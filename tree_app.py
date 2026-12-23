"""Tree ID: identifies a tree from photos with Pl@ntNet and FlorID.

Needs Python 3.10 or newer. On Windows and Mac also one small package:

    python -m pip install truststore      (on Windows also:  py -m pip ...)

On a PC: run  python tree_app.py  and keep it running while you use the app.
On a server: set TREE_ID_SERVER=1 and ACCESS_CODE (see tree-id.yaml). Everyone
must then enter the access code once per device. There it also updates itself
from GitHub: see "Updates" below.

It uses the settings.json next to this file. Don't publish that file: it holds
your Pl@ntNet key.
"""

import gzip
import hashlib
import hmac
import html
import json
import os
import re
import shutil
import signal
import socket
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from base64 import b64decode
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from http.cookies import CookieError, SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

try:
    # Checks certificates the way the operating system does. Python's own check
    # on Windows can miss a certificate authority that the system does trust.
    import truststore
    TLS = truststore.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
except ImportError:
    TLS = ssl.create_default_context()

PLANTNET_URL = "https://my-api.plantnet.org/v2/identify/"
FLORID_URL = "https://speciesid.wsl.ch/florid"
COMMONS_URL = "https://commons.wikimedia.org/w/api.php"
WIKIPEDIA_URL = "https://%s.wikipedia.org/api/rest_v1/page/summary/"
ARTICLE_URL = "https://%s.wikipedia.org/w/api.php"
GBIF_URL = "https://api.gbif.org/v1/species/"
AGENT = "TreeID/1.0 (https://github.com/ThePotatoSensei/tree-id; a family's tree identifier)"

UPDATE_URL = os.environ.get("TREE_ID_UPDATE_URL") or (
    "https://raw.githubusercontent.com/ThePotatoSensei/tree-id/main/tree_app.py")
UPDATE_EVERY = float(os.environ.get("TREE_ID_UPDATE_EVERY") or 600)      # seconds

OWN_FILE = Path(__file__).resolve()
SETTINGS_FILE = Path(os.environ.get("TREE_ID_SETTINGS") or OWN_FILE.with_name("settings.json"))
DEFAULTS = {
    "plantnet_key": "",
    "plantnet_flora": "all",
    "language": "en",
    "port": 8000,
    "phone_access": None,       # asked once, then true or false
}
LANGUAGES = {"en": "eng", "it": "ita"}     # what the page offers, and GBIF's names for them
MAX_BODY = 12 * 1024 * 1024
SERVER_MODE = os.environ.get("TREE_ID_SERVER") == "1"
settings = dict(DEFAULTS)
busy = threading.BoundedSemaphore(4)        # identifications at the same time
PHOTO_PAUSE = 1.0           # seconds between two pictures asked from Wikimedia
RESULT = 3                  # goes up when saved results should be counted again
quota = {"left": None}                      # Pl@ntNet identifications left today, for everyone

# --- How certain is a result? -------------------------------------------------
# First values, set from few test photos. "Copy test results" in the app's settings
# gives the real scores of trees you marked, to adjust them with.
SURE = 0.70             # confidence needed to call the species certain
GENUS_SURE = 0.55       # the same for the genus
OPPOSED = 0.30          # a service this confident in another genus casts doubt
WEAK_SCORE = 0.25       # below this for every genus, the photo shows too little
TRUST = 1.5             # how fast a service loses its say when it recognises little
FLOOR = 0.002           # score assumed for a species a service left out


# --- Talking to the services -------------------------------------------------

def fetch(url, body=None, content_type=None, timeout=45):
    """Returns (HTTP status or 0, answer). The answer is a dict with "error" on failure."""
    headers = {"Accept": "application/json",
               "User-Agent": AGENT}
    if content_type:
        headers["Content-Type"] = content_type
    request = urllib.request.Request(url, data=body, headers=headers)
    try:
        with urllib.request.urlopen(request, timeout=timeout, context=TLS) as reply:
            status, raw = reply.status, reply.read()
    except urllib.error.HTTPError as err:
        status, raw = err.code, err.read()
    except OSError as err:              # also covers URLError and timeouts
        reason = getattr(err, "reason", err)
        if isinstance(reason, ssl.SSLCertVerificationError) and "truststore" not in sys.modules:
            print("Can't check the certificate of %s. Install truststore." % url.split("?")[0])
            return 0, {"error": "certificate"}
        print("Can't reach %s: %s" % (url.split("?")[0], reason))
        return 0, {"error": "unreachable"}
    try:
        return status, json.loads(raw)
    except ValueError:
        return status, {"error": "unreadable"}


def problem(status, answer):
    """A short code. The page turns it into a sentence in the reader's language."""
    if status == 0 or status == 200:
        return answer.get("error", "unreadable") if isinstance(answer, dict) else "unreadable"
    return {401: "key", 403: "key", 429: "limit"}.get(status, "http %d" % status)


def language(wanted):
    return wanted if wanted in LANGUAGES else settings["language"]


def ask_plantnet(images, organs, lang):
    """Returns (list of species, organs seen in the photos, error or None).
    `organs` says what each photo shows: leaf, fruit, flower, bark or auto."""
    key = str(settings["plantnet_key"]).strip()
    if not key:
        return [], [], "no key"
    boundary = uuid.uuid4().hex
    body = b""
    for number, (image, organ) in enumerate(zip(images, organs), 1):
        body += (
            '--%s\r\nContent-Disposition: form-data; name="organs"\r\n\r\n%s\r\n'
            '--%s\r\nContent-Disposition: form-data; name="images"; filename="photo%d.jpg"\r\n'
            "Content-Type: image/jpeg\r\n\r\n" % (boundary, organ, boundary, number)
        ).encode() + b64decode(image) + b"\r\n"
    body += ("--%s--\r\n" % boundary).encode()
    query = urllib.parse.urlencode({
        "api-key": key, "lang": lang, "nb-results": 10,
        "include-related-images": "true"})
    flora = urllib.parse.quote(str(settings["plantnet_flora"]), safe="")
    status, answer = fetch(PLANTNET_URL + flora + "?" + query, body,
                           "multipart/form-data; boundary=" + boundary)
    if status == 404:
        return [], [], "no plant"
    if status != 200 or "results" not in answer:
        return [], [], problem(status, answer)
    species = []
    for row in answer["results"]:
        photos = {}
        for image in row.get("images", []):
            slot = {"habit": "tree", "leaf": "leaf", "bark": "bark", "fruit": "fruit"}.get(image.get("organ"))
            if slot:
                photos.setdefault(slot, []).append({
                    "small": image["url"]["m"], "medium": image["url"]["o"], "large": image["url"]["o"],
                    "credit": image.get("citation", "Pl@ntNet"), "page": "https://identify.plantnet.org/"})
        species.append({
            "name": row["species"]["scientificNameWithoutAuthor"], "score": row["score"],
            "common": row["species"].get("commonNames") or [], "photos": photos,
            "gbif": str((row.get("gbif") or {}).get("id") or "")})
    seen = [o.get("organ") for o in answer.get("predictedOrgans", [])]
    organs = [o for o in seen + organs if o and o != "auto"]
    quota["left"] = answer.get("remainingIdentificationRequests")
    return species, organs, None


def ask_florid(images, also, place, date):
    """Returns (list of species, error or None). `also` holds names to score as well."""
    body = {"images": images, "num_taxon_ids": 10, "lat": None, "lon": None, "date": None}
    if place:
        body.update(lat=place[0], lon=place[1], date=date)
    if also:
        body["req_taxon_ids"] = also[:100]
    status, answer = fetch(FLORID_URL, json.dumps(body).encode(), "application/json")
    if status not in (0, 200, 429) and also:
        del body["req_taxon_ids"]
        status, answer = fetch(FLORID_URL, json.dumps(body).encode(), "application/json")
    if status != 200 or "top_n" not in answer:
        return [], problem(status, answer)
    found = {}
    tables = [answer["top_n"].get("by_image"), answer["top_n"].get("by_combined"), answer.get("requested_taxa")]
    for table in filter(None, tables):
        for i, name in enumerate(table["name"]):
            if not name:
                continue
            # The combined score uses the location; it's empty when there is none.
            score = table["combined_model"][i]
            if score is None:
                score = table["image_model"][i]
            found[name] = (score or 0) / 100
    return [{"name": n, "score": s} for n, s in found.items()], None


# --- Names -------------------------------------------------------------------

def split_name(name):
    """'Platanus ×hispanica Münchh.' -> ('Platanus', 'hispanica', True)"""
    words = name.replace("×", " × ").split()
    if words and words[0] == "×":
        words = words[1:]
    hybrid = len(words) > 2 and words[1] in ("×", "x")
    if hybrid:
        del words[1]
    return words[0], (words[1] if len(words) > 1 else "sp."), hybrid


def key_of(name):
    genus, epithet, _ = split_name(name)
    return (genus + " " + epithet).lower()


def pretty(name):
    genus, epithet, hybrid = split_name(name)
    return genus + (" × " if hybrid else " ") + epithet


@lru_cache(maxsize=2000)
def gbif_match(name):
    """The accepted GBIF number of a species, so that synonyms can be paired up."""
    status, answer = fetch(GBIF_URL + "match?" + urllib.parse.urlencode(
        {"name": name, "kingdom": "Plantae"}), timeout=8)
    if status != 200 or answer.get("rank") != "SPECIES":
        return ""
    return str(answer.get("acceptedUsageKey") or answer.get("usageKey") or "")


def pair_synonyms(plantnet, florid):
    """Gives FlorID's species the same key as Pl@ntNet's when GBIF says they're one."""
    for row in plantnet + florid:
        row["key"] = key_of(row["name"])
    known = {row["key"] for row in plantnet}
    by_number = {row["gbif"]: row["key"] for row in plantnet if row["gbif"]}
    lonely = [row for row in florid if row["key"] not in known and row["score"] >= 0.005]
    if by_number and lonely:
        with ThreadPoolExecutor(8) as pool:
            for row, number in zip(lonely, pool.map(lambda r: gbif_match(r["name"]), lonely)):
                row["key"] = by_number.get(number, row["key"])


# --- Combining the two answers -----------------------------------------------

def by_genus(table):
    totals = {}
    for key, value in table.items():
        totals[key.split()[0]] = totals.get(key.split()[0], 0) + value
    return totals


def top(table):
    return max(table, key=table.get) if table else None


def strength(table):
    """How much a service recognised in the photo: the score of its best genus."""
    return min(1, max(by_genus(table).values(), default=0))


def say(p, f):
    """How much each service counts, adding up to 1. One that recognised nearly
    nothing says nearly nothing: its low scores are no evidence against a tree."""
    a, b = strength(p) ** TRUST, strength(f) ** TRUST
    return (a / (a + b), b / (a + b)) if a + b else (0.5, 0.5)


def pool_scores(p, f, weights, agreement):
    """Combines two score tables into shares that add up to 1.

    "agreement" sharpens the result when both services recognised something.
    FlorID only knows plants found in Switzerland. The others keep the share that
    Pl@ntNet gave them, less only when FlorID is confident in something it knows.
    """
    wp, wf = weights
    both = {k: (max(p.get(k, 0), FLOOR) ** wp * max(f[k], FLOOR) ** wf) ** (1 + agreement) for k in f}
    only_p = {k: v for k, v in p.items() if k not in f}
    total_p = sum(p.values())
    known = sum(p.get(k, 0) for k in f) / total_p if total_p else 1
    voice = wf * min(1, sum(f.values()))
    part = (wp * known + voice) / (wp + voice) if only_p and wp + voice else 1
    size, rest = sum(both.values()), sum(only_p.values())
    shares = {k: part * v / size for k, v in both.items()} if size else {}
    shares.update({k: (1 - part) * v / rest for k, v in only_p.items()} if rest else {})
    return shares


def combine(plantnet, florid):
    """First settles the genus, then the species within it. Returns the scores of
    both services and the confidence in each species, from 0 to 1."""
    p = {r["key"]: r["score"] for r in plantnet}
    f = {}
    for r in florid:
        f[r["key"]] = max(r["score"], f.get(r["key"], 0))
    if not p or not f:
        return p, f, dict(p or f)
    same = top(by_genus(p)) == top(by_genus(f))
    weights, agreement = say(p, f), min(strength(p), strength(f)) if same else 0
    inside = lambda t, genus: {k: v for k, v in t.items() if k.split()[0] == genus}
    # What the services left for "something else entirely" lowers every confidence.
    seen = sum(w * min(1, sum(t.values())) for w, t in zip(weights, (p, f)))
    seen = 1 - (1 - seen) * (1 - agreement)
    trust = {}
    for genus, share in pool_scores(by_genus(p), by_genus(f), weights, agreement).items():
        for key, part in pool_scores(inside(p, genus), inside(f, genus), weights, agreement).items():
            trust[key] = seen * share * part
    return p, f, trust


def judge(p, f, trust):
    """Returns "sure", "genus", "unsure" or "weak" for the best species."""
    best = top(trust)
    genus = best.split()[0]
    if max(strength(p), strength(f)) < WEAK_SCORE:
        return "weak"
    if any(strength(t) >= OPPOSED and top(by_genus(t)) != genus for t in (p, f)):
        return "unsure"
    if trust[best] >= SURE:
        return "sure"
    return "genus" if by_genus(trust)[genus] >= GENUS_SURE else "unsure"


def identify(data):
    images = data["images"]
    if not isinstance(images, list) or not 1 <= len(images) <= 5:
        raise ValueError("Send 1 to 5 photos")
    organs = [o if o in ("leaf", "fruit", "flower", "bark") else "auto" for o in data.get("organs") or []]
    organs = (organs + ["auto"] * len(images))[:len(images)]
    place = None
    if data.get("lat") is not None and data.get("lon") is not None:
        place = (float(data["lat"]), float(data["lon"]))
    date = data.get("date")
    if date and not re.fullmatch(r"\d{4}-\d\d-\d\d", str(date)):
        raise ValueError("Bad date")
    lang = language(data.get("lang"))

    plantnet, organs, plantnet_error = ask_plantnet(images, organs, lang)
    names = []
    for row in plantnet:
        genus, epithet, hybrid = split_name(row["name"])
        names.append(genus + (" ×" if hybrid else " ") + epithet)     # FlorID's spelling
    florid, florid_error = ask_florid(images, names, place, date)
    pair_synonyms(plantnet, florid)
    return {"plantnet_error": plantnet_error, "florid_error": florid_error,
            "organs": organs, "left": quota["left"], **rank(plantnet, florid, lang)}


def rank(plantnet, florid, lang):
    """The combined result: the best tree always, then up to four that aren't far behind."""
    result = {"version": RESULT, "verdict": "none", "trees": []}
    p, f, trust = combine(plantnet, florid)
    if not trust:
        return result
    result["verdict"] = judge(p, f, trust)
    result["say"] = [round(w, 3) for w in say(p, f)]
    ranked = sorted(trust, key=trust.get, reverse=True)
    best = ranked[0]
    result["genus"] = split_name(next(r for r in plantnet + florid if r["key"] == best)["name"])[0]
    for key in [k for k in ranked if k == best or trust[k] >= max(0.004, 0.06 * trust[best])][:5]:
        a = next((r for r in plantnet if r["key"] == key), None)
        b = next((r for r in florid if r["key"] == key), None)
        result["trees"].append({
            "name": pretty((a or b)["name"]), "guide": guide_key(key),
            "common": merge_names(guide_names(key, lang), a["common"] if a else []),
            "photos": a["photos"] if a else {},
            "plantnet": p.get(key), "florid": f.get(key),
            "confidence": round(min(trust[key], 0.99), 3)})
    listing = lambda t, rows: [
        {"name": pretty(next(r for r in rows if r["key"] == k)["name"]), "guide": guide_key(k), "score": round(v, 4)}
        for k, v in sorted(t.items(), key=lambda kv: -kv[1])[:10]]
    result["plantnet_top"], result["florid_top"] = listing(p, plantnet), listing(f, florid)
    return result


def recount(data):
    """Ranks a saved result again, after a change in how the scores are combined."""
    old = data["result"]
    details = {t["name"]: t for t in old["trees"]}
    def rows(service):
        scores = {r["name"]: r["score"] for r in old.get(service + "_top") or []}
        scores.update({n: t[service] for n, t in details.items() if t.get(service) is not None})
        return [{"name": str(n), "score": float(v), "key": key_of(str(n)), "gbif": "",
                 "common": details.get(n, {}).get("common", []),
                 "photos": details.get(n, {}).get("photos", {})} for n, v in scores.items()]
    keep = {k: old.get(k) for k in ("plantnet_error", "florid_error", "organs", "left")}
    return {**keep, **rank(rows("plantnet"), rows("florid"), language(data.get("lang")))}


# --- The field guide -----------------------------------------------------------

PARTS = ("leaf", "bark", "fruit", "tip")
CONIFERS = {"abies", "picea", "larix", "pinus", "pseudotsuga", "taxus", "cedrus", "sequoiadendron", "sequoia",
            "metasequoia", "taxodium", "cryptomeria", "cunninghamia", "cupressus", "chamaecyparis", "thuja",
            "platycladus", "calocedrus", "juniperus", "araucaria", "sciadopitys", "tsuga"}
PALMS = {"trachycarpus", "chamaerops", "phoenix"}
HYBRIDS = {"platanus hispanica", "tilia europaea", "populus canadensis", "salix fragilis", "cupressus leylandii",
           "aesculus carnea", "magnolia soulangeana"}
# Other scientific names that the services or Wikipedia use for trees in the guide.
OTHER_NAMES = {
    "platanus acerifolia": "platanus hispanica", "aria edulis": "sorbus aria",
    "torminalis glaberrima": "sorbus torminalis", "cormus domestica": "sorbus domestica",
    "scandosorbus intermedia": "sorbus intermedia", "crataegus germanica": "mespilus germanica",
    "rhaphiolepis bibas": "eriobotrya japonica", "hesperocyparis arizonica": "cupressus arizonica",
    "hesperocyparis glabra": "cupressus arizonica", "cupressus glabra": "cupressus arizonica",
    "cuprocyparis leylandii": "cupressus leylandii", "hesperotropsis leylandii": "cupressus leylandii",
    "cupressocyparis leylandii": "cupressus leylandii", "thuja orientalis": "platycladus orientalis",
    "alnus viridis": "alnus alnobetula", "betula alba": "betula pubescens", "betula verrucosa": "betula pendula",
    "quercus sessiliflora": "quercus petraea", "quercus pedunculata": "quercus robur",
    "fraxinus oxycarpa": "fraxinus angustifolia", "tilia vulgaris": "tilia europaea",
    "ulmus campestris": "ulmus minor", "ulmus procera": "ulmus minor", "ulmus carpinifolia": "ulmus minor",
    "populus euramericana": "populus canadensis", "salix sepulcralis": "salix babylonica",
    "salix pendulina": "salix babylonica", "salix euxina": "salix fragilis", "salix rubens": "salix fragilis",
    "malus pumila": "malus domestica", "prunus amygdalus": "prunus dulcis", "sophora japonica": "styphnolobium japonicum",
    "rhus hirta": "rhus typhina", "camphora officinarum": "cinnamomum camphora", "cerasus avium": "prunus avium",
    "padus avium": "prunus padus", "padus serotina": "prunus serotina", "laurocerasus officinalis": "prunus laurocerasus",
    "poncirus trifoliata": "citrus trifoliata", "frangula dodonei": "frangula alnus", "benthamidia japonica": "cornus kousa",
    "benthamidia florida": "cornus florida", "elaeagnus rhamnoides": "hippophae rhamnoides",
}


def read_guide(trees, pictures):
    table = lambda text: [line.split("|") for line in text.splitlines() if line and line[0] != "#"]
    guide = {}
    for place, (key, en, it, height, origin, poison, *rest, like) in enumerate(table(trees)):
        genus, epithet = key.split()
        guide[key] = {"names": {"en": en, "it": it}, "origin": origin, "poison": int(poison),
                      "height": [int(n) for n in height.split("-")], "like": like, "common": place < 60,
                      "kind": "conifer" if genus in CONIFERS else "palm" if genus in PALMS else "broad",
                      "name": "%s %s%s" % (genus.capitalize(), "× " if key in HYBRIDS else "", epithet),
                      "en": dict(zip(PARTS, rest[0::2])), "it": dict(zip(PARTS, rest[1::2])),
                      "files": {slot: [] for slot in ("tree", "bark", "leaf", "fruit")}}
    for key, *files in table(pictures):
        guide[key]["files"] = {slot: ids.split(",") if ids else []
                               for slot, ids in zip(("tree", "bark", "leaf", "fruit"), files)}
    return guide


def guide_key(key):
    key = OTHER_NAMES.get(key, key)
    return key if key in GUIDE else None


def guide_names(key, lang):
    key = guide_key(key)
    return [GUIDE[key]["names"].get(lang) or GUIDE[key]["names"]["en"]] if key else []


def merge_names(*lists):
    """Joins lists of names without repeats that differ only in capitals or hyphens."""
    seen = {}
    for name in (n for names in lists for n in names):
        seen.setdefault(re.sub(r"[\s-]", "", name).casefold(), name)
    return list(seen.values())[:3]


# Wikimedia refuses pictures that are asked for too fast. So this program fetches the
# first picture of every part slowly, keeps it in a temporary folder and serves it itself.
# Phones ask Wikimedia for the others. On a mobile network many people share one address,
# so Wikimedia often refuses a phone: then this program fetches that picture for it.
album = {"photos": {}, "seen": {}, "asked": 0.0, "lock": threading.Lock(), "guide": b"[]", "mark": ""}
PHOTO_FOLDER = Path(os.environ.get("TREE_ID_WORK") or ("/dev/shm" if SERVER_MODE else tempfile.gettempdir())) / "tree-id-photos"
KEEP_FREE = 12_000_000          # that folder is small in a container, and updates need room there too
fetching = threading.BoundedSemaphore(4)


def first_photos(slot):
    return [entry["files"][slot][0] for entry in GUIDE.values() if entry["files"][slot]]


def photo_file(wanted, width=330, tries=2):
    """The bytes of a picture, by its number, or None. Only pictures that this program
    showed before can be asked for, and only the small main ones of the guide are kept."""
    path = PHOTO_FOLDER / (wanted + ".jpg")
    if width == 330 and path.is_file():
        return path.read_bytes()
    photo = album["photos"].get(wanted) or album["seen"].get(wanted)
    if not photo:
        return None
    data = None
    for attempt in range(tries):
        with fetching:
            request = urllib.request.Request(photo["medium"].replace("/960px-", "/%dpx-" % width),
                                             headers={"User-Agent": AGENT})
            try:
                with urllib.request.urlopen(request, timeout=20, context=TLS) as reply:
                    data = reply.read(6_000_000)
                break
            except OSError as err:          # 429 means: too fast
                if attempt + 1 == tries:
                    print("No picture %s: %s" % (wanted, err))
                    return None
        time.sleep((1.5 if tries == 2 else 4) * (attempt + 1))
    if width != 330 or not any(wanted in first_photos(slot) for slot in SLOTS):
        return data
    try:
        PHOTO_FOLDER.mkdir(exist_ok=True)
        if shutil.disk_usage(PHOTO_FOLDER).free > KEEP_FREE + len(data):
            half = path.with_suffix(".%s" % uuid.uuid4().hex[:8])
            half.write_bytes(data)
            half.replace(path)
    except OSError:                         # no space: then it's asked for again next time
        pass
    return data


def gather_photos():
    """Runs in the background after every start."""
    guide_answer()
    files = {number for slot in SLOTS for number in first_photos(slot)}
    for old in PHOTO_FOLDER.glob("*.*") if PHOTO_FOLDER.is_dir() else []:
        if old.stem not in files or old.suffix != ".jpg":
            old.unlink(missing_ok=True)     # a picture that was replaced, or half of one
    for slot in ("leaf", "tree", "fruit", "bark"):
        for number in first_photos(slot):
            path = PHOTO_FOLDER / (number + ".jpg")
            if not path.is_file():
                photo_file(number, tries=4)
                if not path.is_file() and PHOTO_FOLDER.is_dir() and shutil.disk_usage(PHOTO_FOLDER).free < KEEP_FREE * 1.1:
                    return print("No room for more pictures of the guide. The others come from Wikimedia.")
                time.sleep(PHOTO_PAUSE)
    print("The guide's pictures are ready.")


def guide_photos():
    """What Commons says about the pictures of the guide, asked once a day."""
    wanted = {number for entry in GUIDE.values() for files in entry["files"].values() for number in files}
    pause = 86400 if len(album["photos"]) == len(wanted) else 300
    if time.time() - album["asked"] > pause or not album["asked"]:
        album["asked"] = time.time()
        numbers = sorted(wanted - album["photos"].keys() if pause == 300 else wanted)
        with ThreadPoolExecutor(3) as pool:
            for found in pool.map(numbered_photos, [numbers[i:i + 50] for i in range(0, len(numbers), 50)]):
                album["photos"].update(found)
        album["mark"] = ""
        print("Pictures for the guide: %d of %d" % (len(album["photos"]), len(wanted)))
    return album["photos"]


def guide_answer():
    """The whole guide for the app, already compressed, and a mark that changes with it."""
    with album["lock"]:
        photos = guide_photos()
        if not album["mark"]:
            guide = []
            for key, entry in GUIDE.items():
                sets = {}
                for slot, numbers in entry["files"].items():
                    sets[slot] = [dict(photos[n]) for n in numbers if n in photos]
                    if sets[slot] and numbers[0] in photos:
                        sets[slot][0]["small"] = "/photo/" + numbers[0]
                guide.append({**{k: v for k, v in entry.items() if k != "files"}, "key": key, "photos": sets})
            plain = json.dumps(guide, ensure_ascii=False, separators=(",", ":")).encode()
            album["guide"], album["mark"] = gzip.compress(plain, 7), '"%s"' % hashlib.sha256(plain).hexdigest()[:16]
        return album["guide"], album["mark"]


# --- Pictures and text about a species ----------------------------------------

# For each part of a tree: which Commons categories hold it, words to search with,
# words in a file name that speak for a picture, and words that speak against it.
SLOTS = {
    "tree": (r"\b(habitus|habit|notable specimens|solitary trees?|trees)\b", ["tree"],
             r"habit|tree|baum|albero|arbre|solit",
             r"leaf|leaves|bark|flower|fruit|cone|bud|twig|bonsai|juvenile|street|trunk|detail|fung|trametes|root|log|fell"),
    "bark": (r"\b(bark|trunks?)\b", ["bark", "trunk"],
             r"bark|trunk|rinde|borke|stamm|tronc|cortecc|corteza|[ée]corce",
             r"branch|twig|zweig|leaf|leaves|litter|log\b|logs|cut|section|lying|fallen|moss|lichen|ivy|hole|carv"
             r"|resin|young|fung|beetle|nest|burl|insect|damage|canker"),
    "leaf": (r"\b(leaves|leaf|foliage|needles)\b", ["leaves", "leaf"],
             r"leaf|leaves|foliage|blatt|bl[äa]tter|foglia|foglie|feuille|needle|hoja",
             r"autumn|fall|herbst|gall|mildew|miner|skelet|litter|dry|dead|flower|bud|scar|rust|insect|disease|spot"
             r"|cultivar|variegat|snow|winter|bark|trunk"),
    "fruit": (r"\b(fruits?|cones?|acorns?|nuts?|samaras?|berries|strobili)\b", ["fruit", "cone"],
              r"fruit|cone|acorn|nut|samara|berr|frucht|frutt|zapfen|seed|cherr",
              r"flower|\bmale|pollen|gall|insect|bird|dish|food|cake|market|cook|wine|\boil|fung|mushroom"),
}
NEVER = (r"illustr|herbar|diagram|\bmap\b|distribut|stamp|drawing|plate|seedling|\bwood\b|timber|stump|microscop"
         r"|pressed|k[oö]hler|flora von|sculpt|museum|coin|cross.section|1[789]\d\d\b")
IMAGE_INFO = {"prop": "imageinfo", "iiprop": "url|size|mime|extmetadata", "iiurlwidth": 960,
              "iiextmetadatafilter": "Artist|LicenseShortName|Assessments"}


def commons(post=False, **query):
    query.update(action="query", format="json", formatversion=2)
    query = urllib.parse.urlencode(query)
    if post:
        status, answer = fetch(COMMONS_URL, query.encode(), "application/x-www-form-urlencoded", timeout=20)
    else:
        status, answer = fetch(COMMONS_URL + "?" + query, timeout=15)
    return answer.get("query", {}) if status == 200 else {}


def read_photo(page):
    """One picture from an answer of Commons, or None if it can't be used."""
    info = (page.get("imageinfo") or [{}])[0]
    if info.get("mime") != "image/jpeg" or min(info["width"], info["height"]) < 500:
        return None
    meta = info.get("extmetadata", {})
    plain = lambda f: html.unescape(re.sub(r"<[^>]+>", "", meta.get(f, {}).get("value", ""))).strip()
    author = " ".join(plain("Artist").split())[:60] or "Unknown author"
    medium = info["thumburl"].split("?")[0]
    photo = {"id": str(page.get("pageid", "")), "small": medium.replace("/960px-", "/500px-"), "medium": medium,
            "large": medium.replace("/960px-", "/1280px-") if info["width"] > 1280 else medium,
            "credit": "%s / Wikimedia Commons, %s" % (author, plain("LicenseShortName") or "see page"),
            "page": info["descriptionurl"]}
    if len(album["seen"]) > 5000:
        album["seen"].clear()
    album["seen"][photo["id"]] = photo
    return photo


def named_photos(names):
    """Looks up pictures by file name."""
    answer = commons(post=True, titles="|".join("File:" + n for n in names), **IMAGE_INFO)
    photos = {page["title"][5:]: read_photo(page) for page in answer.get("pages", [])}
    return {name: photo for name, photo in photos.items() if photo}


def numbered_photos(numbers):
    """Looks up pictures by their page number, which stays when a file is renamed."""
    answer = commons(post=True, pageids="|".join(numbers), **IMAGE_INFO)
    photos = {str(page.get("pageid")): read_photo(page) for page in answer.get("pages", [])}
    return {number: photo for number, photo in photos.items() if photo}


def search_photos(slot, genus="", **query):
    """Pictures from a category or a search, the most promising first."""
    good, bad = SLOTS[slot][2:]
    ranked = []
    for page in commons(**IMAGE_INFO, **query).get("pages", []):
        photo, title = read_photo(page), page["title"][5:]
        # A search also finds other plants, so there the name must be in the title.
        if not photo or re.search(NEVER, title, re.I) or genus.lower() not in title.lower():
            continue
        points = 1.5 * bool(re.search(good, title, re.I)) - 3 * bool(re.search(bad, title, re.I))
        points += 2 * bool(page["imageinfo"][0].get("extmetadata", {}).get("Assessments", {}).get("value"))
        if points >= 0:
            ranked.append((-points, page.get("index", 0), len(ranked), photo))
    return [r[-1] for r in sorted(ranked, key=lambda r: r[:3])]


def slot_photos(slot, name, categories):
    pattern, words = SLOTS[slot][:2]
    photos = []
    for title in [c for c in categories if re.search(pattern, c, re.I)][:2]:
        photos += search_photos(slot, generator="categorymembers", gcmtitle=title, gcmtype="file", gcmlimit=50)
    if slot == "tree" and len(photos) < 3:
        photos += lead_photos(name)
    for word in words:
        if len(photos) < 3:
            photos += search_photos(slot, name.split()[0], generator="search", gsrnamespace=6, gsrlimit=20,
                                    gsrsearch='"%s" %s filetype:bitmap' % (name, word))
    return list({p["page"]: p for p in photos}.values())[:5]


def lead_photos(name):
    """The picture at the top of the article in a few languages: usually the whole tree."""
    names = []
    for lang in ("de", "en", "fr", "it"):
        status, answer = fetch(ARTICLE_URL % lang + "?" + urllib.parse.urlencode({
            "action": "query", "prop": "pageimages", "piprop": "name", "redirects": 1,
            "format": "json", "formatversion": 2, "titles": name}), timeout=10)
        pages = answer.get("query", {}).get("pages", []) if status == 200 else []
        names += [p["pageimage"].replace("_", " ") for p in pages if p.get("pageimage")]
    good = [n for n in dict.fromkeys(names)
            if not re.search(NEVER + "|" + SLOTS["tree"][3], n, re.I)]
    found = named_photos(good) if good else {}
    return [found[n] for n in good if n in found]


def about(name, wanted):
    for lang in dict.fromkeys([wanted, "en"]):
        status, page = fetch(WIKIPEDIA_URL % lang + urllib.parse.quote(name.replace(" ", "_"), safe=""), timeout=10)
        if status == 200 and page.get("type") == "standard" and page.get("extract"):
            return page
    return {}


METRES = r"(\d{1,3}(?:[.,]\d)?)(?:\s*(?:[–-]|to|and|a|e|e i|ai)\s*(\d{1,3}(?:[.,]\d)?))?\s*(?:m|metres|meters|metri)\b"


def find_height(text):
    """The first height in a text such as '... a tree 25–40 m tall', as [from, to]."""
    for sentence in re.split(r"(?<=[.;])\s+", text):
        if not re.search(r"\b(tall|height|high|grow(s|ing)|reach(es|ing)|altezza|alt[oa]|raggiung\w+)\b", sentence, re.I):
            continue
        for match in re.finditer(METRES, sentence):
            # The words around this number, but not those that belong to the next one.
            edge = r"[\d,]|\bwith\b|\bcon\b"
            before = re.split(edge, sentence[max(0, match.start() - 40):match.start()])[-1]
            around = before + " " + re.split(edge, sentence[match.end():match.end() + 40])[0]
            if re.search(r"diamet|sea level|altitud|elevation|livello del mare|s\.l\.m|slm|\bwide|\blarg(?:[oa]|hezza)\b|above", around, re.I):
                continue
            low, high = (float(n.replace(",", ".")) if n else 0 for n in match.groups())
            if 2 <= max(low, high) <= 120:
                return sorted({round(n) for n in (low, high) if n})
    return None


def shorten(text, limit):
    """Cuts a text after the last whole sentence that fits."""
    if len(text) <= limit:
        return text
    cut = max(text.rfind(end, 0, limit) for end in (". ", ".\n"))
    return text[:cut + 1] if cut > 80 else text[:limit].rsplit(" ", 1)[0] + "…"


DESCRIPTION = r"\n== *(?:Descri|Charact|Caratter|Morfolog|Aspetto)[^=]*==\n(.*?)(?=\n== [^=]|\Z)"


def read_article(text):
    """The part of a Wikipedia article about the look of a species, and its height."""
    text = re.sub(r"\s*\([^()]*\b(?:ft|feet|foot|in|inch|inches)\b[^()]*\)", "", text)
    height = find_height(text.split("\n== ")[0])
    found = re.search(DESCRIPTION, text, re.S)
    if not found:
        return "", height
    looks = re.sub(r"(?m)^===.*$", "", found.group(1))
    looks = re.sub(r"\s*\n\s*", " ", looks).strip()
    return shorten(looks, 520) if len(looks) > 60 else "", find_height(looks) or height


def article(name, wanted):
    """What Wikipedia says about the look and size of a species. When the wanted
    language has no such part, the English article is used."""
    height = None
    for lang in dict.fromkeys([wanted, "en"]):
        status, answer = fetch(ARTICLE_URL % lang + "?" + urllib.parse.urlencode({
            "action": "query", "prop": "extracts", "explaintext": 1, "redirects": 1,
            "format": "json", "formatversion": 2, "titles": name}), timeout=12)
        pages = answer.get("query", {}).get("pages", []) if status == 200 else []
        looks, found = read_article(pages[0].get("extract", "") if pages else "")
        height = height or found
        if looks:
            return {"looks": looks, "looks_lang": lang, "height": height}
    return {"looks": "", "looks_lang": "", "height": height}


def common_names(name, lang):
    number = gbif_match(name)
    if not number:
        return []
    status, answer = fetch(GBIF_URL + number + "/vernacularNames?limit=200", timeout=8)
    if status != 200:
        return []
    for code in dict.fromkeys([LANGUAGES.get(lang, "eng"), "eng"]):
        names = [r["vernacularName"] for r in answer.get("results", []) if r.get("language") == code]
        if names:
            return list({n.casefold(): n for n in reversed(names)}.values())[::-1][:3]
    return []


@lru_cache(maxsize=300)
def species_info(name, lang):
    """Text, names and pictures. The facts and pictures of a tree in the guide come from there."""
    genus, epithet, hybrid = split_name(name)
    key = guide_key(key_of(name))
    slots = [s for s in SLOTS if not (key and GUIDE[key]["files"][s])]
    categories = []
    for spelling in [name, "%s ×%s" % (genus, epithet), "%s %s" % (genus, epithet)][:3 if hybrid else 1]:
        if not slots or categories:
            break
        found = commons(list="categorymembers", cmtitle="Category:" + spelling, cmtype="subcat", cmlimit=200)
        categories = [c["title"] for c in found.get("categorymembers", [])
                      if not re.search("illustration|herbari|seedling|wood|diseas|autumn|in art", c["title"], re.I)]
    with ThreadPoolExecutor(7) as pool:
        photos = {slot: pool.submit(slot_photos, slot, name, categories) for slot in slots}
        page, names = pool.submit(about, name, lang), pool.submit(common_names, name, lang)
        looks = None if key else pool.submit(article, name, lang)
        photos = {slot: job.result() for slot, job in photos.items()}
        page, names = page.result(), names.result()
    return {"photos": photos, "about": shorten(page.get("extract", ""), 420),
            "about_link": page.get("content_urls", {}).get("mobile", {}).get("page", ""),
            "about_lang": page.get("lang", ""), "common": merge_names(guide_names(key_of(name), lang), names),
            **(looks.result() if looks else {})}


# --- The access code -------------------------------------------------------------

class Lock:
    """One shared code. A device that entered it gets a cookie that lasts a year.

    Changing the code signs everybody out.
    """

    def __init__(self, code):
        self.code = self.clean(code)
        self.token = hmac.new(self.code.encode(), b"tree-id session 1", hashlib.sha256).hexdigest()
        self.misses, self.guard = deque(), threading.Lock()

    @staticmethod
    def clean(code):
        return str(code).strip().casefold()     # phones like to add capitals

    def open_for(self, cookie_header):
        if not self.code:
            return True
        try:
            cookie = SimpleCookie(cookie_header or "").get("treeid")
        except CookieError:
            return False
        return bool(cookie) and hmac.compare_digest(cookie.value.encode(), self.token.encode())

    def enter(self, code):
        """Returns the HTTP status: 200 right, 403 wrong, 429 too many wrong codes."""
        with self.guard:
            now = time.monotonic()
            while self.misses and now - self.misses[0] > 900:
                self.misses.popleft()
            if len(self.misses) >= 20:
                return 429
            if hmac.compare_digest(self.clean(code).encode(), self.code.encode()):
                return 200
            self.misses.append(now)
            return 403


lock = Lock("")
CSP = ("default-src 'self'; img-src 'self' https: data: blob:; style-src 'unsafe-inline'; "
       "script-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'self'")


# --- The web server ------------------------------------------------------------

class Handler(BaseHTTPRequestHandler):
    server_version, sys_version = "TreeID", ""
    timeout = 60                # drops connections that stall

    def send(self, status, content, content_type, cookie=None, keep="no-store", extra={}):
        packed = not extra and len(content) > 2000 and "gzip" in self.headers.get("Accept-Encoding", "") \
            and not content_type.startswith("image/")
        if packed:
            content = gzip.compress(content, 6)
        self.send_response(status)
        if packed:
            self.send_header("Content-Encoding", "gzip")
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(content)))
        self.send_header("Cache-Control", keep)
        self.send_header("Content-Security-Policy", CSP)
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Robots-Tag", "noindex, nofollow")
        for name, value in {**extra, **({"Set-Cookie": cookie} if cookie else {})}.items():
            self.send_header(name, value)
        self.end_headers()
        self.wfile.write(content)

    def send_json(self, status, value):
        self.send(status, json.dumps(value).encode(), "application/json")

    def allowed(self):
        return lock.open_for(self.headers.get("Cookie"))

    def do_GET(self):
        path, _, query = self.path.partition("?")
        if path == "/":
            page = PAGE.replace("__VERSION__", version(OWN_FILE)) if self.allowed() else LOGIN
            self.send(200, page.encode("utf-8"), "text/html; charset=utf-8")
        elif path == "/icon.png":
            self.send(200, b64decode(ICON), "image/png")
        elif path == "/manifest.json":
            self.send_json(200, {"name": "Tree ID", "short_name": "Tree ID", "start_url": "/",
                                 "display": "standalone", "background_color": "#e9eee9",
                                 "theme_color": "#e9eee9",
                                 "icons": [{"src": "/icon.png", "sizes": "180x180", "type": "image/png"}]})
        elif not self.allowed():
            self.send_json(401, {"error": "login"})
        elif path == "/version":
            self.send_json(200, {"version": version(OWN_FILE)})
        elif re.fullmatch(r"/photo/\d{1,12}(/960)?", path):
            number, large = path[7:].partition("/")[::2]
            data = photo_file(number, 960 if large else 330)
            if data:
                self.send(200, data, "image/jpeg", keep="private, max-age=7776000, immutable")
            else:
                self.send(503, b"Try again", "text/plain")
        elif path == "/guide":
            content, mark = guide_answer()
            if self.headers.get("If-None-Match") == mark:
                self.send_response(304)
                self.send_header("ETag", mark)
                self.end_headers()
            else:
                packed = "gzip" in self.headers.get("Accept-Encoding", "")
                self.send(200, content if packed else gzip.decompress(content), "application/json", keep="private, no-cache",
                          extra={"ETag": mark, **({"Content-Encoding": "gzip"} if packed else {})})
        elif path == "/species":
            query = urllib.parse.parse_qs(query)
            name = query.get("name", [""])[0]
            if not re.fullmatch(r"[A-Z][a-z-]+ (× )?[a-z.-]+", name):
                return self.send_json(400, {"error": "request"})
            try:
                self.send_json(200, species_info(name, language(query.get("lang", [""])[0])))
            except Exception as err:                    # pictures are optional: never break the page
                print("Pictures for %s failed: %r" % (name, err))
                self.send_json(502, {"error": "pictures"})
        else:
            self.send(404, b"Not found", "text/plain")

    def do_POST(self):
        # Requiring JSON stops other websites from using this program and your key.
        if self.headers.get_content_type() != "application/json":
            return self.send_json(415, {"error": "request"})
        try:
            length = int(self.headers.get("Content-Length", 0))
        except ValueError:
            length = 0
        if self.path == "/login":
            return self.login(length)
        if not self.allowed():                  # before reading any photos
            self.close_connection = True
            return self.send_json(401, {"error": "login"})
        if self.path not in ("/identify", "/recount"):
            self.close_connection = True
            return self.send_json(404, {"error": "request"})
        if not 0 < length <= MAX_BODY:
            self.close_connection = True
            return self.send_json(413, {"error": "large"})
        body = self.rfile.read(length)
        if not busy.acquire(timeout=30):
            return self.send_json(503, {"error": "busy"})
        try:
            result = (identify if self.path == "/identify" else recount)(json.loads(body))
        except (ValueError, KeyError, TypeError) as err:
            print("Could not use a request or an answer: %r" % err)
            return self.send_json(400, {"error": "request"})
        finally:
            busy.release()
        self.send_json(200, result)

    def login(self, length):
        if not 0 < length <= 1000:
            self.close_connection = True
            return self.send_json(400, {"error": "wrong"})
        try:
            code = json.loads(self.rfile.read(length))["code"]
        except (ValueError, KeyError, TypeError):
            return self.send_json(400, {"error": "wrong"})
        status = lock.enter(code)
        if status == 429:
            return self.send_json(429, {"error": "many"})
        if status == 403:
            return self.send_json(403, {"error": "wrong"})
        cookie = "treeid=%s; Path=/; Max-Age=31536000; HttpOnly; SameSite=Lax" % lock.token
        self.send(200, b"{}", "application/json", cookie + ("; Secure" if SERVER_MODE else ""))

    def log_message(self, *args):
        pass


class Server(ThreadingHTTPServer):
    # Windows would otherwise let two programs share one port and mix them up.
    allow_reuse_address = sys.platform != "win32"
    daemon_threads = True

    def handle_error(self, request, client_address):
        if not isinstance(sys.exc_info()[1], (ConnectionError, TimeoutError)):
            super().handle_error(request, client_address)       # a closed page is no error


def load_settings():
    if SETTINGS_FILE.exists():
        try:
            # utf-8-sig also accepts files saved by Windows Notepad
            settings.update(json.loads(SETTINGS_FILE.read_text(encoding="utf-8-sig")))
        except ValueError as err:
            sys.exit("settings.json is not valid JSON: %s" % err)
    if SERVER_MODE:
        return                                  # the files are read-only there
    if sys.stdin.isatty():
        if not str(settings["plantnet_key"]).strip():
            key = input("Paste your Pl@ntNet key and press Enter (or only Enter to skip): ")
            settings["plantnet_key"] = key.strip().strip("\"',").strip()
        if settings["phone_access"] is None:
            answer = input("Let your phone open the app through your Wi-Fi or Tailscale? (y/n): ")
            settings["phone_access"] = answer.strip().lower().startswith(("y", "s"))
    SETTINGS_FILE.write_text(json.dumps(settings, indent=2), encoding="utf-8")


def own_address(target):
    """The address this PC uses towards a target. Sends nothing."""
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        try:
            s.connect((target, 53))
            return s.getsockname()[0]
        except OSError:
            return ""


# --- Updates -------------------------------------------------------------------
#
# On the server, the file you installed only supervises. It downloads the newest
# tree_app.py from GitHub, checks it, runs it, and looks again every 10 minutes.
# If a new version fails, it goes back to the last one that worked. Without
# GitHub, it runs the installed file itself.

def version(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()[:7]


def self_check():
    """Run on every new version before it's used. An error here rejects it."""
    rows = [{"name": "Platanus × hispanica", "score": 0.8, "gbif": ""}]
    other = [{"name": "Platanus ×hispanica Münchh.", "score": 0.7}]
    pair_synonyms(rows, other)
    assert judge(*combine(rows, other)) == "sure"
    # A service that recognised nearly nothing must not pull down one that did.
    rows = [{"key": "quercus robur", "score": 0.64}, {"key": "quercus petraea", "score": 0.12}]
    other = [{"key": "quercus robur", "score": 0.004}, {"key": "fagus sylvatica", "score": 0.05}]
    assert 0.55 < combine(rows, other)[2]["quercus robur"] < 0.7
    assert len(GUIDE) > 200 and all(len(e["en"]) == len(e["it"]) == len(e["files"]) == 4 for e in GUIDE.values())
    assert all(not e["like"] or e["like"] in GUIDE for e in GUIDE.values())
    assert find_height("A large tree growing to 25–40 metres tall with a trunk up to 2 m in diameter.") == [25, 40]
    assert "/identify" in PAGE and "/login" in LOGIN and b64decode(ICON)
    assert callable(serve) and callable(supervise)
    print("ok")


class Supervisor:
    def __init__(self):
        self.folder = Path(os.environ.get("TREE_ID_WORK") or "/dev/shm")    # writable even in a read-only container
        self.etag, self.rejected, self.process, self.running = "", set(), None, OWN_FILE

    def download(self):
        """Returns the path of a new, checked version, or None."""
        request = urllib.request.Request(UPDATE_URL, headers={
            "User-Agent": "TreeID-updater/1.0", "If-None-Match": self.etag})
        try:
            with urllib.request.urlopen(request, timeout=30, context=TLS) as reply:
                code, etag = reply.read(2_000_001), reply.headers.get("ETag", "")
        except urllib.error.HTTPError as err:
            if err.code != 304:
                print("Update check: GitHub answered %d" % err.code)
            return None
        except OSError as err:
            print("Update check failed: %s" % getattr(err, "reason", err))
            return None
        self.etag = etag
        name = hashlib.sha256(code).hexdigest()[:7]
        if len(code) > 2_000_000 or name == version(self.running) or name in self.rejected:
            return None
        path = self.folder / ("tree_app_%s.py" % name)
        path.write_bytes(code)
        try:
            check = subprocess.run([sys.executable, str(path), "--check"], capture_output=True, text=True, timeout=60)
            if check.returncode == 0:
                return path
            reason = (check.stderr.strip().splitlines() or ["no reason given"])[-1]
        except subprocess.TimeoutExpired:
            reason = "it took too long"
        self.reject(path, reason)
        return None

    def reject(self, path, reason):
        print("Version %s rejected: %s" % (version(path), reason))
        self.rejected.add(version(path))
        path.unlink(missing_ok=True)

    def start(self, path):
        self.process = subprocess.Popen([sys.executable, str(path)], env={
            **os.environ, "TREE_ID_CHILD": "1", "TREE_ID_SETTINGS": str(SETTINGS_FILE)})
        for _ in range(60):
            if self.process.poll() is not None:
                return False
            try:
                with urllib.request.urlopen("http://127.0.0.1:8000/icon.png", timeout=5) as reply:
                    return reply.status == 200
            except OSError:
                time.sleep(0.5)
        return False

    def stop(self):
        if self.process and self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(10)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()

    def switch(self, path):
        self.stop()
        if self.start(path):
            old, self.running = self.running, path
            if old not in (OWN_FILE, path):
                old.unlink(missing_ok=True)
            print("Running version %s" % version(path))
            return True
        self.stop()
        self.reject(path, "it didn't start")
        return self.start(self.running)

    def run(self):
        new = self.download()
        if not (self.switch(new) if new else self.start(OWN_FILE)):
            sys.exit("The app didn't start. The lines above say why.")
        if not new:
            print("Running the installed version %s" % version(OWN_FILE))
        next_check, crashes = time.monotonic() + UPDATE_EVERY, deque(maxlen=3)
        while True:
            time.sleep(1)
            now = time.monotonic()
            if self.process.poll() is not None:
                crashes.append(now)
                print("The app stopped by itself. Starting it again.")
                if len(crashes) == 3 and now - crashes[0] < 300 and self.running != OWN_FILE:
                    broken, self.running = self.running, OWN_FILE
                    self.reject(broken, "it stopped three times")
                    crashes.clear()
                time.sleep(2)
                if not self.start(self.running) and self.running == OWN_FILE:
                    sys.exit("The app doesn't start any more.")
            if now >= next_check:
                next_check = now + UPDATE_EVERY
                new = self.download()
                if new:
                    self.switch(new)


def access_code():
    code = os.environ.get("ACCESS_CODE", "")
    if len(Lock.clean(code)) < 10 or Lock.clean(code) == "change-this-code":
        sys.exit("Set ACCESS_CODE to a code of your own with at least 10 characters.")
    return code


def supervise():
    access_code()
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(0))       # what "Stop" in TrueNAS sends
    supervisor = Supervisor()
    try:
        supervisor.run()
    finally:
        supervisor.stop()


def serve():
    """Runs on the server, behind Tailscale Funnel."""
    global lock
    lock = Lock(access_code())
    if not str(settings["plantnet_key"]).strip():
        print("No Pl@ntNet key: copy settings.json from your PC next to tree_app.py.")
    threading.Thread(target=gather_photos, daemon=True).start()
    print("Tree ID is running, protected by the access code.")
    Server(("0.0.0.0", 8000), Handler).serve_forever()


def main():
    if "--check" in sys.argv:
        return self_check()
    if SERVER_MODE and os.environ.get("TREE_ID_CHILD") != "1":
        return supervise()
    load_settings()
    if SERVER_MODE:
        return serve()
    phone, port = bool(settings["phone_access"]), int(settings["port"])
    try:
        server = Server(("0.0.0.0" if phone else "127.0.0.1", port), Handler)
    except OSError as err:
        sys.exit("Can't use port %d (%s).\nIs tree_test.py still running? Stop it, "
                 "or change \"port\" in settings.json." % (port, err))
    if sys.platform in ("win32", "darwin") and "truststore" not in sys.modules:
        print("Package truststore is missing, so Pl@ntNet may fail. To install it, run:")
        print('  "%s" -m pip install truststore' % sys.executable)
    threading.Thread(target=gather_photos, daemon=True).start()
    print("\nTree ID is running. Ctrl+C stops it.")
    print("  On this PC:            http://localhost:%d" % port)
    if phone:
        wifi, tailscale = own_address("192.0.2.1"), own_address("100.100.100.100")
        if wifi:
            print("  Phone, same Wi-Fi:     http://%s:%d" % (wifi, port))
        if tailscale.startswith("100.") and tailscale != wifi:
            print("  Phone, over Tailscale: http://%s:%d" % (tailscale, port))
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")


# --- The page ------------------------------------------------------------------

ICON = (
    "iVBORw0KGgoAAAANSUhEUgAAALQAAAC0CAMAAAAKE/YAAAAAwFBMVEXx9O/r7urp7uno7ujo7eji6eOy6Mur4cWq4MOp4MO51cao"
    "38Km3cCV2bWN17CQ1LCL1K6J0qyI0quI0auI0KuH0KqHz6mGz6qGz6mFz6mGzqmFzqmFzqiFzaiEzqiEzaeDzqeJx6d/x6J2vppm"
    "qIlNj3JCfGQra1IjYUkeX0YcXEMaWUEZWUEZWUAYWUAZWEEYWEAXWD8YV0AXVz8XVz4WVz8XVj8WVT4VVT0VVD0TVDwSUjoRUTkQ"
    "UDgNTzcNTjb42/KIAAAJ7ElEQVR4Xu2ca3OizBaFzUwEjYDwop7WQ8Rw9UKcznBmcLjI//9XbzWIgop0N0jVnGJ9spKgT5ar9242"
    "aM/9C9X7C5k76NbUxaMtdU63pc7pttQ53ZY6p9tS53Rb6pxuS53Tbalzui11TucFkZ5k/ROcho4Df3h/DofDAaLHzZM3DP3Tcdwg"
    "jsNou95s1psgjOPQaxy8UWjoHI6xa1uGrvEcx3H8h2aY9jaKfcdp0u8GoT+dIN5axnjIMAzDJkoe8bq5PkawQezGoKETxrbBMwwz"
    "RCaPEqFHQ5ZhON0K4uawm4Le+bGlcwzLcaPhlUYcxzLshxlETS3KZqAhjG2DZYa3xCdxI4b5sGKvmYw0Ar3zQ5NjRty1x3mNOIYx"
    "dtGuiQXZBLRzXGsM+xAZiRsxYztuouM0AO0cLZ4pDUZeHMOaoVu/29SH3sUmhs2puCFjRPWpa0Mj5uFNxSjTiGuCui60Q8SMzG6A"
    "uia0cyTxOY0IYwQ1Y10P2jlaBNnIgs0Ycb3KVwsa+mu+utTdaMRYx1pdph50qDGV5fkONMuv/ToJqQONCgcFM4q1XsvqGtDQtzkW"
    "u9hddRmzDnUNaCc26IxGVo9/e/QBoYd2QovS57TuxfRrsQZ0rNMaPRyOWH5LbzU1NAxsujxnLaZGqqmhayQ6zccHfV+khYbelqeP"
    "dBIQK6RNNS00auB14lFrKVJD09e7U6jZMfWZFy20644pdh1F2QFlPiihncAu3ehjimNM2lJNC1030rVCTQtdN9K1ih4lNOWmNK8R"
    "y28OdPsPWuiIaiddhObaha7dWhKxtOWDymm487e0W+mLRowVb/c0xZoC2oFB5FlNQJtfQeRRjFKJoR038m1DF0cDzHpcLpbXDWsf"
    "H4hbDCE03EeupUuCNGkCejwVBN3cxKSDMjJo5xBZuiAq6rIZ6JX6Lgma6RH2cyJoJ9oYgqQqAIAlx9aNx2A0mQOgqLKg2xHRBJgE"
    "Gka2Jrwj5AahEbYomwHJyRc+NPyKLPEfNUEGsxVf22mWm6dPBt6BYPgE3REf2g0MYZHajKDHFdCDwaCivrD8anZ6OqAK+hZ/6IQN"
    "DSNDeM9eA4ClWI6EriAOk0tyyaMy5aERNcT2Ghf6M7KEUzQSzWfcfWqWHXI8PxYnk8lEGo95blTGPRCXFxOAKuBPgDGhndAW/5t7"
    "ibKVyLIcL4LlcqmA+Xw+Xy5Xc2nMDe/ZPeBmWaYTqQL2SQEe9Ndho/2T5bl8JbIsN56vFDA7Z3U2A/OlIvJ3sAvpQFJEO8TbiuBB"
    "o0Dnw4HycdteWG68XIIMeLHIFi1QViLHXqeJHefTgaAl3fGw9k9Y0PurQN8tegOWn+cwZFmWz3maKcvxqJiRAfefQtzSgERY+xAs"
    "aNfVpUI4kJbFoseOxquzywAsNE3TMq+RjfNJsYfepANpamPVPRzoe0ZfL0WWmyzPSQYLWVtvt2tNzrBVUZOX+X6U9vArqYIR/cAI"
    "CA409HXxxmgA8k2R5aY5ZgS99f3tGRr1DkMoHMBfJRppMVXX/lc1NQY0DOzbcBStZrlp4b9ayNrG8zYZNGIOAkO8UN81GrvsYUA7"
    "t6Uj1TnVg9Gk6FsRWhX0nb+DsSGuslzfTXRSQH651VZXQ3+5UJdySyqnzDl2nM8Gep/zTifM+8/YUoByqpOXvdK1ZjZGPqqhUTpu"
    "njvVfJY4d2tbHjpldmJLkBfZm1Ps4DnhtcVqaCc2rxvLWcm26WzbJdY56DOziH6fbmlZflVigyIYYfUABwM6KodGARmdWpsCLiXm"
    "Al1kThrpkOXuVI5UiqhjNMVqaBga9wpethj5E4IyVS5/d4a+Zk6s5qa3JfokdOChciVWQifr8E6VvlAne4iFLFjxeYOSQYMsz0k2"
    "0nUgc5MHTzd9x2iK1dCHc7m9rxOBYsUwzKgz6FvmpKOXPFOaD6s61PWhT69loJsFM+oUegtOdePic6XQ/rRyJTYEDRTRCN19Rp1A"
    "/1kb26TWETC3C50UqzN1sp5+bdP6TMLcVDy8bVlDLErNUadFwPMgKTMAE7v6omhlPFwYPCp5hW529vpUub6ImRsqeahO52cHD5Tz"
    "Oi23xMxgIel7r36dftjGSxMCEDQkzHNS8Zpp4zC0HnTEklzz2ubw6ZOtQaSmNkxfh61WsjW91TkhMjoJUOXcTApLioSxDjEWovsj"
    "MoQHjfeu1765/nM5c8HWQtJ31ZHGgSbJRzLeCt39bx9W9v+7bxTWEKG65Lmut8er1KkSagiTqdT5bBxXeDMEHOhHpwFluaaCVkS8"
    "ISQONKlnqdekR52meZW7JRcr06778OSlxGsPEsfjHXfai+M0irUuklQvVTB8YuhkVINjNCb0PrBlcH+McFeLqZof1uAJr7Fgx4M4"
    "IFcTJiyhlYDlM67TyV6vdJBwKwpoVdS3uBddMDPtfnm+jk9NDq1K6jrAuw6A77QLD1t8amJoVVQJbv7Addp1oQ8NQcHbhBBCo5HO"
    "muD6OD60Cw+BKUpXl15Kqkdx1FshdSoYWwJmEujks3C6ADCwSaDfFUE1w8Nn9Sz9LAKnUeULd+ZUmCb3IRR09YMy6NvjVCCKxprw"
    "Y2hk0K7jRbahCiJQVSVrNsq7qkjF1lMCrUg3xwlTww58rGtatE677pcTRGtTnwqCKANFURQgS4Ig6dPC9Yv70IqkK9fHmXYQEt3r"
    "QdARc4Kff+LftmnomiKKoihrumHaniXk3/u70Kpg/O/6uF0UECOTLcRM0HH9OPI2tmXblr2BYRy48eVekOvLF6kUIBihd30czb1i"
    "dNCoaDt79+CHYRgGh9/Qge4e3XVzXqC3TquSbAYuvDmOSoQLsfh1B3v0fQen0conur9JPmFfQ6tA0O04+9PCcTSqA12U4/uWdsIu"
    "QCsqEIC5o/4EwK2ag0a9Z2NqggjeZxfoiaJIwsKwYw93N4ShBqFd1znEG0sHwkqdapufPzfadLUSJd1cR6SV+LEahUbf4BD5a5Pj"
    "x9qvOP6ljccDw/6MfYr7SR+pWWiE7UTbfq/ff3t7e+v3X3tWvGsYmbrkPRA8rPsv3156vV7v5eW1Zx3rfTT1npp2Gu271/2X1++v"
    "r6+v37/9XdDfUnXQlPtpHKXx6Jy+1rMWYud05/RddQvxvrqFmKiLRxePR1vTro23up/u2njXxrs2TqCujf/ftHHzr5h7uD/9t96p"
    "Tr9+6+PcSEWq5jPt7mKj10+ov/d7HzW/+6yljojumfzovaAJ07feG+3XHTzUE5x2oRcafTTL639sGhylX/QM6GS8blmWZVN8+h5H"
    "T4F23d3heDzGwQ7zrhNCPQnahc7OeRLyM+bTLehZTj9VHXRb6pxuS53Tbalzui11Trelzum21Dndljqn21LndFvqnG5LndNtqXO6"
    "Lf2VTv8LQoV7h1c1wHkAAAAASUVORK5CYII="
)

PAGE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>Tree ID</title>
<link rel="manifest" href="/manifest.json">
<link rel="apple-touch-icon" href="/icon.png">
<link rel="icon" href="/icon.png">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-title" content="Tree ID">
<meta name="theme-color" content="#e9eee9" media="(prefers-color-scheme: light)">
<meta name="theme-color" content="#111814" media="(prefers-color-scheme: dark)">
<script>
// Before anything is drawn: the saved choices of this device.
let stored = {};
try { stored = JSON.parse(localStorage.getItem("treeid")) || {}; } catch {}
const prefs = Object.assign({ lang: (navigator.language || "").toLowerCase().startsWith("it") ? "it" : "en", theme: "auto", grows: "planted", scores: true, save: true }, stored);
document.documentElement.lang = prefs.lang;
document.documentElement.dataset.theme = prefs.theme;
</script>
<style>
:root { color-scheme:light dark; --bg:#e9eee9; --card:#fbfdfb; --ink:#14201a; --soft:#526158; --line:#cbd6cd; --main:#17573f; --onmain:#fff; --doubt:#7a4a00; --doubtbg:#fbecc9; --bad:#9c2f1b; --badbg:#f9e1da; --empty:#dfe6df; --pick:#fbfdfb; --shoot:#17573f; --warm:#c2662d; --mid:#b98618; --serif:ui-serif,"New York",Georgia,serif; }
:root[data-theme=light] { color-scheme:light; }
:root[data-theme=dark] { color-scheme:dark; --bg:#111814; --card:#1a231e; --ink:#e7eee9; --soft:#a0b0a6; --line:#33413a; --main:#86cfa9; --onmain:#0c2218; --doubt:#f3cd84; --doubtbg:#3a2d12; --bad:#f6a693; --badbg:#432018; --empty:#25302a; --pick:#4a5f53; --shoot:#1d5c43; --warm:#e08a53; --mid:#dcb04a; }
@media (prefers-color-scheme:dark) { :root[data-theme=auto] { --bg:#111814; --card:#1a231e; --ink:#e7eee9; --soft:#a0b0a6; --line:#33413a; --main:#86cfa9; --onmain:#0c2218; --doubt:#f3cd84; --doubtbg:#3a2d12; --bad:#f6a693; --badbg:#432018; --empty:#25302a; --pick:#4a5f53; --shoot:#1d5c43; --warm:#e08a53; --mid:#dcb04a; } }
* { box-sizing:border-box; }
html { -webkit-text-size-adjust:100%; }
body { margin:0; background:var(--bg); color:var(--ink); font:17px/1.5 system-ui,-apple-system,sans-serif; }
main { max-width:640px; margin:0 auto; padding:calc(20px + env(safe-area-inset-top)) 16px calc(100px + env(safe-area-inset-bottom)); }
h1,h2,h3,p,dl,dd { margin:0; }
h1 { font:700 34px/1.15 var(--serif); }
h1:focus { outline:none; }
h3 { font-size:19px; line-height:1.3; }
.soft { color:var(--soft); font-size:15px; }
.latin { font-family:var(--serif); font-style:italic; }
a { color:var(--main); }
[hidden] { display:none !important; }
:focus-visible { outline:3px solid var(--main); outline-offset:2px; }

button,.button { display:inline-flex; align-items:center; justify-content:center; gap:8px; min-height:50px; padding:10px 18px; border:1.5px solid var(--main); border-radius:12px; background:transparent; color:var(--main); font:600 17px/1.2 system-ui,-apple-system,sans-serif; cursor:pointer; text-align:center; }
label.button:focus-within, .shoot:focus-within, .choice label:focus-within { outline:3px solid var(--main); outline-offset:2px; }
label > input[type=file] { position:absolute; width:1px; height:1px; opacity:0; }
.solid { background:var(--main); color:var(--onmain); }
button:disabled { opacity:.45; cursor:default; }
.wide { width:100%; margin-top:12px; }
.quiet { min-height:44px; padding:8px 4px; border:0; }
.danger { border-color:var(--bad); color:var(--bad); }
.bad { color:var(--bad); }
.top { display:flex; align-items:center; justify-content:space-between; gap:12px; min-height:44px; }

.tabs { position:fixed; z-index:5; left:0; right:0; bottom:0; display:flex; justify-content:center; background:var(--card); border-top:1px solid var(--line); padding-bottom:env(safe-area-inset-bottom); }
.tabs a { flex:1 1 auto; max-width:130px; display:flex; flex-direction:column; align-items:center; gap:2px; padding:8px 0 7px; color:var(--soft); font-size:12.5px; letter-spacing:-.01em; font-weight:600; line-height:1.2; text-decoration:none; }
.tabs a[aria-current] { color:var(--main); }
.tabs svg { width:26px; height:26px; }

/* ---- Home ---- */
.shoot { position:relative; display:grid; place-items:center; align-content:center; gap:4px; min-height:250px; margin-top:18px; padding:28px 20px; border-radius:24px; background:var(--shoot); color:#fff; text-align:center; cursor:pointer; }
.shoot::before { content:""; position:absolute; inset:18px; border-radius:14px; pointer-events:none; opacity:.55;
  background:linear-gradient(currentColor,currentColor) 0 0/28px 3px,linear-gradient(currentColor,currentColor) 0 0/3px 28px,linear-gradient(currentColor,currentColor) 100% 0/28px 3px,linear-gradient(currentColor,currentColor) 100% 0/3px 28px,linear-gradient(currentColor,currentColor) 0 100%/28px 3px,linear-gradient(currentColor,currentColor) 0 100%/3px 28px,linear-gradient(currentColor,currentColor) 100% 100%/28px 3px,linear-gradient(currentColor,currentColor) 100% 100%/3px 28px; background-repeat:no-repeat; }
.shoot svg { width:64px; height:64px; margin-bottom:6px; }
.shoot strong { font-size:24px; line-height:1.2; }
.shoot.over { background:#0c2f21; }
#thumbs { display:grid; grid-template-columns:repeat(5,1fr); gap:8px; }
#thumbs button { position:relative; min-height:0; padding:0; border:0; aspect-ratio:1; border-radius:10px; overflow:hidden; }
#thumbs img { width:100%; height:100%; object-fit:cover; display:block; }
#thumbs span { position:absolute; right:4px; top:4px; width:22px; height:22px; border-radius:50%; background:rgba(0,0,0,.65); color:#fff; font:600 15px/22px system-ui; }
#waiting { margin-top:18px; padding:14px; border-radius:16px; background:var(--card); border:1px solid var(--line); }
#status { margin-bottom:12px; }
fieldset { border:0; padding:0; margin:20px 0 0; min-width:0; }
legend { padding:0; font-weight:600; margin-bottom:8px; }
.choice { display:grid; grid-template-columns:1fr 1fr; gap:4px; padding:4px; background:var(--empty); border-radius:12px; }
.choice.three { grid-template-columns:1fr 1fr 1fr; }
.choice label { position:relative; display:flex; align-items:center; justify-content:center; min-height:44px; padding:4px 8px; border-radius:9px; font-size:16px; line-height:1.25; text-align:center; cursor:pointer; }
.choice input { position:absolute; opacity:0; }
.choice label:has(:checked) { background:var(--pick); font-weight:600; box-shadow:0 1px 3px rgba(0,0,0,.18); }
#place { margin-top:10px; }
#coords { display:grid; grid-template-columns:1fr 1fr; gap:10px; margin-top:8px; }
#coords label { font-size:15px; }
input[type=search],#coords input { width:100%; min-height:48px; padding:8px 14px; font:inherit; color:inherit; background:var(--card); border:1px solid var(--line); border-radius:12px; }
#recent { margin-top:26px; } #recent h2 { font-size:19px; }
.row { display:flex; gap:10px; margin:10px -16px 0; padding:0 16px 4px; overflow-x:auto; scrollbar-width:none; } .row::-webkit-scrollbar { display:none; }
.row .find { flex:none; width:118px; }
footer { margin-top:28px; }

/* ---- While the services look at the photo ---- */
#scan { position:fixed; inset:0; z-index:10; background:#0a0f0c; color:#fff; display:grid; grid-template-rows:1fr auto; }
#scan .stage { position:relative; overflow:hidden; min-height:0; }
#scan img { width:100%; height:100%; object-fit:cover; opacity:.8; display:block; }
#scan i { position:absolute; left:0; right:0; top:0; height:3px; background:#a6f0c6; box-shadow:0 0 28px 12px rgba(130,235,175,.5); animation:beam 2.4s ease-in-out infinite alternate; }
@keyframes beam { from { top:4%; } to { top:95%; } }
#scan .words { padding:20px 20px calc(20px + env(safe-area-inset-bottom)); display:grid; gap:4px; text-align:center; }
#scan strong { font:700 25px/1.2 var(--serif); }
#scan button { justify-self:center; border:0; color:#fff; min-height:44px; }

/* ---- A tree ---- */
.deckview { max-width:640px; padding-left:0; padding-right:0; }
.deckview > * { margin-left:16px; margin-right:16px; }
.deckview > .pills { display:flex; gap:8px; margin:6px 0 0; padding:3px 16px; overflow-x:auto; scrollbar-width:none; }
.pills::-webkit-scrollbar { display:none; }
.pills button { flex:none; max-width:250px; min-height:48px; gap:8px; padding:4px 14px 4px 5px; border:1px solid var(--line); border-radius:24px; background:var(--card); color:var(--ink); font-size:15px; font-weight:500; }
.pills button span { overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
.pills button b { font-weight:600; color:var(--soft); }
.pills img,.pills i { flex:none; width:38px; height:38px; border-radius:50%; object-fit:cover; background:var(--empty); }
.pills button[aria-pressed=true] { background:var(--main); border-color:var(--main); color:var(--onmain); font-weight:600; }
.pills button[aria-pressed=true] b { color:inherit; }
.deckview > .deck { display:flex; align-items:flex-start; gap:12px; margin:12px 0 0; padding:0 16px; overflow-x:auto; overflow-y:hidden; scroll-snap-type:x mandatory; scroll-padding:0 16px; overscroll-behavior-x:contain; scrollbar-width:none; }
.deck::-webkit-scrollbar { display:none; }
.tree { flex:none; width:calc(100% - 22px); scroll-snap-align:start; background:var(--card); border:1px solid var(--line); border-radius:22px; overflow:hidden; }
.deck.single .tree { width:100%; }
.hero { position:relative; display:block; width:100%; min-height:0; padding:0; border:0; border-radius:0; aspect-ratio:1/1; background:var(--empty); overflow:hidden; }
.hero:disabled,.thumbs button:disabled,.how button:disabled,.duel button:disabled { opacity:1; }
.hero img { width:100%; height:100%; object-fit:cover; display:block; }
.tag { position:absolute; left:10px; bottom:10px; padding:2px 10px; border-radius:8px; background:rgba(8,16,12,.74); color:#fff; font-size:14px; font-weight:600; line-height:1.5; }
.blank { display:grid; place-items:center; height:100%; padding:8px; color:var(--soft); font-size:15px; font-weight:400; }
img.wait { opacity:0; }          /* no broken picture while it loads or is tried again */
.thumbs { display:grid; grid-auto-flow:column; grid-auto-columns:minmax(0,96px); justify-content:start; gap:6px; padding:6px 6px 0; }
.thumbs button { position:relative; min-height:0; padding:0; border:0; border-radius:10px; aspect-ratio:1; max-height:96px; overflow:hidden; background:var(--empty); width:100%; }
.thumbs img { width:100%; height:100%; object-fit:cover; display:block; }
.thumbs span { position:absolute; left:0; right:0; bottom:0; padding:10px 2px 2px; background:linear-gradient(transparent,rgba(6,12,9,.82)); color:#fff; font-size:12px; font-weight:600; line-height:1.3; }
.thumbs button[aria-pressed=true]::after { content:""; position:absolute; inset:0; border:3px solid var(--main); border-radius:10px; }
.body { padding:16px 16px 20px; }
.names { display:grid; grid-template-columns:1fr auto; gap:12px; align-items:start; }
.names h2 { font:700 32px/1.1 var(--serif); overflow-wrap:anywhere; }
.names .latin { font-size:20px; line-height:1.35; margin-top:2px; }
.ring { position:relative; width:78px; height:78px; } .ring svg { width:100%; height:100%; transform:rotate(-90deg); }
.ring b { position:absolute; inset:0; display:grid; place-items:center; font-size:20px; font-variant-numeric:tabular-nums; } .ring b.small { font-size:14px; line-height:1.1; text-align:center; }
.l0,.l1 { --tone:var(--warm); } .l2 { --tone:var(--mid); } .l3 { --tone:var(--main); }
.level { display:flex; align-items:center; gap:8px; margin-top:8px; font-weight:600; }
.level::before { content:""; width:11px; height:11px; border-radius:50%; background:var(--tone); }
.acts { display:grid; grid-template-columns:1fr 1fr; gap:8px; margin-top:14px; } .acts.one { grid-template-columns:1fr; }
.acts button { font-size:16px; padding:8px 10px; }
.mine[aria-pressed=true] { background:var(--main); color:var(--onmain); }
.note { margin-top:14px; padding:12px 14px 14px; border-radius:14px; background:var(--doubtbg); color:var(--doubt); font-size:16px; line-height:1.4; }
.note strong { display:block; }
.more { display:flex; flex-wrap:wrap; gap:8px; margin-top:8px; }
.more .button { position:relative; min-height:44px; padding:6px 13px; border-color:var(--doubt); color:var(--doubt); font-size:16px; } .more svg { width:20px; height:20px; }
.body h3 { margin-top:24px; }
.side { padding:0 22px 24px; } .side h3 { margin-top:22px; }
.size { display:block; width:100%; max-width:420px; height:auto; margin-top:6px; color:var(--main); }
.facts { display:grid; grid-template-columns:repeat(auto-fit,minmax(140px,1fr)); gap:8px; margin-top:14px; }
.facts div { padding:10px 12px; border-radius:12px; background:var(--empty); }
.facts dt { color:var(--soft); font-size:14px; }
.facts dd { font-weight:600; line-height:1.3; }
.facts .warn { background:var(--badbg); color:var(--bad); } .facts .warn dt { color:inherit; }
.how { display:grid; gap:10px; margin-top:10px; }
.how > div { display:grid; grid-template-columns:104px 1fr; gap:14px; align-items:center; }
.how button { min-height:0; padding:0; border:0; border-radius:14px; aspect-ratio:1; overflow:hidden; background:var(--empty); }
.how img { width:100%; height:100%; object-fit:cover; display:block; }
.how b { display:block; } .how p { line-height:1.4; }
.tip { margin-top:14px; padding:12px 14px; border-radius:14px; background:var(--empty); line-height:1.4; } .tip b { display:block; }
.text { margin-top:4px; }
.said { display:grid; grid-template-columns:auto 1fr auto; gap:6px 12px; align-items:center; margin-top:8px; font-size:15px; }
.bar { display:block; height:8px; border-radius:4px; background:var(--empty); overflow:hidden; }
.bar i { display:block; height:100%; background:var(--main); }
.said .no { grid-column:2 / 4; color:var(--soft); line-height:1.35; }

/* ---- Compare ---- */
.duel { display:grid; grid-template-columns:1fr 1fr; gap:14px 10px; margin-top:14px; }
.duel h2 { font:700 21px/1.15 var(--serif); overflow-wrap:anywhere; } .duel .latin { font-size:15px; }
.duel h3 { grid-column:1 / 3; margin:6px 0 -8px; }
.duel button { position:relative; width:100%; } .duel .shot { display:block; min-height:0; padding:0; border:0; border-radius:14px; aspect-ratio:1; overflow:hidden; background:var(--empty); }
.duel .shot img { width:100%; height:100%; object-fit:cover; display:block; }
.duel p { margin-top:6px; font-size:16px; line-height:1.35; }
.ownbar { position:sticky; top:0; z-index:3; display:flex; gap:8px; align-items:center; margin:10px -16px 0; padding:calc(8px + env(safe-area-inset-top)) 16px 8px; background:var(--bg); border-bottom:1px solid var(--line); }
.ownbar button { flex:none; width:92px; height:92px; min-height:0; padding:0; border:0; border-radius:12px; overflow:hidden; } .ownbar img { width:100%; height:100%; object-fit:cover; }

/* ---- Quiz ---- */
.quizhead { display:grid; gap:4px; margin-bottom:14px; }
.chips { display:flex; flex-wrap:wrap; gap:8px; }
.chips button { min-height:44px; padding:6px 15px; border:1px solid var(--line); border-radius:22px; background:var(--card); color:var(--ink); font-size:16px; font-weight:500; }
.chips button[aria-pressed=true] { background:var(--main); border-color:var(--main); color:var(--onmain); font-weight:600; }
.chips small { font-size:14px; opacity:.8; font-weight:500; }
body.playing .tabs { display:none; }
#view-play { padding-top:calc(8px + env(safe-area-inset-top)); padding-bottom:calc(24px + env(safe-area-inset-bottom)); }
#view-play.answered { padding-bottom:calc(330px + env(safe-area-inset-bottom)); }
.steps { height:8px; border-radius:4px; background:var(--empty); overflow:hidden; } .steps i { display:block; height:100%; background:var(--main); border-radius:4px; transition:width .25s; }
.clock { height:4px; margin-top:4px; border-radius:2px; overflow:hidden; } .clock i { display:block; height:100%; background:var(--mid); transform-origin:left; animation:clock linear forwards; }
@keyframes clock { to { transform:scaleX(0); } }
.shown { position:relative; display:block; width:100%; height:min(44vh,390px); min-height:210px; margin-top:12px; padding:0; border:0; border-radius:20px; overflow:hidden; background:var(--empty); }
.shown img { width:100%; height:100%; object-fit:cover; display:block; }
.asked { margin:14px 0 10px; font:700 23px/1.2 var(--serif); }
.options { display:grid; gap:8px; }
.options button { justify-content:space-between; min-height:52px; padding:8px 16px; border:1.5px solid var(--line); background:var(--card); color:var(--ink); text-align:left; }
.options button span { overflow-wrap:anywhere; } .options em { display:block; font:italic 15px/1.3 var(--serif); color:var(--soft); }
.options.pics { grid-template-columns:1fr 1fr; } .options.pics button { position:relative; padding:0; aspect-ratio:1; border-width:3px; border-radius:18px; overflow:hidden; }
.options.pics img { width:100%; height:100%; object-fit:cover; display:block; }
.options.pics .tag { left:6px; right:6px; bottom:6px; text-align:center; line-height:1.25; padding:4px 6px; }
.options button:disabled { opacity:1; } .options button.dim { opacity:.5; }
.options button.yes { border-color:var(--main); background:var(--main); color:var(--onmain); } .options button.yes em { color:inherit; }
.options button.no { border-color:var(--bad); background:var(--badbg); color:var(--bad); } .options button.no em { color:inherit; }
.typing { display:grid; grid-template-columns:1fr auto; gap:8px; } .typing input { width:100%; min-height:52px; padding:8px 14px; font:inherit; font-size:18px; color:inherit; background:var(--card); border:1.5px solid var(--line); border-radius:12px; }
.verdict { position:fixed; z-index:6; left:0; right:0; bottom:0; padding:16px 16px calc(16px + env(safe-area-inset-bottom)); border-radius:22px 22px 0 0; background:var(--card); box-shadow:0 -6px 30px rgba(0,0,0,.22); }
.verdict > div { max-width:640px; margin:0 auto; }
.verdict strong { display:block; font:700 23px/1.2 var(--serif); } .verdict.good strong { color:var(--main); } .verdict.poor strong { color:var(--bad); }
.verdict p { margin-top:6px; font-size:16px; line-height:1.4; }
.verdict .acts { grid-template-columns:auto 1fr; }
.total { margin-top:10px; font:700 64px/1 var(--serif); color:var(--main); font-variant-numeric:tabular-nums; }
.review { display:grid; gap:8px; margin-top:20px; }
.review button { display:grid; grid-template-columns:64px 1fr auto; gap:12px; justify-content:stretch; padding:6px 14px 6px 6px; border:1px solid var(--line); border-radius:14px; background:var(--card); color:var(--ink); text-align:left; font-weight:400; }
.review img { width:64px; height:64px; border-radius:10px; object-fit:cover; background:var(--empty); }
.review b { display:block; font-family:var(--serif); font-size:18px; } .review small { display:block; font-size:14px; color:var(--soft); }
.review i { font-style:normal; font-weight:700; font-size:20px; color:var(--main); } .review i.x { color:var(--bad); }

/* ---- Library, guide and settings ---- */
.grid { display:grid; grid-template-columns:repeat(auto-fill,minmax(150px,1fr)); gap:12px; margin-top:16px; }
.find { position:relative; display:flex; flex-direction:column; align-items:stretch; justify-content:flex-start; gap:0; min-height:0; padding:0; border:1px solid var(--line); border-radius:16px; background:var(--card); color:var(--ink); overflow:hidden; text-align:left; font-weight:400; }
.find img,.find .blank { width:100%; aspect-ratio:1; height:auto; object-fit:cover; display:grid; background:var(--empty); }
.find span { display:block; padding:0 12px; }
.find .n { padding-top:9px; font:700 18px/1.2 var(--serif); overflow-wrap:anywhere; }
.find .d { padding-top:3px; padding-bottom:11px; font-size:14px; line-height:1.35; color:var(--soft); }
.row .find .n { font-size:16px; padding:8px 10px 10px; }
.find .ok { position:absolute; right:8px; top:8px; width:30px; height:30px; padding:0; border-radius:50%; display:grid; place-items:center; background:var(--main); color:var(--onmain); font-weight:700; font-size:16px; }
.blankpage { margin-top:48px; text-align:center; } .blankpage h2 { font-size:21px; } .blankpage p { margin:6px auto 0; max-width:320px; }
.filters { display:flex; gap:8px; margin:12px -16px 0; padding:3px 16px; overflow-x:auto; scrollbar-width:none; } .filters::-webkit-scrollbar { display:none; }
.filters button { flex:none; min-height:44px; padding:6px 15px; border:1px solid var(--line); border-radius:22px; background:var(--card); color:var(--ink); font-size:16px; font-weight:500; }
.filters button[aria-pressed=true] { background:var(--main); border-color:var(--main); color:var(--onmain); font-weight:600; }
.switch { display:flex; align-items:center; justify-content:space-between; gap:16px; min-height:50px; margin-top:18px; cursor:pointer; }
.switch b { display:block; font-weight:600; line-height:1.3; }
.switch input { appearance:none; -webkit-appearance:none; flex:none; width:52px; height:32px; margin:0; border-radius:16px; background:#8b998f; position:relative; cursor:pointer; }
.switch input::after { content:""; position:absolute; left:3px; top:3px; width:26px; height:26px; border-radius:50%; background:#fff; box-shadow:0 1px 3px rgba(0,0,0,.35); transition:transform .15s; }
.switch input:checked { background:var(--main); }
.switch input:checked::after { transform:translateX(20px); }
.panel { margin-top:24px; padding-top:18px; border-top:1px solid var(--line); }
.numbers { display:grid; grid-template-columns:1fr auto; gap:8px 16px; font-size:16px; }
.numbers dt { color:var(--soft); } .numbers dd { text-align:right; font-variant-numeric:tabular-nums; }
#toast { position:fixed; z-index:20; left:16px; right:16px; bottom:calc(84px + env(safe-area-inset-bottom)); max-width:560px; margin:0 auto; padding:12px 16px; border-radius:14px; background:var(--ink); color:var(--bg); font-size:16px; line-height:1.4; box-shadow:0 6px 24px rgba(0,0,0,.3); }

dialog { width:100vw; height:100dvh; max-width:none; max-height:none; margin:0; padding:0; border:0; background:#0a0f0c; color:#fff; }
dialog[open] { display:grid; grid-template-rows:auto 1fr auto; }
dialog button { border:0; color:#fff; }
dialog .barline { display:flex; justify-content:space-between; align-items:center; padding:calc(6px + env(safe-area-inset-top)) 8px 6px 16px; font-weight:600; }
dialog img { width:100%; height:100%; min-height:0; object-fit:contain; }
dialog .foot { display:grid; grid-template-columns:auto 1fr auto; align-items:center; gap:4px; padding:6px 4px calc(10px + env(safe-area-inset-bottom)); }
dialog .foot a { color:#fff; font-size:14px; text-align:center; overflow-wrap:anywhere; }

@media (min-width:900px) {
  main { max-width:760px; padding-top:32px; }
  .deckview,.broadview { max-width:1080px; }
  .deckview .tree { display:grid; grid-template-columns:minmax(0,5fr) minmax(0,6fr); align-items:start; }
  .deckview .tree .body { padding:22px 26px 26px; }
  .names h2 { font-size:38px; }
  .hero { cursor:zoom-in; }
  .grid { grid-template-columns:repeat(auto-fill,minmax(180px,1fr)); }
  .duel { max-width:820px; }
}
@media (prefers-reduced-motion:no-preference) { .deck { scroll-behavior:smooth; } }
@media (prefers-reduced-motion:reduce) { #scan i { animation:none; top:50%; } }
</style>
</head>
<body>
<main id="view-home">
  <h1 data-t="title" tabindex="-1"></h1>
  <label class="shoot" id="shoot"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.500" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 8h3l1.700-2.500h6.600L17 8h3a1 1 0 0 1 1 1v9.500a1 1 0 0 1-1 1H4a1 1 0 0 1-1-1V9a1 1 0 0 1 1-1z"/><circle cx="12" cy="13.500" r="3.600"/></svg><strong id="shoot1"></strong><span id="shoot2"></span><input id="camera" type="file" accept="image/*" capture="environment"></label>
  <label class="button wide" id="gallery"><span data-t="gallery"></span><input id="library" type="file" accept="image/*" multiple></label>
  <div id="waiting" hidden>
    <p id="status" role="status"></p>
    <div id="thumbs"></div>
    <button id="go" class="solid wide" data-t="retry"></button>
  </div>
  <p class="soft" style="margin-top:12px" data-t="winter"></p>
  <fieldset><legend data-t="grows"></legend><div class="choice">
    <label><input type="radio" name="grows" value="planted" checked><span data-t="planted"></span></label>
    <label><input type="radio" name="grows" value="wild"><span data-t="wild"></span></label>
  </div></fieldset>
  <div id="place" hidden>
    <p class="soft" id="placetext"></p>
    <button id="locate" hidden style="margin-top:8px" data-t="locate"></button>
    <div id="coords" hidden>
      <label><span data-t="lat"></span><input id="lat" inputmode="decimal" autocomplete="off" placeholder="46.0037"></label>
      <label><span data-t="lon"></span><input id="lon" inputmode="decimal" autocomplete="off" placeholder="8.9511"></label>
    </div>
  </div>
  <section id="recent" hidden><h2 data-t="recent"></h2><div class="row"></div></section>
  <footer class="soft"><span data-t="credit"></span> <a href="https://florid.ch/">FlorID</a> (WSL, InfoFlora), <a href="https://my.plantnet.org/">Pl@ntNet API</a>. <span data-t="warning"></span></footer>
</main>

<main id="view-result" class="deckview" hidden></main>
<main id="view-tree" class="deckview" hidden></main>
<main id="view-compare" class="broadview" hidden></main>

<main id="view-library" class="broadview" hidden>
  <h1 data-t="library" tabindex="-1"></h1>
  <div id="finds"></div>
</main>

<main id="view-guide" class="broadview" hidden>
  <h1 data-t="guide" tabindex="-1"></h1>
  <p class="soft" id="guidetext" style="margin:4px 0 12px"></p>
  <input type="search" id="search" data-hint="search" autocomplete="off">
  <div class="filters" id="filters"></div>
  <div id="trees"></div>
  <p class="soft" style="margin-top:20px" data-t="nevereat"></p>
</main>

<main id="view-quiz" hidden></main>
<main id="view-play" hidden></main>
<main id="view-score" hidden></main>

<main id="view-settings" hidden>
  <h1 data-t="settings" tabindex="-1"></h1>
  <fieldset><legend data-t="language"></legend><div class="choice">
    <label><input type="radio" name="lang" value="it"><span lang="it">Italiano</span></label>
    <label><input type="radio" name="lang" value="en"><span lang="en">English</span></label>
  </div></fieldset>
  <fieldset><legend data-t="look"></legend><div class="choice three">
    <label><input type="radio" name="theme" value="auto"><span data-t="auto"></span></label>
    <label><input type="radio" name="theme" value="light"><span data-t="light"></span></label>
    <label><input type="radio" name="theme" value="dark"><span data-t="dark"></span></label>
  </div></fieldset>
  <fieldset><legend data-t="usual"></legend><div class="choice">
    <label><input type="radio" name="usual" value="planted"><span data-t="planted"></span></label>
    <label><input type="radio" name="usual" value="wild"><span data-t="wild"></span></label>
  </div></fieldset>
  <label class="switch"><span><b data-t="save"></b><span class="soft" data-t="save2"></span></span><input type="checkbox" id="psave" role="switch"></label>
  <label class="switch"><span><b data-t="scores"></b><span class="soft" data-t="scores2"></span></span><input type="checkbox" id="pscores" role="switch"></label>
  <section class="panel">
    <h3 data-t="accuracy"></h3>
    <p class="soft" id="accuracytext" style="margin-bottom:10px"></p>
    <dl class="numbers" id="accuracy"></dl>
    <div id="copybox" hidden><button id="copy" class="wide" data-t="copy"></button><p class="soft" style="margin-top:8px" data-t="copy2"></p></div>
  </section>
  <section class="panel">
    <dl class="numbers"><dt data-t="left"></dt><dd id="left"></dd><dt data-t="library"></dt><dd id="saved"></dd><dt data-t="version"></dt><dd>__VERSION__</dd></dl>
    <button id="wipe" class="wide danger" data-t="wipe" hidden></button>
    <p class="soft" style="margin-top:16px" data-t="device"></p>
  </section>
</main>

<nav class="tabs">
  <a href="#home"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 21v-8M12 16l-4-3.5M12 14.500l3.500-3"/><path d="M12 3a5 5 0 0 0-4.700 3.300A4.500 4.500 0 0 0 7.500 15h9a4.500 4.500 0 0 0 .2-8.700A5 5 0 0 0 12 3z"/></svg><span data-t="identify"></span></a>
  <a href="#library"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="3.500" y="4" width="7" height="7" rx="1.500"/><rect x="13.500" y="4" width="7" height="7" rx="1.500"/><rect x="3.500" y="14" width="7" height="6.500" rx="1.500"/><rect x="13.500" y="14" width="7" height="6.500" rx="1.500"/></svg><span data-t="library"></span></a>
  <a href="#guide"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 6.500C10 5 7 4.500 3.500 4.800v13.400c3.500-.3 6.500.2 8.500 1.700 2-1.500 5-2 8.500-1.700V4.800C17 4.500 14 5 12 6.500zM12 6.500v13.400"/></svg><span data-t="guide"></span></a>
  <a href="#quiz"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M20 11.500a8 8 0 0 1-11.600 7.100L4 20l1.400-4.400A8 8 0 1 1 20 11.500z"/><path d="M9.700 9.600a2.400 2.400 0 1 1 3.400 2.200c-.8.4-1.100.8-1.100 1.500M12 15.800v.1"/></svg><span data-t="quiz"></span></a>
  <a href="#settings"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 7h9M19 7h1M4 17h1M11 17h9"/><circle cx="16" cy="7" r="3"/><circle cx="8" cy="17" r="3"/></svg><span data-t="settings"></span></a>
</nav>

<div id="scan" hidden><div class="stage"><img id="scanimg" alt=""><i></i></div><div class="words" role="status"><strong id="scan1"></strong><span id="scan2"></span><button id="stop" data-t="cancel"></button></div></div>
<div id="toast" role="alert" hidden></div>

<dialog id="viewer">
  <div class="barline"><span id="vtitle"></span><button id="vclose" data-t="close"></button></div>
  <img id="vimg" alt="">
  <div class="foot"><button id="vprev" data-label="prev">‹</button><a id="vcredit" target="_blank" rel="noopener"></a><button id="vnext" data-label="next">›</button></div>
</dialog>

<script>
const TEXT = {
en: {
  title: "Which tree is this?", shoot: "Take a photo", shoot2: "One leaf, close up, works best", gallery: "Choose from your photos",
  drop: "Drop photos here", drop2: "or click to choose, or paste with Ctrl+V", winter: "In winter, use a fallen leaf, a cone or the trunk.",
  grows: "How does it grow?", planted: "Planted or not sure", wild: "Wild, in Switzerland", recent: "Your latest trees", retry: "Try again",
  locate: "Use my position", lat: "Latitude", lon: "Longitude",
  credit: "Identified with the help of", warning: "Your photos are sent to both. Never eat anything based on a result.",
  identify: "Identify", library: "Library", guide: "Guide", settings: "Settings", newtree: "New tree", back: "Back", del: "Delete",
  language: "Language", look: "Appearance", auto: "Automatic", light: "Light", dark: "Dark",
  usual: "Usual choice for “How does it grow?”", scores: "Show what each service said", scores2: "The percentages from Pl@ntNet and FlorID",
  save: "Save to the library", save2: "Keeps your photos and results on this device", wipe: "Delete the whole library", wipesure: "Delete all saved trees and photos from this device?",
  delsure: "Delete this tree and its photos from the library?",
  left: "Identifications left today", unknown: "Shown after a photo", version: "Version", device: "These choices apply to this device only.",
  close: "Close", prev: "Previous photo", next: "Next photo", remove: n => "Remove photo " + n, cancel: "Cancel",
  preparing: "Preparing photos…", scanning: "Looking at your photo…", asking: "Pl@ntNet and FlorID are comparing it with thousands of plants", five: "Only 5 photos fit, so the rest were left out.",
  cantopen: "One photo can't be opened here. Save it as JPEG and try again.", cantshrink: "One photo could not be made small enough.",
  placeme: "Using your position.", placephoto: "Using the place saved in your photo.",
  placenone: "Where the tree grows helps FlorID. A place saved in the photo is used by itself.",
  placetype: "Where the tree grows helps FlorID. A place saved in the photo is used by itself. Otherwise type it here or leave it empty.",
  noposition: "Your position isn't available. You can go on without it.", badplace: "Check the latitude and longitude, or leave both empty.",
  offline: "No connection to the app. Check your internet, then try again.",
  tree: "Whole tree", bark: "Trunk", leaf: "Leaves", fruit: "Fruits", yours: "Your photo", nopicture: "No picture", loading: "Loading…",
  addleaf: "Leaf", addfruit: "Fruit or flower", addbark: "Trunk", adding: "Add a photo of:",
  none: "No tree recognised.", noneboth: "Neither service gave an answer.", nonetip: "Try a sharper photo with the leaf or trunk filling the picture.",
  levels: ["Only a guess", "Not sure", "Fairly sure", "Very sure"],
  weak: "The photo doesn't show enough.", weakleaf: "Use a sharp photo of one flat leaf in good light.", weakfar: "The leaves are too small to recognise.",
  surealone: "Only one service answered, so nothing confirms this.", surepn: "This rests on Pl@ntNet alone. FlorID doesn't know this species.",
  genus: g => "Almost certainly " + g + ", but which one isn't clear.", someof: g => "a " + g,
  unsurealone: "Only one service answered, and it isn't confident.", unsureboth: "Several trees are possible.",
  each: "What each service said", noanswer: "no answer", notknown: "doesn't know this species", notsuggested: "didn't suggest it", under: "under 1%",
  counted: s => s + " recognised little in this photo, so it hardly counted.", itsfirst: "First choice: ",
  also: "Also called ", nexttree: "Next possibility: ", itsmine: "This is my tree", ismine: "Your tree", other: "It's a different tree",
  pickother: "Tap the tree it really is.", compare: "Compare", comparewith: "Compare with ", versus: "Compare", same: "This one",
  size: "How big it gets", metres: (a, b) => b ? a + "–" + b + "\u00a0m" : "about " + a + "\u00a0m", floors: n => "As tall as a building with " + n + " floors", origin: "In Switzerland",
  origins: { N: "Native", S: "Native in the south", A: "Brought long ago", P: "Planted, not native", I: "Introduced, invasive" },
  poison: "Caution", poisons: ["", "Partly poisonous", "Very poisonous"],
  recognise: "How to recognise it", tip: "Good to know", about: "About this tree", nodescription: "No description found yet.",
  from: "From ", inenglish: " (in English)", aboutfailed: "The description couldn't be loaded. Check your internet.", photo: "Photo: ", of: " of ",
  empty: "No trees yet", empty2: "Every tree you identify is saved here with your photos and the result.", emptyoff: "Saving is off. You can turn it on in the settings.",
  nolibrary: "This browser doesn't allow saving here. Private windows often block it.", confirmed: "Confirmed",
  counts: (n, s) => n + (n === 1 ? " tree" : " trees") + ", " + s + " species",
  safari: "Tip: add this page to your Home Screen. Safari may delete the library if you don't open the page for a week.",
  guide2: (all, n) => all + " trees and large shrubs you can meet in Switzerland. Found so far: " + n + ".", search: "Search a name", all: "All", broad: "Leafy", conifer: "Conifers", native: "Native", small: "Small, up to 8 m", poisonous: "Poisonous", found: "Found",
  quiz: "Quiz", start: "Start", quiz1: "Look at a picture and guess the tree.", known: (n, all) => "You know " + n + " of " + all + " trees.", streak: n => "Best streak: " + n + ".",
  showme: "What do you want to see?", which: "Which trees?", kind: "How do you answer?", level: "How similar are the choices?", choices: "How many choices?", length: "How many questions?", naming: "Which names?", time: "Time for each question",
  common: "The 60 most common", mine: "Those I found", missed: "My mistakes", toname: "Picture, choose the name", topicture: "Name, choose the picture", totype: "Picture, type the name", mixed: "Mixed",
  easy: "Very different", medium: "A bit similar", hard: "Very similar", endless: "Endless", everyday: "Common", latin: "Latin", bothnames: "Both", notime: "No limit", seconds: n => n + " s",
  toofew: "There are too few trees for this choice. Pick another one.", oneleast: "Keep at least one.", ask: "Which tree is this?", askwhich: n => "Which one is the " + n + "?", typehere: "Type the name", check: "Check", dontknow: "I don't know", genusonly: "Right group! Which one exactly?",
  right: ["Right!", "Well done!", "Exactly!"], wrong: "It was", late: "Time's up. It was", next: "Next", finish: "See the result", stop: "End", run: n => n + " in a row", openpage: "More about it",
  score: "Your result", scores5: ["Every expert started like this.", "A good start.", "Good, you know quite a few.", "Great, nearly all right.", "Perfect!"], practise: "Practise the mistakes", again: "Play again", change: "Change the quiz", reset: "Reset my progress", resetsure: "Forget which trees you know and your best streak?",
  nevereat: "The facts come from general knowledge. Never eat anything based on this guide.", nothing: "No tree matches.", noguide: "The guide couldn't be loaded. Check your internet.", yourphotos: "Your photos of it",
  accuracy: "Who was right?", accuracy2: "Counted on the trees you confirmed.", accuracy0: "Tap “This is my tree” on your results. Then you'll see here who guesses best.", together: "Both together", outof: (n, of) => n + " of " + of,
  copy: "Copy test results", copy2: "The scores of your confirmed trees, without photos or places. They help to tune the app.", copied: "Copied.", notcopied: "Copying isn't possible in this browser.",
  errors: { certificate: "its certificate couldn't be checked", unreachable: "it couldn't be reached", unreadable: "it sent an unreadable answer",
    key: "it refused the key", limit: "too many requests, try again later", "no key": "there is no key in settings.json yet",
    "no plant": "it didn't recognise a plant in the photo", large: "The photos are too large together.",
    busy: "The app is busy. Try again in a minute.", request: "Something in the photos or answers couldn't be read." },
  httperror: n => "it answered with error " + n,
  genera: { acer: "a maple", abies: "a fir", picea: "a spruce", pinus: "a pine", larix: "a larch", cedrus: "a cedar", taxus: "a yew", juniperus: "a juniper", cupressus: "a cypress", quercus: "an oak", fagus: "a beech", castanea: "a chestnut", carpinus: "a hornbeam", betula: "a birch", alnus: "an alder", corylus: "a hazel", fraxinus: "an ash", tilia: "a lime tree", ulmus: "an elm", populus: "a poplar", salix: "a willow", platanus: "a plane tree", magnolia: "a magnolia", juglans: "a walnut", prunus: "a cherry or plum", sorbus: "a rowan or whitebeam", malus: "an apple tree", pyrus: "a pear tree", crataegus: "a hawthorn", ilex: "a holly", aesculus: "a horse chestnut" },
},
it: {
  title: "Che albero è?", shoot: "Scatta una foto", shoot2: "Meglio una foglia, da vicino", gallery: "Scegli dalle tue foto",
  drop: "Trascina qui le foto", drop2: "oppure clicca per sceglierle, o incolla con Ctrl+V", winter: "In inverno usa una foglia caduta, una pigna o il tronco.",
  grows: "Come cresce?", planted: "Piantato o non so", wild: "Selvatico, in Svizzera", recent: "I tuoi ultimi alberi", retry: "Riprova",
  locate: "Usa la mia posizione", lat: "Latitudine", lon: "Longitudine",
  credit: "Riconoscimento con l'aiuto di", warning: "Le foto vengono inviate a entrambi. Non mangiare mai nulla in base a un risultato.",
  identify: "Riconosci", library: "Libreria", guide: "Guida", settings: "Impostazioni", newtree: "Nuovo albero", back: "Indietro", del: "Elimina",
  language: "Lingua", look: "Aspetto", auto: "Automatico", light: "Chiaro", dark: "Scuro",
  usual: "Scelta abituale per «Come cresce?»", scores: "Mostra cosa ha detto ogni servizio", scores2: "Le percentuali di Pl@ntNet e FlorID",
  save: "Salva nella libreria", save2: "Conserva foto e risultati su questo dispositivo", wipe: "Elimina tutta la libreria", wipesure: "Eliminare da questo dispositivo tutti gli alberi e le foto salvati?",
  delsure: "Eliminare questo albero e le sue foto dalla libreria?",
  left: "Riconoscimenti rimasti oggi", unknown: "Visibile dopo una foto", version: "Versione", device: "Queste scelte valgono solo per questo dispositivo.",
  close: "Chiudi", prev: "Foto precedente", next: "Foto successiva", remove: n => "Togli la foto " + n, cancel: "Annulla",
  preparing: "Preparo le foto…", scanning: "Guardo la tua foto…", asking: "Pl@ntNet e FlorID la confrontano con migliaia di piante", five: "Ci stanno solo 5 foto, le altre sono state escluse.",
  cantopen: "Una foto non si apre qui. Salvala in JPEG e riprova.", cantshrink: "Non è stato possibile ridurre abbastanza una foto.",
  placeme: "Uso la tua posizione.", placephoto: "Uso il luogo salvato nella foto.",
  placenone: "Sapere dove cresce l'albero aiuta FlorID. Se la foto contiene il luogo, viene usato da solo.",
  placetype: "Sapere dove cresce l'albero aiuta FlorID. Se la foto contiene il luogo, viene usato da solo. Altrimenti scrivilo qui o lascia vuoto.",
  noposition: "La posizione non è disponibile. Puoi continuare senza.", badplace: "Controlla latitudine e longitudine, oppure lasciale vuote.",
  offline: "Nessuna connessione con l'app. Controlla internet e riprova.",
  tree: "Albero intero", bark: "Tronco", leaf: "Foglie", fruit: "Frutti", yours: "La tua foto", nopicture: "Nessuna foto", loading: "Carico…",
  addleaf: "Foglia", addfruit: "Frutto o fiore", addbark: "Tronco", adding: "Aggiungi una foto di:",
  none: "Nessun albero riconosciuto.", noneboth: "Nessuno dei due servizi ha risposto.", nonetip: "Prova con una foto più nitida, in cui la foglia o il tronco riempia l'immagine.",
  levels: ["Solo un'ipotesi", "Poco sicuro", "Abbastanza sicuro", "Molto sicuro"],
  weak: "La foto non mostra abbastanza.", weakleaf: "Usa una foto nitida di una sola foglia ben distesa, con buona luce.", weakfar: "Le foglie sono troppo piccole per riconoscerle.",
  surealone: "Ha risposto un solo servizio, quindi manca una conferma.", surepn: "Si basa solo su Pl@ntNet. FlorID non conosce questa specie.",
  genus: g => "Quasi certamente " + g + ", ma non è chiaro quale.", someof: g => "un " + g,
  unsurealone: "Ha risposto un solo servizio, e senza molta sicurezza.", unsureboth: "Sono possibili più alberi.",
  each: "Cosa ha detto ogni servizio", noanswer: "nessuna risposta", notknown: "non conosce questa specie", notsuggested: "non l'ha proposta", under: "meno dell'1%",
  counted: s => s + " ha riconosciuto poco in questa foto, quindi ha contato pochissimo.", itsfirst: "Prima scelta: ",
  also: "Detto anche ", nexttree: "Altra possibilità: ", itsmine: "È il mio albero", ismine: "Il tuo albero", other: "È un altro albero",
  pickother: "Tocca l'albero che è davvero.", compare: "Confronta", comparewith: "Confronta con ", versus: "Confronto", same: "È questo",
  size: "Quanto cresce", metres: (a, b) => b ? a + "–" + b + "\u00a0m" : "circa " + a + "\u00a0m", floors: n => "Alto come un palazzo di " + n + " piani", origin: "In Svizzera",
  origins: { N: "Autoctono", S: "Autoctono al sud", A: "Portato in antichità", P: "Piantato, non autoctono", I: "Introdotto, invasivo" },
  poison: "Attenzione", poisons: ["", "In parte velenoso", "Molto velenoso"],
  recognise: "Come riconoscerlo", tip: "Da sapere", about: "Informazioni", nodescription: "Ancora nessuna descrizione.",
  from: "Da ", inenglish: " (in inglese)", aboutfailed: "Non è stato possibile caricare la descrizione. Controlla internet.", photo: "Foto: ", of: " di ",
  empty: "Ancora nessun albero", empty2: "Ogni albero che riconosci viene salvato qui con le tue foto e il risultato.", emptyoff: "Il salvataggio è disattivato. Puoi attivarlo nelle impostazioni.",
  nolibrary: "Questo browser non permette di salvare qui. Spesso succede nelle finestre private.", confirmed: "Confermato",
  counts: (n, s) => n + (n === 1 ? " albero" : " alberi") + ", " + s + " specie",
  safari: "Consiglio: aggiungi questa pagina alla schermata Home. Safari può cancellare la libreria se non apri la pagina per una settimana.",
  guide2: (all, n) => all + " alberi e grandi arbusti che puoi incontrare in Svizzera. Trovati finora: " + n + ".", search: "Cerca un nome", all: "Tutti", broad: "Latifoglie", conifer: "Conifere", native: "Autoctoni", small: "Piccoli, fino a 8 m", poisonous: "Velenosi", found: "Trovati",
  quiz: "Quiz", start: "Inizia", quiz1: "Guarda una foto e indovina l'albero.", known: (n, all) => "Conosci " + n + " alberi su " + all + ".", streak: n => "Serie migliore: " + n + ".",
  showme: "Cosa vuoi vedere?", which: "Quali alberi?", kind: "Come vuoi rispondere?", level: "Quanto si somigliano le risposte?", choices: "Quante risposte?", length: "Quante domande?", naming: "Quali nomi?", time: "Tempo per ogni domanda",
  common: "I 60 più comuni", mine: "Quelli che ho trovato", missed: "I miei errori", toname: "Foto, scegli il nome", topicture: "Nome, scegli la foto", totype: "Foto, scrivi il nome", mixed: "Misto",
  easy: "Molto diverse", medium: "Un po' simili", hard: "Molto simili", endless: "Senza fine", everyday: "Comuni", latin: "Latini", bothnames: "Entrambi", notime: "Senza limite", seconds: n => n + " s",
  toofew: "Ci sono troppo pochi alberi per questa scelta. Scegline un'altra.", oneleast: "Lasciane almeno una.", ask: "Che albero è?", askwhich: n => "Qual è: " + n + "?", typehere: "Scrivi il nome", check: "Controlla", dontknow: "Non lo so", genusonly: "Gruppo giusto! Quale di preciso?",
  right: ["Giusto!", "Ottimo!", "Esatto!"], wrong: "Era", late: "Tempo scaduto. Era", next: "Avanti", finish: "Vedi il risultato", stop: "Termina", run: n => n + " di fila", openpage: "Scopri di più",
  score: "Il tuo risultato", scores5: ["Tutti gli esperti hanno iniziato così.", "Un buon inizio.", "Bene, ne conosci parecchi.", "Ottimo, quasi tutti giusti.", "Perfetto!"], practise: "Ripassa gli errori", again: "Gioca ancora", change: "Cambia il quiz", reset: "Azzera i miei progressi", resetsure: "Dimenticare gli alberi che conosci e la serie migliore?",
  nevereat: "I dati vengono da conoscenze generali. Non mangiare mai nulla in base a questa guida.", nothing: "Nessun albero corrisponde.", noguide: "Non è stato possibile caricare la guida. Controlla internet.", yourphotos: "Le tue foto",
  accuracy: "Chi aveva ragione?", accuracy2: "Calcolato sugli alberi che hai confermato.", accuracy0: "Tocca «È il mio albero» nei risultati. Poi qui vedrai chi indovina di più.", together: "Insieme", outof: (n, of) => n + " su " + of,
  copy: "Copia i risultati di prova", copy2: "I punteggi degli alberi confermati, senza foto né luoghi. Servono a regolare l'app.", copied: "Copiato.", notcopied: "In questo browser non è possibile copiare.",
  errors: { certificate: "non è stato possibile verificare il suo certificato", unreachable: "non è raggiungibile", unreadable: "ha dato una risposta illeggibile",
    key: "ha rifiutato la chiave", limit: "troppe richieste, riprova più tardi", "no key": "manca la chiave in settings.json",
    "no plant": "non ha riconosciuto una pianta nella foto", large: "Le foto insieme sono troppo grandi.",
    busy: "L'app è occupata. Riprova tra un minuto.", request: "Qualcosa nelle foto o nelle risposte non si è potuto leggere." },
  httperror: n => "ha risposto con l'errore " + n,
  genera: { acer: "un acero", abies: "un abete", picea: "un abete rosso", pinus: "un pino", larix: "un larice", cedrus: "un cedro", taxus: "un tasso", juniperus: "un ginepro", cupressus: "un cipresso", quercus: "una quercia", fagus: "un faggio", castanea: "un castagno", carpinus: "un carpino", betula: "una betulla", alnus: "un ontano", corylus: "un nocciolo", fraxinus: "un frassino", tilia: "un tiglio", ulmus: "un olmo", populus: "un pioppo", salix: "un salice", platanus: "un platano", magnolia: "una magnolia", juglans: "un noce", prunus: "un ciliegio o un prugno", sorbus: "un sorbo", malus: "un melo", pyrus: "un pero", crataegus: "un biancospino", ilex: "un agrifoglio", aesculus: "un ippocastano" },
} };

let T = TEXT[prefs.lang] || TEXT.en;
const explain = code => T.errors[code] || (/^http \d+$/.test(code) ? T.httperror(code.slice(5)) : T.errors.request);
const MAX_BASE64 = 1390124;        // largest photo the services accept
const RESULT = 3;                  // saved results of an older kind are counted again
const SLOTS = ["tree", "leaf", "bark", "fruit"];
const CAMERA = `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 8h3l1.700-2.500h6.600L17 8h3a1 1 0 0 1 1 1v9.500a1 1 0 0 1-1 1H4a1 1 0 0 1-1-1V9a1 1 0 0 1 1-1z"/><circle cx="12" cy="13.500" r="3.600"/></svg>`;
const $ = id => document.getElementById(id);
let photos = [], position = null, busy = false, left = null;
let current = null;                // the result on screen: { id, time, lang, result, own, photos, chosen, saved }

const el = (tag, text, cls) => {
  const node = document.createElement(tag);
  if (text != null) node.textContent = text;
  if (cls) node.className = cls;
  return node;
};
const button = (text, cls, click) => { const b = el("button", text, cls); b.type = "button"; b.onclick = click; return b; };
const percent = x => x >= .995 ? "99%" : x >= .01 ? Math.round(x * 100) + "%" : T.under;
const level = x => x >= .7 ? 3 : x >= .4 ? 2 : x >= .15 ? 1 : 0;
const upper = s => s.charAt(0).toUpperCase() + s.slice(1);
let toastEnd = 0;
function toast(text) { $("toast").textContent = text; $("toast").hidden = false; clearTimeout(toastEnd); toastEnd = setTimeout(() => $("toast").hidden = true, 5000); }

// ---- The guide: trees with facts and hand-picked pictures ----
const G = new Map();
let guideLoad = null;
function loadGuide() {
  return guideLoad ||= fetch("/guide").then(r => r.ok ? r.json() : Promise.reject()).then(list => {
    for (const t of list) G.set(t.key, t);
    // The very first visitor may be faster than the pictures.
    if (list.filter(t => (t.photos.leaf || []).length).length < list.length * .8) setTimeout(() => { guideLoad = null; }, 20000);
  }).catch(() => { guideLoad = null; });
}
const guideOf = tree => G.get(tree.guide) || [...G.values()].find(g => g.name === tree.name);
const nameOf = tree => {
  const g = guideOf(tree);
  return g ? g.names[prefs.lang] : (tree.names || {})[prefs.lang] || (tree.common && tree.common.length ? upper(tree.common[0]) : tree.name);
};
const asTree = g => ({ name: g.name, guide: g.key, common: [], photos: {} });

// ---- Photos ----
// Reads the date and place a camera stores inside a JPEG.
function readExif(buffer) {
  try {
    const v = new DataView(buffer);
    if (v.getUint16(0) !== 0xFFD8) return {};
    let at = 2;
    while (v.getUint16(at) !== 0xFFE1 || v.getUint32(at + 4) !== 0x45786966) {
      if (v.getUint8(at) !== 0xFF || v.getUint16(at) === 0xFFDA) return {};
      at += 2 + v.getUint16(at + 2);
    }
    const t = at + 10, le = v.getUint16(t) === 0x4949;
    const u16 = o => v.getUint16(t + o, le), u32 = o => v.getUint32(t + o, le);
    const tags = o => { const m = {}; for (let i = 0, n = u16(o); i < n; i++) m[u16(o + 2 + i * 12)] = o + 2 + i * 12; return m; };
    const text = (e, n) => { const o = n > 4 ? u32(e + 8) : e + 8; let s = ""; for (let i = 0; i < n; i++) s += String.fromCharCode(v.getUint8(t + o + i)); return s; };
    const root = tags(u32(4)), found = {};
    if (root[0x8769]) {
      const sub = tags(u32(root[0x8769] + 8));
      const m = sub[0x9003] && text(sub[0x9003], 19).match(/^(\d{4}):(\d\d):(\d\d)/);
      if (m) found.date = m[1] + "-" + m[2] + "-" + m[3];
    }
    if (root[0x8825]) {
      const g = tags(u32(root[0x8825] + 8));
      const deg = e => [0, 1, 2].reduce((sum, i) => { const o = u32(e + 8) + i * 8; return sum + u32(o) / u32(o + 4) / 60 ** i; }, 0);
      if (g[2] && g[4]) {
        const lat = deg(g[2]) * (text(g[1], 1) === "S" ? -1 : 1), lon = deg(g[4]) * (text(g[3], 1) === "W" ? -1 : 1);
        if (isFinite(lat) && isFinite(lon) && (lat || lon)) Object.assign(found, { lat, lon });
      }
    }
    return found;
  } catch { return {}; }
}

async function prepare(file) {
  const exif = readExif(await file.arrayBuffer());
  const img = new Image(), source = URL.createObjectURL(file);
  img.src = source;
  try { await img.decode(); }
  catch { throw new Error(T.cantopen); }
  finally { URL.revokeObjectURL(source); }
  for (let longest = 1800, quality = .9; longest >= 600; longest -= 200, quality = .85) {
    const k = Math.min(1, longest / Math.max(img.naturalWidth, img.naturalHeight));
    const canvas = document.createElement("canvas");
    canvas.width = Math.round(img.naturalWidth * k);
    canvas.height = Math.round(img.naturalHeight * k);
    canvas.getContext("2d").drawImage(img, 0, 0, canvas.width, canvas.height);
    const url = canvas.toDataURL("image/jpeg", quality), base64 = url.slice(url.indexOf(",") + 1);
    if (base64.length <= MAX_BASE64) return { url, base64, exif, small: Math.min(img.naturalWidth, img.naturalHeight) < 800 };
  }
  throw new Error(T.cantshrink);
}

async function add(files, part, entry) {
  files = [...files].filter(f => !f.type || f.type.startsWith("image/"));
  if (!files.length || busy) return;
  busy = true;
  if (entry) photos = entry.photos || await Promise.all(entry.own.map((url, i) => prepare(toFile(url)).then(p => ({ ...p, part: (entry.parts || [])[i] }))));
  const room = 5 - photos.length;
  let trouble = files.length > room ? T.five : "";
  scan(URL.createObjectURL(files[0]), T.preparing);
  const before = photos.length;
  for (const file of files.slice(0, Math.max(0, room))) {
    try { photos.push({ ...(await prepare(file)), part }); }
    catch (err) { trouble = err.message; }
  }
  busy = false;
  if (photos.length === before) { scan(null); if (entry) photos = []; else waiting(trouble, true); if (entry) toast(trouble); return; }
  if (trouble) toast(trouble);
  await ask(entry);
}
for (const id of ["camera", "library"]) $(id).onchange = e => { const files = [...e.target.files]; e.target.value = ""; startOver(); add(files); };

// With a mouse: drop, click or paste instead of taking a photo.
const desk = matchMedia("(pointer:fine)").matches;
if (desk) { $("camera").removeAttribute("capture"); $("camera").multiple = true; $("gallery").hidden = true; }
addEventListener("dragover", e => { e.preventDefault(); $("shoot").classList.add("over"); });
addEventListener("dragleave", e => { if (!e.relatedTarget) $("shoot").classList.remove("over"); });
const bring = files => { if (files.length && !busy) { startOver(); current = null; go("home"); add(files); } };
addEventListener("drop", e => { e.preventDefault(); $("shoot").classList.remove("over"); bring(e.dataTransfer.files); });
addEventListener("paste", e => { if (e.clipboardData && e.clipboardData.files.length) bring(e.clipboardData.files); });

// Photos that didn't lead to a result wait on the first page.
function waiting(text, bad) {
  $("status").textContent = text; $("status").className = bad ? "bad" : "soft";
  $("waiting").hidden = !text && !photos.length;
  $("go").hidden = !photos.length;
  $("thumbs").replaceChildren(...photos.map((p, i) => {
    const b = button(null, null, () => { photos.splice(i, 1); waiting("", false); }), img = el("img");
    b.setAttribute("aria-label", T.remove(i + 1));
    img.src = p.url; img.alt = "";
    b.append(img, el("span", "×"));
    return b;
  }));
  refreshPlace();
}
function startOver() { photos = []; position = null; waiting(""); }

// ---- Place ----
const wild = () => document.querySelector("[name=grows]:checked").value === "wild";
const photoPlace = () => photos.map(p => p.exif).find(e => e.lat != null);
const canLocate = window.isSecureContext && navigator.geolocation;
function refreshPlace() {
  $("place").hidden = !wild();
  const known = position || photoPlace();
  $("placetext").textContent = position ? T.placeme : known ? T.placephoto : canLocate ? T.placenone : T.placetype;
  $("locate").hidden = !canLocate || !!known;
  $("coords").hidden = !!canLocate || !!known;
}
document.querySelectorAll("[name=grows]").forEach(r => r.onchange = refreshPlace);
$("locate").onclick = () => navigator.geolocation.getCurrentPosition(
  p => { position = { lat: p.coords.latitude, lon: p.coords.longitude }; refreshPlace(); },
  () => toast(T.noposition), { timeout: 10000 });

function place() {
  if (!wild()) return {};
  let where = position || photoPlace();
  if (!where) {
    const read = id => $(id).value.trim().replace(",", ".");
    const lat = read("lat"), lon = read("lon");
    if (!lat && !lon) return {};
    where = { lat: Number(lat), lon: Number(lon) };
    if (!lat || !lon || !(Math.abs(where.lat) <= 90) || !(Math.abs(where.lon) <= 180)) throw new Error(T.badplace);
  }
  const now = new Date(), two = n => String(n).padStart(2, "0");
  const taken = photos.map(p => p.exif.date).find(Boolean);
  return { lat: where.lat, lon: where.lon, date: taken || now.getFullYear() + "-" + two(now.getMonth() + 1) + "-" + two(now.getDate()) };
}

// ---- Asking the services ----
let stopper = null;
function scan(url, title, text) {
  $("scan").hidden = !url;
  if (!url) return;
  $("scanimg").src = url; $("scan1").textContent = title; $("scan2").textContent = text || "";
}
$("stop").onclick = () => { if (stopper) stopper.abort(); };

async function ask(entry) {
  let where;
  try { where = place(); } catch (err) { scan(null); return waiting(err.message, true); }
  busy = true; stopper = new AbortController();
  scan(photos[photos.length - 1].url, T.scanning, T.asking);
  const fail = text => { if (entry) { photos = []; toast(text); } else waiting(text, true); };
  try {
    const reply = await fetch("/identify", { method: "POST", signal: stopper.signal, headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ images: photos.map(p => p.base64), organs: photos.map(p => p.part || "auto"), lang: prefs.lang, ...where }) });
    if (reply.status === 401) return location.reload();        // the access code was changed
    const answer = await reply.json();
    if (!reply.ok) throw new Error(explain(answer.error));
    if (answer.left != null) left = answer.left;
    if (!answer.trees.length) {
      const both = answer.plantnet_error && answer.florid_error;
      fail([T.none, both ? T.noneboth : T.nonetip, ...failures(answer)].join(" "));
    } else {
      await Promise.race([loadGuide(), new Promise(done => setTimeout(done, 2500))]);
      const kept = photos.slice();
      startOver();
      current = { id: entry ? entry.id : Date.now(), time: entry ? entry.time : Date.now(), lang: prefs.lang, result: answer, own: kept.map(p => p.url),
        photos: kept, parts: kept.map(p => p.part), chosen: entry ? entry.chosen : null, saved: false, opened: !!(entry && entry.opened) };
      go("result");
      if (prefs.save) keepFind(current, kept);
    }
  } catch (err) {
    if (err.name !== "AbortError") fail(err instanceof TypeError ? T.offline : err.message);
    else if (entry) photos = []; else waiting("");
  } finally { busy = false; stopper = null; scan(null); }
}
$("go").onclick = () => ask();
const failures = r => [["Pl@ntNet", r.plantnet_error], ["FlorID", r.florid_error]].filter(x => x[1]).map(x => x[0] + ": " + explain(x[1]) + ".");

// ---- Pieces of a tree page ----
const infoCache = new Map();
function info(name) {
  const key = prefs.lang + name;
  if (!infoCache.has(key)) infoCache.set(key, fetch("/species?lang=" + prefs.lang + "&name=" + encodeURIComponent(name))
    .then(x => x.ok ? x.json() : Promise.reject()).catch(() => { infoCache.delete(key); return null; }));
  return infoCache.get(key);
}
// Chosen pictures first, then Pl@ntNet's, which people there checked, then a search.
function pictures(tree, extra) {
  const g = guideOf(tree), sets = {};
  for (const slot of SLOTS) {
    const from = x => (x && x.photos && x.photos[slot]) || [];
    sets[slot] = slot === "tree" ? [...from(g), ...from(extra), ...from(tree)] : [...from(g), ...from(tree), ...from(extra)];
  }
  return sets;
}
// Loads a picture. Wikimedia often refuses phones on a mobile network, so then the
// server is asked to fetch it, and both are tried again before giving up.
function load(img, photo, size, giveUp) {
  const own = photo.id ? "/photo/" + photo.id : "", big = own && own + "/960";
  const places = [...new Set({ small: [photo.small, own, photo.medium], medium: [photo.medium, big, photo.small, own], large: [photo.large, photo.medium, big, photo.small, own] }[size])].filter(Boolean);
  const last = own || photo.small, steps = [...places.map(url => [0, url]), [3000, last], [9000, last]];
  const turn = img.turn = {};      // a newer picture in the same place ends older tries
  let at = 0;
  img.referrerPolicy = "no-referrer";
  img.onerror = () => {
    if (img.turn !== turn) return;
    if (++at >= steps.length) return giveUp && giveUp();
    setTimeout(() => { if (img.turn === turn) img.src = steps[at][1]; }, steps[at][0]);
  };
  img.classList.add("wait");
  img.onload = () => img.classList.remove("wait");
  img.src = steps[0][1];
}
// Puts the first picture that loads into a button.
function picture(b, list, label, title, size, empty) {
  const blank = () => { b.disabled = true; b.replaceChildren(el("span", empty, "blank")); };
  if (!list.length) return blank();
  const img = el("img"), next = () => load(img, list[0], size, () => { list.shift(); if (list.length) next(); else blank(); });
  img.alt = label + T.of + title; img.loading = "lazy";
  next();
  b.disabled = false; b.replaceChildren(img);
  b.onclick = () => view(label + ": " + title, list);
}

function media(tree, own) {
  const box = el("div", null, "media"), hero = el("button", null, "hero"), row = el("div", null, "thumbs");
  let sets = {}, shownSlot = "tree", picked = false, done = false;
  hero.type = "button";
  box.append(hero, row);
  const label = slot => slot === "own" ? T.yours : T[slot];
  const show = slot => {
    shownSlot = slot;
    picture(hero, (sets[slot] || []).slice(), label(slot), nameOf(tree), "medium", done ? T.nopicture : T.loading);
    hero.append(el("span", label(slot), "tag"));
    row.querySelectorAll("button").forEach(b => b.setAttribute("aria-pressed", b.dataset.slot === slot));
  };
  const paint = (extra, last) => {
    done = last;
    sets = { ...pictures(tree, extra), own: own.map(url => ({ small: url, medium: url, large: url, credit: "" })) };
    const filled = [...SLOTS, "own"].filter(slot => sets[slot].length);
    row.hidden = filled.length < 2;
    row.replaceChildren(...filled.map(slot => {
      const b = button(null, null, () => { picked = true; show(slot); }), img = el("img");
      b.dataset.slot = slot; b.setAttribute("aria-label", label(slot));
      const list = sets[slot].slice(), next = () => load(img, list[0], "small", () => { list.shift(); if (list.length) next(); });
      img.alt = ""; next();
      b.append(img, el("span", label(slot)));
      return b;
    }));
    show(picked && filled.includes(shownSlot) ? shownSlot : filled[0] || "tree");
  };
  return { box, paint };
}

function ring(x) {
  const box = el("div", null, "ring"), c = 2 * Math.PI * 33;
  box.innerHTML = '<svg viewBox="0 0 78 78" aria-hidden="true"><circle cx="39" cy="39" r="33" fill="none" stroke="var(--empty)" stroke-width="8"/><circle cx="39" cy="39" r="33" fill="none" stroke="var(--tone)" stroke-width="8" stroke-linecap="round" stroke-dasharray="' + (Math.max(.02, x) * c).toFixed(1) + " " + c.toFixed(1) + '"/></svg>';
  box.append(el("b", percent(x), x < .01 ? "small" : ""));
  return box;
}

// The tree next to a house of 8 m and a person of 1.7 m.
function sizeArt(height, kind) {
  const max = height[height.length - 1], min = height.length > 1 ? height[0] : 0, H = 150, ground = 168, px = m => m / (Math.max(max, 11) * 1.04) * H, h = px(max), x = 92, y = f => (ground - h * f).toFixed(1);
  const n = v => v.toFixed(1), house = px(8), hw = px(9), hx = 212, person = Math.max(5, px(1.7));
  let shape;
  if (kind === "conifer") shape = [[1, .44, .15], [.78, .24, .2], [.55, .08, .25]].map(([a, b, w]) => `<path d="M${x} ${y(a)}L${n(x + h * w)} ${y(b)}H${n(x - h * w)}Z"/>`).join("");
  else if (kind === "palm") shape = [-1, -.6, 0, .6, 1].map(k => `<path d="M${x} ${y(.8)}q${n(h * .22 * k)} ${n(-h * .26)} ${n(h * .36 * k)} ${n(h * (Math.abs(k) * .16 - .04))}" fill="none" stroke="currentColor" stroke-width="${n(h * .05)}" stroke-linecap="round"/>`).join("");
  else shape = [[.01, .83, .17], [-.15, .73, .16], [.16, .71, .17], [-.25, .55, .15], [.26, .52, .15], [-.15, .4, .13], [.13, .38, .14], [0, .56, .25]].map(([dx, c, r]) => `<circle cx="${n(x + h * dx)}" cy="${y(c)}" r="${n(h * r)}"/>`).join("");
  const line = (m, text) => `<path d="M${x} ${n(ground - px(m))}H180" stroke="var(--soft)" stroke-dasharray="3 4" fill="none"/><text x="184" y="${n(ground - px(m) + 5)}" font-size="15" font-weight="600" fill="var(--ink)">${text}</text>`;
  const svg = `<svg class="size" viewBox="0 0 340 190" role="img" aria-label="${T.metres(...height)}"><path d="M0 ${ground}H340" stroke="var(--line)" stroke-width="2"/>`
    + line(max, max + " m") + (min && px(max - min) > 22 ? line(min, min + " m") : "")
    + `<g fill="currentColor"><rect x="${n(x - h * .03)}" y="${y(kind === "palm" ? .8 : .45)}" width="${n(h * .06)}" height="${n(h * (kind === "palm" ? .8 : .45))}"/>${shape}</g>`
    + `<g fill="var(--soft)"><path d="M${hx + 40} ${ground}v${n(-house * .62)}l${n(hw / 2)} ${n(-house * .38)}l${n(hw / 2)} ${n(house * .38)}v${n(house * .62)}z"/><circle cx="${hx + 26}" cy="${n(ground - person * .86)}" r="${n(person * .16)}"/><rect x="${n(hx + 26 - person * .13)}" y="${n(ground - person * .68)}" width="${n(person * .26)}" height="${n(person * .68)}" rx="${n(person * .1)}"/></g></svg>`;
  const box = document.createElement("template");
  box.innerHTML = svg;
  return box.content.firstChild;
}

function describe(tree, data) {
  const g = guideOf(tree), size = [], parts = [], facts = el("dl", null, "facts"), sets = pictures(tree, data);
  const height = g ? g.height : data && data.height;
  if (height) {
    size.push(el("h3", T.size + ": " + T.metres(...height)), sizeArt(height, g ? g.kind : "broad"));
    const floors = Math.round(height[height.length - 1] / 3);
    if (floors > 3) size.push(el("p", T.floors(floors) + ".", "soft"));
  }
  const fact = (name, value, cls) => { const d = el("div", null, cls); d.append(el("dt", name), el("dd", value)); facts.append(d); };
  if (g && g.origin) fact(T.origin, T.origins[g.origin]);
  if (g && g.poison) fact(T.poison, T.poisons[g.poison], "warn");
  if (facts.children.length) size.push(facts);
  if (g || (data && (data.looks || ["leaf", "bark", "fruit"].some(s => sets[s].length)))) {
    parts.push(el("h3", T.recognise));
    if (!g && data.looks) parts.push(el("p", data.looks, "text"), source(data, data.looks_lang));
    const how = el("div", null, "how");
    for (const slot of ["leaf", "bark", "fruit"]) {
      if (!g && !sets[slot].length) continue;
      const line = el("div"), b = el("button"), words = el("div");
      b.type = "button";
      picture(b, sets[slot], T[slot], nameOf(tree), "small", data === undefined ? T.loading : T.nopicture);
      words.append(el("b", T[slot]));
      if (g) words.append(el("p", g[prefs.lang][slot]));
      line.append(b, words); how.append(line);
    }
    parts.push(how);
  }
  if (g) {
    const tip = el("p", null, "tip"), like = G.get(g.like);
    tip.append(el("b", T.tip), g[prefs.lang].tip + ".");
    parts.push(tip);
    if (like) parts.push(button(T.comparewith + nameOf(asTree(like)), "wide", () => compare(tree, asTree(like))));
  }
  if (data === undefined) parts.push(el("p", T.loading, "soft"));
  else if (!data) parts.push(el("p", T.aboutfailed, "soft"));
  else {
    parts.push(el("h3", T.about), el("p", data.about || T.nodescription, "text"));
    if (data.about_link) parts.push(source(data, data.about_lang));
  }
  return { size, parts };
}
function source(data, lang) {
  const line = el("p", T.from, "soft"), link = el("a", "Wikipedia");
  if (/^https:/.test(data.about_link)) { link.href = data.about_link; link.target = "_blank"; link.rel = "noopener"; }
  line.append(link, (lang && lang !== prefs.lang ? T.inenglish : "") + ", CC BY-SA 4.0");
  return line;
}

function said(tree, r) {
  const grid = el("div", null, "said"), both = !r.plantnet_error && !r.florid_error;
  [["Pl@ntNet", tree.plantnet, r.plantnet_error, r.plantnet_top], ["FlorID", tree.florid, r.florid_error, r.florid_top]].forEach(([service, score, error, own], i) => {
    grid.append(el("span", service));
    if (score == null) grid.append(el("span", error ? T.noanswer : i ? T.notknown : T.notsuggested, "no"));
    else {
      const bar = el("span", null, "bar"), fill = el("i");
      fill.style.width = Math.max(1, score * 100) + "%";
      bar.append(fill);
      grid.append(bar, el("span", percent(score)));
    }
    const first = own && own[0], lines = [];
    if (first && first.name !== tree.name && first.score >= .01) lines.push(T.itsfirst + nameOf({ name: first.name, common: [] }) + ", " + percent(first.score) + ".");
    if (both && r.say && r.say[i] < .2) lines.push(T.counted(service));
    if (lines.length) grid.append(el("span", lines.join(" "), "no"));
  });
  return grid;
}

// What to do when the result isn't certain: which photo to add, one tap away.
function note(entry) {
  const r = entry.result, best = r.trees[0], count = entry.own.length, has = o => (r.organs || []).includes(o);
  const alone = r.plantnet_error || r.florid_error;
  let head = "", text = "";
  if (r.verdict === "weak") { head = T.weak; text = has("leaf") ? T.weakleaf : T.weakfar; }
  else if (r.verdict === "genus") head = T.genus(T.genera[r.genus.toLowerCase()] || T.someof(r.genus));
  else if (r.verdict === "unsure") head = alone ? T.unsurealone : T.unsureboth;
  else if (alone) head = T.surealone;
  else if (best.florid == null) head = T.surepn;
  if (!head) return null;
  const box = el("div", null, "note");
  box.append(el("strong", head), [text, ...failures(r)].filter(Boolean).join(" "));
  if (r.verdict !== "sure" && count < 5) {
    const more = el("div", null, "more");
    let missing = [["leaf", T.addleaf], ["fruit", T.addfruit], ["bark", T.addbark]].filter(x => !has(x[0]));
    if (!missing.length || r.verdict === "weak") missing = [["leaf", T.addleaf], ...missing.filter(x => x[0] !== "leaf")];
    more.append(...missing.map(([part, text]) => {
      const label = el("label", null, "button"), input = el("input");
      label.innerHTML = CAMERA; input.type = "file"; input.accept = "image/*";
      input.onchange = () => add(input.files, part, entry);
      label.append(text, input);
      return label;
    }));
    box.append(el("div", T.adding), more);
  }
  return box;
}

const wide = matchMedia("(min-width:900px)");
wide.onchange = () => { if (shown === "result" || shown === "tree") route(); };
function card(tree, entry, i) {
  const box = el("article", null, "tree"), body = el("div", null, "body"), pics = media(tree, entry ? entry.own : []);
  const names = el("div", null, "names"), words = el("div"), details = el("div"), marks = [];
  const write = () => {
    const latin = el("p", tree.name, "latin"), title = el("h2", nameOf(tree)), known = nameOf(tree) !== tree.name;
    const rest = (tree.common || []).filter(n => upper(n) !== nameOf(tree) && upper(n) !== tree.name);
    title.classList.toggle("latin", !known); latin.hidden = !known;
    words.replaceChildren(title, latin, ...(rest.length ? [el("p", T.also + rest.join(", "), "soft")] : []));
  };
  write();
  names.append(words);
  if (entry) {
    const grade = level(tree.confidence), acts = el("div", null, "acts"), rival = entry.result.trees[i ? 0 : 1];
    body.classList.add("l" + grade);
    names.append(ring(tree.confidence));
    const mine = button("", "mine", () => choose(entry, entry.chosen === tree.name ? null : tree.name));
    marks.push(() => {
      const yes = entry.chosen === tree.name;
      mine.textContent = yes ? "✓ " + T.ismine : T.itsmine; mine.setAttribute("aria-pressed", yes);
    });
    acts.append(mine);
    if (rival) acts.append(button(T.compare, null, () => compare(tree, rival, entry))); else acts.classList.add("one");
    body.append(names, el("p", T.levels[grade], "level"), acts, ...(i ? [] : [note(entry)].filter(Boolean)));
  } else body.append(names);
  // In a wide window the size goes below the pictures, on a phone below the name.
  const side = el("div", null, wide.matches ? "side" : ""), fill = data => {
    const { size, parts } = describe(tree, data);
    side.replaceChildren(...size); details.replaceChildren(...parts);
  };
  if (wide.matches) pics.box.append(side); else body.append(side);
  body.append(details);
  fill(undefined);
  pics.paint(null, false);
  if (entry) {
    if (prefs.scores) body.append(el("h3", T.each), said(tree, entry.result));
    const following = entry.result.trees[i + 1];
    if (following) body.append(button(T.nexttree + nameOf(following) + " (" + percent(following.confidence) + ") ›", "wide quiet", () => { show(i + 1); scrollTo({ top: 0, behavior: "smooth" }); }));
    else body.append(button(T.other, "wide quiet", () => { picking = entry; go("guide"); }));
  }
  box.append(pics.box, body);
  marks.forEach(m => m());
  return { box, mark: () => marks.forEach(m => m()), load: async () => {
    const data = await info(tree.name);
    if (data && data.common.length && (!(tree.common || []).length || (entry && entry.lang !== prefs.lang))) { tree.common = data.common; write(); }
    pics.paint(data, true);
    const dot = entry && box.parentNode && box.parentNode.parentNode.querySelectorAll(".pills button")[i], first = pictures(tree, data).tree[0];
    if (dot && first && dot.firstChild.tagName === "I") { const img = el("img"); img.alt = ""; load(img, first, "small"); dot.firstChild.replaceWith(img); }
    fill(data);
    fit();
  } };
}
function choose(entry, name) {
  entry.chosen = name;
  cards.forEach(c => c.mark());
  if (entry.saved) store.update(entry.id, { chosen: name });
}

// ---- Result: the best match and the others beside it ----
let deck = null, cards = [], active = 0;
function drawDeck(box, trees, entry, top) {
  cards = trees.map((t, i) => card(t, entry, i));
  deck = el("div", null, "deck" + (cards.length === 1 ? " single" : ""));
  deck.append(...cards.map(c => c.box));
  const pills = el("div", null, "pills");
  if (cards.length > 1) pills.append(...trees.map((t, i) => {
    const b = button(null, null, () => show(i)), first = pictures(t).tree[0] || pictures(t).leaf[0], img = el(first ? "img" : "i");
    if (first) { img.alt = ""; load(img, first, "small"); }
    b.append(img, el("span", nameOf(t)), el("b", percent(t.confidence)));
    return b;
  })); else pills.hidden = true;
  box.replaceChildren(top, pills, deck);
  const mine = deck;
  deck.addEventListener("scroll", () => {
    if (mine !== deck) return;
    const step = cards[0].box.offsetWidth + 12, i = Math.min(cards.length - 1, Math.max(0, Math.round(deck.scrollLeft / step)));
    if (i !== active) select(i);
  }, { passive: true });
  select(0);
}
function drawResult() {
  const entry = current, top = el("div", null, "top");
  top.append(button("‹ " + (entry.opened ? T.library : T.newtree), "quiet", () => { if (entry.opened) go("library"); else { current = null; startOver(); go("home"); } }));
  if (entry.saved) top.append(eraser(entry));
  drawDeck($("view-result"), entry.result.trees, entry, top);
}
function eraser(entry) {
  const b = button(T.del, "quiet", async () => { if (confirm(T.delsure)) { await store.remove(entry.id); entry.saved = false; current = null; go("library"); } });
  b.style.color = "var(--bad)";
  return b;
}
function show(i) { deck.scrollTo({ left: i * (cards[0].box.offsetWidth + 12) }); select(i); }
function select(i) {
  active = i;
  deck.parentNode.querySelectorAll(".pills button").forEach((b, n) => {
    b.setAttribute("aria-pressed", n === i);
    if (n === i) b.parentNode.scrollTo({ left: b.offsetLeft - b.parentNode.offsetLeft - 48, behavior: "smooth" });
  });
  for (const n of [i, i + 1]) if (cards[n] && !cards[n].loaded) { cards[n].loaded = true; cards[n].load(); }
  fit();
}
// The deck is as tall as the card in view, so there's no empty space below a short one.
function fit() { if (deck && cards[active] && cards[active].box.offsetHeight) deck.style.height = cards[active].box.offsetHeight + "px"; }
new ResizeObserver(fit).observe(document.body);

// ---- A tree of the guide ----
let opened = null, cameFrom = "guide";      // its key, and the page to go back to
async function drawTree() {
  await loadGuide();
  const g = G.get(opened), box = $("view-tree");
  if (!g) return go("guide");
  const top = el("div", null, "top");
  top.append(button("‹ " + (cameFrom === "guide" ? T.guide : T.back), "quiet", () => cameFrom === "guide" ? go("guide") : history.back()));
  drawDeck(box, [asTree(g)], null, top);
  let finds = [];
  try { finds = (await store.list()).filter(f => canon(chosenTree(f)) === g.name); } catch {}
  if (finds.length && deck.parentNode === box) {
    const own = el("section"), row = el("div", null, "row");
    row.append(...finds.map(f => findButton(f)));
    own.append(el("h3", T.yourphotos), row);
    own.style.marginTop = "24px";
    box.append(own);
  }
}

// ---- Two trees side by side ----
let duel = null;
function compare(a, b, entry) { duel = { a, b, entry: entry || (location.hash === "#result" ? current : null) }; go("compare"); }
async function drawCompare() {
  const { a, b, entry } = duel, box = $("view-compare"), top = el("div", null, "top"), grid = el("div", null, "duel");
  top.append(button("‹ " + T.back, "quiet", () => history.back()));
  const rest = entry ? entry.result.trees.filter(t => t.name !== a.name) : [];
  if (!rest.some(t => t.name === b.name)) rest.push(b);
  const pills = el("div", null, "filters");
  pills.append(...rest.map(t => { const x = button(nameOf(t), null, () => { duel.b = t; drawCompare(); }); x.setAttribute("aria-pressed", t.name === b.name); return x; }));
  pills.hidden = rest.length < 2;
  const own = el("div", null, "ownbar");
  if (entry) own.append(...entry.own.slice(0, 3).map(url => { const x = button(null, null, () => view(T.yours, entry.own.map(u => ({ small: u, large: u, credit: "" })))), img = el("img"); img.src = url; img.alt = T.yours; x.append(img); return x; }), el("strong", T.yours));
  own.hidden = !entry;
  box.replaceChildren(top, el("h1", T.versus), pills, own, grid);
  const extra = [undefined, undefined], draw = () => {
    grid.replaceChildren();
    for (const t of [a, b]) { const d = el("div"); d.append(el("h2", nameOf(t))); if (nameOf(t) !== t.name) d.append(el("p", t.name, "latin soft")); grid.append(d); }
    for (const slot of ["leaf", "fruit", "bark", "tree"]) {
      grid.append(el("h3", T[slot]));
      [a, b].forEach((t, n) => {
        const d = el("div"), shot = el("button", null, "shot"), g = guideOf(t);
        shot.type = "button";
        picture(shot, pictures(t, extra[n])[slot], T[slot], nameOf(t), "small", extra[n] === undefined ? T.loading : T.nopicture);
        d.append(shot);
        const text = slot === "tree" ? g && T.metres(...g.height) : g && g[prefs.lang][slot];
        if (text) d.append(el("p", text));
        grid.append(d);
      });
    }
    if (entry) for (const t of [a, b]) grid.append(button((entry.chosen === t.name ? "✓ " : "") + T.same, entry.chosen === t.name ? "solid" : null, () => { choose(entry, t.name); draw(); }));
  };
  draw();
  for (const [n, t] of [a, b].entries()) info(t.name).then(x => { extra[n] = x; if (duel.a === a && duel.b === b) draw(); });
}

// ---- Library: kept on this device only ----
const store = (() => {
  let opening = null;
  const open = () => opening ||= new Promise((yes, no) => {
    const ask = indexedDB.open("treeid", 1);
    ask.onupgradeneeded = () => { ask.result.createObjectStore("finds", { keyPath: "id" }); ask.result.createObjectStore("photos"); };
    ask.onsuccess = () => yes(ask.result);
    ask.onerror = ask.onblocked = () => no(ask.error);
  });
  const run = async (mode, work) => {
    const db = await open();
    return new Promise((yes, no) => {
      const t = db.transaction(["finds", "photos"], mode), request = work(t.objectStore("finds"), t.objectStore("photos"));
      t.oncomplete = () => yes(request && request.result);
      t.onerror = t.onabort = () => no(t.error);
    });
  };
  return {
    list: () => run("readonly", finds => finds.getAll()).then(all => all.sort((a, b) => b.time - a.time)),
    photos: id => run("readonly", (finds, pics) => pics.get(id)),
    save: (find, pics) => run("readwrite", (finds, photos) => { finds.put(find); photos.put(pics, find.id); }),
    update: (id, change) => run("readwrite", finds => { const r = finds.get(id); r.onsuccess = () => r.result && finds.put({ ...r.result, ...change }); }),
    remove: id => run("readwrite", (finds, pics) => { finds.delete(id); pics.delete(id); }),
    clear: () => run("readwrite", (finds, pics) => { finds.clear(); pics.clear(); }),
  };
})();
const chosenTree = e => {
  if (!e.chosen) return e.result.trees[0];
  const g = [...G.values()].find(x => x.name === e.chosen);
  return e.result.trees.find(t => t.name === e.chosen) || (g ? asTree(g) : { name: e.chosen, common: [], photos: {} });
};
const canon = tree => { const g = guideOf(tree); return g ? g.name : tree.name; };      // one name for all synonyms
const settled = e => e.chosen || e.result.verdict === "sure" ? canon(chosenTree(e)) : null;

async function smaller(url, longest, square) {
  const img = new Image();
  img.src = url; await img.decode();
  const w = img.naturalWidth, h = img.naturalHeight, canvas = document.createElement("canvas"), side = Math.min(w, h);
  const k = Math.min(1, longest / (square ? side : Math.max(w, h)));
  canvas.width = Math.round((square ? side : w) * k); canvas.height = Math.round((square ? side : h) * k);
  canvas.getContext("2d").drawImage(img, square ? (w - side) / 2 : 0, square ? (h - side) / 2 : 0, square ? side : w, square ? side : h, 0, 0, canvas.width, canvas.height);
  return canvas.toDataURL("image/jpeg", .8);
}
const toFile = url => new File([Uint8Array.from(atob(url.split(",")[1]), c => c.charCodeAt(0))], "photo.jpg", { type: "image/jpeg" });
async function keepFind(entry, taken) {
  try {
    const pics = [];
    for (const p of taken) pics.push(await smaller(p.url, 1280));
    await store.save({ id: entry.id, time: entry.time, lang: entry.lang, result: entry.result, chosen: entry.chosen, parts: entry.parts, thumb: await smaller(taken[0].url, 360, true) }, pics);
    entry.saved = true;
    if (current === entry && !$("view-result").hidden) document.querySelector("#view-result .top").append(eraser(entry));
    if (navigator.storage && navigator.storage.persist) navigator.storage.persist();
  } catch (err) { console.warn("Not saved:", err); }
}
// Results saved before the scoring changed are counted again, once.
async function refreshFinds() {
  let finds = [];
  try { finds = await store.list(); } catch { return; }
  for (const f of finds.filter(f => (f.result.version || 1) < RESULT && f.result.trees.length)) {
    try {
      const reply = await fetch("/recount", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ result: f.result, lang: f.lang }) });
      if (!reply.ok) return;
      const result = await reply.json();
      if (result.trees.length) await store.update(f.id, { result });
    } catch { return; }
  }
}
const updated = refreshFinds();

const day = f => new Intl.DateTimeFormat(prefs.lang === "en" ? "en-GB" : prefs.lang, { day: "numeric", month: "short", year: "numeric" }).format(f.time);
function findButton(f, detail) {
  const b = button(null, "find", async () => {
    startOver();
    current = { ...f, own: (await store.photos(f.id)) || [f.thumb], saved: true, opened: true };
    go("result");
  }), img = el("img");
  img.src = f.thumb; img.alt = "";
  b.append(img, el("span", nameOf(chosenTree(f)), "n"));
  if (detail) b.append(el("span", day(f) + " · " + (f.chosen ? T.confirmed : percent(chosenTree(f).confidence || 0)), "d"));
  if (f.chosen) b.append(el("span", "✓", "ok"));
  return b;
}
async function drawRecent() {
  let finds = [];
  await updated; await loadGuide();
  try { finds = await store.list(); } catch {}
  $("recent").hidden = !finds.length;
  document.querySelector("#recent .row").replaceChildren(...finds.slice(0, 8).map(f => findButton(f)));
}
async function drawLibrary() {
  const box = $("finds");
  let finds;
  await updated; await loadGuide();
  try { finds = await store.list(); } catch { return box.replaceChildren(el("p", T.nolibrary, "soft")); }
  if (!finds.length) {
    const blank = el("div", null, "blankpage");
    blank.append(el("h2", T.empty), el("p", prefs.save ? T.empty2 : T.emptyoff, "soft"));
    return box.replaceChildren(blank);
  }
  const grid = el("div", null, "grid");
  grid.append(...finds.map(f => findButton(f, true)));
  const standalone = navigator.standalone || matchMedia("(display-mode: standalone)").matches;
  const iphone = "standalone" in navigator && !standalone;
  box.replaceChildren(...[el("p", T.counts(finds.length, new Set(finds.map(f => canon(chosenTree(f)))).size), "soft"), iphone && el("p", T.safari, "soft"), grid].filter(Boolean));
}

// ---- Guide ----
let filter = "all", picking = null;
async function drawGuide() {
  const box = $("trees");
  if (!G.size) box.replaceChildren(el("p", T.loading, "soft"));
  await loadGuide(); await updated;
  if (!G.size) return box.replaceChildren(el("p", T.noguide, "soft"));
  let finds = [];
  try { finds = await store.list(); } catch {}
  const found = new Set(finds.map(settled).filter(Boolean)), all = [...G.values()];
  $("guidetext").textContent = picking ? T.pickother : T.guide2(all.length, all.filter(g => found.has(g.name)).length);
  $("filters").replaceChildren(...["all", "broad", "conifer", "native", "small", "poisonous", "found"].map(f => { const b = button(T[f], null, () => { filter = f; drawGuide(); }); b.setAttribute("aria-pressed", f === filter); return b; }));
  const plain = s => s.toLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g, ""), words = plain($("search").value.trim());
  const fits = g => ({ all: true, broad: g.kind !== "conifer", conifer: g.kind === "conifer", native: g.origin && "NS".includes(g.origin), small: g.height[g.height.length - 1] <= 8, poisonous: g.poison > 0, found: found.has(g.name) })[filter]
    && plain([g.name, ...Object.values(g.names)].join(" ")).includes(words);
  const list = all.filter(fits).sort((a, b) => a.names[prefs.lang].localeCompare(b.names[prefs.lang], prefs.lang)), grid = el("div", null, "grid");
  grid.append(...list.map(g => {
    const b = button(null, "find", () => {
      if (picking) { const e = picking; picking = null; choose(e, g.name); current = e; go("result"); toast(T.ismine + ": " + g.names[prefs.lang]); }
      else { opened = g.key; cameFrom = "guide"; go("tree"); }
    }), first = ["leaf", "tree", "fruit", "bark"].flatMap(p => g.photos[p] || [])[0], img = el(first ? "img" : "span", null, first ? "" : "blank");
    if (first) { img.alt = ""; img.loading = "lazy"; load(img, first, "small"); }
    b.append(img, el("span", g.names[prefs.lang], "n"), el("span", g.name, "d latin"));
    if (found.has(g.name)) b.append(el("span", "✓", "ok"));
    return b;
  }));
  box.replaceChildren(list.length ? grid : el("p", T.nothing, "soft"));
}
$("search").oninput = () => drawGuide();

// ---- Quiz ----
const PARTS = ["leaf", "bark", "fruit", "tree"];
const rules = Object.assign({ parts: PARTS.slice(), pool: "common", kind: "toname", level: "medium", choices: 4, length: 10, naming: "everyday", time: 0 }, prefs.quiz);
let learned = { trees: {}, best: 0 };          // key: [right, wrong, right in a row]
try { learned = Object.assign(learned, JSON.parse(localStorage.getItem("treeid-quiz"))); } catch {}
const remember = () => { try { localStorage.setItem("treeid-quiz", JSON.stringify(learned)); } catch {} };
let game = null, clock = 0;
const random = list => list[Math.floor(Math.random() * list.length)];
const shuffle = list => { list = list.slice(); for (let i = list.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [list[i], list[j]] = [list[j], list[i]]; } return list; };
const partsOf = g => rules.parts.filter(p => g.photos[p] && g.photos[p].length);

function poolOf(name, found) {
  return [...G.values()].filter(g => partsOf(g).length && ({ all: true, common: g.common, native: g.origin && "NS".includes(g.origin), broad: g.kind !== "conifer", conifer: g.kind === "conifer",
    mine: found.has(g.name), missed: (learned.trees[g.key] || [0, 0, 1])[2] === 0 })[name]);
}
let foundTrees = new Set();
async function drawQuiz() {
  const box = $("view-quiz");
  if (!G.size) box.replaceChildren(el("h1", T.quiz), el("p", T.loading, "soft"));
  await loadGuide(); await updated;
  if (!G.size) return box.replaceChildren(el("h1", T.quiz), el("p", T.noguide, "soft"));
  try { foundTrees = new Set((await store.list()).map(settled).filter(Boolean)); } catch {}
  const known = Object.values(learned.trees).filter(x => x[2] >= 2).length, missed = poolOf("missed", foundTrees).length;
  const head = el("div", null, "quizhead"), title = el("h1", T.quiz);
  title.tabIndex = -1;
  head.append(title, el("p", T.quiz1 + (Object.keys(learned.trees).length ? " " + T.known(known, G.size) + (learned.best > 1 ? " " + T.streak(learned.best) : "") : ""), "soft"));
  const start = button(T.start, "solid wide", () => begin()), parts = [head, start];
  if (missed) parts.push(button(T.practise + " (" + missed + ")", "wide", () => begin(poolOf("missed", foundTrees))));
  const save = change => { Object.assign(rules, change); keep({ quiz: { ...rules } }); drawQuiz(); };
  const group = (label, items, on, press, extra) => {
    const set = el("fieldset"), chips = el("div", null, "chips");
    chips.append(...items.map(([value, text]) => {
      const b = button(text, null, () => press(value));
      if (extra) { const n = extra(value); b.append(el("small", String(n))); b.disabled = !n && !on(value); }
      b.setAttribute("aria-pressed", on(value));
      return b;
    }));
    set.append(el("legend", label), chips);
    parts.push(set);
  };
  const one = (label, key, items, extra) => group(label, items, v => rules[key] === v, v => save({ [key]: v }), extra);
  group(T.showme, PARTS.map(p => [p, T[p]]), p => rules.parts.includes(p), p => {
    const next = rules.parts.includes(p) ? rules.parts.filter(x => x !== p) : [...rules.parts, p];
    if (next.length) save({ parts: next }); else toast(T.oneleast);
  });
  one(T.which, "pool", ["common", "all", "native", "broad", "conifer", "mine", "missed"].map(p => [p, T[p]]), p => poolOf(p, foundTrees).length);
  one(T.kind, "kind", ["toname", "topicture", "totype", "mixed"].map(k => [k, T[k]]));
  if (rules.kind !== "totype") {
    one(T.level, "level", ["easy", "medium", "hard"].map(l => [l, T[l]]));
    one(T.choices, "choices", [2, 3, 4, 6].map(n => [n, String(n)]));
  }
  one(T.length, "length", [5, 10, 20, 0].map(n => [n, n ? String(n) : T.endless]));
  one(T.time, "time", [0, 20, 10, 5].map(n => [n, n ? T.seconds(n) : T.notime]));
  one(T.naming, "naming", ["everyday", "latin", "bothnames"].map(n => [n, T[n]]));
  if (Object.keys(learned.trees).length) parts.push(button(T.reset, "wide quiet", () => { if (confirm(T.resetsure)) { learned = { trees: {}, best: 0 }; remember(); drawQuiz(); } }));
  box.replaceChildren(...parts);
}

function begin(trees) {
  const mistakes = trees || rules.pool === "missed";
  trees = trees || poolOf(rules.pool, foundTrees);
  if (!trees.length) return toast(T.toofew);
  game = { trees, log: [], run: 0, used: new Set(), length: mistakes ? Math.min(trees.length, rules.length || 20) : rules.length };
  game.now = question(); game.after = question();
  go("play");
}
// Trees you got wrong come back more often, those you know less often.
function question() {
  let left = game.trees.filter(g => !game.used.has(g.key));
  if (!left.length) { game.used.clear(); left = game.trees.filter(g => !game.now || g !== game.now.tree || game.trees.length === 1); }
  const weight = g => { const x = learned.trees[g.key]; return !x ? 1.5 : x[2] === 0 ? 4 : x[2] === 1 ? 1.5 : .5; };
  let at = Math.random() * left.reduce((sum, g) => sum + weight(g), 0), tree = left[left.length - 1];
  for (const g of left) if ((at -= weight(g)) <= 0) { tree = g; break; }
  game.used.add(tree.key);
  const part = random(partsOf(tree)), photo = random(tree.photos[part]), kind = rules.kind === "mixed" ? random(["toname", "toname", "topicture"]) : rules.kind;
  const q = { tree, part, photo, kind, start: 0 };
  if (kind !== "totype") {
    q.options = shuffle([tree, ...others(tree, part, rules.choices - 1)]);
    q.photos = q.options.map(g => g === tree ? photo : random(g.photos[part]));
  }
  if (kind === "topicture") q.photos.forEach(p => { new Image().src = p.small; }); else { const img = new Image(); img.referrerPolicy = "no-referrer"; img.src = photo.medium; }
  return q;
}
const genusOf = g => g.key.split(" ")[0];
function others(tree, part, count) {
  const usable = list => list.filter(g => g !== tree && g.photos[part] && g.photos[part].length);
  let near = usable(game.trees);
  if (near.length < count + 2) near = usable([...G.values()]);
  const close = g => {
    if (rules.level === "easy") return (genusOf(g) !== genusOf(tree) ? 10 : 0) + Math.random() * 9;
    const kin = g.like === tree.key || tree.like === g.key, two = (G.get(tree.like) || {}).like === g.key || (G.get(g.like) || {}).like === tree.key || (g.like && g.like === tree.like);
    const alike = (kin ? 8 : 0) + (genusOf(g) === genusOf(tree) ? 7 : 0) + (two ? 5 : 0) + (g.kind === tree.kind ? 4 : 0);
    return rules.level === "hard" ? alike + Math.random() * 2 : (g.kind === tree.kind ? 10 : 0) + (alike > 4 ? -3 : 0) + Math.random() * 9;
  };
  if (rules.level === "hard") near = usable([...G.values()]).filter(g => game.trees.includes(g) || g.common || genusOf(g) === genusOf(tree));
  return near.map(g => [close(g), g]).sort((a, b) => b[0] - a[0]).slice(0, count).map(x => x[1]);
}
const label = g => rules.naming === "latin" ? g.name : g.names[prefs.lang];
const plainPhoto = (p, answered) => answered ? p : { ...p, page: "" };      // the page's address holds the name

function drawPlay() {
  const q = game.now, box = $("view-play"), number = game.log.length + (q.answer ? 0 : 1), top = el("div", null, "top"), steps = el("div", null, "steps"), done = el("i");
  top.append(button("‹ " + T.stop, "quiet", () => { clearTimeout(clock); if (game.log.length) go("score"); else go("quiz"); }),
    el("span", (game.length ? number + T.of + game.length : String(number)) + (game.run > 1 ? " · " + T.run(game.run) : ""), "soft"));
  done.style.width = (game.length ? (number - 1 + (q.answer ? 1 : 0)) / game.length * 100 : 100) + "%";
  steps.append(done);
  const parts = [top, steps], unusable = () => { if (game.now === q && !q.answer) { game.now = game.after; game.after = question(); drawPlay(); } };
  if (rules.time) {
    const c = el("div", null, "clock"), bar = el("i"), passed = q.start ? (Date.now() - q.start) / 1000 : 0;
    if (!q.answer) { q.start ||= Date.now(); bar.style.animationDuration = rules.time + "s"; bar.style.animationDelay = -passed + "s"; clock = setTimeout(() => answer(null, true), Math.max(0, rules.time - passed) * 1000); c.append(bar); }
    parts.push(c);
  }
  if (q.kind === "topicture") {
    parts.push(el("h1", T.askwhich(label(q.tree)), "asked"));
    const grid = el("div", null, "options pics");
    grid.append(...q.options.map((g, i) => {
      const b = button(null, null, () => answer(g)), img = el("img");
      img.alt = T[q.part] + " " + (i + 1); load(img, q.photos[i], "small", unusable);
      b.append(img);
      mark(b, g, q);
      if (q.answer) b.append(el("span", label(g), "tag"));
      return b;
    }));
    parts.push(grid);
  } else {
    const shot = button(null, "shown", () => view(T[q.part], [plainPhoto(q.photo, q.answer)])), img = el("img");
    img.alt = T[q.part]; load(img, q.photo, "medium", unusable);
    shot.append(img, el("span", T[q.part], "tag"));
    parts.push(shot, el("h1", T.ask, "asked"));
    if (q.kind === "totype") parts.push(typing(q));
    else {
      const list = el("div", null, "options");
      list.append(...q.options.map(g => {
        const b = button(null, null, () => answer(g)), text = el("span", label(g));
        if (rules.naming === "bothnames") text.append(el("em", g.name));
        b.append(text); mark(b, g, q);
        if (q.answer && (g === q.tree || g === q.answer.pick)) b.append(el("span", g === q.tree ? "✓" : "✗"));
        return b;
      }));
      parts.push(list);
    }
  }
  if (q.answer) parts.push(verdict(q));
  box.classList.toggle("answered", !!q.answer);
  box.replaceChildren(...parts);
  if (q.answer) box.querySelector(".verdict .solid").focus({ preventScroll: true });
}
function mark(b, g, q) {
  if (!q.answer) return;
  b.disabled = true;
  b.classList.add(g === q.tree ? "yes" : g === q.answer.pick ? "no" : "dim");
}
function typing(q) {
  const form = el("form", null, "typing"), input = el("input"), hint = el("p", "", "soft"), skip = button(T.dontknow, "quiet", () => answer(null)), wrap = el("div");
  input.type = "text"; input.placeholder = T.typehere; input.setAttribute("aria-label", T.typehere); input.autocomplete = "off"; input.autocapitalize = "none"; input.spellcheck = false;
  if (q.answer) { input.value = q.answer.typed || ""; input.disabled = true; }
  const send = el("button", T.check, "solid"); send.type = "submit"; send.disabled = !!q.answer;
  form.onsubmit = e => {
    e.preventDefault();
    if (!input.value.trim()) return;
    const result = judgeText(input.value, q.tree);
    if (result === "genus" && !q.hinted) { q.hinted = true; hint.textContent = T.genusonly; input.select(); return; }
    answer(result === "right" ? q.tree : null, false, input.value.trim());
  };
  form.append(input, send); wrap.append(form, hint);
  if (!q.answer) { wrap.append(skip); if (desk) setTimeout(() => input.focus(), 50); }
  return wrap;
}
const simple = s => s.toLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g, "").replace(/[^a-z ]/g, " ").replace(/\b(x|the|a|an|un|uno|una|il|lo|la|l|i|gli|le)\b/g, " ").replace(/\s+/g, " ").trim();
function distance(a, b) {
  let row = [...Array(b.length + 1).keys()];
  for (let i = 1; i <= a.length; i++) { let last = row[0]; row[0] = i; for (let j = 1; j <= b.length; j++) { const keepIt = row[j]; row[j] = Math.min(row[j] + 1, row[j - 1] + 1, last + (a[i - 1] === b[j - 1] ? 0 : 1)); last = keepIt; } }
  return row[b.length];
}
// Small typing mistakes are fine, unless they make the name of another tree.
function judgeText(typed, tree) {
  const said = simple(typed), names = g => [g.name, ...Object.values(g.names)].map(simple);
  const fits = g => Math.min(...names(g).map(n => distance(said, n) - Math.floor(n.length / 6))) ;
  if (names(tree).includes(said)) return "right";
  const exact = [...G.values()].find(g => names(g).includes(said));
  if (!exact && fits(tree) <= 0) return "right";
  const group = [genusOf(tree), simple(T.genera[genusOf(tree)] || "")];
  return (exact && genusOf(exact) === genusOf(tree)) || group.some(n => n && distance(said, n) <= Math.floor(n.length / 6)) ? "genus" : "wrong";
}

function answer(pick, late, typed) {
  const q = game && game.now;
  if (!q || q.answer || $("view-play").hidden) return;
  clearTimeout(clock);
  const right = pick === q.tree;
  q.answer = { pick, late, typed, right };
  game.log.push(q);
  game.run = right ? game.run + 1 : 0;
  const x = learned.trees[q.tree.key] ||= [0, 0, 0];
  x[right ? 0 : 1]++; x[2] = right ? x[2] + 1 : 0;
  learned.best = Math.max(learned.best, game.run);
  remember();
  drawPlay();
}
function verdict(q) {
  const { pick, late, right } = q.answer, box = el("div", null, "verdict " + (right ? "good" : "poor")), inner = el("div"), last = game.length && game.log.length >= game.length;
  box.setAttribute("role", "status");
  const say = (g, named) => { const p = el("p"); p.append(named ? el("b", label(g) + ". ") : "", T[q.part] + ": " + (q.part === "tree" ? T.metres(...g.height) + ". " + g[prefs.lang].tip : g[prefs.lang][q.part]) + "."); return p; };
  inner.append(el("strong", right ? q.praise ||= random(T.right) : (late ? T.late : T.wrong) + ": " + label(q.tree)), say(q.tree, right));
  if (pick && !right) inner.append(say(pick, true));
  const acts = el("div", null, "acts");
  acts.append(button(T.openpage, null, () => { opened = q.tree.key; cameFrom = "quiz"; go("tree"); }), button(last ? T.finish : T.next, "solid", advance));
  inner.append(acts); box.append(inner);
  return box;
}
function advance() {
  if (game.length && game.log.length >= game.length) return go("score");
  game.now = game.after; game.after = question();
  drawPlay(); scrollTo(0, 0);
}
addEventListener("keydown", e => {
  if ($("view-play").hidden || $("viewer").open || e.target.tagName === "INPUT" || !game || !game.now) return;
  const n = Number(e.key), q = game.now;
  if (!q.answer && q.options && n >= 1 && n <= q.options.length) answer(q.options[n - 1]);
});

function drawScore() {
  const box = $("view-score"), all = game.log.length, right = game.log.filter(q => q.answer.right).length, title = el("h1", T.score), wrong = [...new Set(game.log.filter(q => !q.answer.right).map(q => q.tree))];
  title.tabIndex = -1;
  const share = right / all, parts = [title, el("p", right + T.of + all, "total"), el("p", T.scores5[share === 1 ? 4 : share >= .8 ? 3 : share >= .5 ? 2 : share >= .25 ? 1 : 0], "soft")];
  if (wrong.length) parts.push(button(T.practise + " (" + wrong.length + ")", "solid wide", () => begin(wrong)));
  parts.push(button(T.again, (wrong.length ? "" : "solid ") + "wide", () => begin()), button(T.change, "wide quiet", () => go("quiz")));
  const list = el("div", null, "review");
  list.append(...game.log.map(q => {
    const b = button(null, null, () => { opened = q.tree.key; cameFrom = "score"; go("tree"); }), img = el("img"), text = el("span");
    img.alt = ""; load(img, q.photo, "small");
    text.append(el("b", label(q.tree)));
    if (!q.answer.right) text.append(el("small", q.answer.pick ? "✗ " + label(q.answer.pick) : q.answer.typed ? "✗ " + q.answer.typed : q.answer.late ? T.late.split(".")[0] : T.dontknow));
    b.append(img, text, el("i", q.answer.right ? "✓" : "✗", q.answer.right ? "" : "x"));
    return b;
  }));
  parts.push(list);
  box.replaceChildren(...parts);
}

// ---- Large photo ----
let gallery = [], index = 0;
function view(title, all) { gallery = all; index = 0; $("vtitle").textContent = title; turn(0); $("viewer").showModal(); }
function turn(step) {
  index = (index + step + gallery.length) % gallery.length;
  const p = gallery[index];
  load($("vimg"), p, "large");
  $("vimg").alt = $("vtitle").textContent;
  $("vcredit").textContent = p.credit ? T.photo + p.credit : "";
  if (/^https:/.test(p.page || "")) $("vcredit").href = p.page; else $("vcredit").removeAttribute("href");
  $("vprev").style.visibility = $("vnext").style.visibility = gallery.length > 1 ? "" : "hidden";
}
$("vprev").onclick = () => turn(-1);
$("vnext").onclick = () => turn(1);
$("viewer").onkeydown = e => { if (gallery.length > 1 && e.key === "ArrowLeft") turn(-1); if (gallery.length > 1 && e.key === "ArrowRight") turn(1); };
$("vclose").onclick = () => $("viewer").close();
$("viewer").onclose = () => { $("vimg").turn = null; $("vimg").removeAttribute("src"); };

// ---- Moving between the pages ----
const VIEWS = ["home", "result", "compare", "library", "guide", "tree", "quiz", "play", "score", "settings"], places = {};
let shown = "";
// A page that stays open for days gets the new version by itself, at a moment
// when nothing would be lost.
let newer = "", checked = Date.now();
const calm = () => !busy && !$("viewer").open && (!photos.length || (current && current.saved)) && !(game && game.now && shown === "play");
function renew() {
  let done = "";
  try { done = sessionStorage.getItem("treeid-new"); sessionStorage.setItem("treeid-new", newer); } catch { return false; }
  if (done === newer) return false;               // already tried
  location.reload();
  return true;
}
async function checkVersion() {
  if (document.hidden || Date.now() - checked < 60000) return;
  checked = Date.now();
  try {
    const reply = await fetch("/version", { cache: "no-store" });
    if (reply.ok) newer = (await reply.json()).version;
  } catch { return; }
  if (newer !== "__VERSION__" && calm() && ["home", "library", "guide", "quiz", "settings"].includes(shown)) renew();
}
document.addEventListener("visibilitychange", checkVersion);
function go(name) { if (location.hash === "#" + name) route(); else location.hash = name; }
function route() {
  let name = location.hash.slice(1);
  if (!VIEWS.includes(name) || (name === "result" && !current) || (name === "compare" && !duel) || (name === "tree" && !opened)) name = "home";
  if ((name === "play" && !(game && game.now)) || (name === "score" && !(game && game.log.length))) name = "quiz";
  if ($("viewer").open) $("viewer").close();
  if (newer && newer !== "__VERSION__" && ["library", "guide", "quiz", "settings"].includes(name) && calm() && renew()) return;
  checkVersion();
  if (shown) places[shown] = scrollY;
  const same = name === shown;
  for (const v of VIEWS) $("view-" + v).hidden = v !== name;
  if (name !== "guide") picking = null;
  document.body.classList.toggle("playing", name === "play");
  clearTimeout(clock);
  const tab = name === "result" || name === "compare" ? (current && !current.opened ? "home" : current ? "library" : "guide") : name === "tree" ? (cameFrom === "guide" ? "guide" : "quiz") : name === "play" || name === "score" ? "quiz" : name;
  document.querySelectorAll(".tabs a").forEach(a => a.hash === "#" + tab ? a.setAttribute("aria-current", "page") : a.removeAttribute("aria-current"));
  const drawn = ({ home: drawRecent, result: drawResult, compare: drawCompare, library: drawLibrary, guide: drawGuide, tree: drawTree, quiz: drawQuiz, play: drawPlay, score: drawScore, settings: drawNumbers })[name]();
  if (!same) {
    scrollTo(0, 0);
    // Back to a list: to where it was left.
    if ((name === "library" && shown === "result") || (name === "guide" && shown === "tree")) Promise.resolve(drawn).then(() => scrollTo(0, places[name] || 0));
    const h = document.querySelector("#view-" + name + " h1");
    if (shown && h) h.focus({ preventScroll: true });
  }
  shown = name;
}
addEventListener("hashchange", route);
// The Identify tab starts with a new tree once the last one has its result.
document.querySelector(".tabs a").addEventListener("click", () => { if (current && !busy) { startOver(); current = null; } });

// ---- Settings ----
function translate() {
  T = TEXT[prefs.lang] || TEXT.en;
  document.documentElement.lang = prefs.lang;
  document.querySelectorAll("[data-t]").forEach(n => n.textContent = T[n.dataset.t]);
  document.querySelectorAll("[data-label]").forEach(n => n.setAttribute("aria-label", T[n.dataset.label]));
  document.querySelectorAll("[data-hint]").forEach(n => { n.placeholder = T[n.dataset.hint]; n.setAttribute("aria-label", T[n.dataset.hint]); });
  $("shoot1").textContent = desk ? T.drop : T.shoot; $("shoot2").textContent = desk ? T.drop2 : T.shoot2;
  waiting("");
}
async function drawNumbers() {
  $("left").textContent = left == null ? T.unknown : left;
  let finds = [];
  await updated;
  try { finds = await store.list(); } catch {}
  $("saved").textContent = finds.length;
  $("wipe").hidden = !finds.length;
  await loadGuide();
  const sure = finds.filter(f => f.chosen), box = $("accuracy"), top = list => list && list[0] && canon(list[0]);
  $("accuracytext").textContent = sure.length ? T.accuracy2 : T.accuracy0;
  $("copybox").hidden = !sure.length;
  box.replaceChildren();
  if (sure.length) for (const [name, pick] of [[T.together, r => top(r.trees)], ["Pl@ntNet", r => top(r.plantnet_top)], ["FlorID", r => top(r.florid_top)]])
    box.append(el("dt", name), el("dd", T.outof(sure.filter(f => pick(f.result) === canon(chosenTree(f))).length, sure.length)));
}
$("copy").onclick = async () => {
  const brief = list => (list || []).map(x => [x.name, x.score]);
  const rows = (await store.list()).filter(f => f.chosen).map(f => ({ tree: f.chosen, organs: f.result.organs, verdict: f.result.verdict, plantnet: brief(f.result.plantnet_top), florid: brief(f.result.florid_top) }));
  try { await navigator.clipboard.writeText(JSON.stringify(rows)); toast(T.copied); } catch { toast(T.notcopied); }
};
function keep(change) {
  Object.assign(prefs, change);
  try { localStorage.setItem("treeid", JSON.stringify(prefs)); } catch {}
}
const radios = (name, value, change) => document.getElementsByName(name).forEach(r => {
  r.checked = r.value === value;
  if (change) r.onchange = () => change(r.value);
});
radios("lang", prefs.lang, lang => { keep({ lang }); translate(); drawNumbers(); });
radios("theme", prefs.theme, theme => { keep({ theme }); document.documentElement.dataset.theme = theme; });
radios("usual", prefs.grows, grows => { keep({ grows }); radios("grows", grows); refreshPlace(); });
for (const [id, key] of [["pscores", "scores"], ["psave", "save"]]) {
  $(id).checked = prefs[key];
  $(id).onchange = e => keep({ [key]: e.target.checked });
}
$("wipe").onclick = async () => { if (confirm(T.wipesure)) { await store.clear(); if (current && current.saved) current = null; drawNumbers(); } };
radios("grows", prefs.grows);
translate();
loadGuide();
route();
</script>
</body>
</html>
"""

LOGIN = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>Tree ID</title>
<link rel="manifest" href="/manifest.json">
<link rel="apple-touch-icon" href="/icon.png">
<link rel="icon" href="/icon.png">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-title" content="Tree ID">
<style>
:root { color-scheme:light dark; --bg:#e9eee9; --card:#fbfdfb; --ink:#14201a; --soft:#526158; --line:#8fa096; --main:#17573f; --onmain:#fff; --bad:#9c2f1b; }
@media (prefers-color-scheme:dark) { :root { --bg:#111814; --card:#1a231e; --ink:#e7eee9; --soft:#a0b0a6; --line:#64766c; --main:#86cfa9; --onmain:#0c2218; --bad:#f2917b; } }
* { box-sizing:border-box; }
body { margin:0; min-height:100dvh; display:grid; place-items:center; padding:24px 16px; background:var(--bg); color:var(--ink); font:17px/1.5 system-ui,-apple-system,sans-serif; }
form { width:100%; max-width:380px; }
img { width:72px; height:72px; border-radius:16px; display:block; }
h1 { font-size:28px; line-height:1.2; margin:18px 0 6px; }
p { margin:0; color:var(--soft); }
label { display:block; font-weight:600; margin:22px 0 6px; }
input { width:100%; min-height:50px; padding:10px 14px; font:inherit; color:inherit; background:var(--card); border:1.5px solid var(--line); border-radius:12px; }
button { width:100%; min-height:50px; margin-top:12px; border:0; border-radius:12px; background:var(--main); color:var(--onmain); font:600 17px system-ui,-apple-system,sans-serif; cursor:pointer; }
button:disabled { opacity:.5; }
:focus-visible { outline:3px solid var(--main); outline-offset:2px; }
#status { min-height:26px; margin-top:12px; color:var(--bad); }
</style>
</head>
<body>
<form id="form">
  <img src="/icon.png" alt="">
  <h1>Tree ID</h1>
  <p id="hint"></p>
  <label for="code" id="label"></label>
  <input id="code" autocomplete="current-password" autocapitalize="none" autocorrect="off" spellcheck="false" required>
  <button id="open"></button>
  <p id="status" role="status"></p>
</form>
<script>
const $ = id => document.getElementById(id);
let lang = (navigator.language || "").toLowerCase().startsWith("it") ? "it" : "en";
try { lang = (JSON.parse(localStorage.getItem("treeid")) || {}).lang || lang; } catch {}
const T = lang === "it"
  ? { hint: "Inserisci il codice di famiglia. Questo dispositivo lo ricorda.", label: "Codice di accesso", open: "Apri", offline: "Nessuna connessione. Riprova.",
      wrong: "Il codice non è giusto.", many: "Troppi codici sbagliati. Aspetta 15 minuti e riprova." }
  : { hint: "Enter the family code. This device remembers it.", label: "Access code", open: "Open", offline: "No connection. Try again.",
      wrong: "That's not the right code.", many: "Too many wrong codes. Wait 15 minutes and try again." };
document.documentElement.lang = lang;
for (const id of ["hint", "label", "open"]) $(id).textContent = T[id];
async function enter(code) {
  $("open").disabled = true; $("status").textContent = "";
  try {
    const reply = await fetch("/login", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ code }) });
    if (reply.ok) return location.replace("/");
    $("status").textContent = T[(await reply.json()).error] || T.wrong;
  } catch { $("status").textContent = T.offline; }
  $("open").disabled = false;
}
$("form").onsubmit = e => { e.preventDefault(); enter($("code").value); };
// A link ending in #code=... opens the app in one tap. Browsers don't put that part in the request.
const match = location.hash.match(/^#code=(.+)$/);
if (match) {
  history.replaceState(null, "", "/");
  try { $("code").value = decodeURIComponent(match[1]); enter($("code").value); } catch {}
}
</script>
</body>
</html>
"""

GUIDE = read_guide(r"""# The field guide: one tree per line, fields separated by |
# key | English | Italian | height in m | origin | poison | leaf en | leaf it | bark en | bark it | fruit en | fruit it | tip en | tip it | the tree it is most often confused with
# origin: N native in Switzerland, S native in the south, A brought long ago, P planted, I introduced and invasive, empty = not stated
# poison: 0 no warning, 1 some parts are poisonous or irritating, 2 very poisonous
abies alba|Silver fir|Abete bianco|30-50|N|0|Flat needles in two rows, two white stripes below|Aghi piatti in due file, con due strisce bianche sotto|Smooth and silvery grey, cracked with age|Liscia e grigio argento, screpolata con l'età|Upright cones that fall apart on the tree|Pigne erette che si sfaldano sull'albero|Norway spruce has sharp needles and hanging cones|L'abete rosso ha aghi pungenti e pigne pendenti|picea abies
picea abies|Norway spruce|Abete rosso|30-50|N|0|Sharp four-sided needles all around the twig|Aghi pungenti a quattro lati, tutt'intorno al rametto|Reddish brown, in thin scales|Bruno-rossastra, a scaglie sottili|Hanging cones, 10–15 cm, that fall whole|Pigne pendenti di 10–15 cm, che cadono intere|Silver fir has flat blunt needles and upright cones|L'abete bianco ha aghi piatti e smussati e pigne erette|abies alba
larix decidua|European larch|Larice comune|25-45|N|0|Soft needles in tufts, golden in autumn, then they fall|Aghi morbidi a ciuffi, dorati in autunno, poi cadono|Thick, reddish, deeply cracked|Spessa, rossastra, molto fessurata|Small egg-shaped cones, 2–4 cm|Piccole pigne ovali di 2–4 cm|The only native conifer that is bare in winter|L'unica conifera autoctona spoglia in inverno|larix kaempferi
pinus sylvestris|Scots pine|Pino silvestre|15-35|N|0|Twisted blue-green needles in pairs, 4–7 cm|Aghi verde-azzurro ritorti, a coppie, 4–7 cm|Orange and flaking on the upper trunk|Arancione e a scaglie nella parte alta del tronco|Small hanging cones, 3–6 cm|Piccole pigne pendenti di 3–6 cm|Black pine has longer dark needles and grey bark|Il pino nero ha aghi più lunghi e scuri e corteccia grigia|pinus nigra
pinus cembra|Swiss stone pine|Pino cembro|10-25|N|0|Needles in bundles of five, 5–9 cm|Aghi a mazzetti di cinque, 5–9 cm|Grey-brown, smooth, later cracked|Grigio-bruna, liscia, poi fessurata|Violet to brown cones that stay closed, with edible seeds|Pigne da violette a brune che restano chiuse, con semi commestibili|The other native pines have needles in pairs|Gli altri pini autoctoni hanno aghi a coppie|pinus sylvestris
pinus nigra|Black pine|Pino nero|20-40|P|0|Stiff dark needles in pairs, 8–15 cm|Aghi rigidi e scuri, a coppie, 8–15 cm|Dark grey, in deep plates|Grigio scuro, a placche profonde|Shiny cones, 5–9 cm|Pigne lucide di 5–9 cm|Scots pine has shorter blue-green needles and an orange upper trunk|Il pino silvestre ha aghi più corti verde-azzurro e tronco arancione in alto|pinus sylvestris
pseudotsuga menziesii|Douglas fir|Douglasia|35-60|P|0|Soft flat needles that smell of citrus when crushed|Aghi morbidi e piatti, che sanno di agrumi se strofinati|Thick and brown, with corky furrows|Spessa e bruna, con solchi sugherosi|Hanging cones with three-pointed tongues sticking out|Pigne pendenti con linguette a tre punte che sporgono|Silver fir has upright cones|L'abete bianco ha pigne erette|abies alba
taxus baccata|Yew|Tasso|5-20|N|2|Soft dark needles, pale green below without white stripes|Aghi morbidi e scuri, sotto verde chiaro senza strisce bianche|Red-brown, peeling|Bruno-rossa, si sfoglia|Red fleshy cup around one seed|Coppa rossa carnosa attorno a un seme|Almost every part is deadly poisonous|Quasi ogni parte è velenosa e può essere mortale|juniperus communis
cedrus atlantica|Atlas cedar|Cedro dell'Atlante|25-40|P|0|Short stiff needles in tufts, often blue-grey|Aghi corti e rigidi a ciuffi, spesso grigio-azzurri|Grey, cracked into plates|Grigia, fessurata a placche|Upright barrel-shaped cones, 5–8 cm|Pigne erette a botticella, 5–8 cm|Deodar cedar has longer needles and drooping branch tips|Il cedro dell'Himalaya ha aghi più lunghi e punte dei rami pendenti|cedrus deodara
cedrus deodara|Deodar cedar|Cedro dell'Himalaya|30-50|P|0|Soft needles in tufts, 3–5 cm, on drooping branch tips|Aghi morbidi a ciuffi, 3–5 cm, su rami con la punta pendente|Dark grey, cracked into plates|Grigio scuro, fessurata a placche|Large upright barrel-shaped cones, 7–12 cm|Grandi pigne erette a botticella, 7–12 cm|Atlas cedar has shorter stiffer needles|Il cedro dell'Atlante ha aghi più corti e rigidi|cedrus atlantica
sequoiadendron giganteum|Giant sequoia|Sequoia gigante|30-55|P|0|Small pointed scales that hug the twig|Piccole squame appuntite, aderenti al rametto|Red, thick, soft and spongy|Rossa, spessa, morbida e spugnosa|Woody egg-shaped cones, 5–8 cm|Pigne legnose ovali, 5–8 cm|Coast redwood has flat needles in two rows|La sequoia sempreverde ha aghi piatti su due file|sequoia sempervirens
ginkgo biloba|Ginkgo|Ginkgo|15-35|P|1|Fan-shaped, bright yellow in autumn|A ventaglio, giallo vivo in autunno|Grey-brown, with corky furrows|Grigio-bruna, con solchi sugherosi|Yellow plum-like seeds that smell bad and irritate the skin|Semi gialli simili a prugne, maleodoranti e irritanti per la pelle|The fan-shaped leaf makes it easy to tell apart|La foglia a ventaglio lo rende inconfondibile|
acer pseudoplatanus|Sycamore maple|Acero di monte|20-35|N|0|Five lobes with blunt teeth, greyish below|Cinque lobi con denti smussati, grigiastra sotto|Grey, comes off in plates when old|Grigia, da vecchia si stacca a placche|Paired winged seeds at about a right angle|Semi alati a coppie, ad angolo circa retto|Norway maple has finely pointed lobes and milky sap in the leaf stalk|L'acero riccio ha lobi con punte sottili e lattice bianco nel picciolo|acer platanoides
acer platanoides|Norway maple|Acero riccio|20-30|N|0|Five lobes with fine points, milky sap in the stalk|Cinque lobi con punte sottili, lattice bianco nel picciolo|Grey, finely ridged, doesn't flake|Grigia, a solchi fini, non si stacca|Winged seeds spread almost in a straight line|Semi alati aperti quasi in linea retta|Sycamore maple has blunt teeth and no milky sap|L'acero di monte ha denti smussati e niente lattice|acer pseudoplatanus
acer campestre|Field maple|Acero campestre|8-20|N|0|Small, 4–10 cm, with rounded lobes|Piccola, 4–10 cm, con lobi arrotondati|Light brown, twigs often corky|Bruno chiaro, rametti spesso sugherosi|Winged seeds in a straight line|Semi alati in linea retta|Its leaves are smaller than those of the other common maples|Ha foglie più piccole degli altri aceri comuni|acer platanoides
acer opalus|Italian maple|Acero opalo|8-20|N|0|Short, broad, blunt lobes|Lobi corti, larghi e smussati|Grey-pink, flaking in squares|Grigio-rosata, a placche quadrate|Paired winged seeds, fairly close together|Semi alati a coppie, piuttosto ravvicinati|Sycamore maple has deeper lobes|L'acero di monte ha lobi più profondi|acer pseudoplatanus
acer negundo|Box elder|Acero negundo|10-20|P|0|Made of 3–7 leaflets|Composta da 3–7 foglioline|Grey-brown, slightly furrowed|Grigio-bruna, poco solcata|Hanging clusters of narrow paired winged seeds|Grappoli pendenti di semi alati stretti, a coppie|Ash seeds have a single wing|I semi del frassino hanno una sola ala|fraxinus excelsior
acer palmatum|Japanese maple|Acero giapponese|4-10|P|0|Small, with 5–9 deep pointed lobes, often red|Piccola, con 5–9 lobi profondi e appuntiti, spesso rossa|Smooth, greenish to grey-brown|Liscia, da verdastra a grigio-bruna|Tiny paired winged seeds|Piccolissimi semi alati a coppie|Garden forms vary a lot in colour and shape|Le varietà da giardino cambiano molto per colore e forma|acer rubrum
fagus sylvatica|European beech|Faggio|25-40|N|0|Oval, wavy edge, silky hairs when young|Ovale, bordo ondulato, peli setosi da giovane|Smooth and silver-grey, even when old|Liscia e grigio argento, anche da vecchio|Three-sided nuts in a bristly husk|Faggiole a tre lati in un guscio setoloso|Hornbeam has toothed leaves and a fluted trunk|Il carpino bianco ha foglie dentate e tronco scanalato|carpinus betulus
castanea sativa|Sweet chestnut|Castagno|20-35|A|0|Long, 10–25 cm, with sharp teeth|Lunga, 10–25 cm, con denti appuntiti|Brown, long furrows that often spiral|Bruna, lunghi solchi spesso a spirale|Edible chestnuts in a very spiny husk|Castagne commestibili in un riccio molto spinoso|Horse chestnut has hand-shaped leaves and poisonous seeds|L'ippocastano ha foglie a mano e semi velenosi|aesculus hippocastanum
quercus robur|Pedunculate oak|Farnia|20-40|N|0|Rounded lobes, very short stalk, small ears at the base|Lobi arrotondati, picciolo cortissimo, orecchiette alla base|Grey-brown, deeply furrowed|Grigio-bruna, con solchi profondi|Acorns on long stalks|Ghiande su lunghi peduncoli|Sessile oak has stalked leaves and acorns without a stalk|La rovere ha foglie con picciolo e ghiande senza peduncolo|quercus petraea
quercus petraea|Sessile oak|Rovere|20-35|N|0|Rounded lobes, clear leaf stalk of 1–2 cm|Lobi arrotondati, picciolo evidente di 1–2 cm|Grey-brown, furrowed lengthwise|Grigio-bruna, solcata nel senso della lunghezza|Acorns with almost no stalk|Ghiande quasi senza peduncolo|Pedunculate oak has acorns on long stalks|La farnia ha ghiande su lunghi peduncoli|quercus robur
quercus pubescens|Downy oak|Roverella|8-20|N|0|Rounded lobes, downy below, dry leaves often stay on in winter|Lobi arrotondati, peluria sotto, foglie secche spesso presenti in inverno|Dark grey, rough, deeply cracked|Grigio scuro, ruvida, molto fessurata|Acorns with almost no stalk, in a downy cup|Ghiande quasi senza peduncolo, con cupola pelosa|Sessile oak has hairless twigs|La rovere ha rametti senza peli|quercus petraea
quercus rubra|Northern red oak|Quercia rossa|20-30|P|0|Large, lobes ending in a bristle, red in autumn|Grande, lobi che finiscono in una setola, rossa in autunno|Smooth and grey, slightly cracked when old|Liscia e grigia, poco fessurata da vecchia|Round acorns in a flat cup|Ghiande tonde in una cupola piatta|The native oaks have rounded lobes without bristles|Le querce autoctone hanno lobi arrotondati senza setole|quercus robur
carpinus betulus|Hornbeam|Carpino bianco|15-25|N|0|Oval, double-toothed, strong parallel veins|Ovale, doppiamente dentata, nervature parallele marcate|Smooth and grey, the trunk looks muscular|Liscia e grigia, il tronco sembra muscoloso|Hanging clusters, each seed on a three-lobed wing|Grappoli pendenti, ogni seme su un'ala a tre lobi|Beech has leaves without teeth|Il faggio ha foglie senza denti|fagus sylvatica
ostrya carpinifolia|Hop hornbeam|Carpino nero|10-20|S|0|Oval, finely double-toothed, 5–10 cm|Ovale, finemente e doppiamente dentata, 5–10 cm|Grey-brown and rough, in small scales|Grigio-bruna e ruvida, a piccole scaglie|Pale hanging clusters that look like hops|Grappoli pendenti chiari, simili al luppolo|Hornbeam has smooth bark|Il carpino bianco ha la corteccia liscia|carpinus betulus
betula pendula|Silver birch|Betulla bianca|15-25|N|0|Triangular to diamond-shaped, double-toothed, 3–7 cm|Da triangolare a romboidale, doppiamente dentata, 3–7 cm|White and peeling, black cracks at the base|Bianca, si sfoglia, con fessure nere alla base|Small hanging catkins that fall apart|Piccoli amenti pendenti che si sfaldano|Downy birch has hairy twigs|La betulla pubescente ha rametti pelosi|betula pubescens
alnus glutinosa|Black alder|Ontano nero|15-25|N|0|Round with a notched tip, sticky when young|Tonda con la punta incavata, appiccicosa da giovane|Dark brown, cracked|Bruno scuro, fessurata|Small woody cones that stay on all winter|Piccoli coni legnosi che restano tutto l'inverno|Grey alder has pointed leaves, grey below|L'ontano bianco ha foglie appuntite, grigie sotto|alnus incana
alnus incana|Grey alder|Ontano bianco|10-20|N|0|Oval and pointed, grey and downy below|Ovale e appuntita, grigia e pelosa sotto|Smooth, light grey|Liscia, grigio chiaro|Small woody cones with hardly any stalk|Piccoli coni legnosi quasi senza peduncolo|Black alder has round leaves with a notched tip|L'ontano nero ha foglie tonde con la punta incavata|alnus glutinosa
corylus avellana|Hazel|Nocciolo|3-7|N|0|Round, soft and hairy, with a short point|Tonda, morbida e pelosa, con una piccola punta|Brown and shiny, with pale pores|Bruna e lucida, con pori chiari|Hazelnuts in a leafy green cup|Nocciole in un involucro verde sfrangiato|Usually a shrub with many stems|Di solito è un arbusto con molti fusti|corylus colurna
fraxinus excelsior|European ash|Frassino maggiore|25-40|N|0|Made of 9–13 toothed leaflets|Composta da 9–13 foglioline dentate|Grey and smooth, later a net of ridges|Grigia e liscia, poi con creste a rete|Hanging bunches of seeds with a single wing|Mazzi pendenti di semi con una sola ala|Its black buds give it away in winter|In inverno si riconosce dalle gemme nere|fraxinus ornus
fraxinus ornus|Manna ash|Orniello|6-15|S|0|Made of 5–9 leaflets on short stalks|Composta da 5–9 foglioline con un corto picciolo|Smooth and grey|Liscia e grigia|Bunches of narrow seeds with a single wing|Mazzi di semi stretti con una sola ala|White scented flowers in spring; its buds are grey-brown, not black|Fiori bianchi profumati in primavera; gemme grigio-brune, non nere|fraxinus excelsior
tilia cordata|Small-leaved lime|Tiglio selvatico|15-30|N|0|Heart-shaped, 4–7 cm, tufts of rusty hairs below|A cuore, 4–7 cm, ciuffi di peli color ruggine sotto|Grey, finely furrowed|Grigia, a solchi fini|Small round nuts, almost smooth, hanging from a pale wing|Piccole noci tonde quasi lisce, appese a un'ala chiara|Large-leaved lime has bigger leaves with whitish hairs|Il tiglio nostrano ha foglie più grandi con peli biancastri|tilia platyphyllos
tilia platyphyllos|Large-leaved lime|Tiglio nostrano|20-35|N|0|Heart-shaped, 7–15 cm, soft and hairy below|A cuore, 7–15 cm, morbida e pelosa sotto|Dark grey, finely furrowed|Grigio scuro, a solchi fini|Small round nuts with strong ribs, hanging from a pale wing|Piccole noci tonde con costole marcate, appese a un'ala chiara|Small-leaved lime has smaller leaves with rusty hairs|Il tiglio selvatico ha foglie più piccole con peli color ruggine|tilia cordata
ulmus glabra|Wych elm|Olmo montano|20-35|N|0|Rough, uneven at the base, widest near the tip|Ruvida, asimmetrica alla base, più larga verso la punta|Grey-brown, furrowed lengthwise|Grigio-bruna, solcata nel senso della lunghezza|Flat round wing with the seed in the middle|Ala piatta e tonda con il seme al centro|Field elm has smaller leaves|L'olmo campestre ha foglie più piccole|ulmus minor
populus nigra|Black poplar|Pioppo nero|20-30|N|0|Triangular to diamond-shaped, with a long tip|Da triangolare a romboidale, con punta lunga|Dark grey, deeply furrowed|Grigio scuro, con solchi profondi|Capsules with white cottony seeds|Capsule con semi cotonosi bianchi|The tall narrow Lombardy poplar is a form of it|Il pioppo cipressino, alto e stretto, è una sua forma|populus canadensis
populus tremula|Aspen|Pioppo tremulo|10-25|N|0|Round, on a flat stalk, trembles in the lightest wind|Tonda, con picciolo piatto, trema al minimo vento|Smooth, greenish grey, with diamond marks|Liscia, grigio-verdastra, con segni a rombo|Hanging catkins with cottony seeds|Amenti pendenti con semi cotonosi|White poplar has leaves that are white below|Il pioppo bianco ha foglie bianche sotto|populus alba
populus alba|White poplar|Pioppo bianco|15-30||0|Lobed or toothed, thick white felt below|Lobata o dentata, con feltro bianco sotto|Whitish with dark diamond marks|Biancastra con segni scuri a rombo|Hanging catkins with cottony seeds|Amenti pendenti con semi cotonosi|Aspen leaves are green on both sides|Le foglie del pioppo tremulo sono verdi su entrambi i lati|populus tremula
salix alba|White willow|Salice bianco|10-25|N|0|Narrow and pointed, silvery and silky below|Stretta e appuntita, argentata e setosa sotto|Grey, with a net of deep furrows|Grigia, con una rete di solchi profondi|Catkins with cottony seeds|Amenti con semi cotonosi|Garden weeping willows are usually hybrids of it|I salici piangenti dei giardini sono di solito suoi ibridi|salix fragilis
salix caprea|Goat willow|Salicone|3-10|N|0|Broad and oval, wrinkled, grey felt below|Larga e ovale, rugosa, con feltro grigio sotto|Grey, with diamond-shaped cracks|Grigia, con fessure a rombo|Soft silver catkins in early spring, then cottony seeds|Amenti argentati a inizio primavera, poi semi cotonosi|Most other willows have narrower leaves|Quasi tutti gli altri salici hanno foglie più strette|salix alba
platanus hispanica|London plane|Platano comune|20-35|P|0|3–5 lobes; the stalk covers the bud|3–5 lobi; il picciolo copre la gemma|Flakes off in cream, green and grey patches|Si stacca a chiazze crema, verdi e grigie|Bristly balls, usually two per stalk|Palline ispide, di solito due per peduncolo|Maple leaves grow in opposite pairs, plane leaves one by one|Le foglie degli aceri sono a coppie opposte, quelle dei platani singole|platanus orientalis
platanus occidentalis|American sycamore|Platano americano|25-40|P|0|Very broad, with shallow lobes|Molto larga, con lobi poco profondi|Flakes off, leaving the upper trunk white|Si sfoglia e lascia bianca la parte alta del tronco|Bristly balls, usually one per stalk|Palline ispide, di solito una per peduncolo|Rare in Europe, where the similar London plane is common|Raro in Europa, dove è comune il simile platano comune|platanus hispanica
platanus orientalis|Oriental plane|Platano orientale|20-30|P|0|5–7 deep narrow lobes|5–7 lobi stretti e profondi|Flakes off in brown and pale patches|Si stacca a chiazze brune e chiare|Bristly balls, 3–6 per stalk|Palline ispide, 3–6 per peduncolo|London plane has shallower lobes and fewer balls|Il platano comune ha lobi meno profondi e meno palline|platanus hispanica
liriodendron tulipifera|Tulip tree|Albero dei tulipani|25-40|P|0|Four lobes, the tip looks cut off|Quattro lobi, la punta sembra tagliata|Grey-brown, with regular ridges|Grigio-bruna, a creste regolari|Upright cones of winged seeds|Coni eretti di semi alati|Yellow-green flowers like tulips in early summer|A inizio estate ha fiori giallo-verdi simili a tulipani|
liquidambar styraciflua|Sweetgum|Storace americano|15-30|P|0|Star with 5–7 points, scented when crushed|A stella con 5–7 punte, profumata se strofinata|Grey-brown and furrowed, twigs often with corky wings|Grigio-bruna e solcata, rametti spesso con ali sugherose|Hanging spiky woody balls|Palline legnose e spinose, pendenti|Maple leaves grow in opposite pairs, these one by one|Le foglie degli aceri sono a coppie opposte, queste singole|acer palmatum
aesculus hippocastanum|Horse chestnut|Ippocastano|15-30|P|1|Hand-shaped, with 5–7 leaflets|A mano, con 5–7 foglioline|Grey-brown, flaking in plates|Grigio-bruna, a placche che si staccano|Shiny brown seeds in a green husk with few spines|Semi bruni lucidi in un guscio verde con poche spine|The seeds look like chestnuts but are poisonous|I semi sembrano castagne ma sono velenosi|aesculus carnea
juglans regia|Walnut|Noce|15-25|A|0|Made of 5–9 leaflets with smooth edges, scented|Composta da 5–9 foglioline con bordo liscio, profumata|Smooth and silver-grey, cracked when old|Liscia e grigio argento, fessurata da vecchia|Walnuts in a green husk|Noci in un mallo verde|Ash has toothed leaflets and winged seeds|Il frassino ha foglioline dentate e semi alati|juglans nigra
robinia pseudoacacia|Black locust|Robinia|15-25|I|1|Made of 9–19 oval leaflets, thorns at the base|Composta da 9–19 foglioline ovali, spine alla base|Thick, with deep criss-cross furrows|Spessa, con solchi profondi incrociati|Flat brown pods|Baccelli piatti e bruni|Bark, leaves and seeds are poisonous|Corteccia, foglie e semi sono velenosi|styphnolobium japonicum
ailanthus altissima|Tree of heaven|Ailanto|15-25|I|1|Very long, 40–90 cm, many leaflets, smells unpleasant|Molto lunga, 40–90 cm, molte foglioline, odore sgradevole|Smooth and grey, with pale streaks|Liscia e grigia, con striature chiare|Large bunches of twisted winged seeds|Grandi mazzi di semi con ali ritorte|The sap can irritate the skin|La linfa può irritare la pelle|rhus typhina
prunus avium|Wild cherry|Ciliegio selvatico|15-25|N|0|Oval and toothed, two red glands on the stalk|Ovale e dentata, due ghiandole rosse sul picciolo|Red-brown and shiny, with horizontal bands|Bruno-rossa e lucida, con bande orizzontali|Small dark red cherries|Piccole ciliegie rosso scuro|Bird cherry has flowers and fruits in long clusters|Il pado ha fiori e frutti in lunghi grappoli|prunus padus
prunus padus|Bird cherry|Pado|6-15|N|1|Oval, finely toothed, matt green|Ovale, finemente dentata, verde opaco|Dark grey and smooth, smells bitter|Grigio scuro e liscia, odore amaro|Small black cherries in long clusters|Piccole ciliegie nere in lunghi grappoli|Wild cherry has fruits in small bunches|Il ciliegio selvatico ha frutti in piccoli mazzi|prunus serotina
sorbus aucuparia|Rowan|Sorbo degli uccellatori|5-15|N|1|Made of 9–17 toothed leaflets|Composta da 9–17 foglioline dentate|Smooth, shiny grey|Liscia, grigio lucido|Clusters of orange-red berries, not to be eaten raw|Grappoli di bacche rosso-arancio, da non mangiare crude|Ash has winged seeds instead of berries|Il frassino ha semi alati invece di bacche|sorbus domestica
sorbus aria|Whitebeam|Sorbo montano|5-15|N|0|Oval, thick white felt below|Ovale, con feltro bianco sotto|Smooth and grey|Liscia e grigia|Clusters of red berries|Grappoli di bacche rosse|From afar the crown looks silvery in the wind|Da lontano la chioma sembra argentata quando c'è vento|sorbus intermedia
ilex aquifolium|Holly|Agrifoglio|3-10|N|1|Evergreen, thick and shiny, with spines|Sempreverde, spessa e lucida, con spine|Smooth and grey|Liscia e grigia|Red berries in winter, poisonous|Bacche rosse in inverno, velenose|High up on old plants the leaves can have no spines|In alto, sulle piante vecchie, le foglie possono essere senza spine|quercus ilex
celtis australis|Nettle tree|Bagolaro|15-25|S|0|Rough, with a long point and an uneven base|Ruvida, con punta lunga e base asimmetrica|Smooth and grey, like an elephant's leg|Liscia e grigia, come la zampa di un elefante|Small dark berries on long stalks|Piccole bacche scure su lunghi peduncoli|Elms have winged fruits instead of berries|Gli olmi hanno frutti alati invece di bacche|ulmus glabra
trachycarpus fortunei|Windmill palm|Palma di Fortune|4-12|I|0|Large fans on long stalks|Grandi ventagli su lunghi piccioli|Trunk wrapped in brown fibres|Tronco avvolto da fibre brune|Bunches of small blue-black fruits|Grappoli di piccoli frutti nero-bluastri|Known as the Ticino palm, but it comes from Asia|Detta palma ticinese, ma viene dall'Asia|chamaerops humilis
paulownia tomentosa|Empress tree|Paulonia|10-20|I|0|Very large, heart-shaped and downy|Molto grande, a cuore e vellutata|Grey-brown, slightly cracked|Grigio-bruna, poco fessurata|Woody capsules full of tiny winged seeds|Capsule legnose piene di minuscoli semi alati|Catalpa has long thin pods|La catalpa ha baccelli lunghi e sottili|catalpa bignonioides
magnolia grandiflora|Southern magnolia|Magnolia sempreverde|8-20|P|0|Evergreen, large, thick and shiny, often rusty below|Sempreverde, grande, spessa e lucida, spesso color ruggine sotto|Smooth and grey|Liscia e grigia|Cone-like fruits with red seeds|Frutti simili a pigne con semi rossi|Most other garden magnolias are bare in winter|Quasi tutte le altre magnolie da giardino sono spoglie in inverno|prunus laurocerasus
laburnum anagyroides|Golden chain|Maggiociondolo|4-7|S|2|Made of three leaflets|Composta da tre foglioline|Smooth and greenish|Liscia e verdastra|Flat, silky pods|Baccelli piatti e setosi|Every part is very poisonous, above all the seeds|Ogni parte è molto velenosa, soprattutto i semi|laburnum alpinum
cercis siliquastrum|Judas tree|Albero di Giuda|5-10|P|0|Round to heart-shaped, with a smooth edge|Da tonda a forma di cuore, con bordo liscio|Dark, cracked with age|Scura, fessurata con l'età|Flat reddish-brown pods|Baccelli piatti bruno-rossastri|Pink flowers grow straight from the branches and trunk|I fiori rosa nascono direttamente dai rami e dal tronco|cercidiphyllum japonicum
# The first 60 above are the most common ones. The quiz can be limited to them.
pinus mugo|Mountain pine|Pino mugo|1-6|N|0|Dark needles in pairs, 3–7 cm|Aghi scuri a coppie, 3–7 cm|Grey-brown, in small scales|Grigio-bruna, a piccole scaglie|Small shiny cones, 2–5 cm|Piccole pigne lucide di 2–5 cm|Mostly a low shrub near the tree line|Di solito è un arbusto basso vicino al limite del bosco|pinus sylvestris
pinus strobus|Weymouth pine|Pino strobo|20-40|P|0|Thin soft needles in bundles of five, 5–12 cm|Aghi sottili e morbidi a mazzetti di cinque, 5–12 cm|Smooth when young, later dark and furrowed|Liscia da giovane, poi scura e solcata|Long slender cones, 8–20 cm|Pigne lunghe e sottili, 8–20 cm|Swiss stone pine has round closed cones|Il pino cembro ha pigne tonde e chiuse|pinus wallichiana
pinus wallichiana|Himalayan pine|Pino dell'Himalaya|15-35|P|0|Drooping needles in bundles of five, 12–20 cm|Aghi pendenti a mazzetti di cinque, 12–20 cm|Grey, cracked into small plates|Grigia, fessurata a piccole placche|Very long hanging cones, 15–30 cm|Pigne pendenti molto lunghe, 15–30 cm|Weymouth pine has shorter needles and cones|Il pino strobo ha aghi e pigne più corti|pinus strobus
pinus pinea|Stone pine|Pino domestico|12-25|P|0|Needles in pairs, 10–20 cm|Aghi a coppie, 10–20 cm|Red-brown, in large long plates|Bruno-rossa, a grandi placche allungate|Big round cones with edible pine nuts|Grandi pigne tonde con i pinoli|Easy to spot by its umbrella-shaped crown|Si riconosce dalla chioma a ombrello|pinus halepensis
pinus halepensis|Aleppo pine|Pino d'Aleppo|10-20|P|0|Thin light green needles in pairs, 6–12 cm|Aghi sottili verde chiaro a coppie, 6–12 cm|Silver-grey, later reddish and cracked|Grigio argento, poi rossastra e fessurata|Cones on short curved stalks|Pigne su corti peduncoli ricurvi|Stone pine has thicker needles and round cones|Il pino domestico ha aghi più robusti e pigne tonde|pinus pinea
abies nordmanniana|Nordmann fir|Abete del Caucaso|25-50|P|0|Dense, soft, shiny needles that point forward|Aghi fitti, morbidi e lucidi, rivolti in avanti|Smooth and grey, cracked with age|Liscia e grigia, fessurata con l'età|Large upright cones, 12–18 cm|Grandi pigne erette di 12–18 cm|The usual Christmas tree that keeps its needles|È l'albero di Natale che non perde gli aghi|abies alba
abies grandis|Grand fir|Abete di Vancouver|30-60|P|0|Long flat needles in two very flat rows, smell of orange|Aghi lunghi e piatti in due file molto piane, profumo d'arancia|Smooth and grey-brown with resin blisters|Liscia e grigio-bruna, con bolle di resina|Upright cones, 5–10 cm|Pigne erette di 5–10 cm|Silver fir has shorter needles without the orange scent|L'abete bianco ha aghi più corti e senza profumo d'arancia|abies alba
abies concolor|White fir|Abete del Colorado|20-40|P|0|Long blue-grey needles, the same colour on both sides|Aghi lunghi grigio-azzurri, dello stesso colore sui due lati|Grey, smooth, later thick and cracked|Grigia e liscia, poi spessa e fessurata|Upright cones, 7–12 cm|Pigne erette di 7–12 cm|Blue spruce has sharp needles|L'abete blu ha aghi pungenti|picea pungens
abies koreana|Korean fir|Abete coreano|5-12|P|0|Short needles, bright white below|Aghi corti, bianchissimi sotto|Smooth and grey|Liscia e grigia|Violet-blue upright cones, even on small trees|Pigne erette blu-viola, anche su piante piccole|Its many violet cones give it away|Si riconosce dalle numerose pigne viola|abies alba
picea pungens|Blue spruce|Abete blu|15-30|P|0|Stiff, very sharp blue-grey needles all around the twig|Aghi rigidi e molto pungenti, grigio-azzurri, intorno al rametto|Grey-brown and scaly|Grigio-bruna, a scaglie|Hanging pale brown cones, 6–10 cm|Pigne pendenti bruno chiaro, 6–10 cm|White fir has soft flat needles|L'abete del Colorado ha aghi morbidi e piatti|abies concolor
picea omorika|Serbian spruce|Abete di Serbia|15-30|P|0|Flat needles with two white stripes below|Aghi piatti con due strisce bianche sotto|Brown, in thin scales|Bruna, a scaglie sottili|Small violet-brown cones, 3–6 cm|Piccole pigne bruno-viola, 3–6 cm|Very narrow crown, like a column|Chioma molto stretta, a colonna|picea abies
larix kaempferi|Japanese larch|Larice giapponese|20-35|P|0|Blue-green soft needles in tufts, fall in autumn|Aghi morbidi verde-azzurri a ciuffi, cadono in autunno|Red-brown and scaly|Bruno-rossa, a scaglie|Cones with scales that curl outwards like a rose|Pigne con squame arricciate all'infuori, come una rosa|European larch has straight cone scales|Il larice comune ha squame dritte|larix decidua
tsuga canadensis|Eastern hemlock|Tsuga del Canada|15-30|P|0|Very short flat needles in two rows|Aghi piatti cortissimi in due file|Brown and furrowed|Bruna e solcata|Tiny hanging cones, 1–2 cm|Minuscole pigne pendenti, 1–2 cm|The top of the tree droops|La cima dell'albero è piegata verso il basso|picea abies
cedrus libani|Cedar of Lebanon|Cedro del Libano|20-40|P|0|Short dark green needles in tufts|Aghi corti verde scuro a ciuffi|Dark grey, finely cracked|Grigio scuro, finemente fessurata|Upright barrel-shaped cones, 8–12 cm|Pigne erette a botticella, 8–12 cm|Old trees have wide, flat layers of branches|Le piante vecchie hanno rami larghi a piani orizzontali|cedrus atlantica
sequoia sempervirens|Coast redwood|Sequoia sempreverde|30-50|P|0|Flat needles in two rows, white stripes below|Aghi piatti in due file, strisce bianche sotto|Red-brown, thick and fibrous|Bruno-rossa, spessa e fibrosa|Small round woody cones, 2–3 cm|Piccole pigne legnose tonde, 2–3 cm|Giant sequoia has pointed scales instead of flat needles|La sequoia gigante ha squame appuntite invece di aghi piatti|sequoiadendron giganteum
metasequoia glyptostroboides|Dawn redwood|Metasequoia|20-35|P|0|Soft flat needles in opposite pairs, rust red in autumn, then they fall|Aghi morbidi e piatti a coppie opposte, rossicci in autunno, poi cadono|Red-brown and stringy, deep hollows under the branches|Bruno-rossa e sfibrata, con incavi sotto i rami|Small round cones on long stalks|Piccole pigne tonde su lunghi peduncoli|Swamp cypress has needles that alternate|Il cipresso calvo ha aghi alternati|taxodium distichum
taxodium distichum|Swamp cypress|Cipresso calvo|20-35|P|0|Soft pale green needles that alternate, rust red in autumn, then they fall|Aghi morbidi verde chiaro alternati, rossicci in autunno, poi cadono|Red-brown and fibrous|Bruno-rossa e fibrosa|Round cones, 2–3 cm|Pigne tonde di 2–3 cm|Near water it grows knees of wood out of the ground|Vicino all'acqua forma «ginocchia» di legno che escono dal suolo|metasequoia glyptostroboides
cryptomeria japonica|Japanese cedar|Criptomeria|20-35|P|0|Curved awl-shaped needles in spirals|Aghi a lesina ricurvi, disposti a spirale|Red-brown, peels in long strips|Bruno-rossa, si stacca in lunghe strisce|Round spiny cones, 2–3 cm|Pigne tonde e spinose, 2–3 cm|Giant sequoia has shorter needles that hug the twig|La sequoia gigante ha squame più corte e aderenti|sequoiadendron giganteum
cunninghamia lanceolata|China fir|Cunninghamia|12-25|P|0|Long, wide, sharp needles, 3–7 cm|Aghi lunghi, larghi e pungenti, 3–7 cm|Brown, peels in strips|Bruna, si stacca in strisce|Round cones with pointed scales, 3–4 cm|Pigne tonde con squame appuntite, 3–4 cm|Dead brown twigs often stay in the crown|I rami secchi e bruni restano spesso nella chioma|araucaria araucana
cupressus sempervirens|Italian cypress|Cipresso comune|15-30|P|0|Tiny dark green scales that hug the twig|Minuscole squame verde scuro aderenti al rametto|Grey-brown, with long shallow furrows|Grigio-bruna, con lunghi solchi poco profondi|Round woody cones, 2–4 cm|Pigne legnose tonde, 2–4 cm|Often a tall narrow column|Spesso è una colonna alta e stretta|cupressus arizonica
cupressus arizonica|Arizona cypress|Cipresso dell'Arizona|10-20|P|0|Blue-grey scales with a strong scent|Squame grigio-azzurre molto profumate|Reddish, smooth, peels in flakes|Rossastra e liscia, si sfoglia|Round woody cones, 2–3 cm|Pigne legnose tonde, 2–3 cm|Italian cypress is dark green|Il cipresso comune è verde scuro|cupressus sempervirens
chamaecyparis lawsoniana|Lawson cypress|Cipresso di Lawson|15-30|P|1|Flat sprays of tiny scales, smell of parsley|Rametti piatti di piccole squame, odore di prezzemolo|Red-brown and fibrous|Bruno-rossa e fibrosa|Round cones the size of a pea|Pigne tonde grandi come un pisello|The top shoot droops; thujas have an upright one|La cima è pendente; nelle tuie è dritta|thuja plicata
cupressus leylandii|Leyland cypress|Cipresso di Leyland|15-30|P|0|Flat to rounded sprays of green scales|Rametti di squame verdi, un po' appiattiti|Red-brown, shallow furrows|Bruno-rossa, poco solcata|Round cones, 1.5–2 cm, rarely formed|Pigne tonde di 1,5–2 cm, rare|Very common as a fast-growing hedge|Molto comune come siepe a crescita rapida|chamaecyparis lawsoniana
thuja plicata|Western red cedar|Tuia gigante|20-40|P|1|Flat glossy sprays of scales, smell of fruit|Rametti piatti e lucidi di squame, profumo fruttato|Red-brown, peels in strips|Bruno-rossa, si stacca in strisce|Small oval upright cones, 1–2 cm|Piccole pigne ovali erette, 1–2 cm|Eastern white cedar is duller and smaller|La tuia occidentale è più opaca e più piccola|thuja occidentalis
thuja occidentalis|Eastern white cedar|Tuia occidentale|5-20|P|1|Flat dull green sprays with a small gland on each scale|Rametti piatti verde opaco, con una ghiandola su ogni squama|Red-brown and fibrous|Bruno-rossa e fibrosa|Small oval cones, about 1 cm|Piccole pigne ovali di circa 1 cm|The classic thuja hedge|È la classica siepe di tuia|thuja plicata
platycladus orientalis|Oriental thuja|Tuia orientale|5-15|P|1|Flat sprays held upright, green on both sides|Rametti piatti tenuti in verticale, verdi sui due lati|Red-brown, peels in thin strips|Bruno-rossa, si stacca in strisce sottili|Blue-green cones with small hooks|Pigne verde-azzurre con piccoli uncini|Its sprays stand like the pages of a book|I rametti stanno dritti come le pagine di un libro|thuja occidentalis
calocedrus decurrens|Incense cedar|Libocedro|20-35|P|0|Flat sprays of long green scales|Rametti piatti di squame verdi allungate|Red-brown, thick and furrowed|Bruno-rossa, spessa e solcata|Narrow cones that open like a beak|Pigne strette che si aprono come un becco|Usually a dense, narrow column|Di solito è una colonna fitta e stretta|thuja plicata
juniperus communis|Common juniper|Ginepro comune|1-8|N|0|Sharp needles in threes, one white stripe above|Aghi pungenti a gruppi di tre, una striscia bianca sopra|Red-brown, peels in strips|Bruno-rossa, si stacca in strisce|Blue-black berries, used as a spice|Bacche nero-bluastre, usate come spezia|Can be a flat shrub or a narrow column|Può essere un arbusto basso o una colonna stretta|taxus baccata
araucaria araucana|Monkey puzzle|Araucaria del Cile|15-30|P|0|Hard, triangular, sharp leaves like scales|Foglie dure, triangolari e pungenti, come squame|Grey, wrinkled like an elephant's skin|Grigia e rugosa, come pelle d'elefante|Round cones as big as a head|Pigne tonde grandi come una testa|Nothing else here looks like it|Qui nient'altro le somiglia|cunninghamia lanceolata
sciadopitys verticillata|Umbrella pine|Pino a ombrello giapponese|5-15|P|0|Long thick needles in whorls, like umbrella ribs|Aghi lunghi e spessi a raggiera, come stecche d'ombrello|Red-brown, peels in strips|Bruno-rossa, si stacca in strisce|Oval cones, 6–10 cm|Pigne ovali di 6–10 cm|Slow-growing garden tree|Albero da giardino a crescita lenta|
acer monspessulanum|Montpellier maple|Acero minore|4-10|P|0|Small, leathery, three rounded lobes|Piccola, coriacea, tre lobi arrotondati|Grey-brown, finely cracked|Grigio-bruna, finemente fessurata|Winged seeds almost parallel, often red|Semi alati quasi paralleli, spesso rossi|Field maple has five lobes|L'acero campestre ha cinque lobi|acer campestre
acer tataricum|Tatarian maple|Acero tatarico|4-9|P|0|Oval and toothed, often without lobes|Ovale e dentata, spesso senza lobi|Smooth and brown with pale stripes|Liscia e bruna con strisce chiare|Red winged seeds, almost parallel|Semi alati rossi, quasi paralleli|Bright red in autumn|Rosso vivo in autunno|acer campestre
acer saccharinum|Silver maple|Acero argentato|20-30|P|0|Five deep, sharply toothed lobes, silver below|Cinque lobi profondi e molto dentati, argentata sotto|Grey, peels in long strips when old|Grigia, da vecchia si sfoglia in lunghe strisce|Large winged seeds in late spring|Grandi semi alati a fine primavera|Red maple has shallower lobes|L'acero rosso ha lobi meno profondi|acer rubrum
acer rubrum|Red maple|Acero rosso|15-25|P|0|3–5 toothed lobes, whitish below, bright red in autumn|3–5 lobi dentati, biancastra sotto, rosso vivo in autunno|Smooth and grey, later scaly|Liscia e grigia, poi a scaglie|Small red winged seeds in spring|Piccoli semi alati rossi in primavera|Its red flowers open before the leaves|I fiori rossi si aprono prima delle foglie|acer saccharinum
acer saccharum|Sugar maple|Acero da zucchero|20-30|P|0|Five lobes with few long teeth, orange in autumn|Cinque lobi con pochi denti lunghi, arancione in autunno|Grey-brown, in long ridges|Grigio-bruna, a lunghe creste|Winged seeds in a U shape|Semi alati a forma di U|Norway maple has milky sap in the leaf stalk|L'acero riccio ha lattice bianco nel picciolo|acer platanoides
acer griseum|Paperbark maple|Acero dalla corteccia di carta|5-10|P|0|Made of three leaflets, red in autumn|Composta da tre foglioline, rossa in autunno|Cinnamon red, peels in thin curls|Rosso cannella, si arriccia in fogli sottili|Large winged seeds|Grandi semi alati|The bark is enough to know it|Basta la corteccia per riconoscerlo|
alnus alnobetula|Green alder|Ontano verde|1-4|N|0|Oval, finely toothed, slightly sticky|Ovale, finemente dentata, un po' appiccicosa|Smooth and grey-brown|Liscia e grigio-bruna|Small woody cones on stalks|Piccoli coni legnosi con peduncolo|A shrub of damp mountain slopes|È un arbusto dei pendii umidi di montagna|alnus incana
alnus cordata|Italian alder|Ontano napoletano|15-25|P|0|Heart-shaped, shiny, finely toothed|A cuore, lucida, finemente dentata|Grey-brown, slightly cracked|Grigio-bruna, poco fessurata|Large woody cones, 2–3 cm|Grandi coni legnosi, 2–3 cm|Black alder has a notched leaf tip|L'ontano nero ha la punta della foglia incavata|alnus glutinosa
betula pubescens|Downy birch|Betulla pubescente|10-20|N|0|Rounded triangle, single teeth, downy when young|Triangolo arrotondato, denti semplici, pelosa da giovane|Greyish white, without black cracks at the base|Bianco-grigia, senza fessure nere alla base|Small hanging catkins that fall apart|Piccoli amenti pendenti che si sfaldano|Silver birch has bald, warty, hanging twigs|La betulla bianca ha rametti pendenti senza peli|betula pendula
betula utilis|Himalayan birch|Betulla dell'Himalaya|10-20|P|0|Oval, toothed, with strong veins|Ovale, dentata, con nervature marcate|Pure white, peels in papery sheets|Bianchissima, si sfoglia in fogli sottili|Hanging catkins|Amenti pendenti|Whiter than silver birch and without black cracks|È più bianca della betulla bianca e senza fessure nere|betula pendula
betula nigra|River birch|Betulla nera|12-25|P|0|Diamond-shaped, double-toothed|Romboidale, doppiamente dentata|Salmon to brown, peels in shaggy curls|Da salmone a bruna, si sfoglia in riccioli|Upright catkins that ripen in spring|Amenti eretti che maturano in primavera|The shaggy pinkish bark is typical|È tipica la corteccia rosata e arruffata|betula pendula
quercus cerris|Turkey oak|Cerro|20-35|S|0|Long, rough, with narrow pointed lobes|Lunga, ruvida, con lobi stretti e appuntiti|Dark, deep furrows, orange at the bottom|Scura, con solchi profondi e arancioni sul fondo|Acorns in a shaggy cup|Ghiande in una cupola con lunghi ricci|The shaggy cup is unmistakable|La cupola riccia è inconfondibile|quercus robur
quercus ilex|Holm oak|Leccio|10-25|P|0|Evergreen, leathery, felt-white below, sometimes spiny|Sempreverde, coriacea, bianca e feltrosa sotto, a volte spinosa|Dark, in small square plates|Scura, a piccole placche quadrate|Pointed acorns, half in a grey cup|Ghiande appuntite, per metà in una cupola grigia|Holly has shiny leaves without felt|L'agrifoglio ha foglie lucide senza feltro|quercus suber
quercus suber|Cork oak|Quercia da sughero|10-20|P|0|Evergreen, small, grey below, few teeth|Sempreverde, piccola, grigia sotto, pochi denti|Very thick, light and corky|Molto spessa, leggera e sugherosa|Acorns, half in a scaly cup|Ghiande, per metà in una cupola a scaglie|Harvested trunks are smooth and red|I tronchi appena decorticati sono lisci e rossi|quercus ilex
quercus palustris|Pin oak|Quercia di palude|18-28|P|0|Very deep lobes ending in bristles, red in autumn|Lobi molto profondi che finiscono in setole, rossa in autunno|Smooth and grey-brown for long|Liscia e grigio-bruna a lungo|Small round acorns in a flat cup|Piccole ghiande tonde in una cupola piatta|The lower branches hang down|I rami bassi pendono verso terra|quercus rubra
quercus frainetto|Hungarian oak|Farnetto|20-30|P|0|Very large, many deep rounded lobes|Molto grande, con molti lobi arrotondati e profondi|Grey, finely cracked|Grigia, finemente fessurata|Acorns in a cup with loose scales|Ghiande in una cupola a scaglie larghe|Pedunculate oak has smaller leaves with few lobes|La farnia ha foglie più piccole con pochi lobi|quercus robur
corylus colurna|Turkish hazel|Nocciolo di Costantinopoli|12-22|P|0|Heart-shaped, double-toothed|A cuore, doppiamente dentata|Pale brown, corky and flaking|Bruno chiaro, sugherosa, a scaglie|Clusters of nuts in fringed sticky husks|Gruppi di nocciole in involucri frangiati e appiccicosi|A real tree with one trunk, unlike common hazel|È un vero albero con un solo tronco, a differenza del nocciolo|corylus avellana
fraxinus angustifolia|Narrow-leaved ash|Frassino ossifillo|15-25|P|0|Made of 7–13 narrow leaflets|Composta da 7–13 foglioline strette|Dark grey, deeply cracked|Grigio scuro, molto fessurata|Bunches of seeds with a single wing|Mazzi di semi con una sola ala|European ash has black buds, this one brown|Il frassino maggiore ha gemme nere, questo brune|fraxinus excelsior
tilia tomentosa|Silver lime|Tiglio argentato|20-30|P|0|Heart-shaped, white felt below|A cuore, con feltro bianco sotto|Grey, finely furrowed|Grigia, a solchi fini|Small oval nuts hanging from a pale wing|Piccole noci ovali appese a un'ala chiara|The leaves flash white in the wind|Con il vento le foglie sembrano bianche|tilia platyphyllos
tilia europaea|Common lime|Tiglio comune|20-35|N|0|Heart-shaped, 6–10 cm, small pale tufts below|A cuore, 6–10 cm, piccoli ciuffi chiari sotto|Grey, finely furrowed, often with burrs|Grigia, a solchi fini, spesso con escrescenze|Small round nuts hanging from a pale wing|Piccole noci tonde appese a un'ala chiara|A natural hybrid of the two native limes|È un ibrido naturale dei due tigli autoctoni|tilia cordata
ulmus minor|Field elm|Olmo campestre|10-30|N|0|Smooth above, toothed, uneven at the base|Liscia sopra, dentata, asimmetrica alla base|Grey-brown, deeply cracked; twigs often corky|Grigio-bruna, molto fessurata; rametti spesso sugherosi|Round wing with the seed near the top|Ala tonda con il seme vicino alla punta|Wych elm has large rough leaves|L'olmo montano ha foglie grandi e ruvide|ulmus glabra
ulmus laevis|European white elm|Olmo ciliato|15-30|N|0|Very uneven base, hooked teeth, soft below|Base molto asimmetrica, denti a uncino, morbida sotto|Grey-brown, in broad thin flakes|Grigio-bruna, a scaglie larghe e sottili|Fringed round wings on long stalks|Ali tonde e frangiate su lunghi peduncoli|Other elms have fruits almost without stalks|Gli altri olmi hanno frutti quasi senza peduncolo|ulmus glabra
zelkova serrata|Japanese zelkova|Zelkova del Giappone|15-25|P|0|Oval with large even teeth, orange-red in autumn|Ovale con grandi denti regolari, rosso-arancio in autunno|Smooth and grey, flakes with age|Liscia e grigia, si sfoglia con l'età|Tiny green nuts without wings|Minuscole noci verdi senza ali|Elms have uneven leaf bases and winged seeds|Gli olmi hanno foglie asimmetriche e semi alati|ulmus minor
populus canadensis|Hybrid black poplar|Pioppo ibrido|20-35|P|0|Triangular, shiny, with a flat stalk|Triangolare, lucida, con picciolo piatto|Grey, with straight deep furrows|Grigia, con solchi dritti e profondi|Hanging catkins with cottony seeds|Amenti pendenti con semi cotonosi|Planted in straight rows for its wood|Piantato in filari per il legno|populus nigra
salix babylonica|Weeping willow|Salice piangente|8-18|P|0|Narrow and pointed, 8–15 cm|Stretta e appuntita, 8–15 cm|Grey-brown, furrowed|Grigio-bruna, solcata|Small catkins in spring|Piccoli amenti in primavera|Its long twigs hang down to the ground|I lunghi rami pendono fino a terra|salix alba
salix purpurea|Purple willow|Salice rosso|2-5|N|0|Narrow, blue-green, widest near the tip, often in pairs|Stretta, verde-azzurra, più larga verso la punta, spesso a coppie|Smooth and grey; young twigs reddish|Liscia e grigia; rametti giovani rossastri|Slender silky catkins|Amenti sottili e setosi|Osier has much longer leaves|Il salice da vimini ha foglie molto più lunghe|salix viminalis
salix viminalis|Osier|Salice da vimini|3-8|N|0|Very long and narrow, silver and silky below|Lunghissima e stretta, argentata e setosa sotto|Grey-green, shallow furrows|Grigio-verde, poco solcata|Silky catkins before the leaves|Amenti setosi prima delle foglie|Its long rods are used for baskets|I suoi lunghi rami servono per fare cesti|salix alba
salix fragilis|Crack willow|Salice fragile|8-20|N|0|Long, pointed, shiny, coarse teeth|Lunga, appuntita, lucida, con denti grossi|Grey, deeply furrowed|Grigia, con solchi profondi|Catkins with cottony seeds|Amenti con semi cotonosi|Its twigs snap off cleanly with a crack|I rametti si spezzano di netto con uno schiocco|salix alba
salix eleagnos|Hoary willow|Salice ripaiolo|2-8|N|0|Very narrow like rosemary, white felt below|Strettissima come il rosmarino, con feltro bianco sotto|Grey-brown, cracked|Grigio-bruna, fessurata|Slender catkins|Amenti sottili|Typical of gravel banks along rivers|Tipico dei greti dei fiumi|salix viminalis
morus alba|White mulberry|Gelso bianco|8-15|P|0|Shiny, very varied, with or without lobes|Lucida, molto variabile, con o senza lobi|Grey-brown and furrowed|Grigio-bruna e solcata|Berries like blackberries, white to violet, sweet|More bianche o viola, dolci|Once planted in Ticino to feed silkworms|In Ticino si piantava per nutrire i bachi da seta|morus nigra
morus nigra|Black mulberry|Gelso nero|6-12|P|0|Rough, dark, heart-shaped, seldom lobed|Ruvida, scura, a cuore, raramente lobata|Orange-brown and rough|Bruno-arancio e ruvida|Large dark red to black berries, juicy|Grandi more da rosso scuro a nere, succose|White mulberry has shiny smooth leaves|Il gelso bianco ha foglie lucide e lisce|morus alba
ficus carica|Fig|Fico|3-8|A|1|Large, rough, with 3–5 deep lobes|Grande, ruvida, con 3–5 lobi profondi|Smooth and grey|Liscia e grigia|Edible figs, green to violet|Fichi commestibili, da verdi a viola|The white sap irritates the skin in the sun|Il lattice bianco irrita la pelle al sole|broussonetia papyrifera
broussonetia papyrifera|Paper mulberry|Gelso da carta|6-15|I|0|Rough above, felt below, with or without lobes|Ruvida sopra, feltrosa sotto, con o senza lobi|Smooth and grey with pale stripes|Liscia e grigia con strisce chiare|Orange-red balls|Palline rosso-arancio|Mulberries have berries like blackberries|I gelsi hanno frutti simili a more|morus alba
maclura pomifera|Osage orange|Maclura|8-15|P|1|Shiny, oval, with a long point; thorny twigs|Lucida, ovale, con punta lunga; rametti spinosi|Orange-brown, deeply furrowed|Bruno-arancio, con solchi profondi|Large green wrinkled balls, not edible|Grandi palle verdi rugose, non commestibili|The fruit looks like a green brain|Il frutto sembra un cervello verde|
juglans nigra|Black walnut|Noce nero|20-35|P|0|Made of 11–23 toothed leaflets|Composta da 11–23 foglioline dentate|Nearly black, deeply furrowed|Quasi nera, con solchi profondi|Round nuts in a green husk that stains|Noci tonde in un mallo verde che macchia|Common walnut has 5–9 smooth-edged leaflets|Il noce comune ha 5–9 foglioline a bordo liscio|juglans regia
pterocarya fraxinifolia|Caucasian wingnut|Noce del Caucaso|15-25|P|0|Very long, made of 11–25 toothed leaflets|Lunghissima, composta da 11–25 foglioline dentate|Grey, deeply furrowed|Grigia, con solchi profondi|Long hanging chains of winged nuts|Lunghe catene pendenti di noci alate|Often has several trunks near water|Spesso ha più tronchi, vicino all'acqua|juglans nigra
carya ovata|Shagbark hickory|Noce hickory|15-30|P|0|Made of five large leaflets|Composta da cinque grandi foglioline|Grey, peels in long loose plates|Grigia, si stacca in lunghe placche|Round nuts in a thick four-part husk|Noci tonde in un guscio spesso in quattro parti|The shaggy trunk is typical|È tipico il tronco arruffato|juglans regia
malus sylvestris|Crab apple|Melo selvatico|4-10|N|0|Oval, finely toothed, bald when mature|Ovale, finemente dentata, senza peli da adulta|Grey-brown, flaking|Grigio-bruna, a scaglie|Small hard sour apples, 2–3 cm|Piccole mele dure e aspre, 2–3 cm|Twigs often end in a thorn|I rametti spesso finiscono con una spina|malus domestica
malus domestica|Apple|Melo|3-10|A|0|Oval, toothed, downy below|Ovale, dentata, pelosa sotto|Grey-brown, flaking|Grigio-bruna, a scaglie|Apples|Mele|Pear has glossy leaves and dark checked bark|Il pero ha foglie lucide e corteccia scura a quadretti|pyrus communis
pyrus communis|Pear|Pero|6-18|A|0|Oval, glossy, long-stalked|Ovale, lucida, con picciolo lungo|Dark, cracked into small squares|Scura, fessurata a piccoli quadrati|Pears|Pere|White flowers with dark red stamens|Fiori bianchi con stami rosso scuro|malus domestica
pyrus calleryana|Callery pear|Pero da fiore|8-15|P|0|Glossy, oval, wavy, red late in autumn|Lucida, ovale, ondulata, rossa ad autunno inoltrato|Grey-brown, finely cracked|Grigio-bruna, finemente fessurata|Tiny brown pears the size of a pea|Minuscole pere brune grandi come un pisello|Common street tree, white in early spring|Albero da viale comune, bianco a inizio primavera|pyrus communis
cydonia oblonga|Quince|Cotogno|3-6|A|0|Oval, smooth edge, grey felt below|Ovale, bordo liscio, feltro grigio sotto|Grey-brown, flakes off in patches|Grigio-bruna, si stacca a chiazze|Large yellow scented fruits with down|Grandi frutti gialli, profumati e lanuginosi|Large single pink-white flowers in May|Grandi fiori singoli bianco-rosa in maggio|mespilus germanica
mespilus germanica|Medlar|Nespolo comune|2-6|A|0|Long, dull, downy, 8–15 cm|Lunga, opaca, pelosa, 8–15 cm|Grey-brown, flaking|Grigio-bruna, a scaglie|Brown fruits, open at the end with five tips|Frutti bruni, aperti in fondo con cinque punte|Eaten only when very soft, after the frost|Si mangia solo molto morbida, dopo il gelo|cydonia oblonga
eriobotrya japonica|Loquat|Nespolo del Giappone|3-8|P|0|Evergreen, very large, ribbed, rusty felt below|Sempreverde, molto grande, a coste, feltro rugginoso sotto|Grey-brown and rough|Grigio-bruna e ruvida|Orange fruits with large brown seeds|Frutti arancioni con grandi semi bruni|Flowers in autumn, bears fruit in spring|Fiorisce in autunno e matura in primavera|magnolia grandiflora
sorbus torminalis|Wild service tree|Ciavardello|8-20|N|0|Maple-like, with pointed toothed lobes|Simile all'acero, con lobi appuntiti e dentati|Grey-brown, in small plates|Grigio-bruna, a piccole placche|Brown speckled berries|Bacche brune punteggiate|Maple leaves grow in opposite pairs, these one by one|Le foglie degli aceri sono a coppie opposte, queste singole|acer pseudoplatanus
sorbus domestica|Service tree|Sorbo domestico|10-20|N|0|Made of 11–21 leaflets, toothed towards the tip|Composta da 11–21 foglioline, dentate verso la punta|Dark, cracked like that of a pear tree|Scura, fessurata come quella del pero|Fruits like tiny pears or apples, 2–3 cm|Frutti come piccole pere o mele, 2–3 cm|Rowan has smooth bark and small berries|Il sorbo degli uccellatori ha corteccia liscia e bacche piccole|sorbus aucuparia
sorbus intermedia|Swedish whitebeam|Sorbo svedese|6-15|P|0|Oval with shallow rounded lobes, grey felt below|Ovale con lobi arrotondati poco profondi, feltro grigio sotto|Smooth and grey|Liscia e grigia|Clusters of orange-red berries|Grappoli di bacche rosso-arancio|Whitebeam leaves have no lobes|Le foglie del sorbo montano non hanno lobi|sorbus aria
amelanchier ovalis|Snowy mespilus|Pero corvino|1-3|N|0|Small, oval, white felt below when young|Piccola, ovale, con feltro bianco sotto da giovane|Smooth and dark|Liscia e scura|Blue-black sweet berries|Bacche dolci nero-bluastre|White starry flowers on sunny rocks|Fiori bianchi a stella su rocce soleggiate|amelanchier lamarckii
amelanchier lamarckii|Juneberry|Amelanchier di Lamarck|3-8|P|0|Oval, coppery when young, orange-red in autumn|Ovale, ramata da giovane, rosso-arancio in autunno|Smooth and grey|Liscia e grigia|Red to violet sweet berries in June|Bacche dolci da rosse a viola in giugno|Many loose white flowers in April|Tanti fiori bianchi leggeri in aprile|amelanchier ovalis
crataegus monogyna|Common hawthorn|Biancospino comune|2-8|N|0|Small, 3–7 deep lobes|Piccola, con 3–7 lobi profondi|Brown, in small plates|Bruna, a piccole placche|Red berries with one stone|Bacche rosse con un solo nocciolo|Midland hawthorn has shallow lobes and two stones|Il biancospino selvatico ha lobi poco profondi e due noccioli|crataegus laevigata
crataegus laevigata|Midland hawthorn|Biancospino selvatico|2-6|N|0|Small, 3 shallow rounded lobes|Piccola, con 3 lobi arrotondati poco profondi|Grey-brown, in small plates|Grigio-bruna, a piccole placche|Red berries with two or three stones|Bacche rosse con due o tre noccioli|Common hawthorn has deeply cut leaves|Il biancospino comune ha foglie molto incise|crataegus monogyna
prunus spinosa|Blackthorn|Prugnolo|1-4|N|0|Small, oval, finely toothed|Piccola, ovale, finemente dentata|Nearly black, very thorny twigs|Quasi nera, rametti molto spinosi|Blue-black sloes, very sour|Prugnole nero-bluastre, molto aspre|White flowers before the leaves|Fiori bianchi prima delle foglie|prunus cerasifera
prunus mahaleb|Mahaleb cherry|Ciliegio canino|2-8|N|0|Small, round, shiny, finely toothed|Piccola, tonda, lucida, finemente dentata|Grey-brown with horizontal marks|Grigio-bruna con segni orizzontali|Tiny black bitter cherries|Minuscole ciliegie nere e amare|Wild cherry has larger, longer leaves|Il ciliegio selvatico ha foglie più grandi e lunghe|prunus avium
prunus cerasifera|Cherry plum|Mirabolano|4-10|P|0|Oval, toothed; dark red in the common garden form|Ovale, dentata; rosso scuro nella forma da giardino|Dark brown, cracked|Bruno scuro, fessurata|Round yellow or red plums, 2–3 cm|Prugne tonde gialle o rosse, 2–3 cm|One of the first trees to flower|È uno dei primi alberi a fiorire|prunus spinosa
prunus domestica|Plum|Prugno|4-10|A|0|Oval, dull, wrinkled, downy below|Ovale, opaca, rugosa, pelosa sotto|Dark grey-brown, cracked|Grigio-bruno scuro, fessurata|Plums, blue, red or yellow|Prugne blu, rosse o gialle|Cherry plum has thin shiny green twigs|Il mirabolano ha rametti sottili, verdi e lucidi|prunus cerasifera
prunus serrulata|Japanese cherry|Ciliegio da fiore|4-10|P|0|Oval with long bristle-like teeth|Ovale con denti lunghi e sottili|Shiny brown with horizontal bands|Bruna e lucida con bande orizzontali|Seldom any fruit|Raramente fa frutti|Grown for its pink or white, often double flowers|Coltivato per i fiori rosa o bianchi, spesso doppi|prunus avium
prunus laurocerasus|Cherry laurel|Lauroceraso|2-6|I|2|Evergreen, thick, shiny, 10–18 cm|Sempreverde, spessa, lucida, 10–18 cm|Smooth and dark grey|Liscia e grigio scuro|Upright spikes of black berries, poisonous|Spighe erette di bacche nere, velenose|Crushed leaves smell of bitter almonds|Le foglie stropicciate sanno di mandorla amara|laurus nobilis
prunus armeniaca|Apricot|Albicocco|3-8|A|0|Broad, nearly round, with a short tip|Larga, quasi tonda, con una punta corta|Dark red-brown, cracked|Bruno-rossa scura, fessurata|Apricots|Albicocche|In Switzerland grown above all in Valais|In Svizzera si coltiva soprattutto in Vallese|prunus persica
prunus persica|Peach|Pesco|3-7|A|0|Long and narrow, 7–15 cm, often folded|Lunga e stretta, 7–15 cm, spesso piegata|Dark grey, scaly|Grigio scuro, a scaglie|Peaches with a furrowed stone|Pesche con nocciolo solcato|Almond has shorter leaves and dry green fruits|Il mandorlo ha foglie più corte e frutti verdi asciutti|prunus dulcis
prunus dulcis|Almond|Mandorlo|4-8|P|1|Long, narrow, finely toothed|Lunga, stretta, finemente dentata|Dark, cracked into small plates|Scura, fessurata a piccole placche|Green velvety fruits holding the almond|Frutti verdi vellutati che contengono la mandorla|Bitter almonds are poisonous|Le mandorle amare sono velenose|prunus persica
prunus cerasus|Sour cherry|Ciliegio acido|3-8|A|0|Oval, shiny, stiff, bald|Ovale, lucida, rigida, senza peli|Grey-brown with horizontal bands|Grigio-bruna con bande orizzontali|Bright red sour cherries|Ciliegie aspre rosso vivo|Wild cherry has larger, duller leaves|Il ciliegio selvatico ha foglie più grandi e opache|prunus avium
prunus serotina|Black cherry|Ciliegio tardivo|8-20|I|1|Oval, leathery, very shiny|Ovale, coriacea, molto lucida|Dark, in curling plates|Scura, a placche arricciate|Long clusters of dark red to black cherries|Lunghi grappoli di ciliegie da rosso scuro a nere|Bird cherry has matt leaves|Il pado ha foglie opache|prunus padus
prunus lusitanica|Portugal laurel|Lauro del Portogallo|3-8|P|2|Evergreen, dark, shiny, toothed; red stalks|Sempreverde, scura, lucida, dentata; piccioli rossi|Smooth and dark grey|Liscia e grigio scuro|Long spikes of small dark berries, poisonous|Lunghe spighe di piccole bacche scure, velenose|Cherry laurel has larger leaves with green stalks|Il lauroceraso ha foglie più grandi con piccioli verdi|prunus laurocerasus
aesculus carnea|Red horse chestnut|Ippocastano rosso|10-20|P|1|Hand-shaped, 5 crinkled dark leaflets|A mano, con 5 foglioline scure e increspate|Grey-green, slightly cracked|Grigio-verde, poco fessurata|Brown seeds in a husk with few or no spines|Semi bruni in un guscio con poche spine o nessuna|Pink-red flowers in May|Fiori rosso-rosa in maggio|aesculus hippocastanum
koelreuteria paniculata|Golden rain tree|Koelreuteria|6-12|P|0|Made of many deeply toothed leaflets|Composta da molte foglioline molto dentate|Grey-brown, furrowed|Grigio-bruna, solcata|Papery bladders like small lanterns|Vesciche cartacee simili a piccole lanterne|Yellow flowers in midsummer|Fiori gialli in piena estate|
cotinus coggygria|Smoke tree|Scotano|2-5|S|1|Round, smooth-edged, on a long stalk, red in autumn|Tonda, a bordo liscio, con picciolo lungo, rossa in autunno|Grey-brown, in thin scales|Grigio-bruna, a scaglie sottili|Tiny seeds in a cloud of pinkish hairs|Minuscoli semi in una nuvola di peli rosati|In summer it looks wrapped in smoke|In estate sembra avvolto dal fumo|cercis siliquastrum
rhus typhina|Staghorn sumac|Sommacco maggiore|3-7|I|1|Very long, made of 11–31 toothed leaflets, red in autumn|Lunghissima, composta da 11–31 foglioline dentate, rossa in autunno|Brown; twigs velvety like a stag's antlers|Bruna; rametti vellutati come corna di cervo|Upright dark red furry cones|Pannocchie erette, rosso scuro e pelose|It is forbidden to plant it in Switzerland|In Svizzera è vietato piantarlo|ailanthus altissima
gleditsia triacanthos|Honey locust|Spino di Giuda|15-30|P|0|Made of many tiny leaflets|Composta da molte foglioline minuscole|Grey; often with bunches of long thorns|Grigia; spesso con mazzi di lunghe spine|Long, twisted, dark brown pods, 20–40 cm|Lunghi baccelli ritorti bruno scuro, 20–40 cm|Black locust has round leaflets and short pods|La robinia ha foglioline tonde e baccelli corti|robinia pseudoacacia
styphnolobium japonicum|Pagoda tree|Sofora del Giappone|12-25|P|1|Made of 7–17 pointed leaflets|Composta da 7–17 foglioline appuntite|Grey-brown, furrowed; green twigs|Grigio-bruna, solcata; rametti verdi|Pods pinched between the seeds like beads|Baccelli strozzati fra i semi, come perle|Flowers in August, when few trees do|Fiorisce in agosto, quando pochi alberi lo fanno|robinia pseudoacacia
albizia julibrissin|Silk tree|Albizia|5-10|P|0|Feathery, with tiny leaflets that fold at night|Piumosa, con minuscole foglioline che si chiudono di notte|Smooth and grey|Liscia e grigia|Flat straw-coloured pods|Baccelli piatti color paglia|Pink flowers like powder brushes|Fiori rosa come pennelli da cipria|acacia dealbata
gymnocladus dioicus|Kentucky coffee tree|Albero del caffè del Kentucky|12-25|P|1|Huge, up to 90 cm, with many leaflets|Enorme, fino a 90 cm, con molte foglioline|Grey, with thin raised ridges|Grigia, con sottili creste rialzate|Thick brown pods with hard seeds|Baccelli bruni e spessi con semi duri|In winter it has only few thick twigs|In inverno ha solo pochi rametti grossi|gleditsia triacanthos
cercidiphyllum japonicum|Katsura|Katsura|8-20|P|0|Round to heart-shaped, in pairs, yellow to pink in autumn|Da tonda a cuore, a coppie, da gialla a rosa in autunno|Grey-brown, peels in strips|Grigio-bruna, si stacca in strisce|Bunches of tiny banana-shaped pods|Mazzetti di piccoli baccelli a forma di banana|Falling leaves smell of caramel|Le foglie che cadono sanno di caramello|cercis siliquastrum
laburnum alpinum|Alpine laburnum|Maggiociondolo alpino|4-10|S|2|Made of three leaflets, bald, light green|Composta da tre foglioline senza peli, verde chiaro|Smooth and greenish|Liscia e verdastra|Flat bald pods with a thin wing|Baccelli piatti senza peli, con un bordo sottile|Every part is very poisonous|Ogni parte è molto velenosa|laburnum anagyroides
acacia dealbata|Mimosa|Mimosa|5-15|I|0|Silver-green and feathery, evergreen|Verde argento e piumosa, sempreverde|Smooth and grey-green|Liscia e grigio-verde|Flat brown pods|Baccelli piatti e bruni|Yellow flower balls in late winter|Fiori a palline gialle a fine inverno|albizia julibrissin
catalpa bignonioides|Indian bean tree|Catalpa|8-15|P|0|Very large, heart-shaped, light green|Molto grande, a cuore, verde chiaro|Grey-brown, in thin scales|Grigio-bruna, a scaglie sottili|Pods like long thin cigars, 20–40 cm|Baccelli come sigari lunghi e sottili, 20–40 cm|Empress tree has oval capsules and downy leaves|La paulonia ha capsule ovali e foglie vellutate|paulownia tomentosa
davidia involucrata|Handkerchief tree|Albero dei fazzoletti|8-18|P|0|Heart-shaped, sharply toothed, like a lime leaf|A cuore, molto dentata, simile a quella del tiglio|Brown, in small scales|Bruna, a piccole scaglie|Hard round fruits hanging singly|Frutti duri e tondi, pendenti e singoli|In May it seems hung with white handkerchiefs|In maggio sembra coperto di fazzoletti bianchi|tilia platyphyllos
cornus mas|Cornelian cherry|Corniolo|2-7|N|0|Oval, with curved veins|Ovale, con nervature ricurve|Yellow-brown, in small scales|Giallo-bruna, a piccole scaglie|Oblong red edible fruits|Frutti rossi allungati, commestibili|Yellow flowers in March, before the leaves|Fiori gialli in marzo, prima delle foglie|cornus sanguinea
cornus sanguinea|Common dogwood|Sanguinella|1-4|N|0|Oval, with 3–4 pairs of curved veins, red in autumn|Ovale, con 3–4 coppie di nervature ricurve, rossa in autunno|Grey-brown; twigs red in the sun|Grigio-bruna; rametti rossi al sole|Black berries in flat clusters|Bacche nere in grappoli piatti|Cornelian cherry has red fruits|Il corniolo ha frutti rossi|cornus mas
cornus kousa|Kousa dogwood|Corniolo giapponese|4-7|P|0|Oval, wavy, with curved veins|Ovale, ondulata, con nervature ricurve|Flakes off in grey and brown patches|Si stacca a chiazze grigie e brune|Red fruits like raspberries on long stalks|Frutti rossi simili a lamponi su lunghi peduncoli|Four pointed white petals in June|Quattro petali bianchi appuntiti in giugno|cornus florida
cornus florida|Flowering dogwood|Corniolo da fiore|4-8|P|1|Oval, with curved veins, red in autumn|Ovale, con nervature ricurve, rossa in autunno|Dark, in small squares like alligator skin|Scura, a piccoli quadrati come pelle di coccodrillo|Tight clusters of shiny red berries, not edible|Gruppi di bacche rosse lucide, non commestibili|Four white or pink petals with a notch, in April|Quattro petali bianchi o rosa intaccati, in aprile|cornus kousa
nyssa sylvatica|Black tupelo|Nissa silvestre|10-20|P|0|Oval, shiny, smooth-edged, scarlet in autumn|Ovale, lucida, a bordo liscio, scarlatta in autunno|Grey-brown, deeply cracked into blocks|Grigio-bruna, molto fessurata a blocchi|Small blue-black fruits|Piccoli frutti nero-bluastri|One of the brightest trees in autumn|È uno degli alberi più accesi in autunno|diospyros lotus
magnolia soulangeana|Saucer magnolia|Magnolia di Soulange|4-8|P|0|Large, oval, widest near the tip, falls in autumn|Grande, ovale, più larga verso la punta, cade in autunno|Smooth and light grey|Liscia e grigio chiaro|Knobbly cones with red seeds|Frutti bitorzoluti con semi rossi|Large pink goblets before the leaves|Grandi calici rosa prima delle foglie|magnolia kobus
magnolia kobus|Kobus magnolia|Magnolia kobus|6-12|P|0|Oval, widest near the tip, falls in autumn|Ovale, più larga verso la punta, cade in autunno|Smooth and grey|Liscia e grigia|Knobbly pink fruits with red seeds|Frutti rosa bitorzoluti con semi rossi|White flowers with six petals before the leaves|Fiori bianchi con sei petali prima delle foglie|magnolia stellata
magnolia stellata|Star magnolia|Magnolia stellata|2-4|P|0|Narrow oval, 5–10 cm, falls in autumn|Ovale stretta, 5–10 cm, cade in autunno|Smooth and silver-grey|Liscia e grigio argento|Small twisted fruits, seldom formed|Piccoli frutti contorti, rari|White flowers with 12–18 narrow petals|Fiori bianchi con 12–18 petali stretti|magnolia kobus
parrotia persica|Persian ironwood|Parrozia|5-12|P|0|Oval, wavy, yellow to purple in autumn|Ovale, ondulata, da gialla a porpora in autunno|Flakes off like that of a plane tree|Si stacca a chiazze come nel platano|Small woody capsules|Piccole capsule legnose|Beech has leaves with a smoother edge and grey bark|Il faggio ha foglie dal bordo più liscio e corteccia grigia|fagus sylvatica
olea europaea|Olive|Olivo|3-10|P|0|Evergreen, narrow, silver below|Sempreverde, stretta, argentata sotto|Grey, gnarled and full of hollows when old|Grigia, nodosa e piena di cavità da vecchia|Olives, green to black|Olive, da verdi a nere|Grown on sunny slopes in Ticino|Si coltiva sui pendii soleggiati del Ticino|elaeagnus angustifolia
ligustrum lucidum|Chinese privet|Ligustro lucido|4-10|P|1|Evergreen, thick, shiny, pointed, in pairs|Sempreverde, spessa, lucida, appuntita, a coppie|Smooth and grey|Liscia e grigia|Large clusters of blue-black berries, poisonous|Grandi grappoli di bacche nero-bluastre, velenose|Camphor tree leaves are scented and grow singly|Le foglie della canfora sono profumate e singole|cinnamomum camphora
syringa vulgaris|Lilac|Lillà|2-6|P|0|Heart-shaped, smooth edge, in pairs|A cuore, bordo liscio, a coppie|Grey-brown, peels in strips|Grigio-bruna, si stacca in strisce|Brown pointed capsules|Capsule brune e appuntite|Scented violet or white flower clusters in May|Grappoli di fiori profumati viola o bianchi in maggio|catalpa bignonioides
osmanthus fragrans|Sweet osmanthus|Osmanto odoroso|3-8|P|0|Evergreen, leathery, in pairs, sometimes toothed|Sempreverde, coriacea, a coppie, a volte dentata|Smooth and grey|Liscia e grigia|Small violet olives, seldom formed|Piccole olive viola, rare|In autumn it scents whole gardens around the lakes|In autunno profuma interi giardini lungo i laghi|laurus nobilis
laurus nobilis|Bay laurel|Alloro|3-10||0|Evergreen, wavy edge, smells of the kitchen spice|Sempreverde, bordo ondulato, profumo di cucina|Smooth and dark grey|Liscia e grigio scuro|Black berries, 1–1.5 cm|Bacche nere di 1–1,5 cm|Cherry laurel is poisonous and smells of almond|Il lauroceraso è velenoso e sa di mandorla|prunus laurocerasus
cinnamomum camphora|Camphor tree|Albero della canfora|10-20|P|1|Evergreen, shiny, three main veins, smells of camphor|Sempreverde, lucida, tre nervature principali, odore di canfora|Grey-brown, furrowed lengthwise|Grigio-bruna, solcata nel senso della lunghezza|Small black berries|Piccole bacche nere|Runs wild around Lake Maggiore and Lake Lugano|Si inselvatichisce attorno al Verbano e al Ceresio|laurus nobilis
arbutus unedo|Strawberry tree|Corbezzolo|2-8|P|0|Evergreen, shiny, toothed, red stalk|Sempreverde, lucida, dentata, picciolo rosso|Red-brown, peels in thin strips|Bruno-rossa, si stacca in strisce sottili|Red warty balls, edible|Palline rosse granulose, commestibili|Flowers and fruits together in autumn|In autunno porta insieme fiori e frutti|laurus nobilis
eucalyptus globulus|Blue gum|Eucalipto|20-40|P|1|Long, curved like a sickle, strong scent|Lunga, ricurva a falce, molto profumata|Peels in long strips, smooth and pale below|Si stacca in lunghe strisce, sotto è liscia e chiara|Hard blue-grey capsules like small tops|Capsule dure grigio-azzurre a forma di trottola|Young leaves are round and blue-grey|Le foglie giovani sono tonde e grigio-azzurre|
lagerstroemia indica|Crape myrtle|Lagerstroemia|3-7|P|0|Small, oval, smooth-edged, red in autumn|Piccola, ovale, a bordo liscio, rossa in autunno|Very smooth, beige to pinkish, flakes off|Molto liscia, da beige a rosata, si sfoglia|Brown round capsules|Capsule brune e tonde|Crinkled pink or red flowers in late summer|Fiori rosa o rossi increspati a fine estate|parrotia persica
punica granatum|Pomegranate|Melograno|2-6|P|0|Narrow, shiny, smooth-edged|Stretta, lucida, a bordo liscio|Grey-brown, cracked|Grigio-bruna, fessurata|Large red fruits full of seeds|Grandi frutti rossi pieni di semi|Bright orange-red flowers in summer|Fiori rosso-arancio vivo in estate|
diospyros kaki|Persimmon|Cachi|4-10|P|0|Large, shiny, oval, orange-red in autumn|Grande, lucida, ovale, rosso-arancio in autunno|Dark, cracked into small blocks|Scura, fessurata a piccoli blocchi|Orange fruits that stay on after the leaves fall|Frutti arancioni che restano dopo la caduta delle foglie|A typical garden tree in Ticino|È un tipico albero da giardino in Ticino|diospyros lotus
diospyros lotus|Date plum|Falso loto|6-12|I|0|Oval, pointed, shiny, smooth-edged|Ovale, appuntita, lucida, a bordo liscio|Dark, cracked into small squares|Scura, fessurata a piccoli quadrati|Small yellow to blue-black fruits, 1–2 cm|Piccoli frutti da gialli a nero-bluastri, 1–2 cm|Runs wild in Ticino|In Ticino si inselvatichisce|diospyros kaki
tamarix gallica|Tamarisk|Tamerice|2-6|P|0|Tiny blue-green scales on thin twigs|Minuscole squame verde-azzurre su rametti sottili|Dark brown, furrowed|Bruno scuro, solcata|Tiny capsules with hairy seeds|Minuscole capsule con semi piumosi|Clouds of small pink flowers|Nuvole di piccoli fiori rosa|juniperus communis
buxus sempervirens|Box|Bosso|1-6|N|1|Evergreen, tiny, thick, shiny, in pairs|Sempreverde, minuscola, spessa, lucida, a coppie|Yellow-grey, finely cracked|Giallo-grigia, finemente fessurata|Small capsules with three horns|Piccole capsule con tre cornetti|Often damaged by the box tree moth|Spesso è danneggiato dalla piralide|
euonymus europaeus|Spindle|Berretta del prete|2-6|N|2|Oval, finely toothed, in pairs, pink-red in autumn|Ovale, finemente dentata, a coppie, rosso-rosa in autunno|Grey-green; young twigs square and green|Grigio-verde; rametti giovani quadrangolari e verdi|Pink four-part capsules with orange seeds, poisonous|Capsule rosa a quattro parti con semi arancioni, velenose|The fruits look like a priest's hat|I frutti sembrano il cappello di un prete|
frangula alnus|Alder buckthorn|Frangola|1-5|N|1|Oval, smooth edge, straight parallel veins|Ovale, bordo liscio, nervature dritte e parallele|Dark with pale dots|Scura con puntini chiari|Berries from red to black, poisonous|Bacche da rosse a nere, velenose|Common buckthorn has toothed leaves and thorns|Lo spinocervino ha foglie dentate e spine|rhamnus cathartica
rhamnus cathartica|Common buckthorn|Spinocervino|2-5|N|1|Oval, finely toothed, curved veins|Ovale, finemente dentata, nervature ricurve|Dark, peels in rings|Scura, si stacca ad anelli|Black berries, poisonous|Bacche nere, velenose|Many twigs end in a thorn|Molti rametti finiscono con una spina|frangula alnus
hippophae rhamnoides|Sea buckthorn|Olivello spinoso|1-5|N|0|Narrow, silver-grey|Stretta, grigio argento|Brown; twigs with strong thorns|Bruna; rametti con forti spine|Many orange berries, sour and edible|Tante bacche arancioni, aspre e commestibili|Grows on gravel banks|Cresce sui greti|elaeagnus angustifolia
elaeagnus angustifolia|Russian olive|Olivagno|3-7|P|0|Narrow, dull green above, silver below|Stretta, verde opaco sopra, argentata sotto|Dark red-brown, peels in strips|Bruno-rossa scura, si stacca in strisce|Small yellowish fruits like olives|Piccoli frutti giallastri simili a olive|Olive is evergreen|L'olivo è sempreverde|olea europaea
sambucus nigra|Elder|Sambuco nero|2-7|N|1|Made of 5–7 toothed leaflets, smells strong|Composta da 5–7 foglioline dentate, odore forte|Grey-brown, corky, deeply cracked|Grigio-bruna, sugherosa, molto fessurata|Flat clusters of black berries, to be cooked|Grappoli piatti di bacche nere, da cuocere|Raw berries, leaves and bark are poisonous|Bacche crude, foglie e corteccia sono velenose|sambucus racemosa
sambucus racemosa|Red elder|Sambuco rosso|1-4|N|1|Made of 5–7 narrow toothed leaflets|Composta da 5–7 foglioline strette e dentate|Grey-brown with corky pores|Grigio-bruna con pori sugherosi|Egg-shaped clusters of red berries|Grappoli ovali di bacche rosse|A shrub of mountain forests|È un arbusto dei boschi di montagna|sambucus nigra
viburnum opulus|Guelder rose|Pallone di maggio|2-4|N|1|Three lobes, like a small maple leaf|Tre lobi, simile a una piccola foglia d'acero|Grey-brown, thin|Grigio-bruna, sottile|Hanging clusters of glassy red berries|Grappoli pendenti di bacche rosse e lucenti|The leaf stalk has small cup-shaped glands|Il picciolo ha piccole ghiandole a coppa|acer campestre
viburnum lantana|Wayfaring tree|Lantana|1-4|N|1|Oval, wrinkled, grey felt below|Ovale, rugosa, feltro grigio sotto|Grey-brown; young twigs felted|Grigio-bruna; rametti giovani feltrosi|Berries that turn from red to black|Bacche che passano dal rosso al nero|In winter its buds have no scales|In inverno le gemme sono senza squame|sorbus aria
staphylea pinnata|Bladdernut|Borsolo|2-5|N|0|Made of 5–7 finely toothed leaflets|Composta da 5–7 foglioline finemente dentate|Grey-brown with pale stripes|Grigio-bruna con strisce chiare|Puffy green bladders with hard seeds|Vesciche verdi gonfie con semi duri|Its seeds used to be made into rosaries|Con i semi si facevano rosari|sambucus nigra
erica arborea|Tree heath|Erica arborea|1-4|S|0|Tiny dark green needles all around the twig|Minuscoli aghi verde scuro intorno al rametto|Red-brown, peels in thin strips|Bruno-rossa, si stacca in strisce sottili|Tiny dry capsules|Minuscole capsule secche|White flowers in spring, on sunny slopes in Ticino|Fiori bianchi in primavera, sui pendii soleggiati del Ticino|juniperus communis
ligustrum vulgare|Wild privet|Ligustro comune|1-4|N|1|Narrow, smooth-edged, in pairs|Stretta, a bordo liscio, a coppie|Smooth and grey-brown|Liscia e grigio-bruna|Clusters of shiny black berries, poisonous|Grappoli di bacche nere lucide, velenose|Common in hedges|Comune nelle siepi|ligustrum lucidum
melia azedarach|Chinaberry|Albero dei rosari|6-12|P|2|Made of many toothed leaflets, twice divided|Composta da molte foglioline dentate, divisa due volte|Dark, furrowed|Scura, solcata|Yellow berries that stay on all winter, poisonous|Bacche gialle che restano tutto l'inverno, velenose|Lilac-scented violet flowers in May|Fiori viola che profumano di lillà in maggio|koelreuteria paniculata
citrus trifoliata|Trifoliate orange|Arancio trifogliato|2-5|P|0|Made of three leaflets with a winged stalk|Composta da tre foglioline con picciolo alato|Green twigs with very long thorns|Rametti verdi con spine lunghissime|Small downy oranges, very bitter|Piccole arance pelose, molto amare|The hardiest citrus, bare in winter|È l'agrume più resistente al freddo, spoglio in inverno|
camellia japonica|Camellia|Camelia|2-7|P|0|Evergreen, thick, very shiny, finely toothed|Sempreverde, spessa, lucidissima, finemente dentata|Smooth and grey-beige|Liscia e grigio-beige|Round woody capsules with large seeds|Capsule legnose tonde con grandi semi|Flowers from winter to spring around Lake Maggiore|Fiorisce dall'inverno alla primavera attorno al Verbano|osmanthus fragrans
chamaerops humilis|Dwarf fan palm|Palma nana|1-4|P|0|Stiff fans on thorny stalks|Ventagli rigidi su piccioli spinosi|Several short trunks wrapped in fibres|Più tronchi corti avvolti da fibre|Bunches of red-brown fruits|Grappoli di frutti bruno-rossi|Windmill palm has one trunk and no thorns|La palma di Fortune ha un solo tronco e niente spine|trachycarpus fortunei
phoenix canariensis|Canary Island date palm|Palma delle Canarie|8-15|P|0|Huge arching feathers, spines at the base|Enormi foglie piumate ad arco, spine alla base|Thick trunk with diamond-shaped scars|Tronco grosso con cicatrici a rombo|Large bunches of orange fruits|Grandi grappoli di frutti arancioni|Windmill palm has fans instead of feathers|La palma di Fortune ha ventagli invece di piume|chamaerops humilis
buddleja davidii|Butterfly bush|Buddleia|1-4|I|0|Long and narrow, white felt below|Lunga e stretta, feltro bianco sotto|Pale brown, peels in strips|Bruno chiaro, si stacca in strisce|Narrow brown capsules with countless seeds|Capsule brune e strette con innumerevoli semi|Long violet flower spikes, loved by butterflies|Lunghe spighe di fiori viola, amate dalle farfalle|salix caprea
""", r"""# Pictures from Wikimedia Commons, chosen by hand: one tree per line, fields separated by |
# key | whole tree | trunk | leaves | fruits. Each number is a page on Commons: https://commons.wikimedia.org/?curid=NUMBER
# The first one is the main picture. An empty field is searched for automatically.
abies alba|19997705|105340199,19999903,186124784|5971058,115944890,2333999|14687333,43309645
picea abies|17257784|6814163,147345,42801589|68497774,68497775,68497773|25635192,18474058,18474045
larix decidua|35465820,14621133,16084969|68506054,220175,68506055|727694,1196440|8453843,8244291,12366429
pinus sylvestris|19946919,3587739,36099454|71792620,4242389,7745860|94870782,181987945,61643189|9090366,23203199
pinus cembra|63559600,3108671,70383538|116966754,203554771|10878901|116906263,192592212
pinus nigra|12899563,765798|1805113,47846597,2564843|81819245,81812975|52426772,2068729,37748460
pseudotsuga menziesii|5069363|131643530,734804,131643469|5629433|78179203,1524849,115683235
taxus baccata|1943848|5046591|163559698,132116046|281179,86310491,2826321
cedrus atlantica|27692151,73681403,175642540|106089482,106089487,2439063|106089489|1958869
cedrus deodara|193558|1684426,60966783|72059208,76545283,46386311|6773893
sequoiadendron giganteum|26110|114234069,121421953,180962423|2494865,427697|29532100,29532097,29532098
ginkgo biloba|151968710,142701248,16362112|10260686,1895292,3138141|17217240,16696863,31196345|11669496
acer pseudoplatanus|2713300,191191638|1892211,3661058|192413410,192413407,10181599|27071831,32444043,31177811
acer platanoides|14989780|89123212,100160309,1774555|4892493,127672879|1774515,2444028,4892495
acer campestre|54611853|76345427,76345934|2837916,1327316,2041487|11365106,11365152
acer opalus|32704145||2891096,43626937,69399066|
acer negundo|89297290|29592764,95836588,103136353|25824292|36202771,81223799,37805631
acer palmatum|176037976,10188906|37536956|81570305,81570303|136611727,136611647
fagus sylvatica|1492141|35047827,11380208,24340767|168928970,106317023|26963409
castanea sativa|312833|58233973,58233992,11650984|11632445,2655411|2968434,2968428,112365660
quercus robur|17612118|183784602,183784604,182530712|215862,7678945,323723|23807384
quercus petraea|2920391|692836,100390438,73350213|72092038|1196016,19410180,4683121
quercus pubescens|59926138|86832982,86832981,193665093|79857161,193665092|64173502,117824848,112412572
quercus rubra|398300|131272281,6910152,60569164|4349297,898145,18097957|136611638,88464347,138898803
carpinus betulus|3674024|4551021,15335973,90159693|536334,4551012,15424354|3372334,25210360,3372336
ostrya carpinifolia|191947922|9889100,423163|91480922|11235162,1148556,35143469
betula pendula|171870110,85861565|38807028,106340667,130819412|45439249,33599320,45439250|28932182,10702531,41149614
alnus glutinosa|21103166,104942898|99980759,99980764,99980760|8103353|280663,97066523
alnus incana|9450613|116750697,38842133|2333909,10399174|2333940,2333981,116750695
corylus avellana|6042301|177860404,3437777|51985026,27087650|9624337,45604026
fraxinus excelsior|2666053|94262327,7849192|21005236,21005202|163972358,75304728,198719968
fraxinus ornus|79164147|35253697|56949978,56949976,56949979|62490372,62490373,7340847
tilia cordata|1360115|132188606|25877481,15908904|32495688,2494901
tilia platyphyllos|40570615,41612511,40957251|90214992|90214995,41021312|1627912,7692350,4250443
ulmus glabra|118264972|12840044,18026101|4391270,1288281,1288282|26500260,26500231,64844197
populus nigra|150415056|31373457|28145752,28145646,32743356|77648496,77725806
populus tremula|41252183|99982713,99982715,99982716|27291456,27291415,27439451|84392760
populus alba|10909235|17531585,28208353,163940|163946,2494840,10909257|26662456,26151902,66806122
salix alba|34124994|2466188,15763597,105054881|27087769,20758412,21104124|33555040,184892046
salix caprea|2643542|31023684,1876679|2041702,6220840,6220894|102506430
platanus hispanica|5814396|69411778,6814086,69411775|1238482|34034296,5715480,43453
platanus occidentalis|150021500,104509567|55260086,40428649|92600160,92600159|179786675,180830561
platanus orientalis|35817054|89468340,89468339,609731|22518408,2126673,32895038|7398552,609732,46874918
liriodendron tulipifera|9873223,133974172|15424213,4399517,15424508|19981876|60528012,48504063
liquidambar styraciflua|36997397,118256712,118264533|47846235,47846247,54775773|30077843,81068305,2784945|88861390,88861391,88860765
aesculus hippocastanum|1492806|1892288,177953623,13266453|19227596|1225787,4612018
juglans regia|2822939|65603003,65603004|84938614|5916018,7299223
robinia pseudoacacia|167821902|60065265|44025125,45107720,91921188|5124412,209890,19862965
ailanthus altissima|311698,20752211,20669208|177953622,18685821,70053796|4233365|134643318,136844003
prunus avium|88338|5703649,27062900,3452016|62256458,4173610|81044106,69364939
prunus padus|5412024,162689908|39851588,27246209|27246201,32736140|5084185
sorbus aucuparia|5029715,126641581|180853540,7724022,25837870|105465723,105465741,81828741|33648878,20684694,33648924
sorbus aria|2409443|116620126|45269643,33154705|23206854,37286083
ilex aquifolium|110321|176283024,95418984,95421704|102644089,91678129,99657054|129193415
celtis australis|59601740,112691617,100527190|1892601,28040059|68828975,23193720,27764957|28627880,28627882
trachycarpus fortunei|187483,41080132|77171422,33419020|175319951|29632922
paulownia tomentosa|3143311|76390815,76390865,90724720|45091074|25872180
magnolia grandiflora|133820599,176089960,147908868|63970732|101333414,1979151,37745802|73796380,11905626
laburnum anagyroides|139977|190821301,122849727|6827111|100037454,64598028,100037472
cercis siliquastrum|88856206,7176053,118266304|92174034,92174035,26387797|22006624,2836058,6263875|45034945,31598562,63404
pinus mugo|203902326,203880951,204049912||203926319,22451540|26496968
pinus strobus|5309401,60060114,54488639|10660240,152787246,322081|67613767,67613778|5309351,666504
pinus wallichiana|398318|119179463,145958059|76545452,762639|26497025,19839527,26497074
pinus pinea|2387,5301388,14255|80013072,9943769|9935568,9943640|233345,114967503
pinus halepensis|35837681,1366377,20722398|68447485,172459470||8263433,11366073,50965180
abies nordmanniana|460626,165072179|96009503,18744913||150938866,154374331,150939414
abies grandis|8372768,10904135|249684|6626842,733869|8371002
abies concolor|1207914|2123339,8805560|4996647,319650|319655
abies koreana|4036598,29575460|15483047|15483063|2276470,8935805
picea pungens|321350,6983569|39336487|666479,321351|95144215
picea omorika|6805197,1899000,99372010|117650048|524890|5058793,3935516
larix kaempferi|17858242|1772172,1342180|2233583|1772173,2233571
tsuga canadensis|116216175|47788828,152787324|97968162,109145391|103696381,47788837
cedrus libani|3426302,158762775,17797235|76322606,156680759||10977463
sequoia sempervirens|8001541,21358083|84431110,64950092|37320262,124011552|9545998,9546021
metasequoia glyptostroboides|15143445,3235383|69565240,21935415|10282757,6786830,1207886|180830549,6294945,147330949
taxodium distichum|204396,69924253|47846478|180006170,180006180,2280665|166844943,62472560
cryptomeria japonica|3311869,351823|11923055,2247723|70628695,36653207|20644649
cunninghamia lanceolata|120042661,24575163|77511423,3852917|71813951,71813970,768998|50721017,75623964
cupressus sempervirens|3985036,102869,26788224|76411236,76411215,137335874|6163732,71627498|11813640
cupressus arizonica|38529076|75629617|171428323|75629605,144664236
chamaecyparis lawsoniana|20934572,165848642,189229600|80770799,30072744|71935887,71935918,71936033|176898344,24286711
cupressus leylandii|4135502,18672068|9021235|6171720|51511418
thuja plicata|10635687|129541915|4551257,2458696|4179073,4179074
thuja occidentalis|2873137|100394290,6910042|127332,111257583|91432901,114254648,2873129
platycladus orientalis|190937,6224619|6226610|90050895,153585189,185726780|117759101,117759104,176616
calocedrus decurrens|20365102,24884578|5763315,91658553,1892455|8877576,200788927|22868171
juniperus communis|1201442,3260474||19259,19260|103513388,203392551
araucaria araucana|17028233,70557515|15823606,66423560|4262040,99838115|20899361,74121695
sciadopitys verticillata|61034461,688106|113376404,11918643|113224349,100528544|113223414,138294223
acer monspessulanum|21513248,151054576|105370279|2891077,2891075|6699485,2891078
acer tataricum|91253789,15730963|31248197,29028694|91253790,29027972,29027973|15979385,91253788,9655906
acer saccharinum|2852003,38557030|1892241|22447477,343778|1008794,81570292
acer rubrum|36970075,2842406,81570301|37537015,1762044|19181854,81068284,67646127|47713556,1008785
acer saccharum|154433260,2611206,1025066|37632782,3137847,3137893|39535773,83883452,29788701|136611729,1008808,140427053
acer griseum|983168,10102237,2988653|1996014,47846613,1996016|89053773,3132848,2241354|2241357,25298046
alnus alnobetula|10118094||29788572,2506310|1293183,10118462
alnus cordata|24436787|4245712|459802,2992198|1589220,3289625
betula pubescens|3674016,974919|11715206|47488927|139999502
betula utilis|1943767,766450|75645352,61189448|61034249,97253517,60852844|
betula nigra|2272227|46808610,48340208|1765859,60852890,60853730|
quercus cerris|1078269|124182323,127639211|29111449,29111450,19410098|115320005,5085105,388724
quercus ilex|62382,302447,4533331|4528499,692877|4551213,749165,749149|10581951,54618758,22942484
quercus suber|499718,4533069,162089093|73444527,41501944|4524296,3876708|1348852,7981889
quercus palustris|2842455,37697895|16286320|81570362,54610985|136611635,81695284
quercus frainetto|5985818,119131620,2647832|37938488,79884232|10697624,2645087,46965504|69433559,67575995,46965483
corylus colurna|5327826,32869633|32515377,76369773|116541058,4413730|33709051,202845733,38804714
fraxinus angustifolia|41887207,1799859|141503007,29063133|1071829,7918378|76184928,76185171
tilia tomentosa|2788202|76758369,76758360|32435432|31072610,5086284
tilia europaea|133089114|10353180|2130512,78837737,32493565|7754636
ulmus minor|18726359|30978105|1217940,19065311,20912939|32286173,31769522
ulmus laevis|1727260,32777386|99677936,41973599|40463106,40463104,10611109|78018135,20896197
zelkova serrata|2807311,168154842|52200130,37536985|2122962|
populus canadensis|349234|28134532,182023226|59112625,24910638|
salix babylonica|160932202,38088501,82593685|197043739,116900117|91921178,92118496|14766709,6227196
salix purpurea|507852,38838963||507858,180244318|
salix viminalis|73857181||43529753,42340364,2187222|14991068
salix fragilis|126267273,157578669||2653825,116993298|
salix eleagnos|116810424,18660049||15674213,1031843|
morus alba|6175873,72341226|2170207|7084073,22049803|1181679,38747302
morus nigra|118266062,118266063,48792862|64041889,16889128|129350019,50034676,6670907|4557910,2176935,48650481
ficus carica|123239006|45443207|89686770|61534823,7596487,25334809
broussonetia papyrifera|3624487|34936744,11250597|44277235,63825631,1191948|44277238,81740753
maclura pomifera|57341437,31888932|154213391,592641,6910384|10643760,42972479|592646,10293270,10798730
juglans nigra|220742,139038697,11076195|1073222,83175365|83175366,18373434|1073230,656839,1998707
pterocarya fraxinifolia|3167238,256931|9888916,178839588|110898580,90918243,7857092|90918237,7923348,7094644
carya ovata|100087158|19582178,5306408,10588886|16433634,18939444,136620889|90494304,1526491,17391304
malus sylvestris|||105411456,105460023|42895601,11740593
malus domestica|1710238,4376535|177406048,153935744|178839035|34566048,18558905,192820238
pyrus communis|35678771,104914618|31229480,31147308,36611196|934561|54290715,71936141
pyrus calleryana|8804925,114696462|114696463,70641262|91921183,3024929,17715910|136659379,65186463
cydonia oblonga|4956278|101643231,101643234|7981088|1473812,12046057
mespilus germanica|16121821|16121924|16121995,16013834|2553989,379146,379157
eriobotrya japonica|3664364,11948156|145742667|71637791,71642682|42749636,112923,67801100
sorbus torminalis|143088,431992|2837317|2314274,79448105|94540106,8719696,93311737
sorbus domestica|40503398,16874068,11911835|4223756,33114844|86302034,86302036,86302038|1169219,1106591,69444934
sorbus intermedia|44597065|127785133|295680,127785127|2626005,54023281,127785131
amelanchier ovalis|48607106,32703835|||26503437,37278073,943102
amelanchier lamarckii|3997211|27062919|85869237,85869236|203385898,2228830,901493
crataegus monogyna|7778928|7806400|26751654,104619071|108405486,5124408,11739912
crataegus laevigata|14282590,54715914|3437781,14282499|19437798|4744064,21198805,47262205
prunus spinosa|721954,52927||3950679|337699,33087111,95284866
prunus mahaleb|85143521|178839440|25683465|
prunus cerasifera|8440153,32024537|25837874,31212995|108266062,108266067,151381755|27452831
prunus domestica|38469502||71936060,16133434|3919550,382912
prunus serrulata|19378062,18929682,88810517||15986607,16400149,92431654|
prunus laurocerasus|2050212||117869350,177459,159688773|117868892
prunus armeniaca|66982559,190903308,120500925|134809656|80531563|61516113,121041,121038
prunus persica|71877084|25837867,6183906|71883100,71936206|110593,171432733
prunus dulcis|271934,2279721|37939189,43085668,43085669|26749143|5267536,20369746
prunus cerasus|91599305,6578241|59159434,59159206|10470533,37686348|29907802
prunus serotina|84637205,26393204|20693296,7843279||905438,313940
prunus lusitanica|||802903,802900,4731285|2152172
aesculus carnea|125038,4523039||105571941,105571942,63176252|42043535,104905634
koelreuteria paniculata|2101636,198561,6632604|37632306,37632303|10114610|127624201,153556102,152720919
cotinus coggygria|25763972,75099774||118432079,1224074,7636054|24664369
rhus typhina|11266847|30110638,1905177|1540659,45504388|174764738,170523626,233558
gleditsia triacanthos|2358823,4882777,84938405|6854682,51036346|192738540|15946877,383352,203072793
styphnolobium japonicum|15665226,5618874||10421510,136022,10421500|389217,30549950
albizia julibrissin|71251566,10936641|45438744,101300513|184231684,198621665|94874710,94874711,3466579
gymnocladus dioicus|7465737,3116925,1805264|47846382,1770835,47788840|128548861,128548860,18213920|146966506,146966507
cercidiphyllum japonicum|15132486,5461396,276025|125493700,4042863|7318135,98691311,100074723|36923934,89921409
laburnum alpinum|33689914,32674299|113333175,99392326|186225841,74135182,74135189|120292757,186225843
acacia dealbata|12740595,128906216|38228826|16986046,60595557,11521990|133416228,998314
catalpa bignonioides|91038186,5637734|4141203,73737952|4141218,10793383|16530892,90447291
davidia involucrata|132664334,162680895,166709580|61181436,16722830,15036465|16722876,2659958,59619611|50516289,50516288
cornus mas|59619046,295623|60851061,25042851|26198355,133361738,51547401|2491326
cornus sanguinea||31169624,157936594|158208876,105399878,5575605|84892632,202970045,109791278
cornus kousa|173112623|25136297,60852046|75886898,4136535|71684629
cornus florida|1979183,102564221|106875779,2126279|19181860,1562027|181124393,379532
nyssa sylvatica|7982465,26572130,3102799|202104784,7140284|20692740,89608284|99972877,99972878
magnolia soulangeana|511530,1340598|3896219,64929047|10566046,81068308|8320453,136611731
magnolia kobus|23779028,94041567||132372136,5063547|2970625,22087719
magnolia stellata|48534193|48376061|4980685,81068345,91921181|81782885,81782880,89161211
parrotia persica|36309337,2097539,17267463|9744709,37537000,9744713|37823425,52962942|45090567,43261052
olea europaea|54181328,12527750|178550729,2686010|15955922,12765694,166294722|123655924,74167391
ligustrum lucidum|38234707,195391885,862035||94454859|25294489,4574309
syringa vulgaris|881|114944666|50267518,93977496|110464120,1380328
osmanthus fragrans|10048701,5599066||88958981,88958982,6183847|
laurus nobilis|6746780,180796251||70630996,4316230,4316234|15077532,8828171
cinnamomum camphora|86359032,118266535,4933497|38233807,35892237|3303757,70606143,38233803|295101,8268284
arbutus unedo|118266220,10121903|60400453,103471507|190993773,54956287|243429,35051384
eucalyptus globulus|6114109,2526059|71815597,71908995,71819207|71853969,71818106|923841,24496215,38232422
lagerstroemia indica|27872003,118283944|105466702,181098073,123079984|6150539,84532719|176878225
punica granatum|169288464,60851314|132343542|18142152,30913051|136227,98826644,11692936
diospyros kaki|422864,1399849,11909795||50171371,71893725,50171373|8321895,40931056
diospyros lotus||71832755|1667421|110225357,43914409,3011969
tamarix gallica|167009,10440941|||
buxus sempervirens|117580406,760434|98281408,2010677|25072407,896132,25075342|7368304,16155789
euonymus europaeus|3133098,78986764|1856550,10505446|36464763,36464762|11710072,1367406,154449359
frangula alnus|8043951|147930025|41503278,5409679,61881168|204470216,204470221,13269683,652068
rhamnus cathartica|7318844|610320,31772187|43626940,43626938|22254088,22749525,8144015
hippophae rhamnoides|309280|31202869,31202809|40268383,1796464,39863460|2613475,36517130,36517170
elaeagnus angustifolia|17191769,100034738|76677094,198537808|33860312,320566,39769101|320586,28705734,25684458
sambucus nigra|2643905,142447739|120186015|23262304|295312,2555067,301908
sambucus racemosa|35419133,32088436||1224090,1224091|19934852,147932181,7726359
viburnum opulus|83541292,56145613|116710241|116710226,116710228|11455618,26728552,3721805
viburnum lantana|32351877|122507698,90133803|69675719,59839009,99390853|27445138,27576032,27445084
staphylea pinnata|205113|126399351|19910614,17540593,124615283|32436186,570473
erica arborea|40067882,4521356|||
ligustrum vulgare|48536398,1210137||19478877,31477397,97743445|29709465,31082498,8301757
melia azedarach|193955866,3604204|486146,109784756|104532102,2144967,71936576|433737,53115658
citrus trifoliata|178470769|157978890,157978893|157978878|176621584,178470778,44449044
camellia japonica|10899766,134823252||133351781,71890811|166682580,36780428
chamaerops humilis|1333755,1333756,1333764||6816519,48737075,3875156|5235235,8113204
phoenix canariensis|837838,710642,147370455|15458510||37667392,14827055
buddleja davidii|2448125,11001701||67765637,40212346|45855606
""")


if __name__ == "__main__":
    main()
