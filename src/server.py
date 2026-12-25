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
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zlib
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
# The Dataset of Camellia Cultivar Names in the World, Wang et al. 2020, doi.org/10.5281/zenodo.4305197
REGISTER_URL = os.environ.get("TREE_ID_REGISTER_URL") or (
    "https://zenodo.org/api/records/4305197/files/%s%%20(tsv%%20for%%20bak)-"
    "The_Dataset_of_Camellia_Cultivar_Names_in_the_World.tsv/content")
REGISTER_MD5 = {"Cultivars": "8ecc906de69edf30bb78e5ef2f66b44b", "Synonyms": "470227f162814571f3274934242b9388"}
# The register's own website shows photographs. Its robots.txt asks for 5 seconds between visits.
FLOWERS_URL = os.environ.get("TREE_ID_FLOWERS_URL") or "https://camellia.iflora.cn"
FLOWERS_PAUSE = float(os.environ.get("TREE_ID_FLOWERS_PAUSE") or 5.5)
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
WORK = Path(os.environ.get("TREE_ID_WORK") or ("/dev/shm" if SERVER_MODE else tempfile.gettempdir()))


def lasting_folder():
    """Where pictures and lists are kept: in /data if the server gives the app such a folder, and
    then they are still there after a restart. Otherwise in the temporary folder, which is small."""
    folder = Path(os.environ.get("TREE_ID_KEEP") or "/data")
    if SERVER_MODE and folder.is_dir():
        try:
            test = folder / ("test.%s" % uuid.uuid4().hex[:8])
            test.write_bytes(b"ok")
            test.unlink()
            return folder
        except OSError as err:
            print("The folder %s can't be used: %s" % (folder, err))
    return WORK


KEEP = lasting_folder()

# --- How much may each device ask? ----------------------------------------------
# Pl@ntNet grants 500 identifications a day to the whole app.
DEVICE_LIMIT = 100      # a day, for each device
NEW_DAYS = 7            # a device counts as new this long. All new ones together share one
                        # DEVICE_LIMIT, or a thief with the code could sign in again for more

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
    tally.today["left"] = answer.get("remainingIdentificationRequests")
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


def identify(data, device=("", 0)):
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

    short = tally.take(device)              # then FlorID answers alone
    plantnet, organs, plantnet_error = ([], [], short) if short else ask_plantnet(images, organs, lang)
    names = []
    for row in plantnet:
        genus, epithet, hybrid = split_name(row["name"])
        names.append(genus + (" ×" if hybrid else " ") + epithet)     # FlorID's spelling
    florid, florid_error = ask_florid(images, names, place, date)
    pair_synonyms(plantnet, florid)
    return {"plantnet_error": plantnet_error, "florid_error": florid_error,
            "organs": organs, **tally.left(device), **rank(plantnet, florid, lang)}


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
            "platycladus", "calocedrus", "juniperus", "araucaria", "sciadopitys", "tsuga", "pseudolarix",
            "thujopsis", "cephalotaxus", "torreya", "podocarpus", "agathis", "wollemia", "fitzroya", "tetraclinis"}
PALMS = {"trachycarpus", "chamaerops", "phoenix", "cocos", "washingtonia", "butia", "brahea", "jubaea", "syagrus",
         "roystonea", "elaeis", "areca", "howea", "sabal",      # and others that look like one:
         "cycas", "dicksonia", "yucca", "dracaena", "cordyline", "aloidendron", "beaucarnea", "ravenala", "musa"}
HYBRIDS = {"platanus hispanica", "tilia europaea", "populus canadensis", "salix fragilis", "cupressus leylandii",
           "aesculus carnea", "magnolia soulangeana", "acer freemanii", "alnus spaethii", "tilia euchlora",
           "ulmus hollandica", "populus canescens", "salix sepulcralis", "quercus hispanica", "crataegus lavalleei",
           "crataegus persimilis", "laburnum watereri", "magnolia loebneri", "photinia fraseri", "prunus yedoensis",
           "hamamelis intermedia", "ilex altaclerensis", "elaeagnus submacrophylla", "citrus limon",
           "citrus aurantium", "citrus sinensis", "citrus paradisi"}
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
    "populus euramericana": "populus canadensis",
    "salix pendulina": "salix babylonica", "salix euxina": "salix fragilis", "salix rubens": "salix fragilis",
    "malus pumila": "malus domestica", "prunus amygdalus": "prunus dulcis", "sophora japonica": "styphnolobium japonicum",
    "rhus hirta": "rhus typhina", "camphora officinarum": "cinnamomum camphora", "cerasus avium": "prunus avium",
    "padus avium": "prunus padus", "padus serotina": "prunus serotina", "laurocerasus officinalis": "prunus laurocerasus",
    "poncirus trifoliata": "citrus trifoliata", "frangula dodonei": "frangula alnus", "benthamidia japonica": "cornus kousa",
    "benthamidia florida": "cornus florida", "elaeagnus rhamnoides": "hippophae rhamnoides",
    "xanthocyparis nootkatensis": "cupressus nootkatensis",
    "callitropsis nootkatensis": "cupressus nootkatensis",
    "chamaecyparis nootkatensis": "cupressus nootkatensis",
    "hesperocyparis macrocarpa": "cupressus macrocarpa", "pinus leucodermis": "pinus heldreichii",
    "pinus pentaphylla": "pinus parviflora", "taxodium huegelii": "taxodium mucronatum",
    "juniperus deltoides": "juniperus oxycedrus", "pinus rotundata": "pinus uncinata",
    "abies arizonica": "abies lasiocarpa", "salix nigricans": "salix myrsinifolia",
    "salix chrysocoma": "salix sepulcralis", "populus hybrida": "populus canescens",
    "betula lutea": "betula alleghaniensis", "quercus macrolepis": "quercus ithaburensis",
    "quercus crenata": "quercus hispanica", "quercus borealis": "quercus rubra",
    "quercus mirbeckii": "quercus canariensis", "malus sieboldii": "malus toringo",
    "pyrus amygdaliformis": "pyrus spinosa", "hedlundia mougeotii": "sorbus mougeotii",
    "karpatiosorbus latifolia": "sorbus latifolia", "chamaemespilus alpina": "sorbus chamaemespilus",
    "hedlundia hybrida": "sorbus hybrida", "crataegus lavallei": "crataegus lavalleei",
    "crataegus carrierei": "crataegus lavalleei", "crataegus pedicellata": "crataegus coccinea",
    "crataegus prunifolia": "crataegus persimilis", "prunus itosakura": "prunus subhirtella",
    "prunus pendula": "prunus subhirtella", "padus maackii": "prunus maackii",
    "padus virginiana": "prunus virginiana", "armeniaca mume": "prunus mume",
    "armeniaca brigantina": "prunus brigantina", "chaenomeles sinensis": "pseudocydonia sinensis",
    "photinia serrulata": "photinia serratifolia", "cladrastis lutea": "cladrastis kentukea",
    "acacia cyanophylla": "acacia saligna", "acacia tortilis": "vachellia tortilis",
    "albizia saman": "samanea saman", "magnolia hypoleuca": "magnolia obovata",
    "magnolia heptapeta": "magnolia denudata", "magnolia quinquepeta": "magnolia liliiflora",
    "cornus stolonifera": "cornus sericea", "swida sericea": "cornus sericea", "swida alba": "cornus alba",
    "swida controversa": "cornus controversa", "aesculus octandra": "aesculus flava",
    "schinus terebinthifolius": "schinus terebinthifolia", "schinus areira": "schinus molle",
    "rhus verniciflua": "toxicodendron vernicifluum", "evodia daniellii": "tetradium daniellii",
    "euodia daniellii": "tetradium daniellii", "euodia hupehensis": "tetradium daniellii",
    "fortunella margarita": "citrus japonica", "fortunella japonica": "citrus japonica",
    "citrus margarita": "citrus japonica", "cedrela sinensis": "toona sinensis",
    "handroanthus heptaphyllus": "handroanthus impetiginosus",
    "tabebuia impetiginosa": "handroanthus impetiginosus", "kigelia pinnata": "kigelia africana",
    "halesia tetraptera": "halesia carolina", "styrax officinale": "styrax officinalis",
    "elaeagnus ebbingei": "elaeagnus submacrophylla", "berberis aquifolium": "mahonia aquifolium",
    "feijoa sellowiana": "acca sellowiana", "eucalyptus citriodora": "corymbia citriodora",
    "melaleuca citrina": "callistemon citrinus", "eugenia caryophyllata": "syzygium aromaticum",
    "cinnamomum zeylanicum": "cinnamomum verum", "ficus retusa": "ficus microcarpa",
    "ficus nitida": "ficus microcarpa", "chorisia speciosa": "ceiba speciosa",
    "sapium sebiferum": "triadica sebifera", "sideroxylon spinosum": "argania spinosa",
    "butyrospermum parkii": "vitellaria paradoxa", "thevetia peruviana": "cascabela thevetia",
    "yucca elephantipes": "yucca gigantea", "yucca guatemalensis": "yucca gigantea",
    "aloe dichotoma": "aloidendron dichotomum", "nolina recurvata": "beaucarnea recurvata",
    "butia capitata": "butia odorata", "arecastrum romanzoffianum": "syagrus romanzoffiana",
    "rhamnus alpinus": "rhamnus alpina", "quercus aegilops": "quercus ithaburensis",
    "rhododendron baeticum": "rhododendron ponticum", "cydonia sinensis": "pseudocydonia sinensis",
    "larix russica": "larix sibirica", "bombax malabaricum": "bombax ceiba",
}


def read_guide(trees, pictures):
    table = lambda text: [line.split("|") for line in text.splitlines() if line and line[0] != "#"]
    guide = {}
    for place, (key, en, it, height, origin, poison, *rest, like) in enumerate(table(trees)):
        genus, epithet = key.split()
        origin, home = origin.split(":")
        guide[key] = {"names": {"en": en, "it": it}, "origin": origin, "home": home, "poison": int(poison),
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
album = {"photos": {}, "seen": {}, "asked": 0.0, "full": False, "lock": threading.Lock(), "guide": b"[]", "mark": "",
         "camellias": None, "tried": {}}
PHOTO_FOLDER = KEEP / "tree-id-photos"
KEEP_FREE = 12_000_000          # that folder is small in a container, and updates need room there too
fetching = threading.BoundedSemaphore(4)


def first_photos(slot):
    """The trees that grow here come first, in case there's no room for all."""
    ranked = sorted(GUIDE.values(), key=lambda entry: "MW".find(entry["origin"] or "-"))
    return [entry["files"][slot][0] for entry in ranked if entry["files"][slot]]


def flower_files():
    """The numbers of the pictures on Commons, for every camellia that has any."""
    files = [[file for file in entry["files"] if isinstance(file, str)] for entry in [*WILD, *CAMELLIAS]]
    return [numbers for numbers in files if numbers]


def main_photos():
    """The first picture of every tree and camellia, for the lists. The most useful ones come first."""
    camellias = [files[0] for files in flower_files()]
    main = [*first_photos("leaf"), *camellias, *first_photos("tree"), *first_photos("fruit"), *first_photos("bark")]
    if KEEP != WORK:                # on a disk there's room for the others too
        main += [n for entry in GUIDE.values() for files in entry["files"].values() for n in files[1:]]
        main += [n for files in flower_files() for n in files[1:]]
    return list(dict.fromkeys(main))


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
    if width != 330 or wanted not in main_photos():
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


def picture_type(data):
    return "image/jpeg" if data[:2] == b"\xff\xd8" else "image/png" if data[:4] == b"\x89PNG" else ""


def gather_photos():
    """Runs in the background after every start."""
    for _ in range(10):                     # Wikimedia may refuse a part of so many questions
        guide_answer()
        if album["full"]:
            break
        time.sleep(PHOTO_PAUSE * 125)
    files = {*main_photos(), "about"}
    for old in PHOTO_FOLDER.glob("*.*") if PHOTO_FOLDER.is_dir() else []:
        if old.stem not in files or old.suffix not in (".jpg", ".json"):
            old.unlink(missing_ok=True)     # a picture that was replaced, or half of one
    wanted = main_photos()
    spare = [number for number in reversed(wanted) if (PHOTO_FOLDER / (number + ".jpg")).is_file()]
    for number in wanted:
        path = PHOTO_FOLDER / (number + ".jpg")
        if not path.is_file():
            # When it's full, the least important ones make room.
            while spare and shutil.disk_usage(PHOTO_FOLDER).free < KEEP_FREE + 60_000 and wanted.index(spare[0]) > wanted.index(number):
                (PHOTO_FOLDER / (spare.pop(0) + ".jpg")).unlink(missing_ok=True)
            photo_file(number, tries=4)
            if not path.is_file() and PHOTO_FOLDER.is_dir() and shutil.disk_usage(PHOTO_FOLDER).free < KEEP_FREE * 1.1:
                return print("No room for more pictures of the guide. The others come from Wikimedia.")
            time.sleep(PHOTO_PAUSE)
    print("The guide's pictures are ready.")


def guide_photos():
    """What Commons says about the pictures of the guide. It's asked once a week, and the
    answers are kept, so a restart doesn't ask it all again. Pictures that a new version
    brings are asked for at once."""
    wanted = {number for entry in GUIDE.values() for files in entry["files"].values() for number in files}
    wanted |= {number for files in flower_files() for number in files}
    notes, week = PHOTO_FOLDER / "about.json", 7 * 86400
    if not album["asked"]:
        try:
            if time.time() - notes.stat().st_mtime < week:
                kept = json.loads(notes.read_text("utf-8"))
                album["photos"].update({n: photo for n, photo in kept.items() if n in wanted})
                album["asked"] = notes.stat().st_mtime
        except (OSError, ValueError):
            pass
    missing = wanted - album["photos"].keys()
    album["full"] = len(missing) <= len(wanted) * 0.03      # a few may be deleted one day
    since, tried = time.time() - album["asked"], album["tried"]
    fresh = [number for number in missing if not album["full"] or tried.get(number, 0) < 3]
    if since > week or (fresh and (since > 100 or any(number not in tried for number in fresh))):
        numbers = sorted(wanted if since > week else fresh)
        tried.update({number: tried.get(number, 0) + 1 for number in numbers})
        with ThreadPoolExecutor(3) as pool:
            for found in pool.map(numbered_photos, [numbers[i:i + 50] for i in range(0, len(numbers), 50)]):
                album["photos"].update(found)
        album["asked"], album["mark"], album["camellias"] = time.time(), "", None
        album["full"] = len(wanted - album["photos"].keys()) <= len(wanted) * 0.03
        print("Pictures for the guide: %d of %d" % (len(album["photos"]), len(wanted)))
        try:
            PHOTO_FOLDER.mkdir(exist_ok=True)
            half = notes.with_suffix(".%s" % uuid.uuid4().hex[:8])
            half.write_text(json.dumps(album["photos"]), "utf-8")
            half.replace(notes)
        except OSError:
            pass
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
                    for photo in sets[slot] if KEEP != WORK else sets[slot][:1] if numbers[:1] and numbers[0] in photos else []:
                        photo["small"] = "/photo/" + photo["id"]
                guide.append({**{k: v for k, v in entry.items() if k != "files"}, "key": key, "photos": sets})
            plain = json.dumps(guide, ensure_ascii=False, separators=(",", ":")).encode()
            album["guide"], album["mark"] = gzip.compress(plain, 7), '"%s"' % hashlib.sha256(plain).hexdigest()[:16]
        return album["guide"], album["mark"]


# --- Camellias -------------------------------------------------------------------
# 830 varieties come with the app: those with a free picture, and those in the Camellia Park of
# Locarno. So do the wild species. All others, about 23,000, are added as soon as the international
# register is loaded: for the list only their name, species and what the flower looks like.

def read_camellias(text):
    fields = ("id", "name", "also", "from", "ja", "year", "land", "color", "second", "pattern", "form", "size",
              "season", "scent", "park", "files")
    camellias = []
    for line in text.splitlines():
        if line and line[0] != "#":
            entry = dict(zip(fields, line.split("|"), strict=True))
            entry["files"] = entry["files"].split(",") if entry["files"] else []
            camellias.append(entry)
    return camellias


def read_wild(text):
    """The wild species. Their pictures come from Commons, "12", and from iNaturalist, "12.jpg:by-nc:Name"."""
    fields = ("name", "also", "color", "wide", "petals", "months", "scent", "tall", "high", "range", "en", "it", "files")
    wild = []
    for line in text.splitlines():
        if line and line[0] != "#":
            entry = dict(zip(fields, line.split("|"), strict=True))
            files = [file for file in entry.pop("files").split(";") if file]
            wild.append({"id": "w-" + entry["name"], **{k: v for k, v in entry.items() if v}, "from": entry["name"],
                         "wild": 1, "form": "1", "files": [file.rstrip("~") if file.rstrip("~").isdigit() else wild_photo(file) for file in files]})
            NO_FLOWER.update(file[:-1] for file in files if file[-1] == "~")
    return wild


def wild_photo(file):
    number, _, rest = file.partition(".")
    kind, licence, author = rest.split(":", 2)
    leaves = {"scan": 1} if licence.endswith("~") else {}          # no flower to see: not for the quiz
    licence = licence.rstrip("~")
    base = "https://inaturalist-open-data.s3.amazonaws.com/photos/%s/%%s.%s" % (number, kind)
    WILD_PICTURES.update({"i%s%s" % (number, size[0]): base % size for size in ("small", "medium", "large")})
    return {"id": "i" + number, "small": "/flower/i%sm" % number, "medium": "/flower/i%sl" % number, "large": "/flower/i%sl" % number,
            "far": base % "medium",
            "credit": "%s, %s, iNaturalist" % (author, "CC0" if licence == "0" else "CC " + licence.upper()),
            "page": "https://www.inaturalist.org/photos/" + number, **leaves}


WILD_PICTURES, NO_FLOWER = {}, set()       # the second: numbers on Commons


def camellia_answer():
    """The varieties in the list, compressed, and a mark that changes with them."""
    with album["lock"]:
        photos = guide_photos()
        if not album["camellias"]:
            rows = []
            for entry in [*CAMELLIAS, *WILD]:
                found = [dict(photos.get(file, {}) if isinstance(file, str) else file) for file in entry["files"]]
                for photo in found if KEEP != WORK else found[:1]:
                    if photo and "page" in photo and photo["id"] in photos:
                        photo["small"] = "/photo/" + photo["id"]
                for photo in found:
                    if photo.get("id") in NO_FLOWER:
                        photo["scan"] = 1
                rows.append({**{k: v for k, v in entry.items() if v and k != "files"}, "photos": [photo for photo in found if photo]})
            plain = json.dumps({"ours": rows, **register.table_of_others()}, ensure_ascii=False, separators=(",", ":")).encode()
            album["camellias"] = gzip.compress(plain, 7), '"%s"' % hashlib.sha256(plain).hexdigest()[:16]
        return album["camellias"]


@lru_cache(1)
def our_numbers():
    return {entry["id"] for entry in CAMELLIAS}


def simple(name):
    """Without accents, capitals, spaces and punctuation, so that a name is found however it's typed."""
    plain = unicodedata.normalize("NFD", name.casefold())
    return "".join(c for c in plain if c.isalnum())


# Reads colour, form, size and season out of the register's English descriptions.
FLOWER_COLORS = dict(pair.split(":") for pair in (
    "black:d|dark red:d|deep red:d|blood red:d|blackish red:d|maroon:d|very dark red:d|dark crimson:d|rose red:r|rosy red:r"
    "|pinkish red:r|pink red:r|purplish red:v|purple red:v|reddish purple:v|rose pink:p|rosy pink:p|reddish pink:p"
    "|lavender pink:p|purplish pink:v|orchid pink:p|orchid:v|salmon:p|coral:p|peach:p|apricot:p|flesh:l|blush pink:l"
    "|blush:l|pale pink:l|light pink:l|soft pink:l|shell pink:l|delicate pink:l|pinkish white:l|white tinged pink:l"
    "|creamy white:w|cream white:w|pure white:w|ivory:w|yellowish white:y|yellow:y|primrose:y|cream:w|white:w|scarlet:r"
    "|crimson:r|carmine:r|cherry pink:p|cherry red:r|cherry:r|cerise:r|vermilion:r|turkey red:r|orange red:r|red:r"
    "|magenta:v|lavender:v|violet:v|mauve:v|lilac:v|purple:v|pink:p|rose:p|rosy:p").split("|"))


def pattern(text, flags=re.I):
    return re.compile(text, flags | re.ASCII)


FLOWER = {
    "source": pattern(r"^[^:]{0,220}?(?:p\.\s?\d+|\d{4}|pl\.\s?\d+)[^:]{0,80}:\s"),
    "quoted": pattern(r"(^|[^A-Za-z])'[A-Z][^']*(?:'s [^']*)?'", 0),
    "plate": pattern(r"colou?r (?:plate|photo)[^.]*\.?"),
    "chart": pattern(r"R\.?H\.?S\.?[^.;,)]*[\d.]+[A-D]?", 0),
    "parent": pattern(r"\b(?:seedling|cross|sport|mutation|mutant|hybrid|derived|raised)\s+(?:of|from|between)\s+[^,.;:]*"),
    "person": pattern(r"(?:\b[A-Z][\w'-]+\s+)+[A-Z][\w'-]+", 0),
    "rose": pattern(r"rose[\s-]+(?:form|double|shaped)"),
    "formal": pattern(r"form(?:al)?[\s-]+double"),
    "end": pattern(r"([.;])\s+"),
    "others": pattern(r"\b(synonym|orthographic|sports?:|there is also|see also|also a variegated|different reading|erroneous)"),
    "parts": pattern(r"(?:\b(?!with\b|and\b|has\b|have\b)[\w-]+\s+){0,3}\b(?:stamens?|filaments?|anthers?|leaves|leaf|foliage|growth"
                     r"|buds?|style|pistil|stem|petaloids?|calyx|sepals?|veins?|veining|bark|bush|berr\w+)\b"
                     r"(?:\s+(?:is|are|with|of|have|has|and)\s+(?:[\w-]+[\s,]*){0,4})?"),
    "color": pattern(r"\b(" + "|".join(name.replace(" ", r"[\s-]+") for name in FLOWER_COLORS) + r")\b"),
    "pale": pattern(r"\b(pale|light|soft|delicate|faint\w*|blush)[\s,-]+(\w+[\s-]+)?$"),
    "deep": pattern(r"\b(dark|deep|black\w*)[\s,-]+(\w+[\s-]+)?$"),
    "striped": pattern(r"\b(strip|streak|fleck|speckl|dash|lined|pencil)"),
    "edged": pattern(r"\b(border|margin|edge|picotee|rim|fring)\w*\s+(?:\w+\s+){0,2}(?:in |of |with )?"
                     r"(?:white|pink|red|rose|deep|pale|dark|crimson)|(?:white|pink|red|rose)\s+(?:border|margin|edge|picotee|rim)"),
    "blotched": pattern(r"\b(blotch|splash|marbl|spott|moir|mottl)|variegated (?:with |by )?(?:white|red|pink|rose)"
                        r"|(?:white|red|pink|rose) variegat"),
    "wide": pattern(r"(\d+(?:[.,]\d+)?)(?:\s*(?:cm)?\s*(?:-|\u2013|to|~)\s*(\d+(?:[.,]\d+)?))?\s*cm\.?\s*(?:in\s+)?"
                    r"(?:diameter|across|dia\b|diam|wide|in width|x\s*\d+(?:[.,]\d+)?\s*cm\.?\s*(?:deep|in depth|high))"),
    "size": pattern(r"\b(very large|large|medium|small|miniature)\b(?:\s*(?:to|-)\s*(?:very )?\w+)?[\s,-]*(?:sized?|flower\w*|bloom\w*"
                    r"|FORMAL|ROSEFORM|semi|single|double|peony|anemone"
                    r"|(?:\w+[\s,]+){0,3}(?:pink|red|white|rose|crimson|scarlet|flower|bloom)\w*)"),
    "season": pattern(r"\b(very early|early|mid[\s-]*season|late|very late)\b(?:\s*(?:to|-|and)\s*(?:the\s+)?"
                      r"(very late|late|mid[\s-]*season|early))?"),
    "scent": pattern(r"\b(fragran|scent|perfum)"),
    "noscent": pattern(r"(?:no|not|without|lacks?|slight\w*|faint\w*)\s+(?:\w+\s+)?(?:fragran|scent|perfum)|unscented"),
}
FLOWER_FORMS = [(pattern(r"\b(?:" + words + ")"), form) for words, form in (
    ("FORMAL|imbricat", "f"), ("ROSEFORM", "r"), (r"incomplete[\s-]+double|semi[\s-]*double", "s"),
    (r"paeony|peony|paeoni\w*|informal double|elegans form", "p"), (r"anemon\w*", "a"), ("single", "1"),
    ("tubular|trumpet|wabisuke", "1"), ("double", "d"))]


def flower_facts(text, name):
    """Colour, second colour, pattern, form, size, season (two places) and scent, one letter each or "-"."""
    look = FLOWER
    text = " " + " ".join(re.sub("[\u2018\u2019\u00b4`]", "'", text).split())
    text = look["source"].sub(" ", text, count=1)
    text = look["chart"].sub(" ", look["plate"].sub(" ", look["quoted"].sub(r"\1 X ", text)))
    text = look["person"].sub(" X ", look["parent"].sub(" # ", text))
    text = look["formal"].sub("FORMAL", look["rose"].sub("ROSEFORM", text))
    parts = [part for part in look["end"].sub("\\1\n", text).split("\n") if not look["others"].search(part)]
    body = " ".join(look["parts"].sub(" # ", part) for part in parts)
    colors = []
    for found in look["color"].finditer(body):
        color, before = FLOWER_COLORS[re.sub(r"[\s-]+", " ", found[1].lower())], body[max(0, found.start() - 24):found.start()]
        if color == "p" and look["pale"].search(before):
            color = "l"
        if color == "r" and look["deep"].search(before):
            color = "d"
        if not colors or colors[-1] != color:
            colors.append(color)
        if len(colors) > 3:
            break
    kind = "s" if look["striped"].search(body) else "e" if look["edged"].search(body) else \
        "b" if look["blotched"].search(body) or "variegat" in name.lower() else ""
    forms = [(found.start(), n, form) for n, (words, form) in enumerate(FLOWER_FORMS) if (found := words.search(body))]
    size, wide = "", look["wide"].search(text)
    if wide and not re.search("leaf|leaves", text[max(0, wide.start() - 45):wide.start()], re.I):
        across = [float(number.replace(",", ".")) for number in wide.groups() if number]
        across = sum(across) / len(across)
        size = next((letter for limit, letter in ((6, "m"), (7.5, "s"), (10, "M"), (12.5, "L"), (25, "V")) if across < limit), "")
    if not size and (found := look["size"].search(body)):
        size = {"very large": "V", "large": "L", "medium": "M", "small": "s", "miniature": "m"}[found[1].lower()]
    when = look["season"].search(" ".join(part for part in parts if re.search("bloom|flower|season", part, re.I)))
    season = "".join(dict.fromkeys("e" if "early" in word.lower() else "l" if "late" in word.lower() else "m"
                                   for word in when.groups() if word)) if when else ""
    scent = look["scent"].search(body) and not look["noscent"].search(body)
    return "".join(letter or "-" for letter in (colors[0] if colors else "", colors[1] if kind and len(colors) > 1 else "", kind,
                                                min(forms)[2] if forms else "", size, season[:1], season[1:], "y" if scent else ""))


class Register:
    """The international register: about 23,900 varieties with what was published about each,
    and 21,000 other names. It's fetched once and kept in the temporary folder."""
    FIELDS = ("id", "name", "from", "ja", "text", "year", "land", "gone", "mean")
    COLUMNS = ("CultivarId", "CultivarEpithet", "SpeciesOrCombination", "JapaneseName", "DescriptionEn",
               "YearPublished", "Country", "IsExtinct", "Meaning", "CultivarType", "DefaultPhoto")

    def __init__(self):
        self.rows, self.names, self.places, self.others = [], [], {}, []

    @staticmethod
    def table(text, columns):
        lines = [line.split("\t") for line in text.lstrip("\ufeff").replace("\r\n", "\n").split("\n")]
        places = [lines[0].index(name) for name in columns]
        return [[" ".join(line[place].split()) for place in places] for line in lines[1:] if len(line) == len(lines[0])]

    def read(self, cultivars, synonyms):
        """Fills the register. Every name leads to the place of its variety."""
        rows = self.table(cultivars, self.COLUMNS)
        named = {row[1]: place for place, row in enumerate(rows)}
        names = [(simple(row[1]), place, "") for place, row in enumerate(rows)]
        for other, name in self.table(synonyms, ("Synonym", "CultivarEpithet")):
            if name in named and simple(other) != simple(name):
                names.append((simple(other), named[name], other))
        self.places = {row[0]: place for place, row in enumerate(rows)}
        self.names, self.rows = names, rows
        album["camellias"] = None
        # The website has photographs of most varieties from China and Japan, but of few others.
        flowers.likely = {row[0] for row in rows if row[6] in ("China", "Japan")}
        flowers.learn((row[0], row[10]) for row in rows if row[10])
        flowers.enlist([(row[0], row[1]) for row in rows])

    def describe(self, facts=None):
        """What each flower looks like. That takes a few seconds, so it's done once and kept."""
        ours = our_numbers()
        facts = facts or [flower_facts(row[4], row[1]) for row in self.rows]
        self.others = [(row, fact) for row, fact in zip(self.rows, facts) if row[0] not in ours]
        album["camellias"] = None
        return facts

    def table_of_others(self):
        """The varieties that don't come with the app, short enough for a phone: number, name,
        place in the list of species, and what the flower looks like."""
        kinds = list(dict.fromkeys(row[2] for row, _ in self.others))
        places = {kind: str(place) for place, kind in enumerate(kinds)}
        return {"kinds": kinds, "others": "\n".join("\t".join((row[0], row[1], places[row[2]], fact)) for row, fact in self.others)}

    def load(self):
        """Runs in the background after every start."""
        kept = KEEP / "tree-id-camellias.gz"
        for wait in (0, 60, 600, 3600, 6 * 3600):
            time.sleep(wait)
            try:
                texts = json.loads(gzip.decompress(kept.read_bytes()))
                self.read(*texts[:2])
                break
            except (OSError, EOFError, ValueError, zlib.error):
                pass
            try:
                texts = []
                for part, md5 in REGISTER_MD5.items():
                    request = urllib.request.Request(REGISTER_URL % part, headers={"User-Agent": AGENT})
                    with urllib.request.urlopen(request, timeout=60, context=TLS) as reply:
                        data = reply.read(30_000_000)
                    if hashlib.md5(data).hexdigest() != md5:
                        raise ValueError("%s isn't the expected file" % part)
                    texts.append(data.decode("utf-8-sig"))
                self.read(*texts)
            except (OSError, ValueError) as err:
                print("Can't get the register of camellias: %s" % err)
                continue
            self.keep(kept, texts)
            break
        if self.rows:
            notes, code = KEEP / "tree-id-flowerfacts.json", hashlib.sha256(json.dumps(
                [3, FLOWER_COLORS, [part.pattern for part in FLOWER.values()]]).encode()).hexdigest()
            try:
                facts = json.loads(notes.read_text("utf-8"))
                facts = facts["facts"] if facts["code"] == code and len(facts["facts"]) == len(self.rows) else None
            except (OSError, ValueError, KeyError, TypeError):
                facts = None
            if facts:
                self.describe(facts)
            else:
                facts = self.describe()
                try:
                    notes.write_text(json.dumps({"code": code, "facts": facts}), "utf-8")
                except OSError:
                    pass
            print("The register of camellias is ready: %d varieties." % len(self.rows))

    def keep(self, path, texts):
        """Only the columns that are used, so that it stays small."""
        table = lambda text, columns: "\n".join("\t".join(row) for row in [columns, *self.table(text, columns)])
        packed = gzip.compress(json.dumps([table(texts[0], self.COLUMNS), table(texts[1], ("Synonym", "CultivarEpithet"))],
                                          ensure_ascii=False).encode(), 6)
        try:
            if shutil.disk_usage(KEEP).free > KEEP_FREE / 2 + len(packed):     # the pictures leave room
                half = path.with_suffix(".new")
                half.write_bytes(packed)
                half.replace(path)
        except OSError:
            pass

    def entry(self, place, also=""):
        found = {"also": also, "photos": flowers.photos(self.rows[place][0])}
        return {k: v for k, v in [*zip(self.FIELDS, self.rows[place]), *found.items()] if v}

    def find(self, words, limit=40):
        """The closest names first: the same one, then those that start like it."""
        words, found = simple(words), {}
        if len(words) >= 2:
            for name, place, also in self.names:
                if words in name:
                    rank = (name != words, not name.startswith(words), bool(also), name)
                    if place not in found or rank < found[place][0]:
                        found[place] = rank, also
        best = sorted(found, key=lambda place: found[place][0])
        return {"all": len(self.rows), "found": len(best), "rows": [[self.rows[place][0], found[place][1]] for place in best[:limit]]}


register = Register()


# --- The register's photographs ----------------------------------------------------
# Most varieties have no free picture, but the register's website shows photographs of them.
# They belong to the people who took them, so the page shows the name and a link, and small
# copies are kept only on this server, for the few people who have its access code.

FLOWER_FOLDER = KEEP / "tree-id-flowers"
FLOWER_PAUSE = float(os.environ.get("TREE_ID_FLOWER_PAUSE") or 1.0)     # seconds between two pictures


class Flowers:
    ADDRESS = r"https://file\d*\.iflora\.cn/Upload/[\w/-]+\.(?:jpe?g|png)"
    SCAN = re.compile(r"^book\b|^\d{4}_|journal|iconograph|catalogue|yearbook|\b1[5-8]\d\d\b", re.I)
    KEEP = 180 * 86400          # seconds until a variety is looked up again
    # The register's file of 2020 has a photograph for 1,446 varieties, at addresses that moved since.
    MOVED = {"dna.iflora.cn:10001": 4, "dna.iflora.cn:10000": 3, "o2i.kib.ac.cn:10001": 2, "o2i.kib.ac.cn:10000": 1}

    def __init__(self):
        self.known, self.large = {}, {}     # variety -> [when, photographs]; photograph -> its large version
        self.todo, self.tries = deque(), {}
        self.urgent, self.bell = {}, threading.Condition()
        self.rest, self.failures, self.new = 0.0, 0, 0
        self.start = uuid.uuid4().hex[:6]
        self.early = {}                     # variety -> address in the register's file, without the name of its author
        self.where, self.bad = {}, set()    # name of a picture's file -> its address; those that aren't there any more
        self.loading = threading.BoundedSemaphore(6)
        self.here = None                    # names of the pictures in our folder
        self.likely = set()                 # varieties that probably have a photograph

    @classmethod
    def read(cls, answer, most=4):
        """The best photographs of a variety, as [number, address, by]. The one that the register
        chose comes first, then those of other people. Pages of old books only if there's nothing else."""
        rows = []
        for row in answer["data"]:
            by = " ".join(html.unescape(str(row.get("CopyRight") or "")).split())
            if row.get("IsPublic", True) and re.fullmatch(cls.ADDRESS, str(row["ImageUrl"]), re.I) \
                    and re.fullmatch(r"[0-9a-f-]{36}", str(row["Id"])):
                poor = 2 if cls.SCAN.search(by) else int(not by or (row.get("ImageWidth") or 999) < 350)
                rows.append((poor, not row.get("IsDefaultPhoto"), [row["Id"], row["ImageUrl"], by]))
        rows.sort(key=lambda row: row[:2])
        if any(row[0] < 2 for row in rows):
            rows = [row for row in rows if row[0] < 2]
        best, people = [], set()
        for again in (False, True):
            for _, _, photo in rows:
                if photo not in best and (again or photo[2] not in people):
                    best.append(photo)
                    people.add(photo[2])
        return best[:most]

    @staticmethod
    def file(address):
        """The name of a picture's file, which is a long random number. Large ones get an "l"."""
        return address.rsplit("/", 1)[1].rsplit(".", 1)[0].lower() + ("l" if "/S/" in address else "")

    def place(self, address):
        """The address of our own copy."""
        self.where[self.file(address)] = address
        return "/flower/" + self.file(address)

    @staticmethod
    def credit(by):
        return re.sub(r"^(\d{4})_\s*(.+)$", r"\2, \1", re.sub(r"^book\s*[:\uff1a]\s*", "", by, flags=re.I))

    def first(self, variety, start=""):
        """The best photograph of a variety, as (name, address, by), or None. With the start of a
        name it's that one, if it's still there."""
        early = self.early.get(variety)
        found = [(self.file(address), address, by) for _, address, by in self.known.get(variety, (0, []))[1]]
        found = [photo for photo in found or ([(self.file(early), early, None)] if early else []) if photo[0] not in self.bad]
        return next((photo for photo in found if photo[0].startswith(start)), found[0] if found else None)

    def brief(self, variety):
        """The same for the list: start of the name, author, and 1 if the author isn't known yet, or 2 for a page of a book."""
        photo = self.first(variety)
        if photo:
            name, _, by = photo
            return [name[:4], self.credit(by or ""), 1 if by is None else 2 if self.SCAN.search(by) else 0]

    def rank(self, item):
        """Who is looked up first: those that come with the app, those whose author is missing, those that
        probably have a photograph, and then all others."""
        return 0 if item[0] in our_numbers() else 1 if item[0] in self.early else 2 if item[0] in self.likely else 3

    def photos(self, variety):
        """What the page needs to show them. "far" is where the register has it."""
        found = []
        for number, address, by in self.known.get(variety, (0, []))[1]:
            scan = {"scan": 1} if self.SCAN.search(by) else {}
            by = self.credit(by)
            large = self.large.get(number)
            found.append({"small": self.place(address), "far": address, "register": number, "credit": by,
                          "page": FLOWERS_URL + "/Photos/Detail?id=" + number, **scan,
                          **({"medium": self.place(large), "large": self.place(large)} if large else {})})
        early = self.early.get(variety)
        if not found and early and self.file(early) not in self.bad:
            found.append({"small": self.place(early), "far": early, "early": 1})
        return found

    def learn(self, addresses):
        """Takes the photographs that the register's file already knows: (variety, address)."""
        for variety, address in addresses:
            old = re.fullmatch(r"https?://([\w.:]+)(/Upload/[\w/-]+\.(?:jpe?g|png))", address, re.I)
            if old and old[1] in self.MOVED:
                self.early[variety] = "https://file%d.iflora.cn%s" % (self.MOVED[old[1]], old[2])
                self.place(self.early[variety])
        with self.bell:
            self.todo = deque(sorted(self.todo, key=self.rank))

    def picture(self, name):
        """The bytes of a picture, from our folder or else from the register, or None."""
        path = FLOWER_FOLDER / (name + ".jpg")
        if path.is_file():
            return path.read_bytes()
        address = self.where.get(name) or WILD_PICTURES.get(name)
        if not address or name in self.bad:
            return None
        with self.loading:
            if path.is_file():              # someone else asked for it meanwhile
                return path.read_bytes()
            try:
                request = urllib.request.Request(address, headers={"User-Agent": AGENT})
                with urllib.request.urlopen(request, timeout=20, context=TLS) as reply:
                    data = reply.read(3_000_000)
            except urllib.error.HTTPError as err:
                if err.code in (404, 410):
                    self.bad.add(name)
                return None
            except OSError as err:
                print("No picture %s: %s" % (address, err))
                return None
        if picture_type(data) == "":
            self.bad.add(name)
            return None
        try:
            FLOWER_FOLDER.mkdir(exist_ok=True)
            if shutil.disk_usage(FLOWER_FOLDER).free > KEEP_FREE + len(data):
                half = path.with_suffix(".%s" % uuid.uuid4().hex[:8])
                half.write_bytes(data)
                half.replace(path)
                self.stored().add(name)
        except OSError:
            pass
        return data

    def stored(self):
        """The names of the pictures in our folder."""
        if self.here is None:
            self.here = {path.stem for path in FLOWER_FOLDER.glob("*.jpg")} if FLOWER_FOLDER.is_dir() else set()
        return self.here

    def listed(self):
        """The varieties of the list without a free picture."""
        return [entry["id"] for entry in CAMELLIAS if not entry["files"]] + [row[0] for row, _ in register.others]

    def wanted(self):
        """The names of all pictures in the list, with the address of each."""
        names = {name: address for name, address in WILD_PICTURES.items() if name.endswith("m")}
        for photo in map(self.first, self.listed()):
            if photo:
                names[photo[0]] = photo[1]
        return names

    def ready(self):
        """How many of them are here, how many could be, and how many varieties are still to be looked up."""
        names = self.wanted()
        return [len(names.keys() & self.stored()), len(names), len(self.todo)]

    def collect(self):
        """Runs in the background after every start, and gets the first picture of every variety."""
        refused, rest = {}, {}              # for each website: failures in a row, and until when it's left alone
        while True:
            for name, address in self.wanted().items():
                self.where.setdefault(name, address)
                site = urllib.parse.urlsplit(address).hostname.split(".", 1)[1]
                if name not in self.stored() and name not in self.bad and time.monotonic() > rest.get(site, 0):
                    if shutil.disk_usage(KEEP).free < KEEP_FREE * 1.1:
                        return print("No room for more pictures of camellias. The others are fetched when they're needed.")
                    refused[site] = 0 if self.picture(name) or name in self.bad else refused.get(site, 0) + 1
                    if refused[site] >= 5:
                        rest[site] = time.monotonic() + min(60 * 2 ** (refused[site] - 5), 3600)
                    time.sleep(FLOWER_PAUSE)
            time.sleep(30)

    def visit(self, path, **query):
        request = urllib.request.Request(FLOWERS_URL + path + "?" + urllib.parse.urlencode(query, quote_via=urllib.parse.quote),
                                         headers={"User-Agent": AGENT})
        with urllib.request.urlopen(request, timeout=20, context=TLS) as reply:
            return reply.read(3_000_000).decode("utf-8", "replace")

    def work(self, kind, key, name):
        if kind == "list":
            answer = json.loads(self.visit("/Cutivars/SearchPhotosList", latin=name, page=1))
            self.known[key] = [int(time.time()), self.read(answer)]
        else:
            shown = re.search(r'og:image"\s+content="(%s)"' % self.ADDRESS, self.visit("/Photos/Detail", id=key), re.I)
            self.large[key] = shown[1] if shown else ""

    def step(self):
        """Makes one visit. A person who waits goes before the round through all varieties."""
        with self.bell:
            if not self.urgent and (not self.todo or time.monotonic() < self.rest):
                self.save(1)
                self.bell.wait(60)
            if self.urgent:
                (kind, key), (name, done) = next(iter(self.urgent.items()))
            elif self.todo and time.monotonic() >= self.rest:
                kind, (key, name), done = "list", self.todo.popleft(), None
            else:
                return
        if key not in (self.known if kind == "list" else self.large):
            try:
                self.work(kind, key, name)
                self.failures = 0
                self.new += 1
                self.save(20 if len(self.known) < 3000 else 100)
            except (OSError, ValueError, KeyError, TypeError) as err:
                self.failures += 1
                self.rest = time.monotonic() + min(60 * 4 ** (self.failures - 1), 3600)
                print("No answer from the camellia register about %s: %s" % (name or key, err))
                self.tries[key] = self.tries.get(key, 0) + 1
                if not done and self.tries[key] < 3:
                    with self.bell:
                        self.todo.append((key, name))
            time.sleep(FLOWERS_PAUSE)
        if done:
            with self.bell:
                self.urgent.pop((kind, key), None)
            done.set()

    def ask(self, kind, key, name="", wait=30):
        """For a variety that someone is looking at."""
        with self.bell:
            if time.monotonic() < self.rest or len(self.urgent) > 20:
                return
            done = self.urgent.setdefault((kind, key), (name, threading.Event()))[1]
            self.bell.notify()
        done.wait(wait)

    def recall(self):
        try:
            kept = json.loads((KEEP / "tree-id-flowers.json").read_text("utf-8"))
            self.known, self.large = kept["known"], kept["large"]
        except (OSError, ValueError, KeyError, TypeError):
            pass
        old = time.time() - self.KEEP
        self.known = {key: value for key, value in self.known.items() if value[0] > old}
        for address in [photo[1] for value in self.known.values() for photo in value[1]] + [large for large in self.large.values() if large]:
            self.place(address)
        entries = sorted((entry for entry in CAMELLIAS if not entry["files"]), key=lambda entry: not entry["park"])
        with self.bell:
            others, self.todo = list(self.todo), deque()        # the register may have been faster
        self.enlist([(entry["id"], entry["name"]) for entry in entries])
        self.enlist(others)

    def enlist(self, varieties):
        """Adds varieties to the round."""
        with self.bell:
            waiting = {key for key, _ in self.todo}
            self.todo.extend(item for item in varieties if item[0] not in self.known and item[0] not in waiting)
            self.todo = deque(sorted(self.todo, key=self.rank))
            self.bell.notify()

    def prefer(self, keys):
        """Those on someone's screen come first."""
        with self.bell:
            first = [item for item in self.todo if item[0] in keys]
            if first:
                self.todo = deque(first + [item for item in self.todo if item[0] not in keys])

    def news(self, since):
        """The first photograph of each variety, or only of those that were looked up after that point."""
        start, _, at = since.partition(".")
        mark, known = self.start + ("b" if self.early else "a"), list(self.known.items())
        if start == mark and at.isdigit():
            ids = [key for key, _ in known[int(at):]]
        else:
            ids = list(dict.fromkeys(self.listed() + [key for key, _ in known]))
        photos = {key: self.brief(key) for key in ids}
        return {"since": "%s.%d" % (mark, len(known)), "left": len(self.todo), "all": len(CAMELLIAS) + len(WILD) + len(register.others),
                "none": [key for key, found in photos.items() if not found and key in self.known],
                "photos": {key: found for key, found in photos.items() if found}}

    def save(self, enough):
        if self.new < enough:
            return
        self.new = 0
        path = KEEP / "tree-id-flowers.json"
        kept = json.dumps({"known": self.known, "large": self.large}, ensure_ascii=False, separators=(",", ":")).encode()
        try:
            if shutil.disk_usage(KEEP).free > KEEP_FREE / 2 + len(kept):
                half = path.with_suffix(".new")
                half.write_bytes(kept)
                half.replace(path)
        except OSError:
            pass

    def run(self):
        """Runs in the background after every start."""
        self.recall()
        print("Photographs of camellias: %d varieties known, %d to look up." % (len(self.known), len(self.todo)))
        while True:
            self.step()


flowers = Flowers()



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
    if len(album["seen"]) > 9000:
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

def today():
    return int(time.time() // 86400)            # in UTC, when Pl@ntNet starts a new day too


class Lock:
    """One shared code. A device that entered it gets a cookie of its own that lasts a year.

    The cookie holds a number for the device and the day it signed in. It's signed with
    the Pl@ntNet key too, so knowing the code isn't enough to make one. Changing the code
    or the key signs everybody out.
    """

    def __init__(self, code, secret=""):
        self.code = self.clean(code)
        self.secret = hmac.new(self.code.encode(), ("tree-id devices " + secret).encode(), hashlib.sha256).digest()
        # The one cookie that all devices shared until December 2026. It's swapped for a new one.
        self.token = hmac.new(self.code.encode(), b"tree-id session 1", hashlib.sha256).hexdigest()
        self.misses, self.guard = deque(), threading.Lock()

    @staticmethod
    def clean(code):
        return str(code).strip().casefold()     # phones like to add capitals

    def sign(self, words):
        return hmac.new(self.secret, words.encode(), hashlib.sha256).hexdigest()

    def new_cookie(self):
        words = "%s.%d" % (uuid.uuid4().hex, today())
        return "treeid=%s.%s; Path=/; Max-Age=31536000; HttpOnly; SameSite=Lax" % (words, self.sign(words)) \
            + ("; Secure" if SERVER_MODE else "")

    def device(self, cookie_header):
        """Returns (number of the device, day it signed in), or None if it isn't allowed in.
        The number is empty when there's no code: then it's a PC with its own key."""
        if not self.code:
            return "", 0
        try:
            cookie = SimpleCookie(cookie_header or "").get("treeid")
        except CookieError:
            return None
        if not cookie:
            return None
        if hmac.compare_digest(cookie.value.encode(), self.token.encode()):
            return "old", today()
        words, _, signature = cookie.value.rpartition(".")
        if not hmac.compare_digest(signature.encode(), self.sign(words).encode()):
            return None
        number, _, day = words.partition(".")
        return number, int(day)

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


class Enough(Exception):
    """This device has asked too much today."""


class Tally:
    """Counts today's requests of each device. The numbers are also kept in the temporary
    folder, so an update of the app doesn't forget them."""

    def __init__(self, path=None):
        self.path, self.guard = path, threading.Lock()
        self.today = self.empty()
        try:
            kept = json.loads(path.read_text("utf-8"))
            if kept.keys() == self.today.keys() and isinstance(kept["used"], dict):
                self.today = kept
        except (AttributeError, OSError, ValueError):
            pass

    @staticmethod
    def empty():
        return {"day": today(), "used": {}, "new": 0, "left": None}

    @staticmethod
    def is_new(device):
        return today() - device[1] < NEW_DAYS

    def turn(self):
        if self.today["day"] != today():
            self.today = self.empty()

    def take(self, device):
        """Counts one request. Returns None, or why Pl@ntNet can't be asked any more: "device"
        or "new". Then FlorID still answers, but not without end either."""
        if not device[0]:
            return None
        with self.guard:
            self.turn()
            used, shared = self.today["used"].get(device[0], 0), self.today["new"] if self.is_new(device) else 0
            if max(used, shared) >= 2 * DEVICE_LIMIT:
                raise Enough
            self.today["used"][device[0]] = used + 1
            self.today["new"] += self.is_new(device)
            if max(used, shared) == DEVICE_LIMIT:
                print("%s used all %d Pl@ntNet requests for today." % (
                    "A device" if used == DEVICE_LIMIT else "The new devices together", DEVICE_LIMIT))
            try:
                if self.path:
                    half = self.path.with_suffix(".new")
                    half.write_text(json.dumps(self.today), "utf-8")
                    half.replace(self.path)
            except OSError:
                pass
        return "device" if used >= DEVICE_LIMIT else "new" if shared >= DEVICE_LIMIT else None

    def left(self, device):
        """What's left today: for everyone, as Pl@ntNet said last, and for this device."""
        with self.guard:
            self.turn()
            used = max(self.today["used"].get(device[0], 0), self.today["new"] if self.is_new(device) else 0)
            return {"left": self.today["left"], "mine": max(0, DEVICE_LIMIT - used) if device[0] else None,
                    "limit": DEVICE_LIMIT}


tally = Tally()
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
        try:
            self.wfile.write(content)
        except (BrokenPipeError, ConnectionResetError):     # the phone went on to something else
            self.close_connection = True

    def send_json(self, status, value):
        self.send(status, json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode(), "application/json")

    def send_kept(self, content, mark):
        """Something big that the browser keeps and only checks again."""
        if self.headers.get("If-None-Match") == mark:
            self.send_response(304)
            self.send_header("ETag", mark)
            self.end_headers()
        else:
            packed = "gzip" in self.headers.get("Accept-Encoding", "")
            self.send(200, content if packed else gzip.decompress(content), "application/json", keep="private, no-cache",
                      extra={"ETag": mark, **({"Content-Encoding": "gzip"} if packed else {})})

    def device(self):
        return lock.device(self.headers.get("Cookie"))

    def do_GET(self):
        path, _, query = self.path.partition("?")
        device = self.device()
        if path == "/":
            page = PAGE.replace("__VERSION__", version(OWN_FILE)) if device else LOGIN
            self.send(200, page.encode("utf-8"), "text/html; charset=utf-8",
                      lock.new_cookie() if device and device[0] == "old" else None)
        elif path == "/icon.png":
            self.send(200, b64decode(ICON), "image/png")
        elif path == "/manifest.json":
            self.send_json(200, {"name": "Tree ID", "short_name": "Tree ID", "start_url": "/",
                                 "display": "standalone", "background_color": "#e9eee9",
                                 "theme_color": "#e9eee9",
                                 "icons": [{"src": "/icon.png", "sizes": "180x180", "type": "image/png"}]})
        elif not device:
            self.send_json(401, {"error": "login"})
        elif path == "/version":
            ready = sum(1 for _ in PHOTO_FOLDER.glob("*.jpg")) if PHOTO_FOLDER.is_dir() else 0
            self.send_json(200, {"version": version(OWN_FILE), **tally.left(device),
                                 "ready": ready, "all": len(main_photos()), "lasting": KEEP != WORK, "flowers": flowers.ready()})
        elif re.fullmatch(r"/photo/\d{1,12}(/960)?", path):
            number, large = path[7:].partition("/")[::2]
            data = photo_file(number, 960 if large else 330)
            if data:
                self.send(200, data, "image/jpeg", keep="private, max-age=7776000, immutable")
            else:
                self.send(503, b"Try again", "text/plain")
        elif re.fullmatch(r"/flower/([0-9a-f-]{36}l?|i\d{1,12}[ml]|c\d{1,8}-[\w-]{4})", path):
            name = path[8:]
            if name[0] == "c" and len(name) < 20:       # the first one of a variety
                photo = flowers.first(*name[1:].split("-", 1))
                name = photo[0] if photo else ""
                if photo:
                    flowers.where[name] = photo[1]
            data = flowers.picture(name) if name else None
            if data:
                self.send(200, data, picture_type(data), keep="private, max-age=7776000, immutable")
            else:
                self.send(503, b"Try again", "text/plain")
        elif path == "/guide":
            self.send_kept(*guide_answer())
        elif path == "/camellias":
            self.send_kept(*camellia_answer())
        elif path == "/register":
            query = urllib.parse.parse_qs(query)
            if "id" in query:
                place = register.places.get(query["id"][0])
                self.send_json(200, {"ready": bool(register.rows), **({} if place is None else register.entry(place))})
            else:
                self.send_json(200, register.find(query.get("q", [""])[0][:60]))
        elif path == "/flowers":
            query = {key: values[0] for key, values in urllib.parse.parse_qs(query).items()}
            if "id" in query:
                return self.send_flowers(query["id"], query.get("large", ""))
            if "want" in query:
                flowers.prefer(set(query["want"].split(",")[:60]))
            self.send_json(200, flowers.news(query.get("since", "")))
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

    def send_flowers(self, number, large):
        """The register's photographs of a variety. "large" is the place of one that's shown big."""
        place = register.places.get(number)
        name = next((entry["name"] for entry in CAMELLIAS if entry["id"] == number), "") or (
            register.rows[place][1] if place is not None else "")
        if not name:
            return self.send_json(404, {"error": "request"})
        if number not in flowers.known:
            flowers.ask("list", number, name)
        photos = flowers.photos(number)
        if large in ("0", "1", "2", "3") and int(large) < len(photos):
            key = photos[int(large)].get("register")
            if key and key not in flowers.large:
                flowers.ask("photo", key)
            photos = flowers.photos(number)
        self.send_json(200, {"photos": photos, "known": number in flowers.known})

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
        device = self.device()
        if not device:                          # before reading any photos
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
            data = json.loads(body)
            result = identify(data, device) if self.path == "/identify" else recount(data)
        except Enough:
            return self.send_json(429, {"error": "enough"})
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
        print("A new device signed in.")
        self.send(200, b"{}", "application/json", lock.new_cookie())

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
    assert len(GUIDE) > 600 and all(len(e["en"]) == len(e["it"]) == len(e["files"]) == 4 for e in GUIDE.values())
    assert all(not e["like"] or e["like"] in GUIDE for e in GUIDE.values())
    assert len(CAMELLIAS) > 800 and len({entry["id"] for entry in CAMELLIAS}) == len(CAMELLIAS)
    book = Register()
    book.read("\t".join(book.COLUMNS) + "\n7\tT\u014djitsu-no-yuki\tC. japonica\t\tWhite.\t1900\tJapan\tno\tSnow\tFor Ornamental\tx",
              "Synonym\tCultivarEpithet\nLe\u00f3n's\tT\u014djitsu-no-yuki")
    book.describe()
    assert book.find("tojitsu no")["rows"][0][0] == "7" and book.find("leons")["rows"][0][1] and book.entry(0)["mean"] == "Snow"
    assert book.table_of_others() == {"kinds": ["C. japonica"], "others": "7\tT\u014djitsu-no-yuki\t0\tw-------"}
    assert flower_facts("Large, deep red, blotched white, peony form flowers, 10 cm across. Blooms early to late.", "X") == "dwbpLel-"
    assert len(WILD) > 110 and sum(1 for entry in WILD if entry["files"]) > 70
    photo = lambda n, by, first=False: {"Id": "%036d" % n, "ImageUrl": "https://file1.iflora.cn/Upload/2021/1/20/T/a-%d.JPG" % n,
                                       "CopyRight": by, "IsDefaultPhoto": first}
    best = Flowers.read({"data": [photo(1, "Book: 2007_X", True), photo(2, "Ren&#233; Y"), photo(3, "Ren&#233; Y"), photo(4, "Z")]})
    assert [int(row[0]) for row in best] == [2, 4, 3] and best[0][2] == "Ren\u00e9 Y"
    book = Flowers()
    book.learn([("9", "http://o2i.kib.ac.cn:10001/Upload/2019/4/28/T/8dc00bbf-e0d7-4702-be41-4591dfb19cba.jpg"), ("8", "http://localhost/x.jpg")])
    assert book.photos("9")[0]["far"].startswith("https://file2.iflora.cn/Upload/2019/4/28/T/8dc") and not book.photos("8")
    assert find_height("A large tree growing to 25–40 metres tall with a trunk up to 2 m in diameter.") == [25, 40]
    door, count = Lock("a code", "a key"), Tally()
    device = door.device(door.new_cookie().split(";")[0])
    assert device[1] == today() and not door.device("treeid=x.1.y") and not Lock("a code").device(door.new_cookie())
    assert not any(count.take((n, today())) for n in ["a"] * 60 + ["b"] * 40) and count.take(("c", today())) == "new"
    assert not any(count.take(("d", 0)) for _ in range(DEVICE_LIMIT)) and count.take(("d", 0)) == "device"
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
    global lock, tally
    lock, tally = Lock(access_code(), str(settings["plantnet_key"]).strip()), Tally(KEEP / "tree-id-today.json")
    if not str(settings["plantnet_key"]).strip():
        print("No Pl@ntNet key: copy settings.json from your PC next to tree_app.py.")
    threading.Thread(target=gather_photos, daemon=True).start()
    threading.Thread(target=register.load, daemon=True).start()
    threading.Thread(target=flowers.run, daemon=True).start()
    threading.Thread(target=flowers.collect, daemon=True).start()
    print("Pictures and lists are kept in %s%s" % (KEEP, ", also after a restart." if KEEP != WORK else " until the next restart."))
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
    threading.Thread(target=register.load, daemon=True).start()
    threading.Thread(target=flowers.run, daemon=True).start()
    threading.Thread(target=flowers.collect, daemon=True).start()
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
