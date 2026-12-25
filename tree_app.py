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
.search { position:sticky; top:0; z-index:4; margin:0 -16px; padding:calc(8px + env(safe-area-inset-top)) 16px 8px; background:var(--bg); } .search input { padding-right:52px; } input[type=search]::-webkit-search-cancel-button { display:none; }
.search button { position:absolute; right:16px; bottom:8px; width:50px; height:48px; min-height:0; padding:0; border:0; background:none; color:var(--soft); display:grid; place-items:center; }
.search button::before { content:"×"; display:grid; place-items:center; width:28px; height:28px; border-radius:50%; background:var(--empty); color:var(--ink); font:600 20px/1 system-ui; }
.search button[hidden] { display:none; }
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
img.wait.peek:not(.broken) { opacity:1; color:transparent; animation:peek .25s steps(1); } @keyframes peek { from { opacity:0; } }   /* a drawing behind it, unless it loads at once */
.thumbs { display:grid; grid-auto-flow:column; grid-auto-columns:minmax(0,96px); justify-content:start; gap:6px; padding:6px 6px 0; }
.thumbs button { position:relative; min-height:0; padding:0; border:0; border-radius:10px; aspect-ratio:1; max-height:96px; overflow:hidden; background:var(--empty); width:100%; }
.thumbs img { width:100%; height:100%; object-fit:cover; display:block; }
.by { margin:0; padding:8px 14px 0; font-size:13px; color:var(--soft); } .by:empty { display:none; } .by a { color:inherit; } .web { display:inline-flex; align-items:center; min-height:44px; padding:0 14px; color:var(--main); font-weight:600; text-decoration:none; }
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
.duel .swap { margin-top:-6px; padding:8px; font-size:16px; }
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
.options button span { overflow-wrap:anywhere; } .options button > img { flex:none; width:42px; height:42px; margin:-2px 0; } .options em { display:block; font:italic 15px/1.3 var(--serif); color:var(--soft); }
.options .form { justify-content:flex-start; padding-left:10px; } .options .form span:last-child:not(:nth-child(2)) { margin-left:auto; }
.about { margin-top:10px; } .options.pics { grid-template-columns:1fr 1fr; } .options.pics button { position:relative; padding:0; aspect-ratio:1; border-width:3px; border-radius:18px; overflow:hidden; }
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
.letters { position:sticky; z-index:3; top:calc(64px + env(safe-area-inset-top)); display:flex; gap:2px; margin:10px -16px 0; padding:4px 12px; overflow-x:auto; scrollbar-width:none; background:var(--bg); } .letters::-webkit-scrollbar { display:none; }
.letters button { flex:1 0 34px; min-height:40px; padding:0; border:0; background:none; color:var(--main); font-size:16px; font-weight:700; }
.letter { margin:20px 0 0; } .grid .letter { margin:8px 0 -4px; } .letter { grid-column:1/-1; font:700 24px/1.2 var(--serif); scroll-margin-top:calc(118px + env(safe-area-inset-top)); }
.filters button { flex:none; min-height:44px; padding:6px 15px; border:1px solid var(--line); border-radius:22px; background:var(--card); color:var(--ink); font-size:16px; font-weight:500; }
.filters button[aria-pressed=true] { background:var(--main); border-color:var(--main); color:var(--onmain); font-weight:600; }
/* ---- Camellias ---- */
.filters .art { display:flex; align-items:center; gap:8px; padding-left:10px; }
.filters .art i { width:24px; height:24px; border-radius:50%; border:1px solid rgba(0,0,0,.25); } .filters .art img { width:32px; height:32px; margin:-3px 0; }
.block { grid-auto-rows:var(--row); } .letter + .block { margin-top:12px; } .block .find { height:100%; overflow:hidden; } .block img { flex:none; }
.block .n { flex:none; display:-webkit-box; -webkit-box-orient:vertical; -webkit-line-clamp:2; overflow:hidden; } .block .d { flex:1 1 0; min-height:0; margin-bottom:11px; padding-bottom:0; overflow:hidden; }
.find .drawn { padding:14%; object-fit:contain; } .hero .drawn { padding:12%; object-fit:contain; } .row .find .d { display:none; }
.single .tree { width:100%; } .single .body > .soft { margin-top:16px; font-size:15px; } .camform img { width:104px; height:104px; } #camgrid section { margin-top:28px; } #camgrid section h2 { font:700 24px/1.2 var(--serif); }
.months { display:grid; grid-template-columns:repeat(8,1fr); gap:4px; margin:10px 0 6px; } .months i { padding:9px 0; border-radius:8px; background:var(--empty); color:var(--soft); font-style:normal; font-size:15px; font-weight:600; text-align:center; } .months .on { background:var(--main); color:var(--onmain); }
.care { margin:8px 0 0; padding:0; list-style:none; display:grid; gap:8px; line-height:1.4; } .single section > .soft { margin-top:14px; font-size:15px; }
.camcard { display:grid; grid-template-columns:auto 1fr auto; gap:14px; align-items:center; justify-content:stretch; width:100%; margin-top:14px; padding:8px 16px 8px 8px; border:1px solid var(--line); border-radius:16px; background:var(--card); color:var(--ink); text-align:left; font-weight:400; }
.camcard img { width:64px; height:64px; } .camcard b { display:block; font:700 20px/1.2 var(--serif); } .camcard span { display:block; font-size:15px; line-height:1.35; color:var(--soft); }
/* ---- Favourites and playlists ---- */
.tools { display:flex; align-items:center; gap:4px; } .icon { width:48px; min-height:48px; padding:0; border:0; } .icon svg { width:27px; height:27px; }
.icon:first-child[aria-pressed=true] path { fill:currentColor; } .icon:nth-child(2)[aria-pressed=true] { background:var(--empty); }
#shelf { margin:14px 0 26px; } #shelf h2,#finds h2 { font:700 24px/1.2 var(--serif); } #shelf .find { width:138px; } #shelf .find .d { display:block; padding:0 10px 10px; } #shelf .find .n { padding-bottom:3px; } #shelf .new .n { padding-bottom:10px; }
.cover { width:100%; aspect-ratio:1; overflow:hidden; background:var(--empty); } .cover.four { display:grid; grid-template-columns:1fr 1fr; gap:2px; } .cover.four img { min-height:0; }
.cover.blank { display:grid; place-items:center; color:var(--soft); font-size:44px; font-weight:300; } .cover svg { width:44px; height:44px; }
.new { border-style:dashed; } .new .cover { background:none; color:var(--main); } .new .n { color:var(--main); }
.rename { width:100%; min-height:50px; margin:10px 0 6px; } .rename,.typing input { padding:8px 14px; font:inherit; font-size:18px; color:inherit; background:var(--card); border:1.5px solid var(--line); border-radius:12px; }
#view-playlist h1 { overflow-wrap:anywhere; } #view-playlist > .soft { margin-top:4px; }
.find .off { background:var(--bad); color:var(--card); font-size:22px; }
.find[aria-pressed=true] { border-color:var(--main); box-shadow:0 0 0 1.5px var(--main); }
#gather { position:fixed; z-index:4; left:0; right:0; bottom:calc(62px + env(safe-area-inset-bottom)); display:flex; align-items:center; justify-content:space-between; gap:12px; max-width:640px; margin:0 auto; padding:10px 10px 10px 18px; border-radius:18px 18px 0 0; background:var(--card); box-shadow:0 -4px 22px rgba(0,0,0,.2); font-weight:600; }
#gather span { min-width:0; overflow:hidden; text-overflow:ellipsis; white-space:nowrap; } #gather small { display:block; font-size:14px; font-weight:400; color:var(--soft); } #gather button { flex:none; min-width:96px; }
body.gathering main { padding-bottom:calc(180px + env(safe-area-inset-bottom)); }
#sheet { width:100%; max-width:560px; height:fit-content; max-height:88dvh; margin:auto auto 0; overflow-y:auto; border-radius:22px 22px 0 0; background:var(--card); color:var(--ink); } #sheet[open] { display:block; } #sheet::backdrop { background:rgba(6,12,9,.55); }
#sheet > div { padding:20px 16px calc(12px + env(safe-area-inset-bottom)); } #sheet h2 { font:700 25px/1.2 var(--serif); } #sheet h3 { margin:20px 0 8px; } #sheet form { margin-top:10px; }
#sheet button { border:1.5px solid var(--main); color:var(--main); } #sheet .solid { color:var(--onmain); } #sheet .quiet { border:0; }
.picks { display:grid; gap:8px; margin-top:12px; } #sheet .picks button { justify-content:space-between; min-height:54px; padding:7px 16px; border-color:var(--line); color:var(--ink); text-align:left; }
.picks small { display:block; font-size:14px; font-weight:400; color:var(--soft); } .picks span { min-width:0; overflow-wrap:anywhere; } .picks i { flex:none; display:grid; place-items:center; width:30px; height:30px; border:1.5px solid var(--line); border-radius:50%; font-style:normal; font-weight:700; }
#sheet .picks button[aria-pressed=true] { border-color:var(--main); } .picks [aria-pressed=true] i { border-color:var(--main); background:var(--main); color:var(--onmain); }
@media (min-width:900px) { #sheet { margin:auto; border-radius:22px; } #shelf .find { width:170px; } }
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
  <section id="shelf"></section>
  <div id="finds"></div>
</main>
<main id="view-playlist" class="broadview" hidden></main>

<main id="view-guide" class="broadview" hidden>
  <div class="top" id="pickback" hidden></div>
  <h1 id="guidetitle" tabindex="-1"></h1>
  <p class="soft" id="guidetext" style="margin:4px 0 12px"></p>
  <div class="search"><input type="search" id="search" data-hint="search" autocomplete="off" enterkeyhint="search"><button type="button" id="clear" data-label="clear" hidden></button></div>
  <div class="filters" id="filters"></div>
  <div class="letters" id="letters" hidden></div>
  <div id="trees"></div>
  <p class="soft" style="margin-top:20px" data-t="nevereat"></p>
</main>

<main id="view-camellias" class="broadview" hidden>
  <div class="top" id="camback"></div>
  <h1 data-t="cam" tabindex="-1"></h1>
  <p class="soft" id="camtext" style="margin:4px 0 12px"></p>
  <div class="search"><input type="search" id="camsearch" data-hint="camhint" autocomplete="off" enterkeyhint="search"><button type="button" id="camclear" data-label="clear" hidden></button></div>
  <div class="filters" id="camcolors"></div>
  <div class="filters" id="camforms"></div>
  <div class="filters" id="cammore"></div>
  <div class="letters" id="camletters" hidden></div>
  <div id="camgrid"></div>
</main>
<main id="view-camellia" class="deckview" hidden></main>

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
    <dl class="numbers"><dt data-t="mineleft"></dt><dd id="mineleft"></dd><dt data-t="left"></dt><dd id="left"></dd><dt data-t="library"></dt><dd id="saved"></dd><dt data-t="serverpics"></dt><dd id="serverpics"></dd><dt data-t="serverflowers"></dt><dd id="serverflowers"></dd><dt data-t="tolook"></dt><dd id="tolook"></dd><dt data-t="version"></dt><dd>__VERSION__</dd></dl>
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
<div id="gather" role="status" hidden></div>
<dialog id="sheet"></dialog>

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
  left: "Left today for everyone", mineleft: "Left today on this device", unknown: "Shown after a photo", version: "Version", serverflowers: "Camellia photos on the server", serverpics: "Tree photos on the server", ondisk: "on disk", tolook: "Camellias still to look up", device: "These choices apply to this device only.",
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
  pickother: "Tap the tree it really is.", compare: "Compare", comparewith: "Compare with ", versus: "Compare", same: "This one", compareany: "Compare with another tree", compareto: n => "Compare “" + n + "” with…", pickany: "Choose any tree of the guide.", likely: "Most similar", swap: "Change tree", clear: "Empty the search", showall: n => "Show all " + n + " trees",
  size: "How big it gets", metres: (a, b) => b ? a + "–" + b + "\u00a0m" : "about " + a + "\u00a0m", floors: n => "As tall as a building with " + n + " floors", origin: "In Switzerland",
  origins: { N: "Native", S: "Native in the south", A: "Brought long ago", P: "Planted, not native", I: "Introduced, invasive", M: "Rare; you meet it around the Mediterranean", W: "Doesn't grow outdoors here, or very rarely" },
  home: "Comes from", homes: { eu: "Europe", al: "The Alps", me: "Mediterranean area", wa: "Western Asia and Caucasus", ca: "Central Asia", si: "Siberia", hi: "Himalaya", in: "India and nearby countries", ea: "East Asia", se: "Southeast Asia", na: "North America", ne: "Eastern North America", nw: "Western North America", mx: "Mexico, Central America, Caribbean", sa: "South America", af: "Africa", mg: "Madagascar", sf: "Southern Africa", au: "Australia and New Zealand", pa: "Pacific islands", ma: "Canary Islands and Madeira", ga: "A garden, as a cross" },
  poison: "Caution", poisons: ["", "Partly poisonous", "Very poisonous"],
  recognise: "How to recognise it", tip: "Good to know", about: "About this tree", nodescription: "No description found yet.",
  from: "From ", inenglish: " (in English)", aboutfailed: "The description couldn't be loaded. Check your internet.", photo: "Photo: ", of: " of ",
  empty: "No trees yet", empty2: "Every tree you identify is saved here with your photos and the result.", emptyoff: "Saving is off. You can turn it on in the settings.",
  nolibrary: "This browser doesn't allow saving here. Private windows often block it.", confirmed: "Confirmed",
  counts: (n, s) => n + (n === 1 ? " tree" : " trees") + ", " + s + " species",
  safari: "Tip: add this page to your Home Screen. Safari may delete the library if you don't open the page for a week.",
  guide2: (all, n) => all + " trees and large shrubs, from Swiss woods to the tropics. Found so far: " + n + ".", search: "Search a name", all: "All", swiss: "In Switzerland", med: "Mediterranean", world: "Rest of the world", broad: "Leafy", conifer: "Conifers", palm: "Palms and the like", native: "Native", small: "Small, up to 8 m", poisonous: "Poisonous", found: "Found",
  cam: "Camellias", camcard: "24,000 varieties and the wild species", camhint: "Search a camellia", camkinds: "Camellia varieties", camwhich: "Which variety is it? See the camellias",
  cam2: n => n.toLocaleString("en") + " camellias: the whole world register and the wild species. Those with a photo come first, and the server keeps finding more.",
  camcolors: { w: "White", l: "Light pink", p: "Pink", r: "Red", d: "Dark red", y: "Yellow", v: "Purple" }, camtints: { w: "white", l: "light pink", p: "pink", r: "red", d: "dark red", y: "yellow", v: "purple" },
  campatterns: { s: c => c ? ", striped with " + c : ", striped", e: c => c ? ", edged with " + c : ", with a coloured edge", b: c => c ? ", blotched with " + c : ", blotched" },
  camforms: { 1: "Single", s: "Semi-double", a: "Anemone", p: "Peony", r: "Rose form", f: "Formal double", d: "Double" },
  camformtext: { 1: "One row of petals, no more than eight, with the stamens in full view.", s: "Two or more rows of petals around visible stamens.", a: "Flat outer petals around a dome of tiny petals.", p: "A deep, uneven dome of petals, sometimes with stamens between them.", r: "Many rows of petals. The stamens only show once the flower is fully open.", f: "Many rows of petals laid like roof tiles, and never any stamens.", d: "Many petals. The register doesn't say more about the form." },
  camsizes: { m: "Miniature, under 6 cm", s: "Small, 6–7.5 cm", M: "Medium, 7.5–10 cm", L: "Large, 10–12.5 cm", V: "Very large, over 12.5 cm" }, camseasons: { e: "early", m: "mid-season", l: "late" }, camrange: (a, b) => a + " to " + b,
  camcolor: "Colour", camform: "Flower form", camsize: "Flower size", camseason: "Flowering", camscent2: "Scented", yes: "Yes", camspecies: "Species", camsince: "First published", camland: "Country", camsee: "Where to see it", camsee2: "Camellia Park, Locarno", camstate: "State", camgone: "Believed extinct",
  camhybrid: "Hybrid", camgroup: g => g + " group", camhybridof: s => "Hybrid of " + s, camunknown: "No description", camall: "All colours", camanyform: "All forms", camany: "All", campark: "In Locarno", camphoto: "With a photo", camtwo: "Two colours", camscent: "Scented",
  camcount: n => n.toLocaleString("en") + (n === 1 ? " camellia" : " camellias"), camshowall: n => "Show all " + n.toLocaleString("en"), camguess: "Did you mean one of these?", camothers: "Known by another name", camwild: "Wild species", camwildone: "Wild species",
  camtall: "Height", camhigh: "Altitude", camhome: "Where it grows wild", camchildren: "Varieties that descend from it:", camabout: "About this species", camwildcredit: "Size, months and places mostly come from the Flora of China. The photos are from Wikimedia Commons and iNaturalist.",
  camplaces: { CN: "China", VN: "Vietnam", JP: "Japan", TW: "Taiwan", HK: "Hong Kong", KR: "Korea", LA: "Laos", MM: "Myanmar", TH: "Thailand", KH: "Cambodia", NP: "Nepal", BT: "Bhutan", IN: "north-east India" }, camwait: "The world register is still loading on the server. Try again in a few minutes.",
  camdrawn: "Drawing, no photo found", camseek: "Looking for a photo…", camlater: "Drawing, its photo hasn't been looked up yet", camweb: "Search the web for photos \u203a", camnear: "Similar colour and form", camnearall: n => "See all " + n, camallof: n => "See all " + n + " camellias", camtext: "From the register", camcredit: "Colour, form and size are read automatically from the descriptions in the ",
  camlands: {},
  campetals: "Petals", camgrowth: "Growth", camgrows: { u: "upright", s: "spreading", o: "open", c: "compact", d: "dense", b: "bushy", p: "drooping", v: "vigorous", l: "slow", r: "fast", m: "medium fast", w: "low", t: "tall" }, camleaves: "Leaves", camleaves2: "Variegated", camstrong: "Known for", camhardy: "hardiness", camsun: "standing sun",
  camstory: "Origin and family", camby: "Raised by", camparents: "Parents", camseed: "Seedling of", camsport: "Sport of", camsports: "Its sports", camfirst: "First flowered", cammean: "The name means", camprizes: "Awards", camkin: "Its family in this list:",
  cambloom: "When it flowers", cambloom2: "Approximate months. Where winters are cold it flowers later.", camletters: ["O", "N", "D", "J", "F", "M", "A", "M"], camguide: "The species in the guide \u203a",
  camcare: "How to grow it", camsoil: "Soil", camsoil2: "Acid and rich in humus, never chalky. In a pot, use compost for acid-loving plants.", camplace: "Place", camwater: "Water", camwater2: "Keep it moist all summer, because next year's buds form then. Rainwater is best.", camprune: "Pruning", camprune2: "Only if needed, right after flowering.", camcold: "Cold",
  camkind: {
    j: ["Camellia japonica", "The classic camellia of winter and spring, from Japan, Korea and eastern China. It grows slowly into a dense evergreen shrub or small tree and can live for centuries. The flowers drop whole.", "Half shade, away from cold wind and early morning sun, which spoils frozen flowers.", "Hardy to about \u221210 °C, but frost spoils buds and open flowers."],
    s: ["Autumn camellias", "Sasanqua camellias and their close relatives flower from autumn into winter, often with a light scent, and drop their petals one by one. They have small leaves and make good hedges.", "Sun or half shade, away from cold wind.", "A little more tender than japonica: shelter young plants and pots."],
    r: ["Camellia reticulata", "From Yunnan in south-west China, with the largest flowers of all. It and its hybrids grow taller and more open than japonica.", "The most sheltered place you have, in half shade.", "More tender than japonica: protect it from hard frost."],
    w: ["Camellia × williamsii", "Crosses between C. saluenensis and C. japonica, first raised in Cornwall in the 1920s. They flower for many weeks, even where summers are cool, and most drop their faded flowers by themselves.", "Half shade, away from cold wind and early morning sun.", "Hardy to about \u221210 °C, but frost spoils buds and open flowers."],
    n: ["Snow camellia", "Camellia rusticana comes from the snowy mountains in the west of Japan. It is a low shrub with supple branches that bend under the snow.", "Half shade, away from cold dry wind.", "It survives cold winters under snow, but dry icy wind harms it."],
    g: ["Higo camellias", "Grown for generations by the samurai of Kumamoto in Japan: flat single flowers around a wide ring of a hundred or more stamens.", "Half shade, away from cold wind and early morning sun.", "Hardy to about \u221210 °C, but frost spoils buds and open flowers."],
    t: ["Tea plant", "Camellia sinensis gives both green and black tea. Its small white flowers open in autumn.", "Sun or half shade, away from cold wind.", "Shelter young plants and pots from hard frost."],
    h: ["Hybrid camellia", "A cross between different species. Depending on its parents it can bring scent, smaller leaves, more flowers or new colours.", "Half shade, away from cold wind and early morning sun.", "It depends on the parents: shelter young plants and pots from hard frost."],
    x: ["Wild camellia", "", "Half shade, away from cold wind and strong midday sun, as on a forest floor.", "Many wild species come from mild, humid forests and stand less frost than garden camellias. Unless you know that yours is hardy, keep it in a pot and shelter it in winter."],
    y: ["Yellow camellia", "", "Warm, humid half shade, or a bright cool greenhouse.", "Yellow camellias come from warm forests near the border of China and Vietnam. Keep them free of frost."],
  },
  playlists: "Playlists", favourites: "Favourites", newlist: "New playlist", listname: "Name of the playlist", create: "Create", done: "Done", edit: "Edit", addtolist: "Add to a playlist", isfav: "Added to your favourites.", nofav: "Removed from your favourites.",
  items: n => n === 0 ? "Empty" : n + (n === 1 ? " item" : " items"), trees: n => n + (n === 1 ? " tree" : " trees"), camellias: n => n + (n === 1 ? " camellia" : " camellias"), sometrees: "Trees", yourtrees: "Your photos",
  listempty: "Still empty. Add trees and camellias here, or with the buttons at the top of each page.", tapremove: "Tap what you want to take out.", takeout: n => "Take out " + n, dellist: "Delete this playlist", dellistsure: n => "Delete the playlist “" + n + "”? Your trees and photos stay in the library.",
  gather2: "Tap everything you want in the playlist. Tap again to take it out.", quizlist: "Quiz on this playlist", tolist: "Back to the playlist", nolists: "This browser doesn't allow saving here, so the playlists will be lost when you close it.",
  about1: "What is the quiz about?", quizcam: "Look at a flower and guess the variety, or its form.", knowncam: (n, all) => "You know " + n + " of " + all + " camellias.", whichcam: "Which camellias?", famous: "60 well-known ones", toform: "Picture, choose the flower form",
  askname: "Which camellia is this?", askcam: n => "Which one is ‘" + n + "’?", askform: "Which form does this flower have?", formfrom: n => "This is ‘" + n + "’.", flower: "Flower",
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
    device: "this device has used its requests for today, more tomorrow", new: "the new devices have used the requests they share, more tomorrow", enough: "This device has used all its requests for today. Try again tomorrow.",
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
  left: "Rimasti oggi per tutti", mineleft: "Rimasti oggi su questo dispositivo", unknown: "Visibile dopo una foto", version: "Versione", serverflowers: "Foto di camelie sul server", serverpics: "Foto di alberi sul server", ondisk: "su disco", tolook: "Camelie ancora da cercare", device: "Queste scelte valgono solo per questo dispositivo.",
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
  pickother: "Tocca l'albero che è davvero.", compare: "Confronta", comparewith: "Confronta con ", versus: "Confronto", same: "È questo", compareany: "Confronta con un altro albero", compareto: n => "Confronta «" + n + "» con…", pickany: "Scegli un albero qualsiasi della guida.", likely: "I più simili", swap: "Cambia albero", clear: "Svuota la ricerca", showall: n => "Mostra tutti i " + n + " alberi",
  size: "Quanto cresce", metres: (a, b) => b ? a + "–" + b + "\u00a0m" : "circa " + a + "\u00a0m", floors: n => "Alto come un palazzo di " + n + " piani", origin: "In Svizzera",
  origins: { N: "Autoctono", S: "Autoctono al sud", A: "Portato in antichità", P: "Piantato, non autoctono", I: "Introdotto, invasivo", M: "Raro; si incontra nella zona mediterranea", W: "Non cresce all'aperto, o è rarissimo" },
  home: "Provenienza", homes: { eu: "Europa", al: "Alpi", me: "Area mediterranea", wa: "Asia occidentale e Caucaso", ca: "Asia centrale", si: "Siberia", hi: "Himalaya", in: "India e paesi vicini", ea: "Asia orientale", se: "Sud-est asiatico", na: "Nord America", ne: "Nord America orientale", nw: "Nord America occidentale", mx: "Messico, America Centrale, Caraibi", sa: "Sud America", af: "Africa", mg: "Madagascar", sf: "Africa meridionale", au: "Australia e Nuova Zelanda", pa: "Isole del Pacifico", ma: "Canarie e Madeira", ga: "Incrocio nato in giardino" },
  poison: "Attenzione", poisons: ["", "In parte velenoso", "Molto velenoso"],
  recognise: "Come riconoscerlo", tip: "Da sapere", about: "Informazioni", nodescription: "Ancora nessuna descrizione.",
  from: "Da ", inenglish: " (in inglese)", aboutfailed: "Non è stato possibile caricare la descrizione. Controlla internet.", photo: "Foto: ", of: " di ",
  empty: "Ancora nessun albero", empty2: "Ogni albero che riconosci viene salvato qui con le tue foto e il risultato.", emptyoff: "Il salvataggio è disattivato. Puoi attivarlo nelle impostazioni.",
  nolibrary: "Questo browser non permette di salvare qui. Spesso succede nelle finestre private.", confirmed: "Confermato",
  counts: (n, s) => n + (n === 1 ? " albero" : " alberi") + ", " + s + " specie",
  safari: "Consiglio: aggiungi questa pagina alla schermata Home. Safari può cancellare la libreria se non apri la pagina per una settimana.",
  guide2: (all, n) => all + " alberi e grandi arbusti, dai boschi svizzeri ai tropici. Trovati finora: " + n + ".", search: "Cerca un nome", all: "Tutti", swiss: "In Svizzera", med: "Mediterraneo", world: "Resto del mondo", broad: "Latifoglie", conifer: "Conifere", palm: "Palme e simili", native: "Autoctoni", small: "Piccoli, fino a 8 m", poisonous: "Velenosi", found: "Trovati",
  cam: "Camelie", camcard: "24.000 varietà e le specie selvatiche", camhint: "Cerca una camelia", camkinds: "Varietà di camelia", camwhich: "Quale varietà è? Guarda le camelie",
  cam2: n => n.toLocaleString("it") + " camelie: tutto il registro mondiale e le specie selvatiche. Prima vedi quelle con una foto, e il server continua a trovarne altre.",
  camcolors: { w: "Bianca", l: "Rosa chiaro", p: "Rosa", r: "Rossa", d: "Rosso scuro", y: "Gialla", v: "Viola" }, camtints: { w: "bianco", l: "rosa chiaro", p: "rosa", r: "rosso", d: "rosso scuro", y: "giallo", v: "viola" },
  campatterns: { s: c => c ? ", striata di " + c : ", striata", e: c => c ? ", bordata di " + c : ", con il bordo colorato", b: c => c ? ", macchiata di " + c : ", macchiata" },
  camforms: { 1: "Semplice", s: "Semidoppia", a: "Ad anemone", p: "A peonia", r: "Doppia a rosa", f: "Doppia perfetta", d: "Doppia" },
  camformtext: { 1: "Una sola fila di petali, al massimo otto, con gli stami bene in vista.", s: "Due o più file di petali attorno agli stami visibili.", a: "Petali esterni piatti attorno a una cupola di petalini.", p: "Una cupola alta e irregolare di petali, a volte con qualche stame in mezzo.", r: "Molte file di petali. Gli stami si vedono solo a fiore tutto aperto.", f: "Molte file di petali disposti come le tegole di un tetto, senza mai stami.", d: "Molti petali. Il registro non dice di più sulla forma." },
  camsizes: { m: "Mini, sotto 6 cm", s: "Piccolo, 6–7,5 cm", M: "Medio, 7,5–10 cm", L: "Grande, 10–12,5 cm", V: "Molto grande, oltre 12,5 cm" }, camseasons: { e: "precoce", m: "intermedia", l: "tardiva" }, camrange: (a, b) => "da " + a + " a " + b,
  camcolor: "Colore", camform: "Forma del fiore", camsize: "Fiore", camseason: "Fioritura", camscent2: "Profumata", yes: "Sì", camspecies: "Specie", camsince: "Prima pubblicazione", camland: "Paese", camsee: "Dove vederla", camsee2: "Parco delle Camelie, Locarno", camstate: "Stato", camgone: "Forse estinta",
  camhybrid: "Ibrido", camgroup: g => "Gruppo " + g, camhybridof: s => "Ibrido di " + s, camunknown: "Nessuna descrizione", camall: "Tutti i colori", camanyform: "Tutte le forme", camany: "Tutte", campark: "A Locarno", camphoto: "Con foto", camtwo: "Due colori", camscent: "Profumate",
  camcount: n => n.toLocaleString("it") + (n === 1 ? " camelia" : " camelie"), camshowall: n => "Mostra tutte le " + n.toLocaleString("it"), camguess: "Forse cercavi una di queste?", camothers: "Conosciute con un altro nome", camwild: "Specie selvatiche", camwildone: "Specie selvatica",
  camtall: "Altezza", camhigh: "Altitudine", camhome: "Dove cresce selvatica", camchildren: "Varietà che discendono da lei:", camabout: "Questa specie", camwildcredit: "Misure, mesi e luoghi vengono in gran parte dalla Flora of China. Le foto sono di Wikimedia Commons e iNaturalist.",
  camplaces: { CN: "Cina", VN: "Vietnam", JP: "Giappone", TW: "Taiwan", HK: "Hong Kong", KR: "Corea", LA: "Laos", MM: "Birmania", TH: "Thailandia", KH: "Cambogia", NP: "Nepal", BT: "Bhutan", IN: "India nord-orientale" }, camwait: "Il server sta ancora caricando il registro mondiale. Riprova tra qualche minuto.",
  camdrawn: "Disegno, nessuna foto trovata", camseek: "Cerco una foto…", camlater: "Disegno, la foto non è ancora stata cercata", camweb: "Cerca foto sul web \u203a", camnear: "Simili per colore e forma", camnearall: n => "Vedi tutte le " + n, camallof: n => "Vedi tutte le " + n + " camelie", camtext: "Dal registro (in inglese)", camcredit: "Colore, forma e misura sono ricavati in automatico dalle descrizioni dell'",
  camlands: { USA: "Stati Uniti", Japan: "Giappone", Italy: "Italia", China: "Cina", UK: "Regno Unito", France: "Francia", "New Zealand": "Nuova Zelanda", Belgium: "Belgio", Portugal: "Portogallo", Germany: "Germania", Spain: "Spagna", Netherlands: "Paesi Bassi", Europe: "Europa", Russia: "Russia", Ireland: "Irlanda", Switzerland: "Svizzera", "South Africa": "Sudafrica" },
  campetals: "Petali", camgrowth: "Crescita", camgrows: { u: "eretta", s: "espansa", o: "aperta", c: "compatta", d: "fitta", b: "cespugliosa", p: "ricadente", v: "vigorosa", l: "lenta", r: "veloce", m: "media", w: "bassa", t: "alta" }, camleaves: "Foglie", camleaves2: "Variegate", camstrong: "Resiste bene", camhardy: "al freddo", camsun: "al sole",
  camstory: "Origini e famiglia", camby: "Ottenuta da", camparents: "Genitori", camseed: "Nata da seme di", camsport: "Mutazione di", camsports: "Le sue mutazioni", camfirst: "Prima fioritura", cammean: "Il nome significa (in inglese)", camprizes: "Premi", camkin: "La sua famiglia in questa lista:",
  cambloom: "Quando fiorisce", cambloom2: "Mesi indicativi. Dove l'inverno è freddo fiorisce più tardi.", camletters: ["O", "N", "D", "G", "F", "M", "A", "M"], camguide: "La specie nella guida \u203a",
  camcare: "Come coltivarla", camsoil: "Terreno", camsoil2: "Acido e ricco di humus, mai calcareo. In vaso usa terriccio per acidofile.", camplace: "Posizione", camwater: "Acqua", camwater2: "Tienila umida tutta l'estate, perché è allora che si formano i boccioli dell'anno dopo. Meglio l'acqua piovana.", camprune: "Potatura", camprune2: "Solo se serve, subito dopo la fioritura.", camcold: "Freddo",
  camkind: {
    j: ["Camellia japonica", "La camelia classica dell'inverno e della primavera, originaria di Giappone, Corea e Cina orientale. Cresce lenta fino a diventare un arbusto fitto o un piccolo albero sempreverde e può vivere secoli. I fiori cadono interi.", "Mezz'ombra, al riparo dal vento freddo e dal sole del primo mattino, che rovina i fiori gelati.", "Resiste fino a circa \u221210 °C, ma il gelo rovina i boccioli e i fiori aperti."],
    s: ["Camelie d'autunno", "Le sasanqua e le loro parenti strette fioriscono dall'autunno all'inverno, spesso con un profumo leggero, e perdono i petali uno a uno. Hanno foglie piccole e fanno belle siepi.", "Sole o mezz'ombra, al riparo dal vento freddo.", "Un po' più delicate delle japonica: proteggi le piante giovani e i vasi."],
    r: ["Camellia reticulata", "Viene dallo Yunnan, nel sud-ovest della Cina, e ha i fiori più grandi di tutte. Lei e i suoi ibridi crescono più alti e aperti delle japonica.", "Il posto più riparato che hai, a mezz'ombra.", "Più delicata delle japonica: proteggila dalle gelate forti."],
    w: ["Camellia × williamsii", "Incroci fra C. saluenensis e C. japonica, nati in Cornovaglia negli anni Venti. Fioriscono per molte settimane, anche dove l'estate è fresca, e quasi tutte lasciano cadere da sole i fiori appassiti.", "Mezz'ombra, al riparo dal vento freddo e dal sole del primo mattino.", "Resiste fino a circa \u221210 °C, ma il gelo rovina i boccioli e i fiori aperti."],
    n: ["Camelia della neve", "Camellia rusticana viene dalle montagne nevose del Giappone occidentale. È un arbusto basso, con rami flessibili che si piegano sotto la neve.", "Mezz'ombra, al riparo dal vento freddo e secco.", "Supera inverni freddi sotto la neve, ma soffre il vento gelido e secco."],
    g: ["Camelie Higo", "Coltivate per generazioni dai samurai di Kumamoto, in Giappone: fiori semplici e piatti attorno a un'ampia corona di cento e più stami.", "Mezz'ombra, al riparo dal vento freddo e dal sole del primo mattino.", "Resiste fino a circa \u221210 °C, ma il gelo rovina i boccioli e i fiori aperti."],
    t: ["Pianta del tè", "Da Camellia sinensis vengono sia il tè verde sia il tè nero. I suoi piccoli fiori bianchi si aprono in autunno.", "Sole o mezz'ombra, al riparo dal vento freddo.", "Proteggi dalle gelate forti le piante giovani e i vasi."],
    h: ["Camelia ibrida", "Un incrocio fra specie diverse. A seconda dei genitori può portare profumo, foglie più piccole, più fiori o colori nuovi.", "Mezz'ombra, al riparo dal vento freddo e dal sole del primo mattino.", "Dipende dai genitori: proteggi dalle gelate forti le piante giovani e i vasi."],
    x: ["Camelia selvatica", "", "Mezz'ombra, al riparo dal vento freddo e dal sole forte di mezzogiorno, come nel sottobosco.", "Molte specie selvatiche vengono da foreste miti e umide e sopportano meno gelo delle camelie da giardino. Se non sai che la tua resiste, tienila in vaso e riparala d'inverno."],
    y: ["Camelia gialla", "", "Mezz'ombra calda e umida, oppure una serra fresca e luminosa.", "Le camelie gialle vengono da foreste calde vicino al confine fra Cina e Vietnam. Tienile al riparo dal gelo."],
  },
  playlists: "Playlist", favourites: "Preferiti", newlist: "Nuova playlist", listname: "Nome della playlist", create: "Crea", done: "Fatto", edit: "Modifica", addtolist: "Aggiungi a una playlist", isfav: "Aggiunto ai preferiti.", nofav: "Tolto dai preferiti.",
  items: n => n === 0 ? "Vuota" : n + (n === 1 ? " elemento" : " elementi"), trees: n => n + (n === 1 ? " albero" : " alberi"), camellias: n => n + (n === 1 ? " camelia" : " camelie"), sometrees: "Alberi", yourtrees: "Le tue foto",
  listempty: "Ancora vuota. Aggiungi alberi e camelie da qui, oppure con i pulsanti in cima a ogni scheda.", tapremove: "Tocca quello che vuoi togliere.", takeout: n => "Togli " + n, dellist: "Elimina questa playlist", dellistsure: n => "Eliminare la playlist “" + n + "”? I tuoi alberi e le foto restano nella libreria.",
  gather2: "Tocca tutto quello che vuoi nella playlist. Tocca di nuovo per toglierlo.", quizlist: "Quiz su questa playlist", tolist: "Torna alla playlist", nolists: "Questo browser non permette di salvare qui, quindi le playlist si perdono quando lo chiudi.",
  about1: "Su cosa vuoi il quiz?", quizcam: "Guarda un fiore e indovina la varietà, o la sua forma.", knowncam: (n, all) => "Conosci " + n + " camelie su " + all + ".", whichcam: "Quali camelie?", famous: "60 tra le più note", toform: "Foto, scegli la forma del fiore",
  askname: "Che camelia è?", askcam: n => "Qual è ‘" + n + "’?", askform: "Che forma ha questo fiore?", formfrom: n => "È ‘" + n + "’.", flower: "Fiore",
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
    device: "questo dispositivo ha finito le richieste di oggi, le altre da domani", new: "i dispositivi nuovi hanno finito le richieste che condividono oggi, le altre da domani", enough: "Questo dispositivo ha finito tutte le richieste di oggi. Riprova domani.",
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
let photos = [], position = null, busy = false, left = {};      // left: today's requests, for everyone and for this device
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
    left = answer;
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
  const places = [...new Set({ small: [photo.small, own, photo.far, photo.medium], medium: [photo.medium, big, photo.small, own, photo.far], large: [photo.large, photo.medium, big, photo.small, own, photo.far] }[size])].filter(Boolean);
  const last = own || photo.small, steps = [...places.map(url => [0, url]), [3000, last], [9000, last]];
  const turn = img.turn = {};      // a newer picture in the same place ends older tries
  let at = 0;
  img.referrerPolicy = "no-referrer";
  img.onerror = () => {
    if (img.turn !== turn) return;
    img.classList.add("broken");
    if (++at >= steps.length) return giveUp && giveUp();
    setTimeout(() => { if (img.turn === turn) img.src = steps[at][1]; }, steps[at][0]);
  };
  img.classList.add("wait");
  img.onload = () => img.classList.remove("wait", "broken");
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
  if (g) fact(T.home, T.homes[g.home]);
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
  if (/^Camellia /.test(tree.name)) parts.unshift(button(T.camwhich, "wide", () => { places.camellias = 0; go("camellias"); }));
  if (g) {
    const tip = el("p", null, "tip"), like = G.get(g.like);
    tip.append(el("b", T.tip), g[prefs.lang].tip + ".");
    parts.push(tip);
    if (like) parts.push(button(T.comparewith + nameOf(asTree(like)), "wide", () => compare(tree, asTree(like))));
  }
  parts.push(button(T.compareany, "wide", () => against(tree)));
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
    acts.append(button(T.compare, null, () => rival ? compare(tree, rival, entry) : against(tree)));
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
    else body.append(button(T.other, "wide quiet", () => pick({ title: T.other, text: T.pickother, entry, likely: () => entry.result.trees.map(guideOf).filter(Boolean),
      take: g => { choose(entry, g.name); current = entry; history.back(); toast(T.ismine + ": " + g.names[prefs.lang]); } })));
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
  top.append(button("‹ " + (entry.opened === "playlist" ? T.back : entry.opened ? T.library : T.newtree), "quiet", () => { if (entry.opened === "playlist") history.back(); else if (entry.opened) go("library"); else { current = null; startOver(); go("home"); } }));
  if (entry.saved) top.append(tools(entry));
  drawDeck($("view-result"), entry.result.trees, entry, top);
}
function tools(entry) {
  const box = listButtons(entry), b = button(T.del, "quiet", async () => { if (confirm(T.delsure)) { await store.remove(entry.id); dropFinds(id => id === entry.id); entry.saved = false; current = null; go("library"); } });
  b.style.color = "var(--bad)";
  box.append(b);
  return box;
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
let opened = null, cameFrom = "guide";      // its key, and the page it was opened from
async function drawTree() {
  await loadGuide();
  const g = G.get(opened), box = $("view-tree");
  if (!g) return go("guide");
  const top = el("div", null, "top");
  top.append(button("‹ " + (cameFrom === "guide" ? T.guide : T.back), "quiet", () => cameFrom === "guide" ? go("guide") : history.back()), listButtons(g));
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
const here = () => location.hash === "#result" ? current : null;
const versus = (a, b, entry) => { duel = { a, b, entry, tried: [a, b] }; };      // tried: the trees chosen so far
function compare(a, b, entry) { versus(a, b, entry || here()); go("compare"); }
// What to offer first: the other results, the lookalikes, then its closest relatives.
function similar(tree, entry) {
  const g = guideOf(tree), all = [...G.values()], group = tree.name.split(" ")[0], known = x => (x.common ? 0 : 2) + (groups(x).swiss ? 0 : 1);
  return [...new Set([...(entry ? entry.result.trees.map(guideOf) : []), ...(g ? [G.get(g.like), ...all.filter(x => x.like === g.key)] : []),
    ...all.filter(x => x.name.split(" ")[0] === group).sort((x, y) => known(x) - known(y))])].filter(Boolean);
}
const treeOf = (g, entry) => (entry && entry.result.trees.find(t => canon(t) === g.name)) || asTree(g);
const askfor = (tree, entry, not, take) => pick({ title: T.compareto(nameOf(tree)), text: T.pickany, entry, not: () => not.map(canon), likely: () => similar(tree, entry), take });
function against(tree) {
  const entry = here();
  askfor(tree, entry, [tree], g => { versus(tree, treeOf(g, entry), entry); location.replace("#compare"); });
}
function swap(side) {
  const now = duel, other = side === "a" ? now.b : now.a;
  askfor(other, now.entry, [now.a, now.b], g => { now[side] = treeOf(g, now.entry); now.tried.push(now[side]); history.back(); });
}
async function drawCompare() {
  const { a, b, entry } = duel, box = $("view-compare"), top = el("div", null, "top"), grid = el("div", null, "duel");
  top.append(button("‹ " + T.back, "quiet", () => history.back()));
  const rest = [...(entry ? entry.result.trees : []), ...duel.tried, b].filter((t, i, all) => t.name !== a.name && all.findIndex(x => x.name === t.name) === i);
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
    for (const [side, t] of [["a", a], ["b", b]]) { const x = button(T.swap, "swap", () => swap(side)); x.setAttribute("aria-label", T.swap + ": " + nameOf(t)); grid.append(x); }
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
    if (current === entry && !$("view-result").hidden) document.querySelector("#view-result .top").append(tools(entry));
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
function findButton(f, detail, from) {
  const b = button(null, "find", async () => {
    startOver();
    current = { ...f, own: (await store.photos(f.id)) || [f.thumb], saved: true, opened: from || true };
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
  const box = $("finds"), shelf = drawShelf();
  let finds;
  await updated; await loadGuide();
  try { finds = await store.list(); } catch { return box.replaceChildren(el("p", T.nolibrary, "soft")); }
  if (!finds.length) {
    const blank = el("div", null, "blankpage");
    blank.append(el("h2", T.empty), el("p", prefs.save ? T.empty2 : T.emptyoff, "soft"));
    box.replaceChildren(blank);
    return shelf;
  }
  const grid = el("div", null, "grid");
  grid.append(...finds.map(f => findButton(f, true)));
  const standalone = navigator.standalone || matchMedia("(display-mode: standalone)").matches;
  const iphone = "standalone" in navigator && !standalone;
  box.replaceChildren(...[el("h2", T.yourtrees), el("p", T.counts(finds.length, new Set(finds.map(f => canon(chosenTree(f)))).size), "soft"), iphone && el("p", T.safari, "soft"), grid].filter(Boolean));
  return shelf;
}

// ---- Guide ----
let filter = "all";
// Another page can ask for a tree: { title, text, entry, not(), likely(), take(tree) }.
// Meanwhile what was searched in the guide is put aside.
let picking = null, aside = null;
function pick(wish) {
  aside = { text: $("search").value, filter, place: places.guide };
  whole(); picking = wish; go("guide");
}
function picked() {
  picking = null;
  $("search").value = aside.text; filter = aside.filter; places.guide = aside.place;
}
function treePicture(g) {
  const first = ["leaf", "tree", "fruit", "bark"].flatMap(p => g.photos[p] || [])[0], img = el(first ? "img" : "span", null, first ? "" : "blank");
  if (first) { img.alt = ""; img.loading = "lazy"; load(img, first, "small"); }
  return img;
}
function treeTile(g, click) {
  const b = button(null, "find", click);
  b.append(treePicture(g), el("span", g.names[prefs.lang], "n"), el("span", g.name, "d latin"));
  return b;
}
const whole = () => { $("search").value = ""; filter = "all"; places.guide = $("filters").scrollLeft = 0; };      // the full guide, from the top
async function drawGuide() {
  const box = $("trees");
  $("guidetitle").textContent = picking ? picking.title : T.guide;
  $("pickback").hidden = !picking && !gather;
  $("pickback").replaceChildren(button("‹ " + T.back, "quiet", () => history.back()));
  $("clear").hidden = !$("search").value;
  if (!G.size) box.replaceChildren(el("p", T.loading, "soft"));
  await loadGuide(); await updated;
  if (!G.size) return box.replaceChildren(el("p", T.noguide, "soft"));
  let finds = [];
  try { finds = await store.list(); } catch {}
  const found = new Set(finds.map(settled).filter(Boolean)), all = [...G.values()];
  $("guidetext").textContent = picking ? picking.text : gather ? T.gather2 : T.guide2(all.length, all.filter(g => found.has(g.name)).length);
  $("filters").replaceChildren(...["all", "swiss", "native", "med", "world", "broad", "conifer", "palm", "small", "poisonous", "found"].map(f => { const b = button(T[f], null, () => { filter = f; drawGuide(); }); b.setAttribute("aria-pressed", f === filter); return b; }));
  const plain = s => s.toLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g, ""), words = plain($("search").value.trim());
  const fits = g => ({ ...groups(g), small: g.height[g.height.length - 1] <= 8, poisonous: g.poison > 0, found: found.has(g.name) })[filter]
    && plain([g.name, ...Object.values(g.names)].join(" ")).includes(words);
  const not = picking && picking.not ? picking.not() : [];
  const list = all.filter(g => fits(g) && !not.includes(g.name)).sort((a, b) => a.names[prefs.lang].localeCompare(b.names[prefs.lang], prefs.lang)), grid = el("div", null, "grid");
  // A long list gets a heading for each letter, and a row of letters to jump to them.
  const letter = g => plain(g.names[prefs.lang])[0].toUpperCase(), marks = new Map(), jump = $("letters");
  jump.hidden = words || list.length < 60;
  const tile = g => {
    const b = treeTile(g, () => picking ? picking.take(g) : openThing(g, "guide"));
    if (gather) collect(b, g);
    else if (found.has(g.name)) b.append(el("span", "✓", "ok"));
    return b;
  };
  const likely = picking && !words && filter === "all" ? picking.likely().filter(g => !not.includes(g.name)).slice(0, 6) : [];
  if (likely.length) grid.append(el("h2", T.likely, "letter"), ...likely.map(tile));
  grid.append(...list.flatMap(g => {
    const top = [];
    if (!jump.hidden && !marks.has(letter(g))) { const h = el("h2", letter(g), "letter"); marks.set(letter(g), h); top.push(h); }
    return [...top, tile(g)];
  }));
  jump.replaceChildren(...[...marks].map(([a, h]) => button(a, null, () => h.scrollIntoView({ block: "start" }))));
  box.replaceChildren(list.length ? grid : el("p", T.nothing, "soft"));
  if (!picking && !words && filter === "all") {
    box.prepend(camCard());
    // The camellias are the next page of many: their list and first pictures load now.
    if (!CAM.size) setTimeout(() => loadCamellias().then(() => { for (const c of camSorted.filter(c => c.photos.length).slice(0, 12)) warm(c.photos[0].small); }), 1500);
  }
  // A name can also be a variety of camellia.
  if (!picking && words.length > 2) {
    const kinds = el("div", null, "grid"), typed = $("search").value, fill = () => {
      let some = camMatches(typed);
      if (!some.length && !list.length) some = camGuess(typed);
      if (!some.length || $("search").value !== typed) return;
      kinds.append(el("h2", T.camkinds, "letter"), ...some.slice(0, 6).map(camTile));
      if (some.length > 6) kinds.after(button(T.camallof(some.length), "wide", () => { camWords = typed; places.camellias = 0; go("camellias"); }));
    };
    box.append(kinds);
    if (CAM.size) fill(); else loadCamellias().then(fill);
  }
  if (words) box.append(button(T.showall(all.length - not.length), "wide", () => { whole(); drawGuide(); scrollTo(0, 0); }));
}
// Whoever types further down sees the results from the first one, right below the search.
const toResults = box => { const y = box.getBoundingClientRect().top + scrollY - document.querySelector("main:not([hidden]) .search").offsetHeight - 12; if (scrollY > y) scrollTo(0, y); };
$("search").oninput = () => { drawGuide().then(() => toResults($("trees"))); };
$("search").onkeydown = e => { if (e.key === "Enter") e.target.blur(); };      // closes the keyboard
$("clear").onmousedown = e => e.preventDefault();                             // whoever is typing goes on typing
$("clear").onclick = () => { $("search").value = ""; drawGuide(); };

// ---- Camellias ----
// 830 varieties and the wild species come with the app, 23,000 others from the register that the server keeps.
const CAM = new Map();
let camLoad = null, flower = null, flowerFrom = "guide", camWords = "";      // flowerFrom: the page it was opened from
// Well-known varieties, all with pictures that were looked at: the quiz starts with these.
const FAMOUS = new Set("118 584 822 1697 1559 1459 1762 1781 1292 3310 3355 3469 3543 3749 4063 4192 4271 4565 4639 4636 5105 5324 5603 6496 6702 7425 7354 8146 8585 9105 9168 9272 10206 10554 10685 11713 12146 12178 12179 13867 13977 13981 13982 14442 15224 16191 16528 4284 17137 18057 18079 18488 18832 19078 19199 19588 19739 20342 20664 21490".split(" "));
// Pictures that clearly show one flower form, chosen by looking at each: the only ones for that question of the quiz.
const FORM_OF = new Map("1:130353564 145975975 145975981 145975988 181798914 41943994 57513334 60433233 45263171 146266415 71326940 2247874 146032664 146032699 131566869 53508927 68518854 58008775 58030937 3278853 131566928 3278828 181801033 25153328 61002443 61002440 41945469 41947200 91929924 10860160 53810564 895961|s:60986233 46831676 160102969 160102971 2247857 61216671 59814286 820081 61094216 62066234 62271902 61777366 91935273 61568845 61778688 46863390 61569148 73231382 1436486 45182908 61189850 19025275 25799311 60996805 2247890 58566329|a:41947112 1875076 41946269 41946216 41945857 41946747 41944581 41946368 816867 160102975 160102977 32128380 160102979|p:18506233 517522 91907664 41946135 62097462 62271774 62317283 57533488 1863089 91923371 6263464|r:53810577 156860761 19025288 104028237 91929905|f:21400214 45024771 48433834 51656576 41946961 41946953 56905105 160102978 189182137 3804460 45024648 710687 26891138 20835952 20806066 37003992 105882954 20826643 156807610 55921556 18506313".split("|").flatMap(x => x.slice(2).split(" ").map(id => [id, x[0]])));
const NO_FLOWER = new Set("22954066 58016724 100020515 100020512 58017113".split(" "));      // pictures of leaves, buds or the whole shrub
const camFilter = { color: "", form: "", more: "photo" };
const camReset = () => Object.assign(camFilter, { color: "", form: "", more: "photo" });
function loadCamellias() {
  return camLoad ||= fetch("/camellias").then(r => r.ok ? r.json() : Promise.reject()).then(async ({ ours, kinds, others }) => {
    for (const row of ours) CAM.set(row.id, row);
    camCount = ours.length + (others ? others.split("\n").length : 0);
    const from = kinds.map(kind => kind.replace(/^C\. /, "").replace(/ C\. /g, " "));
    for (const line of others ? others.split("\n") : []) {
      const [id, name, kind, looks] = line.split("\t"), [color, second, pattern, form, size, early, late, scent] = [...looks].map(x => x === "-" ? "" : x);
      CAM.set(id, { id, name, from: from[kind], color, second, pattern, form, size, season: early + late, scent, photos: [], more: 1 });
    }
    for (const c of CAM.values()) {
      if (c.wild) wildFacts(c);
      c.soon = !c.photos.length && !c.wild; c.plain = camPlain(c.wild ? c.from : c.name); c.other = c.also ? camPlain(c.also) : "";
    }
    camSorted = camSort([...CAM.values()]);
    await camNews();
  }).catch(() => { camLoad = null; });
}
// A wild species is called by its Latin name. "wide" is in centimetres, "months" are numbers such as 11-2.
function wildFacts(c) {
  const across = (c.wide || "").split("\u2013").map(parseFloat), middle = (across[0] + across[across.length - 1]) / 2;
  c.name = "Camellia " + c.from;
  c.across = c.wide; c.wide = 0;
  if (middle) c.size = middle < 6 ? "m" : middle < 7.5 ? "s" : middle < 10 ? "M" : middle < 12.5 ? "L" : "V";
}

// The server looks up where the register shows its photographs, one variety after the other.
// Those that are on this screen come first, and the list fills up by itself.
let camSorted = [], camCount = 0, camSince = "", camLeft = 0, camAsked = 0, camMore = false;
const wanted = new Set();
async function camNews() {
  camAsked = Date.now();
  const want = [...wanted].slice(-60);
  wanted.clear();
  try {
    const reply = await fetch("/flowers?since=" + camSince + (want.length ? "&want=" + want.join() : ""));
    if (!reply.ok) return;
    const news = await reply.json();
    camSince = news.since; camLeft = news.left;
    // Right after a restart the server had only the varieties that come with the app.
    if (news.all > camCount && !camMore) { camMore = true; camLoad = null; camSince = ""; await loadCamellias(); if (shown === "camellias") drawCamellias(); return; }
    for (const id of news.none) if (CAM.has(id)) CAM.get(id).soon = false;
    for (const [id, photo] of Object.entries(news.photos)) {
      const c = CAM.get(id), [start, credit, kind] = photo, small = "/flower/c" + id + "-" + start;
      if (!c || (c.photos.length && !c.photos[0].brief)) continue;
      if (!c.photos.length || c.photos[0].small !== small) c.fresh = true;
      c.photos = [{ small, credit, brief: 1, ...(kind === 1 ? { early: 1 } : kind ? { scan: 1 } : {}) }]; c.soon = false;
    }
    for (const b of document.querySelectorAll("#camgrid .find, #view-playlist .find")) {
      const img = b.querySelector("img");
      if (b.camellia && b.camellia.fresh && img.src) img.replaceWith(camPicture(b.camellia, false, true));
    }
    for (const c of CAM.values()) c.fresh = false;
    if (shown === "quiz") drawQuiz();
  } catch {}
}
setInterval(() => {
  if (document.hidden || !CAM.size || !camLeft || !["camellias", "playlist", "quiz"].includes(shown)) return;
  // Often while there are drawings on the screen that may still become a photograph.
  const near = shown === "camellias" && [...document.querySelectorAll("#camgrid .find")].some(b => b.camellia.soon && b.querySelector(".drawn") && Math.abs(b.getBoundingClientRect().top) < innerHeight);
  if (Date.now() - camAsked > (near ? 11000 : 60000)) camNews();
}, 4000);
// Looks up all photographs of one variety, and the large version of the one that is shown.
async function askPhotos(c, large) {
  try {
    const reply = await fetch("/flowers?id=" + encodeURIComponent(c.id) + (large == null ? "" : "&large=" + large));
    if (!reply.ok) return;
    const { photos, known } = await reply.json();
    if (known) c.soon = false;
    // The list has less about the first one. It stays the same picture, with the address that's already loaded.
    const first = c.photos[0];
    if (photos.length && first && first.brief) {
      if (photos[0].small.startsWith("/flower/" + first.small.split("-").pop())) { photos[0].small = first.small; if (!photos[0].early) delete first.early; } else c.photos = [];
    }
    photos.forEach((p, n) => { if (c.photos[n]) Object.assign(c.photos[n], p); else c.photos.push(p); });
  } catch {}
}
// Pictures are loaded long before they are scrolled into view, about six screens ahead.
const ahead = new IntersectionObserver(all => {
  let more = false;
  for (const { isIntersecting, target } of all) {
    if (!isIntersecting) continue;
    ahead.unobserve(target);
    const c = target.camellia;
    target.querySelector("img").replaceWith(camPicture(c, false, true));
    if (c.soon) { wanted.delete(c.id); wanted.add(c.id); more = true; }
  }
  if (more) { clearTimeout(ahead.soon); ahead.soon = setTimeout(camNews, 500); }
}, { rootMargin: "4500px 0px" });

// Draws a flower of that colour and form, for varieties without a picture.
const PAINT = { w: ["#fffaf0", "#d9cfb8"], l: ["#f9cdd8", "#e096ab"], p: ["#ec7f9f", "#c24a70"], r: ["#d62f3f", "#97121f"], d: ["#87182a", "#4f0814"], y: ["#f6e283", "#cdb040"], v: ["#b06bb5", "#7b3a83"], "": ["#e6e2da", "#b9b3a6"] };
const drawings = new Map();
function drawFlower(c) {
  const key = [c.color, c.second, c.pattern, c.form].map(x => x || "").join("-");
  if (!drawings.has(key)) {
    const [fill, line] = PAINT[c.color || ""], other = PAINT[c.second || (c.pattern ? (c.color === "w" ? "r" : "w") : "")][0], form = c.form || "s";
    const petal = (angle, far, long, wide, n) => {
      const odd = c.pattern === "b" && n % 3 === 1, edge = c.pattern === "e";
      let s = `<g transform="rotate(${angle.toFixed(1)} 50 50) translate(50 ${(50 - far).toFixed(1)})"><ellipse rx="${wide}" ry="${long}" fill="${odd ? other : fill}" stroke="${edge ? other : line}" stroke-width="${edge ? 2.2 : .6}"/>`;
      if (c.pattern === "s") s += `<path d="M${-wide * .4} ${-long * .7}L${-wide * .15} ${long * .4}M${wide * .35} ${-long * .75}L${wide * .1} ${long * .3}" stroke="${other}" stroke-width="1.5"/>`;
      return s + "</g>";
    };
    const row = (count, far, long, wide, turn = 0) => Array.from({ length: count }, (_, n) => petal(turn + n * 360 / count, far, long, wide, n)).join("");
    const stamens = r => Array.from({ length: 16 }, (_, n) => { const a = n * Math.PI / 8, x = 50 + Math.cos(a) * r, y = 50 + Math.sin(a) * r; return `<path d="M50 50L${x.toFixed(1)} ${y.toFixed(1)}" stroke="#f3e3a0" stroke-width="1.2"/><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="1.7" fill="#e2a81e"/>`; }).join("") + `<circle cx="50" cy="50" r="${r * .5}" fill="#efc84a"/>`;
    const shape = {
      1: () => row(5, 21, 19, 17) + stamens(12),
      s: () => row(8, 24, 14, 12) + row(7, 16, 12, 10, 24) + stamens(9),
      a: () => row(8, 24, 14, 13) + row(11, 13, 5.5, 4, 10) + row(8, 8, 5, 3.7, 30) + row(5, 3, 4, 3.4),
      p: () => row(9, 25, 13, 12) + row(7, 17, 11, 9, 15) + row(6, 10, 8, 6, 40) + row(4, 5, 6.5, 4.5, 10) + Array.from({ length: 5 }, (_, n) => `<circle cx="${(50 + Math.cos(n * 2.4) * 8).toFixed(1)}" cy="${(50 + Math.sin(n * 2.4) * 8).toFixed(1)}" r="1.5" fill="#e2a81e"/>`).join(""),
      r: () => row(9, 26, 12, 12) + row(8, 19, 11, 10, 20) + row(7, 12, 9, 8, 5) + stamens(4.5),
      f: () => row(10, 27, 11, 11) + row(9, 21, 10, 9.5, 18) + row(8, 15, 9, 8, 5) + row(6, 9.5, 7, 6.5, 28) + row(4, 4.5, 5, 4.8, 10) + row(1, 0, 3, 2.8),
      d: () => row(9, 26, 12, 12) + row(8, 19, 11, 10, 20) + row(7, 12, 9, 8, 5) + row(5, 6, 6.5, 6, 30),
    }[form]();
    const leaf = a => `<g transform="rotate(${a} 50 50)"><path d="M50 30Q36 14 50 -2Q64 14 50 30Z" fill="#4c7a50"/><path d="M50 28V2" stroke="#86ad84" stroke-width="1"/></g>`;
    drawings.set(key, "data:image/svg+xml," + encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100">${leaf(48)}${leaf(-58)}${leaf(168)}${shape}</svg>`));
  }
  return drawings.get(key);
}

// The kinds of camellia that differ in looks and care: autumn, reticulata, williamsii, snow, Higo, tea, japonica, others.
const camGroup = from => { for (const [words, group] of [[/sasanqua|hiemalis|vernalis/, "s"], [/rusticana/, "n"], [/higo/i, "g"], [/sinensis|assamica/, "t"], [/williamsii|saluenensis/, "w"], [/reticulata/, "r"], [/^japonica$/, "j"]]) if (words.test(from || "")) return group; return "h"; };
// Yellow ones come from warm forests. Those with a text of their own keep it: japonica, sasanqua, the tea plant and so on.
const wildGroup = c => c.color === "y" ? "y" : /^(?:japonica|sasanqua|rusticana|sinensis|assamica|reticulata)$/.test(c.from) ? camGroup(c.from) : "x";
const monthName = n => new Intl.DateTimeFormat(prefs.lang, { month: "long" }).format(new Date(2026, n - 1, 15));
const monthsText = m => m && upper(m.split("-").map(n => monthName(+n)).join("\u2013"));
const homeText = r => r && r.replace(/\b[A-Z]{2}\b/g, code => T.camplaces[code] || code);
// The places of the months in the bar, which runs from October to May. Empty if it flowers in summer.
function barMonths(m) {
  const all = new Set();
  if (!m) return all;
  const [from, to] = [...m.split("-"), m].map(Number);
  for (let n = from; ; n = n % 12 + 1) { const at = (n + 2) % 12; if (at > 7) return new Set(); all.add(at); if (n === (to || from) || all.size > 11) return all; }
}
// Parents, sports and namesakes that are in the list too.
function camKin(c, f) {
  const names = new Set([f.from, f.sport, ...(f.sports || [])].filter(Boolean).flatMap(s => [...s.matchAll(/'([^']+)'|\(([^)]+)\)/g)].map(m => m[1] || m[2])
    .concat(s.split(" \u00d7 ").map(x => x.replace(/\([^)]*\)/g, "").replace(/C\. [a-z]+ ?(?:hybrid ?)?/, "").replace(/'/g, "")))).map(camPlain).filter(x => x.length > 2));
  // Of a wild species: the varieties that descend from it.
  if (c.wild) return camSorted.filter(x => !x.wild && (x.from || "").split(/[^a-z]+/i).includes(c.from)).sort((a, b) => (b.photos.length > 0) - (a.photos.length > 0)).slice(0, 10);
  const own = c.plain || camPlain(c.name), near = x => own.length > 4 && x.plain.startsWith(own) && /^(?:variegated|pink|white|red|blush|supreme|rosea|alba|rubra|sport)/.test(x.plain.slice(own.length));
  return camSorted.filter(x => x.id !== c.id && (names.has(x.plain) || (x.also && x.also.split(/, ?/).some(a => names.has(camPlain(a)))) || near(x) || (x.plain.length > 4 && own.startsWith(x.plain) && /^variegated/.test(own.slice(x.plain.length))))).slice(0, 10);
}

const colorText = c => !c.color ? "" : T.camcolors[c.color] + (c.pattern ? T.campatterns[c.pattern](c.second && T.camtints[c.second]) : "");
const speciesText = from => !from || from === "hybrid" ? T.camhybrid : /^[A-Z]/.test(from) ? T.camgroup(from) : from.endsWith(" hybrid") ? T.camhybridof("C. " + from.replace(" hybrid", ""))
  : from.includes("×") ? "C. " + from.replace(/× /g, "× C. ") : "Camellia " + (from === "williamsii" ? "× " : "") + from;
function camPicture(c, big, now) {
  const img = el("img");
  img.alt = "";
  if (!big && !now) img.loading = "lazy";
  if (c.photos.length) {
    // Until the photo is there, its drawing shows through.
    img.classList.add("peek");
    img.style.background = `url("${drawFlower(c)}") center/72% no-repeat var(--empty)`;
    img.addEventListener("load", () => { img.style.background = ""; }, { once: true });
    load(img, c.photos[0], big ? "medium" : "small", () => { img.classList.remove("wait"); img.src = drawFlower(c); });
  }
  else { img.src = drawFlower(c); img.className = "drawn"; }
  return img;
}
function camTile(c, inGrid) {
  const b = button(null, "find", () => openThing(c, shown === "camellia" ? flowerFrom : shown === "playlist" ? shown : "guide")), img = inGrid === true ? el("img") : camPicture(c, false, true);
  b.camellia = c;
  if (inGrid === true) { img.alt = ""; ahead.observe(b); }
  b.append(img, el("span", c.name, "n"), el("span", upper([T.camcolors[c.color], T.camforms[c.form]].filter(Boolean).join(", ").toLowerCase()) || T.camunknown, "d"));
  if (gather) collect(b, c);
  return b;
}
function camCard() {
  const b = button(null, "camcard", () => { camWords = ""; places.camellias = 0; go("camellias"); }), img = el("img"), words = el("div");
  img.src = drawFlower({ color: "r", form: "f" }); img.alt = "";
  words.append(el("b", T.cam), el("span", T.camcard));
  b.append(img, words, el("span", "\u203a"));
  return b;
}
const camPlain = s => s.toLowerCase().normalize("NFD").replace(/[^a-z0-9]/g, "");
const camSort = list => list.sort((a, b) => a.plain < b.plain ? -1 : a.plain > b.plain ? 1 : 0);
const camWord = words => camPlain(words.replace(/^\s*(?:camell?ias?|c\.)\s+/i, ""));
// The same name first, then those that start like it, and those with a photo before the others.
function camMatches(words) {
  const w = camWord(words), rank = c => (c.plain === w ? 0 : c.plain.startsWith(w) ? 2 : c.plain.includes(w) ? 4 : c.other.includes(w) ? 6 : 8) + (c.photos.length ? 0 : 1);
  if (!w) return [];
  // The name of a species also finds its varieties.
  const kind = w.length > 4 ? c => c.from && c.from.toLowerCase().includes(w) : () => false;
  return camSorted.filter(c => c.plain.includes(w) || c.other.includes(w) || kind(c)).map(c => [rank(c), c]).sort((a, b) => a[0] - b[0]).map(x => x[1]);
}
// Names that differ by a few letters, for whoever isn't sure how it's written.
function camGuess(words) {
  const w = camWord(words), limit = w.length > 9 ? 3 : w.length > 5 ? 2 : w.length > 3 ? 1 : 0, found = [];
  for (const c of limit ? camSorted : []) {
    const names = [c.plain, ...(c.also ? c.also.split(/, ?/).map(camPlain) : [])];
    // While someone is still typing, the start of a name counts too.
    const far = Math.min(...names.flatMap(n => Math.abs(n.length - w.length) <= limit ? [distance(w, n)] : n.length > w.length && w.length > 6 ? [distance(w, n.slice(0, w.length))] : []));
    if (far <= limit) found.push([far - (c.wild ? .5 : 0) + (c.photos.length ? 0 : .2), c]);
  }
  return found.sort((a, b) => a[0] - b[0]).slice(0, 12).map(x => x[1]);
}

// Of 24,000 camellias only the tiles near the screen exist. All rows are equally high, so the place
// of each is known before it's drawn. They come long before they're scrolled into view.
const BLOCK = 60;
const blocks = new IntersectionObserver(all => {
  let more = false;
  for (const { target, isIntersecting } of all) {
    if (isIntersecting === !!target.firstChild) continue;
    if (!isIntersecting) { target.replaceChildren(); continue; }
    target.append(...target.items.map(c => camTile(c)));
    for (const c of target.items) if (c.soon) { wanted.delete(c.id); wanted.add(c.id); more = true; }
  }
  if (more) { clearTimeout(ahead.soon); ahead.soon = setTimeout(camNews, 500); }
}, { rootMargin: "4500px 0px" });
function longGrid(list) {
  const parts = [];
  for (let n = 0; n < list.length; n += BLOCK) { const b = el("div", null, "grid block"); b.items = list.slice(n, n + BLOCK); parts.push(b); }
  return parts;
}
function sizeBlocks() {
  const all = $("camgrid").querySelectorAll(".block");
  if (!all.length || !all[0].clientWidth) return;
  const columns = getComputedStyle(all[0]).gridTemplateColumns.split(" "), row = parseFloat(columns[0]) + 86;
  $("camgrid").style.setProperty("--row", row + "px");
  for (const b of all) { const rows = Math.ceil(b.items.length / columns.length); b.style.height = rows * row + (rows - 1) * 12 + "px"; }
}
new ResizeObserver(sizeBlocks).observe($("camgrid"));

let camAsk = 0;
async function drawCamellias() {
  const box = $("camgrid");
  $("camback").replaceChildren(button("\u2039 " + T.back, "quiet", () => history.back()), ...(gather ? [] : [button(T.quiz + " \u203a", "quiet", () => { setRules({ about: "camellias" }); go("quiz"); })]));
  if ($("camsearch").value !== camWords) $("camsearch").value = camWords;
  $("camclear").hidden = !camWords;
  if (!CAM.size) box.replaceChildren(el("p", T.loading, "soft"));
  await loadCamellias();
  if (!CAM.size) return box.replaceChildren(el("p", T.noguide, "soft"));
  $("camtext").textContent = gather ? T.gather2 : T.cam2(CAM.size);
  const chips = (id, key, items) => $(id).replaceChildren(...items.map(([value, text, art]) => {
    const b = button(text, art ? "art" : null, () => { camFilter[key] = camFilter[key] === value ? "" : value; $("camletters").scrollLeft = 0; drawCamellias(); });
    if (art) b.prepend(art);
    b.setAttribute("aria-pressed", camFilter[key] === value);
    return b;
  }));
  const dot = c => { const i = el("i"); i.style.background = PAINT[c][0]; return i; }, icon = form => { const img = el("img"); img.alt = ""; img.src = drawFlower({ color: "p", form }); return img; };
  chips("camcolors", "color", [["", T.camall], ..."wlprdyv".split("").map(c => [c, T.camcolors[c], dot(c)])]);
  chips("camforms", "form", [["", T.camanyform], ..."1saprfd".split("").map(f => [f, T.camforms[f], icon(f)])]);
  chips("cammore", "more", [["photo", T.camphoto], ["", T.camany], ["wild", T.camwild], ["park", T.campark], ["two", T.camtwo], ["scent", T.camscent]]);
  const words = camWord(camWords), more = { "": () => true, wild: c => c.wild, park: c => c.park, photo: c => words || c.photos.length, two: c => c.pattern, scent: c => c.scent }[camFilter.more];
  const fits = c => (!camFilter.color || c.color === camFilter.color) && (!camFilter.form || c.form === camFilter.form) && more(c);
  const list = (words ? camMatches(camWords) : camSorted).filter(fits), guesses = words.length > 3 && !list.length ? camGuess(camWords) : [];
  const parts = [], jump = $("camletters"), marks = [], letter = c => /^[a-z]/.test(c.plain) ? c.plain[0].toUpperCase() : "#";
  jump.hidden = !!words || list.length < 60;
  if (jump.hidden) parts.push(...longGrid(list));
  else for (let n = 0; n < list.length;) {
    let end = n;
    while (end < list.length && letter(list[end]) === letter(list[n])) end++;
    const h = el("h2", letter(list[n]), "letter");
    marks.push(h);
    parts.push(h, ...longGrid(list.slice(n, end)));
    n = end;
  }
  jump.replaceChildren(...marks.map(h => button(h.textContent, null, () => h.scrollIntoView({ block: "start" }))));
  blocks.disconnect();
  box.replaceChildren(...(guesses.length ? [] : [el("p", T.camcount(list.length), "soft")]), ...parts);
  if (guesses.length) box.append(el("h2", T.camguess, "letter"), ...longGrid(guesses));
  sizeBlocks();
  box.querySelectorAll(".block").forEach(b => blocks.observe(b));
  const narrowed = camFilter.color || camFilter.form || camFilter.more;
  if (narrowed && !words) box.append(button(T.camshowall(CAM.size), "wide", () => { Object.assign(camFilter, { color: "", form: "", more: "" }); drawCamellias(); scrollTo(0, 0); }));
  // The rest of the register, as soon as the typing stops.
  const ask = ++camAsk;
  if (words.length < 2) return;
  const rest = el("section");
  box.append(rest);
  await new Promise(done => setTimeout(done, 350));
  if (ask !== camAsk) return;
  try {
    const reply = await fetch("/register?q=" + encodeURIComponent(camWords)), found = await reply.json();
    if (!reply.ok || ask !== camAsk) return;
    if (!found.all) return rest.append(el("p", T.camwait, "soft"));
    // Other names of the same variety, which only the server knows.
    const others = found.rows.filter(([id, also]) => also && CAM.has(id) && !list.includes(CAM.get(id))), more = el("div", null, "grid");
    if (!others.length) return;
    more.append(...others.map(([id, also]) => { const b = camTile(CAM.get(id)); b.querySelector(".d").textContent = T.also + also; return b; }));
    rest.append(el("h2", T.camothers, "letter"), more);
  } catch {}
}

const registerPage = c => "https://camellia.iflora.cn/Cutivars/Detail?latin=" + encodeURIComponent(c.name);
async function drawCamellia() {
  const c = flower, box = $("view-camellia"), top = el("div", null, "top"), card = el("article", null, "tree"), media = el("div", null, "media"), body = el("div", null, "body");
  top.append(button("\u2039 " + T.back, "quiet", () => history.back()), listButtons(c));
  const hero = button(null, "hero"), row = el("div", null, "thumbs"), by = el("p", null, "by");
  let at = 0, seeking = false;
  const show = n => {
    at = n;
    const photo = c.photos[n], img = camPicture({ ...c, photos: photo ? [photo] : [] }, true);
    img.alt = c.name;
    hero.replaceChildren(img);
    hero.disabled = !photo;
    if (!photo) hero.append(el("span", seeking ? T.camseek : c.soon ? T.camlater : T.camdrawn, "tag"));
    hero.onclick = () => { view(c.name, c.photos); turn(at); };
    sign(n);
    row.querySelectorAll("button").forEach((b, k) => b.setAttribute("aria-pressed", k === n));
  };
  // Who took it. Once that's known, the large version is looked up too.
  const sign = n => {
    const photo = c.photos[n];
    by.replaceChildren();
    if (photo && (photo.far || photo.brief || c.wild)) {
      const link = el("a", T.photo + (photo.credit || "") + (c.wild ? "" : (photo.credit ? ", " : "") + "International Camellia Register"));
      link.href = photo.page || registerPage(c); link.target = "_blank"; link.rel = "noopener";
      by.append(link);
      if (photo.register && !photo.medium && !photo.asked) { photo.asked = true; askPhotos(c, n).then(() => { if (flower === c && at === n && photo.medium) sharpen(photo); }); }
    }
  };
  // The large version replaces the small one once it has arrived.
  const sharpen = photo => {
    const big = new Image();
    big.referrerPolicy = "no-referrer";
    big.onload = () => { const img = hero.querySelector("img"); if (flower === c && c.photos[at] === photo && img) { img.turn = null; img.src = photo.medium; } if ($("viewer").open && gallery[index] === photo) load($("vimg"), photo, "large"); };
    big.src = photo.medium;
  };
  const paint = (n, keep) => {
    row.replaceChildren(...(c.photos.length > 1 ? c.photos.map((photo, n) => { const b = button(null, null, () => show(n)), img = el("img"); img.alt = T.photo + (n + 1); load(img, photo, "small"); b.append(img); return b; }) : []));
    row.hidden = c.photos.length < 2;
    if (keep) row.querySelectorAll("button").forEach((b, k) => b.setAttribute("aria-pressed", k === n)); else show(n);
  };
  if (!c.full && !c.wild && !(c.photos[0] && c.photos[0].id)) {
    seeking = true;
    const some = c.photos.length, first = c.photos[0];
    askPhotos(c).then(() => {
      seeking = false; c.wide = 0; c.full = !(c.photos[0] && c.photos[0].early);
      if (flower !== c) return;
      const same = !!some && c.photos[0] === first;
      if (!same || c.photos.length > some) paint(at, same);
      if (same) sign(at);
    });
  }
  paint(0);
  // Many photos on the web may not be copied, but they can be looked at there.
  const web = el("a", T.camweb, "web");
  web.href = "https://www.google.com/search?udm=2&q=" + encodeURIComponent(c.wild ? '"' + c.name + '"' : "Camellia '" + c.name.replace(/ \(.*\)$/, "") + "'");
  web.target = "_blank"; web.rel = "noopener noreferrer";
  media.append(hero, row, by, web);
  const names = el("div", null, "names"), words = el("div"), simple = /^[a-z]+$/.test(c.from || "") && c.from !== "hybrid", latin = el("p", null, "latin");
  const fillLatin = () => { latin.textContent = c.wild ? T.camwildone : (simple ? speciesText(c.from) : "Camellia") + " \u2018" + c.name.replace(/ \(.*\)$/, "") + "\u2019" + (c.ja ? "  " + c.ja : ""); };
  fillLatin();
  words.append(el("h2", c.name), latin);
  if (c.also) words.append(el("p", T.also + c.also, "soft"));
  names.append(words);
  const facts = el("dl", null, "facts"), story = el("section"), group = c.wild ? wildGroup(c) : camGroup(c.from);
  const table = (box, rows) => box.replaceChildren(...rows.filter(x => x[1]).map(([name, value]) => { const d = el("div"); d.append(el("dt", name), el("dd", value)); return d; }));
  const bare = s => s && s.replace(/^'([^']+)'$/, "$1"), local = s => prefs.lang === "it" ? s.replace(/(\d)\.(\d)/g, "$1,$2") : s;
  // First what the app knows, then again with what its description adds.
  const fillFacts = (f, mean) => {
    const size = T.camsizes[c.size];
    if (c.wild) table(facts, [[T.camcolor, colorText(c)], [T.camsize, c.across && local(c.across) + " cm"], [T.campetals, c.petals], [T.camseason, monthsText(c.months)], [T.camscent2, c.scent && T.yes],
      [T.camtall, c.tall && local(c.tall) + " m"], [T.camhigh, c.high && c.high + " m"], [T.camhome, homeText(c.range)]]);
    else table(facts, [[T.camcolor, colorText(c)], [T.camsize, f.wide ? local((size ? size.split(",")[0] + ", " : "") + f.wide + " cm") : size], [T.campetals, f.petals],
      [T.camseason, c.season && upper(c.season.length > 1 ? T.camrange(T.camseasons[c.season[0]], T.camseasons[c.season[1]]) : T.camseasons[c.season])], [T.camscent2, c.scent && T.yes],
      [T.camgrowth, f.growth && f.growth.length && upper(f.growth.map(g => T.camgrows[g]).join(", "))], [T.camleaves, f.leaves && T.camleaves2],
      [T.camstrong, [f.hardy && T.camhardy, f.sun && T.camsun].filter(Boolean).join(", ")], [T.camspecies, speciesText(c.from)], [T.camsee, c.park && T.camsee2], [T.camstate, c.gone && c.gone !== "no" && T.camgone]]);
    const origin = el("dl", null, "facts"), kin = camKin(c, f), parts = [el("h3", T.camstory)];
    table(origin, [[T.camby, f.by], [f.from && f.from.includes("\u00d7") ? T.camparents : T.camseed, bare(f.from)], [T.camsport, bare(f.sport)], [T.camsports, f.sports && f.sports.join(", ")],
      [T.camfirst, f.first], [T.camsince, c.year], [T.camland, T.camlands[c.land] || c.land], [T.cammean, mean && "\u201c" + mean + "\u201d"], [T.camprizes, f.prizes && f.prizes.join(", ")]]);
    if (origin.children.length) parts.push(origin);
    if (kin.length) { const r = el("div", null, "row"); r.append(...kin.map(camTile)); parts.push(el("p", c.wild ? T.camchildren : T.camkin, "soft"), r); }
    story.replaceChildren(...(origin.children.length || (c.wild && kin.length) ? parts : []));
  };
  fillFacts(c.text ? camFacts(c.text) : {}, c.mean);
  body.append(names, facts);
  // The months of flowering, from October to May.
  const months = c.wild ? barMonths(c.months) : new Set([...(c.season || (group === "s" ? "e" : ""))].flatMap(x => ({ e: [0, 1, 2], m: [3, 4], l: [5, 6] })[x]));
  if (months.size) {
    if (!c.wild && months.has(0) && months.has(5)) [3, 4].forEach(m => months.add(m));
    const bar = el("div", null, "months");
    bar.append(...T.camletters.map((letter, m) => { const i = el("i", letter); if (months.has(m)) i.className = "on"; return i; }));
    bar.setAttribute("aria-hidden", "true");
    body.append(el("h3", T.cambloom), bar, el("p", T.cambloom2, "soft"));
  }
  if (c.form) {
    const how = el("div", null, "how camform"), line = el("div"), about = el("div"), img = el("img");
    img.src = drawFlower({ ...c, pattern: "", second: "" }); img.alt = "";
    about.append(el("b", T.camforms[c.form]), el("p", T.camformtext[c.form]));
    line.append(img, about); how.append(line);
    body.append(el("h3", T.camform), how);
  }
  // Its kind of camellia, and how to grow it.
  const [title, plain, place, cold] = T.camkind[group], about = c.wild ? c[prefs.lang] || (/^[xy]$/.test(group) ? "" : plain) : plain, care = el("ul", null, "care");
  care.append(...[[T.camsoil, T.camsoil2], [T.camplace, place], [T.camwater, T.camwater2], [T.camprune, T.camprune2], [T.camcold, cold]].map(([name, words]) => { const li = el("li"); li.append(el("b", name + ". "), words); return li; }));
  const kind = el("section"), text = el("section"), species = ({ j: "camellia japonica", s: "camellia sasanqua", t: "camellia sinensis" })[group];
  if (about) kind.append(el("h3", c.wild ? T.camabout : title), el("p", about, "text"));
  if (species) loadGuide().then(() => { if (G.has(species)) kind.append(button(T.camguide, "quiet", () => openThing(G.get(species), "camellia"))); });
  body.append(story, kind, el("h3", T.camcare), care, text);
  await loadCamellias();
  const near = [...CAM.values()].filter(x => x.id !== c.id && c.color && c.form && x.color === c.color && x.form === c.form);
  near.sort((a, b) => (b.photos.length > 0) - (a.photos.length > 0) || (b.pattern === c.pattern) - (a.pattern === c.pattern) || (b.size === c.size) - (a.size === c.size));
  if (near.length) {
    const r = el("div", null, "row");
    r.append(...near.slice(0, 12).map(camTile));
    body.append(el("h3", T.camnear), r, button(T.camnearall(near.length + 1), "wide", () => { Object.assign(camFilter, { color: c.color, form: c.form, more: "" }); camWords = ""; places.camellias = 0; go("camellias"); }));
  }
  const credit = el("p", null, "soft"), link = el("a", "International Camellia Register");
  link.href = registerPage(c); link.target = "_blank"; link.rel = "noopener";
  if (c.wild) credit.append(T.camwildcredit); else credit.append(T.camcredit, link, ", CC BY 4.0.");
  body.append(credit);
  card.append(media, body);
  const deckbox = el("div", null, "single");
  deckbox.append(card);
  if (flower !== c) return;
  box.replaceChildren(top, deckbox);
  // What was published about it, in English.
  const tell = words => { if (words) text.append(el("h3", T.camtext), el("p", words, "text")); };
  if (c.wild) return;
  if (c.text) return tell(c.text);
  try { const reply = await fetch("/register?id=" + encodeURIComponent(c.id)); if (reply.ok) { const r = await reply.json(); if (r.ready) for (const key of ["text", "mean", "ja", "year", "land", "gone"]) if (r[key]) c[key] = r[key]; if (flower === c) fillLatin(); if (c.text && flower === c) { fillFacts(camFacts(c.text), c.mean); tell(c.text); } } } catch {}
}
$("camsearch").oninput = () => { camWords = $("camsearch").value; drawCamellias(); toResults($("camgrid")); };
$("camsearch").onkeydown = e => { if (e.key === "Enter") e.target.blur(); };
$("camclear").onmousedown = e => e.preventDefault();
$("camclear").onclick = () => { camWords = ""; drawCamellias(); };
// ---- More about one camellia, read out of its description in the register ----
// The descriptions are English prose by many authors, so only clear phrases count. What isn't clear is left out.
const camFacts = (() => {
  // Text up to the end of the sentence. The point after an initial or "Dr" doesn't end it.
  const bit = "(?:\\b(?:[A-Z]|Dr|Mrs?|Ms|Prof|St|Mt|Jr|Sr|Inc|Co|Ltd|Messrs|Rev|Col|Capt|Gen)\\.|[^.;:])";
  const find = (text, words, flags = "") => (text.match(new RegExp(words, flags)) || [])[1] || "";
  const cut = (s, words) => s.split(new RegExp("\\s(?:" + words + ")(?![\\w'-])"))[0].replace(/^[\s,]+|[\s,]+$/g, "");
  const GROWTH = { upright: "u", erect: "u", spreading: "s", open: "o", compact: "c", dense: "d", bushy: "b", pendulous: "p", weeping: "p", drooping: "p", vigorous: "v", strong: "v", slow: "l", rapid: "r", fast: "r", average: "m", medium: "m", low: "w", dwarf: "w", tall: "t" };
  const kind = Object.keys(GROWTH).join("|");
  const growth = text => {
    const found = [];
    for (const s of text.split(/[.;](?=\s|[A-Z])/)) {
      for (const m of s.matchAll(new RegExp("((?:\\b(?:" + kind + ")\\b(?:,? (?:and|to|but|yet|or|somewhat|rather|very|slightly|moderately|fairly) |, | )?)+)(?:rate of |in )?(?=growth|growing|growers?\\b|habit|plant\\b|bush\\b|shrub\\b|rate\\b)|(?:growth|habit|plant|bush|shrub)[,:]?(?: \\w+){0,4}? ((?:\\b(?:" + kind + ")\\b(?:,? (?:and|to|but|yet|or|somewhat|rather|very|slightly|moderately|fairly) |, | )?)+)", "gi")))
        for (const w of (m[1] || m[2]).toLowerCase().matchAll(new RegExp("\\b(" + kind + ")\\b", "g"))) {
          // "medium" and "average" only say something about how fast it grows.
          if ("m" === GROWTH[w[1]] && !/rate|grow/i.test(s.slice(m.index, m.index + m[0].length + 12))) continue;
          if (!found.includes(GROWTH[w[1]])) found.push(GROWTH[w[1]]);
        }
    }
    return found.slice(0, 4);
  };
  const tidy = s => s.replace(/, \(/g, " (").replace(/\bC\.\s?(?:[x\u00d7]\s?)?(?=[a-z]{4})/g, "C. ").replace(/\s[xX\u00d7]\s/g, " \u00d7 ").replace(/C\. hybrid (?=['A-Z])/g, "").replace(/\s+/g, " ").split(" - ")[0].replace(/ [xX\u00d7]?\s*$/, "").trim();
  const parents = "that|which|who|first|firstly|originated|raised|by|made|named|bloom\\w*|flower\\w*|on|in|with|is|was|were|has|having|and (?:first|was|is|has|originated|raised|registered)|from|as|grown|planted|crossed|at|about|around|selected|found|introduced|registered|imported|sent|growing|when|where|but|it|also|a|an|the|this|to|for";
  const named = s => /^(?:'|C\. |[A-Z\u00c0-\u024e])/.test(s) && (/[A-Z\u00c0-\u024e]/.test(s.replace(/\bC\. ?/g, "")) || /C\. [a-z]{4}.*\u00d7/.test(s));
  return text => {
    const t = " " + text.replace(/[\u2018\u2019\u00b4`]/g, "'").replace(/\s+/g, " ") + " ", bare = t.replace(/\s*\([^)]*\)/g, ""), f = {};
    // Who raised it, and where.
    let by = find(bare, "(?:[Oo]riginated|[Rr]aised|[Bb]red|[Hh]ybridi[sz]ed|[Dd]eveloped|[Oo]btained)(?:(?:,? and|,) ?\\w+){0,3} ?by ?(" + bit + "{3,140})");
    by = cut(by, "as|that|which|who|from|with|first|before|about|around|during|on|by|it|is|was|has|had|at|for|when|using|in (?:the )?(?:late |early )?(?:1[6-9]|20)\\d\\d\\w?|in the|and (?:registered|propagated\\w*|introduced|named|released|first|was|is|it)|a chance|a seedling|chance").replace(/^the (?:late )?/, "").replace(/,? (?:in|and|of)$/, "").replace(/,\s*(?:a|the|in \d+.*)$/, "").split(/\sC\. ?[a-z]/)[0].replace(/([a-z])of (?=[A-Z])/g, "$1 of ").replace(/\bAust$/, "Australia");
    if (/^[A-Z\u00c0-\u024e]/.test(by) && by.length < 95) f.by = by;
    // Its parents, or the variety that it mutated from.
    const wild = "(?:the |an? )?(?:old |well-known |unregistered |Japanese |Chinese |white |pink |red )?(?:cultivar |variety |seedling )?";
    let from = cut(find(t, "\\b[Ss]eed parent:?,? (" + bit + "{3,50}?)[;,.]? (?:and )?(?:the )?[Pp]ollen parent"), parents), pollen = cut(find(t, "[Pp]ollen parent:?,? (" + bit + "{3,50})"), parents);
    from = from && pollen && !/unknown/i.test(from + pollen) ? from + " \u00d7 " + pollen : cut(find(t, "(?:\\b[Pp]arent(?:s|age)?(?: are| were| is|:)?|\\b[Cc]ross (?:of|between)|[Ss]eed(?:ling|lings|s)? (?:of|from)(?: the cross(?: of| between)?)?|\\b[Hh]ybrid (?:of|between)) " + wild + "(" + bit + "{3,120})"), parents).replace(/ and (?=C\.|')/, " \u00d7 ");
    from = tidy(from).split(/, (?!\()/)[0];
    if (named(from) && !/unknown|\bcross\b|Nurser|\d{3}/i.test(from) && from.length < 90) f.from = from;
    const sport = tidy(cut(find(t, "\\b(?:[Ss]port|[Mm]utation|[Mm]utant|[Mm]utated) (?:of|from) " + wild + "(" + bit + "{2,70})"), parents)).split(/, (?!\()/)[0];
    if (named(sport) && sport.length < 60 && !/Nurser|\d{3}/.test(sport)) f.sport = sport;
    const sports = find(t, "\\bSports?(?: include| to)?:? ?((?:'[^']{2,40}(?:'s [^']{2,30})?'|(?:[A-Z][\\w.'-]+ ?){1,5})(?:(?:, | and |, and )(?:'[^']{2,40}'|(?:[A-Z][\\w.'-]+ ?){1,5}))*)(?=[.;(]| \\(|$| Chinese| Synonym| See| Ortho)");
    if (sports) f.sports = sports.split(/, and | and |, /).map(s => s.trim().replace(/^'|'?\.?$/g, "")).filter(s => s && !/\d/.test(s) && !/^(?:Synonym|Chinese|See|Colour|Orthographic)/.test(s)).slice(0, 8);
    f.first = find(t, "[Ff]irst (?:to )?(?:flower|bloom)\\w*[^.\\d]{0,14}((?:17|18|19|20)\\d\\d)");
    const count = t.match(/(?:^|[^\d.])(\d{1,3})(?:\s?[-\u2013~]\s?(\d{1,3})| to (\d{1,3}))? ?(?:petals|petal count)\b(?! and \d| surround)/) || t.match(/\b[Pp]etals (?:about |around |approx\w* |number )?(\d{1,3})(?:\s?[-\u2013~]\s?(\d{1,3}))?(?= |,)/);
    if (count && +count[1] > 3 && +count[1] < 250) f.petals = count[1] + (count[2] || count[3] ? "\u2013" + (count[2] || count[3]) : "");
    const wide = t.match(/(\d+(?:[.,]\d+)?)(?:\s*(?:cm)?\s*(?:-|\u2013|to|~)\s*(\d+(?:[.,]\d+)?))?\s*cm\.?\s*(?:in\s+)?(?:diameter|across|dia\b|diam|wide|in width)/i);
    if (wide && !/lea(?:f|ves)[^.]*$/i.test(t.slice(Math.max(0, wide.index - 70), wide.index)) && parseFloat(wide[1]) > 2 && parseFloat(wide[2] || wide[1]) < 25) f.wide = wide[1] + (wide[2] ? "\u2013" + wide[2] : "");
    f.growth = growth(bare);
    f.hardy = /\b(?:very|extremely|quite|cold|frost|winter)[\s-]+hardy|cold[\s-]+(?:resist|toler)/i.test(t);
    f.sun = /sun[\s-]+(?:toler|hardy|resist)|toler\w+ (?:of )?(?:full )?sun/i.test(t);
    f.leaves = /variegated (?:foliage|leaves|leaf)|(?:foliage|leaves)[^.;]{0,50}\bvariegat/i.test(t);
    const prizes = [...bare.matchAll(/((?:(?:[A-Z][\w-]+(?:'s)?|[A-Z]\.|of|the|for) ){0,7}(?:Award of (?:Garden )?Merit|First Class Certificate|Hall of Fame|Award|Medal|Trophy))\b/g)].map(m => m[1].replace(/^(?:(?:The|the|of|for|In|It|Received|Winner|Awarded|Won) )+/, "")).filter(p => p.split(" ").length > 1);
    if (prizes.length) f.prizes = [...new Set(prizes)].slice(0, 3);
    return f;
  };
})();
// ---- Favourites and playlists: kept on this device only ----
// They hold trees of the guide { k: "t", id }, camellias { k: "c", id } and your own finds { k: "f", id }.
// A camellia that doesn't come with the app keeps its facts in the item, as c.
const HEART = `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linejoin="round" aria-hidden="true"><path d="M12 20.300C6.500 16.600 3.500 13.300 3.500 9.500A4.500 4.500 0 0 1 12 7.300a4.500 4.500 0 0 1 8.500 2.200c0 3.800-3 7.100-8.500 10.800z"/></svg>`;
const ADDTO = `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" aria-hidden="true"><path d="M3.500 6.500h15M3.500 12h9M3.500 17.500h6.500M17 12.500v8M13 16.500h8"/></svg>`;
let mylists = [], openList = "fav", editing = false;
let gather = null;          // the playlist that is being filled in the guide
function readLists() {
  let all = null;
  try { all = JSON.parse(localStorage.getItem("treeid-lists")); } catch {}
  mylists = Array.isArray(all) ? all.filter(l => l && l.id && Array.isArray(l.items)) : [];
  if (!mylists.some(l => l.id === "fav")) mylists.unshift({ id: "fav", items: [] });
}
readLists();
addEventListener("storage", e => { if (e.key === "treeid-lists") readLists(); });       // changed in another window
function saveLists() {
  let kept = true;
  try { localStorage.setItem("treeid-lists", JSON.stringify(mylists)); } catch { kept = false; }
  if (navigator.storage && navigator.storage.persist) navigator.storage.persist().catch(() => {});
  if (!kept) setTimeout(() => toast(T.nolists));          // after any other message
}
const listOf = id => mylists.find(l => l.id === id);
const titleOf = l => l.id === "fav" ? T.favourites : l.name;
const holds = (l, item) => l.items.some(x => x.k === item.k && x.id === item.id);
function flip(l, item) {
  const had = holds(l, item);
  if (had) l.items = l.items.filter(x => x.k !== item.k || x.id !== item.id); else l.items.push(item);
  saveLists();
  return !had;
}
function newList(name) {
  const l = { id: Date.now().toString(36) + Math.random().toString(36).slice(2, 5), name, items: [] };
  mylists.push(l);
  saveLists();
  return l;
}
// A find that was deleted leaves all playlists.
function dropFinds(gone) {
  for (const l of mylists) l.items = l.items.filter(x => x.k !== "f" || !gone(x.id));
  saveLists();
}
const isFind = x => !!x.result, isCam = x => !x.key && !x.result;
const LASTING = ["id", "name", "also", "from", "ja", "year", "land", "color", "second", "pattern", "form", "size", "season", "scent", "gone"];
function itemOf(x) {
  if (isFind(x)) return { k: "f", id: x.id };
  if (x.key) return { k: "t", id: x.key };
  if (CAM.has(x.id) && !x.more) return { k: "c", id: x.id };
  const c = {}, p = x.photos[0];
  for (const field of LASTING) if (x[field]) c[field] = x[field];
  if (p) c.photos = [{ small: p.small, far: p.far, early: p.early, brief: p.brief, register: p.register, credit: p.credit, page: p.page, scan: p.scan }];
  return { k: "c", id: x.id, c };
}
// The trees, camellias and finds of a playlist.
const visitors = new Map();
function visitor(item) {
  if (!item.c) return null;
  if (!visitors.has(item.id)) visitors.set(item.id, { ...item.c, photos: (item.c.photos || []).map(p => ({ ...p })), wide: 1 });
  return visitors.get(item.id);
}
const contents = (l, finds) => l.items.map(item => item.k === "t" ? G.get(item.id) : item.k === "f" ? finds.find(f => f.id === item.id) : CAM.get(item.id) || visitor(item)).filter(Boolean);
async function gatherAll(some) {
  await loadGuide(); await updated;
  if (some.some(l => l.items.some(x => x.k === "c"))) await loadCamellias();
  try { return await store.list(); } catch { return []; }
}
const nameThing = x => isFind(x) ? nameOf(chosenTree(x)) : x.key ? x.names[prefs.lang] : x.name;
function openThing(x, from) {
  if (x.key) { opened = x.key; cameFrom = from; go("tree"); }
  else { flower = x; flowerFrom = from; go("camellia"); }
}

// The heart, and the button for the playlists, on every page of a tree or camellia.
function listButtons(x) {
  const box = el("div", null, "tools"), heart = button(null, "icon", () => { toast(flip(listOf("fav"), itemOf(x)) ? T.isfav : T.nofav); paint(); });
  const more = button(null, "icon", () => sheet(x, paint));
  const paint = () => {
    heart.setAttribute("aria-pressed", holds(listOf("fav"), itemOf(x)));
    more.setAttribute("aria-pressed", mylists.some(l => l.id !== "fav" && holds(l, itemOf(x))));
  };
  heart.innerHTML = HEART; more.innerHTML = ADDTO;
  heart.setAttribute("aria-label", T.favourites); more.setAttribute("aria-label", T.addtolist);
  paint();
  box.append(heart, more);
  return box;
}
// Choose the playlists for something, or make a new one. Without a thing it only makes a new one.
function sheet(x, changed) {
  const box = $("sheet"), inner = el("div");
  const draw = () => {
    const form = el("form", null, "typing"), input = el("input"), make = el("button", T.create, "solid");
    input.type = "text"; input.maxLength = 60; input.placeholder = T.listname; input.setAttribute("aria-label", T.listname); input.autocomplete = "off";
    make.type = "submit";
    form.append(input, make);
    form.onsubmit = e => {
      e.preventDefault();
      const name = input.value.trim();
      if (!name) return input.focus();
      const l = newList(name);
      if (!x) { box.close(); openList = l.id; return go("playlist"); }
      flip(l, itemOf(x));
      draw(); changed();
    };
    const rows = el("div", null, "picks");
    if (x) rows.append(...mylists.map(l => {
      const b = button(null, null, () => { flip(l, itemOf(x)); draw(); changed(); }), words = el("span", titleOf(l)), on = holds(l, itemOf(x));
      words.append(el("small", T.items(l.items.length)));
      b.append(words, el("i", on ? "✓" : ""));
      b.setAttribute("aria-pressed", on);
      return b;
    }));
    inner.replaceChildren(el("h2", x ? T.addtolist : T.newlist), ...(x ? [el("p", nameThing(x), "soft"), rows, el("h3", T.newlist)] : []), form, button(x ? T.done : T.cancel, "wide quiet", () => box.close()));
    if (!x) setTimeout(() => input.focus(), 60);
  };
  draw();
  box.replaceChildren(inner);
  if (!box.open) box.showModal();
}
$("sheet").onclick = e => { if (e.target === $("sheet")) $("sheet").close(); };

// ---- The playlists in the library, and one of them ----
function thingPicture(x) {
  if (isFind(x)) { const img = el("img"); img.src = x.thumb; img.alt = ""; return img; }
  return x.key ? treePicture(x) : camPicture(x, false, true);
}
function cover(l, things) {
  const box = el("div", null, "cover");
  if (!things.length) { box.classList.add("blank"); box.innerHTML = l.id === "fav" ? HEART : ADDTO; return box; }
  if (things.length > 3) box.classList.add("four");
  box.append(...things.slice(0, things.length > 3 ? 4 : 1).map(thingPicture));
  return box;
}
async function drawShelf() {
  const finds = await gatherAll(mylists), row = el("div", null, "row");
  row.append(...mylists.map(l => {
    const things = contents(l, finds), b = button(null, "find", () => { openList = l.id; places.playlist = 0; go("playlist"); });
    b.append(cover(l, things), el("span", titleOf(l), "n"), el("span", T.items(things.length), "d"));
    return b;
  }));
  const add = button(null, "find new", () => sheet(null)), plus = el("div", "+", "cover blank");
  add.append(plus, el("span", T.newlist, "n"));
  row.append(add);
  $("shelf").replaceChildren(el("h2", T.playlists), row);
}
async function drawPlaylist() {
  const l = listOf(openList), box = $("view-playlist"), top = el("div", null, "top"), own = l.id !== "fav";
  const finds = await gatherAll([l]);
  if (openList !== l.id || !listOf(l.id)) return;
  const things = contents(l, finds), trees = things.filter(x => !isCam(x)).length, quiz = playable(things);
  top.append(button("‹ " + T.library, "quiet", () => go("library")));
  if (things.length || own) {
    const b = button(editing ? T.done : T.edit, "quiet", () => { editing = !editing; drawPlaylist(); });
    b.setAttribute("aria-pressed", editing);
    top.append(b);
  }
  const title = el("h1", titleOf(l)), parts = [top, title];
  title.tabIndex = -1;
  if (editing && own) {
    const name = el("input", null, "rename");
    name.type = "text"; name.maxLength = 60; name.value = l.name; name.setAttribute("aria-label", T.listname); name.autocomplete = "off";
    name.onchange = () => { l.name = name.value.trim() || l.name; name.value = l.name; title.textContent = l.name; saveLists(); };
    name.onkeydown = e => { if (e.key === "Enter") name.blur(); };
    parts.push(name);
  }
  parts.push(el("p", things.length ? editing ? T.tapremove : [trees && T.trees(trees), things.length - trees && T.camellias(things.length - trees)].filter(Boolean).join(", ") : T.listempty, "soft"));
  if (!editing) {
    const acts = el("div", null, "acts");
    acts.append(button("+ " + T.sometrees, null, () => fill(l, "guide")), button("+ " + T.cam, null, () => fill(l, "camellias")));
    parts.push(acts);
    if (quiz.length > 1) parts.push(button(T.quizlist, "solid wide", () => begin(quiz, quiz)));
  }
  const grid = el("div", null, "grid");
  grid.append(...things.map(x => {
    const b = isFind(x) ? findButton(x, true, "playlist") : x.key ? treeTile(x, () => openThing(x, "playlist")) : camTile(x, true);
    if (editing) {
      b.onclick = () => { flip(l, itemOf(x)); drawPlaylist(); };
      b.querySelector(".ok")?.remove();
      b.append(el("span", "×", "ok off"));
      b.setAttribute("aria-label", T.takeout(nameThing(x)));
    }
    return b;
  }));
  parts.push(grid);
  if (editing && own) parts.push(button(T.dellist, "wide danger", () => {
    if (!confirm(T.dellistsure(l.name))) return;
    mylists = mylists.filter(other => other !== l);
    saveLists(); go("library");
  }));
  box.replaceChildren(...parts);
  // Photographs of varieties that were added before the server had looked for them.
  for (const c of things.filter(x => isCam(x) && (x.wide || x.soon) && !x.photos.length)) {
    await askPhotos(c);
    if (shown !== "playlist" || openList !== l.id) return;
    if (!c.photos.length) continue;
    const at = l.items.findIndex(x => x.k === "c" && x.id === c.id), b = [...grid.children].find(b => b.camellia === c);
    if (at >= 0) { l.items[at] = itemOf(c); saveLists(); }
    if (b) b.querySelector("img").replaceWith(camPicture(c));
  }
}

// Fills a playlist: in the guide and among the camellias, every tap adds or removes one.
function fill(l, where) {
  gather = l.id; whole(); camWords = ""; camReset(); places.camellias = 0;
  go(where);
}
function tick(b, on) {
  b.querySelector(".ok")?.remove();
  if (on) b.append(el("span", "✓", "ok"));
  b.setAttribute("aria-pressed", on);
}
// Makes a tile add to the playlist instead of opening its page.
function collect(b, x) {
  const l = listOf(gather);
  tick(b, holds(l, itemOf(x)));
  b.onclick = () => { tick(b, flip(l, itemOf(x))); drawGather(); };
}
function drawGather() {
  const l = gather && listOf(gather), bar = $("gather");
  bar.hidden = !l;
  document.body.classList.toggle("gathering", !!l);
  if (!l) return;
  const words = el("span", titleOf(l));
  words.append(el("small", T.items(l.items.length)));
  bar.replaceChildren(words, button(T.done, "solid", () => { openList = l.id; go("playlist"); }));
}

// ---- Quiz: on trees, on camellias, or on a playlist with both ----
const PARTS = ["leaf", "bark", "fruit", "tree"];
const FORMLIST = ["1", "s", "a", "p", "r", "f"];      // from few petals to many
const rules = Object.assign({ about: "trees", campool: "famous", camkind: "mixed", parts: PARTS.slice(), pool: "common", kind: "toname", level: "medium", choices: 4, length: 10, naming: "everyday", time: 0 }, prefs.quiz);
const setRules = change => { Object.assign(rules, change); keep({ quiz: { ...rules } }); };
let learned = { trees: {}, cams: {}, best: 0 };          // key: [right, wrong, right in a row]
try { learned = Object.assign(learned, JSON.parse(localStorage.getItem("treeid-quiz"))); } catch {}
const remember = () => { try { localStorage.setItem("treeid-quiz", JSON.stringify(learned)); } catch {} };
let game = null, clock = 0;
const random = list => list[Math.floor(Math.random() * list.length)];
const shuffle = list => { list = list.slice(); for (let i = list.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [list[i], list[j]] = [list[j], list[i]]; } return list; };
const groups = g => ({ all: true, swiss: !"MW".includes(g.origin || "-"), native: !!g.origin && "NS".includes(g.origin), med: g.origin === "M", world: g.origin === "W", broad: g.kind === "broad", conifer: g.kind === "conifer", palm: g.kind === "palm" });
const photosIn = (x, part) => isCam(x) ? x.photos.filter(p => !p.scan && !p.early && !NO_FLOWER.has(p.id)) : x.photos[part] || [];      // pages of books often show the name
const formShots = c => c.photos.filter(p => FORM_OF.has(p.id));
const partsOf = x => (isCam(x) ? ["flower"] : rules.parts).filter(p => photosIn(x, p).length);
const book = x => isCam(x) ? learned.cams : learned.trees, record = x => book(x)[x.key || x.id];

let foundTrees = new Set(), quizFinds = [];
// What can be asked of the things in a playlist. A find counts as its species.
const playable = things => [...new Set(things.map(x => isFind(x) ? guideOf(chosenTree(x)) : x).filter(Boolean))].filter(x => partsOf(x).length);
function poolOf(name) {
  const cams = rules.about === "camellias", missed = x => (record(x) || [0, 0, 1])[2] === 0;
  if (name.startsWith("list:")) { const l = listOf(name.slice(5)); return l ? playable(contents(l, quizFinds)).filter(x => isCam(x) === cams && (!cams || rules.camkind !== "toform" || formShots(x).length)) : []; }
  if (cams) return [...CAM.values()].filter(c => partsOf(c).length && (rules.camkind !== "toform" || formShots(c).length) && ({ famous: FAMOUS.has(c.id), park: c.park, two: c.pattern, every: true, missed: missed(c) })[name]);
  return [...G.values()].filter(g => partsOf(g).length && ({ ...groups(g), common: g.common, mine: foundTrees.has(g.name), missed: missed(g) })[name]);
}
async function drawQuiz() {
  const box = $("view-quiz");
  if (!G.size) box.replaceChildren(el("h1", T.quiz), el("p", T.loading, "soft"));
  await loadGuide(); await updated;
  const cams = rules.about === "camellias", seen = cams ? learned.cams : learned.trees;
  if (cams) await loadCamellias();
  quizFinds = await gatherAll(mylists);
  for (const [key, usual] of [["pool", "common"], ["campool", "famous"]]) if (rules[key].startsWith("list:") && !listOf(rules[key].slice(5))) setRules({ [key]: usual });
  if (!(cams ? CAM : G).size) return box.replaceChildren(el("h1", T.quiz), el("p", T.noguide, "soft"));
  foundTrees = new Set(quizFinds.map(settled).filter(Boolean));
  const known = Object.values(seen).filter(x => x[2] >= 2).length, missed = poolOf("missed").length, tried = Object.keys(seen).length;
  const head = el("div", null, "quizhead"), title = el("h1", T.quiz);
  title.tabIndex = -1;
  head.append(title, el("p", (cams ? T.quizcam : T.quiz1) + (tried ? " " + (cams ? T.knowncam(known, CAM.size) : T.known(known, G.size)) : "") + (tried && learned.best > 1 ? " " + T.streak(learned.best) : ""), "soft"));
  const about = el("div", null, "choice about");
  about.append(...[["trees", T.sometrees], ["camellias", T.cam]].map(([value, text]) => {
    const l = el("label"), i = el("input");
    i.type = "radio"; i.name = "about"; i.checked = rules.about === value; i.onchange = () => save({ about: value });
    l.append(i, el("span", text));
    return l;
  }));
  about.setAttribute("role", "radiogroup"); about.setAttribute("aria-label", T.about1);
  head.append(about);
  const start = button(T.start, "solid wide", () => begin()), parts = [head, start];
  if (missed) parts.push(button(T.practise + " (" + missed + ")", "wide", () => begin(poolOf("missed"))));
  const save = change => { setRules(change); drawQuiz(); };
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
  const own = mylists.filter(l => l.items.length).map(l => ["list:" + l.id, (l.id === "fav" ? "♥ " : "") + titleOf(l)]).filter(([value]) => poolOf(value).length), size = p => poolOf(p).length;
  if (cams) {
    one(T.whichcam, "campool", [["famous", T.famous], ["park", T.campark], ["two", T.camtwo], ["every", T.camany], ["missed", T.missed], ...own], size);
    one(T.kind, "camkind", ["mixed", "toname", "topicture", "toform", "totype"].map(k => [k, T[k]]));
  } else {
  group(T.showme, PARTS.map(p => [p, T[p]]), p => rules.parts.includes(p), p => {
    const next = rules.parts.includes(p) ? rules.parts.filter(x => x !== p) : [...rules.parts, p];
    if (next.length) save({ parts: next }); else toast(T.oneleast);
  });
  one(T.which, "pool", ["common", "swiss", "native", "med", "world", "all", "broad", "conifer", "palm", "mine", "missed"].map(p => [p, T[p]]).concat(own), size);
  one(T.kind, "kind", ["toname", "topicture", "totype", "mixed"].map(k => [k, T[k]]));
  }
  if ((cams ? rules.camkind : rules.kind) !== "totype") {
    one(T.level, "level", ["easy", "medium", "hard"].map(l => [l, T[l]]));
    one(T.choices, "choices", [2, 3, 4, 6].map(n => [n, String(n)]));
  }
  one(T.length, "length", [5, 10, 20, 0].map(n => [n, n ? String(n) : T.endless]));
  one(T.time, "time", [0, 20, 10, 5].map(n => [n, n ? T.seconds(n) : T.notime]));
  if (!cams) one(T.naming, "naming", ["everyday", "latin", "bothnames"].map(n => [n, T[n]]));
  if (tried) parts.push(button(T.reset, "wide quiet", () => { if (confirm(T.resetsure)) { learned = { ...learned, best: 0, [cams ? "cams" : "trees"]: {} }; remember(); drawQuiz(); } }));
  box.replaceChildren(...parts);
}

// Without things it asks about the chosen pool. home: the things of the playlist that it started from.
// kinds: which question to ask again, when the mistakes are practised.
function begin(things, home, kinds) {
  const pool = rules.about === "camellias" ? rules.campool : rules.pool, few = things || pool === "missed" || pool.startsWith("list:");
  things = things || poolOf(pool);
  if (!things.length) return toast(T.toofew);
  game = { things, home, kinds, log: [], run: 0, used: new Set(), length: few ? Math.min(things.length, rules.length || (home ? 1e9 : 20)) : rules.length };
  game.now = question(); game.after = question();
  go("play");
}
const warm = url => { const img = new Image(); img.referrerPolicy = "no-referrer"; img.src = url; };
// Those you got wrong come back more often, those you know less often.
function question() {
  let left = game.things.filter(x => !game.used.has(x));
  if (!left.length) { game.used.clear(); left = game.things.filter(x => !game.now || x !== game.now.tree || game.things.length === 1); }
  const weight = g => { const x = record(g); return !x ? 1.5 : x[2] === 0 ? 4 : x[2] === 1 ? 1.5 : .5; };
  let at = Math.random() * left.reduce((sum, g) => sum + weight(g), 0), tree = left[left.length - 1];
  for (const g of left) if ((at -= weight(g)) <= 0) { tree = g; break; }
  game.used.add(tree);
  const part = random(partsOf(tree)), cam = isCam(tree), shots = cam ? formShots(tree) : [], rule = cam ? rules.camkind : rules.kind;
  let kind = (game.kinds && game.kinds.get(tree)) || (rule !== "mixed" ? rule : random(cam ? ["toname", "toform", "topicture"] : ["toname", "toname", "topicture"]));
  if (kind === "toform" && !shots.length) kind = "toname";
  const photo = random(kind === "toform" ? shots : photosIn(tree, part)), q = { tree, part, photo, kind, right: kind === "toform" ? FORM_OF.get(photo.id) : tree, start: 0 };
  if (kind === "toform") {
    // Anemone and peony, or rose form and formal double, can look the same, so they are never offered together.
    const twin = { a: "p", p: "a", r: "f", f: "r" }[q.right], place = FORMLIST.indexOf(q.right), far = f => Math.abs(FORMLIST.indexOf(f) - place) * ({ easy: -1, hard: 1 }[rules.level] || 0) + Math.random();
    const rest = FORMLIST.filter(f => f !== q.right && f !== twin).map(f => [far(f), f]).sort((a, b) => a[0] - b[0]).slice(0, rules.choices - 1).map(x => x[1]);
    q.options = FORMLIST.filter(f => f === q.right || rest.includes(f));
  } else if (kind !== "totype") {
    q.options = shuffle([tree, ...(cam ? otherCams(tree, kind, rules.choices - 1) : others(tree, part, rules.choices - 1))]);
    q.photos = q.options.map(g => g === tree ? photo : random(photosIn(g, part)));
  }
  if (kind === "topicture") q.photos.forEach(p => warm(p.small));
  else if (photo.medium) warm(photo.medium);
  else if (photo.register) { warm(photo.small); q.larger = askPhotos(tree, tree.photos.indexOf(photo)).then(() => { if (photo.medium) warm(photo.medium); }); }
  return q;
}
const genusOf = g => g.key.split(" ")[0];
function others(tree, part, count) {
  const usable = list => list.filter(g => g !== tree && !isCam(g) && g.photos[part] && g.photos[part].length);
  let near = usable(game.things);
  if (near.length < count + 2) near = usable([...G.values()]);
  const close = g => {
    if (rules.level === "easy") return (genusOf(g) !== genusOf(tree) ? 10 : 0) + Math.random() * 9;
    const kin = g.like === tree.key || tree.like === g.key, two = (G.get(tree.like) || {}).like === g.key || (G.get(g.like) || {}).like === tree.key || (g.like && g.like === tree.like);
    const alike = (kin ? 8 : 0) + (genusOf(g) === genusOf(tree) ? 7 : 0) + (two ? 5 : 0) + (g.kind === tree.kind ? 4 : 0);
    return rules.level === "hard" ? alike + Math.random() * 2 : (g.kind === tree.kind ? 10 : 0) + (alike > 4 ? -3 : 0) + Math.random() * 9;
  };
  if (rules.level === "hard") near = usable([...G.values()]).filter(g => game.things.includes(g) || g.common || genusOf(g) === genusOf(tree));
  return near.map(g => [close(g), g]).sort((a, b) => b[0] - a[0]).slice(0, count).map(x => x[1]);
}
function otherCams(c, kind, count) {
  const mine = camPlain(c.name), sister = x => camPlain(x.name).includes(mine) || mine.includes(camPlain(x.name));
  const usable = list => list.filter(x => isCam(x) && x !== c && (rules.level === "hard" || !sister(x)) && (kind !== "topicture" || photosIn(x).length));
  let near = usable(game.things);
  if (near.length < count + 2 || rules.level === "hard") near = usable([...new Set([...game.things, ...CAM.values()])]);
  const close = x => {
    const alike = (x.color === c.color ? 5 : 0) + (x.form === c.form ? 4 : 0) + (!x.pattern === !c.pattern ? 2 : 0) + (sister(x) ? 3 : 0);
    return rules.level === "easy" ? Math.random() * 4 - alike : rules.level === "hard" ? alike + (game.things.includes(x) ? 3 : 0) + Math.random() * 3 : (alike > 8 ? -4 : alike) + Math.random() * 9;
  };
  return near.map(x => [close(x), x]).sort((a, b) => b[0] - a[0]).slice(0, count).map(x => x[1]);
}
const label = g => isCam(g) ? g.name : rules.naming === "latin" ? g.name : g.names[prefs.lang];
const optionName = (q, option) => q.kind === "toform" ? T.camforms[option] : label(option);
const plainPhoto = (p, answered) => answered ? p : { ...p, page: "" };      // the page's address holds the name

function drawPlay() {
  const q = game.now, box = $("view-play"), number = game.log.length + (q.answer ? 0 : 1), top = el("div", null, "top"), steps = el("div", null, "steps"), done = el("i");
  top.append(button("‹ " + T.stop, "quiet", () => { clearTimeout(clock); go(game.log.length ? "score" : game.home ? "playlist" : "quiz"); }),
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
    parts.push(el("h1", (isCam(q.tree) ? T.askcam : T.askwhich)(label(q.tree)), "asked"));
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
    if (q.larger && !q.photo.medium) q.larger.then(() => { if (q.photo.medium && img.isConnected) { img.turn = null; img.src = q.photo.medium; } });
    parts.push(shot, el("h1", q.kind === "toform" ? T.askform : isCam(q.tree) ? T.askname : T.ask, "asked"));
    if (q.kind === "totype") parts.push(typing(q));
    else {
      const list = el("div", null, "options");
      list.append(...q.options.map(g => {
        const b = button(null, null, () => answer(g)), text = el("span", optionName(q, g)), mine = q.kind === "toform" && el("img");
        if (rules.naming === "bothnames" && g.key) text.append(el("em", g.name));
        if (mine) { mine.src = drawFlower({ color: "p", form: g }); mine.alt = ""; b.classList.add("form"); b.append(mine); }
        b.append(text); mark(b, g, q);
        if (q.answer && (g === q.right || g === q.answer.pick)) b.append(el("span", g === q.right ? "✓" : "✗"));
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
  b.classList.add(g === q.right ? "yes" : g === q.answer.pick ? "no" : "dim");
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
  const cam = isCam(tree), said = simple(typed), names = g => (cam ? [g.name.replace(/ \(.*/, ""), ...(g.also || "").split(",")] : [g.name, ...Object.values(g.names)]).map(simple).filter(Boolean);
  const fits = g => Math.min(...names(g).map(n => distance(said, n) - Math.floor(n.length / 6))) ;
  if (names(tree).includes(said)) return "right";
  const exact = [...(cam ? CAM : G).values()].find(g => names(g).includes(said));
  if (!exact && fits(tree) <= 0) return "right";
  if (cam) return "wrong";
  const group = [genusOf(tree), simple(T.genera[genusOf(tree)] || "")];
  return (exact && genusOf(exact) === genusOf(tree)) || group.some(n => n && distance(said, n) <= Math.floor(n.length / 6)) ? "genus" : "wrong";
}

function answer(pick, late, typed) {
  const q = game && game.now;
  if (!q || q.answer || $("view-play").hidden) return;
  clearTimeout(clock);
  const right = pick === q.right;
  q.answer = { pick, late, typed, right };
  game.log.push(q);
  game.run = right ? game.run + 1 : 0;
  if (q.kind !== "toform") {              // knowing the form isn't knowing the variety
    const x = book(q.tree)[q.tree.key || q.tree.id] ||= [0, 0, 0];
    x[right ? 0 : 1]++; x[2] = right ? x[2] + 1 : 0;
  }
  learned.best = Math.max(learned.best, game.run);
  remember();
  drawPlay();
}
function verdict(q) {
  const { pick, late, right } = q.answer, box = el("div", null, "verdict " + (right ? "good" : "poor")), inner = el("div"), last = game.length && game.log.length >= game.length;
  box.setAttribute("role", "status");
  const say = (g, named) => { const p = el("p"); p.append(named ? el("b", optionName(q, g) + ". ") : "", q.kind === "toform" ? T.camformtext[g] : isCam(g) ? camStory(g) : T[q.part] + ": " + (q.part === "tree" ? T.metres(...g.height) + ". " + g[prefs.lang].tip : g[prefs.lang][q.part]) + "."); return p; };
  inner.append(el("strong", right ? q.praise ||= random(T.right) : (late ? T.late : T.wrong) + ": " + optionName(q, q.right)), say(q.right, right));
  if (pick && !right) inner.append(say(pick, true));
  if (q.kind === "toform") inner.append(el("p", T.formfrom(q.tree.name), "soft"));
  const acts = el("div", null, "acts");
  acts.append(button(T.openpage, null, () => openThing(q.tree, "quiz")), button(last ? T.finish : T.next, "solid", advance));
  inner.append(acts); box.append(inner);
  return box;
}
// A variety in one line: colour, form, country and year.
const camStory = c => upper([colorText(c), (T.camforms[c.form] || "").toLowerCase(), T.camlands[c.land] || c.land, c.year].filter(Boolean).join(", ") || T.camunknown) + ".";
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
  const box = $("view-score"), all = game.log.length, right = game.log.filter(q => q.answer.right).length, title = el("h1", T.score), wrong = new Map(game.log.filter(q => !q.answer.right).map(q => [q.tree, q.kind])), home = game.home;
  title.tabIndex = -1;
  const share = right / all, parts = [title, el("p", right + T.of + all, "total"), el("p", T.scores5[share === 1 ? 4 : share >= .8 ? 3 : share >= .5 ? 2 : share >= .25 ? 1 : 0], "soft")];
  if (wrong.size) parts.push(button(T.practise + " (" + wrong.size + ")", "solid wide", () => begin([...wrong.keys()], home, wrong)));
  parts.push(button(T.again, (wrong.size ? "" : "solid ") + "wide", () => home ? begin(home, home) : begin()), home ? button(T.tolist, "wide quiet", () => go("playlist")) : button(T.change, "wide quiet", () => go("quiz")));
  const list = el("div", null, "review");
  list.append(...game.log.map(q => {
    const b = button(null, null, () => openThing(q.tree, "score")), img = el("img"), text = el("span");
    img.alt = ""; load(img, q.photo, "small");
    text.append(el("b", label(q.tree)));
    if (q.kind === "toform") text.append(el("small", T.camforms[q.right]));
    if (!q.answer.right) text.append(el("small", q.answer.pick ? "✗ " + optionName(q, q.answer.pick) : q.answer.typed ? "✗ " + q.answer.typed : q.answer.late ? T.late.split(".")[0] : T.dontknow));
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
  if (p.far && !p.large && !p.asked && flower && flower.photos === gallery) {
    p.asked = true;
    askPhotos(flower, index).then(() => { if (p.large && $("viewer").open && gallery[index] === p) load($("vimg"), p, "large"); });
  }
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
const VIEWS = ["home", "result", "compare", "library", "playlist", "guide", "tree", "camellias", "camellia", "quiz", "play", "score", "settings"], places = {};
let shown = "";
// A page that stays open for days gets the new version by itself, at a moment
// when nothing would be lost.
let newer = "", checked = Date.now();
const calm = () => !busy && !picking && !gather && !editing && !$("viewer").open && !$("sheet").open && (!photos.length || (current && current.saved)) && !(game && game.now && shown === "play");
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
  if (name === "camellia" && !flower) name = "camellias";
  if (name === "playlist" && (!listOf(openList) || !shown)) name = "library";
  if ((name === "play" && !(game && game.now)) || (name === "score" && !(game && game.log.length))) name = "quiz";
  for (const box of ["viewer", "sheet"]) if ($(box).open) $(box).close();
  if (name !== "guide" && name !== "camellias") gather = null;
  if (name !== shown) editing = false;
  drawGather();
  if (newer && newer !== "__VERSION__" && ["library", "guide", "quiz", "settings"].includes(name) && calm() && renew()) return;
  checkVersion();
  if (shown) places[shown] = scrollY;
  const same = name === shown;
  for (const v of VIEWS) $("view-" + v).hidden = v !== name;
  if (name !== "guide" && picking) picked();
  document.body.classList.toggle("playing", name === "play");
  clearTimeout(clock);
  const from = name === "result" ? current : name === "compare" ? duel.entry : picking && picking.entry;
  const section = page => page === "playlist" ? "library" : page === "quiz" || page === "score" ? "quiz" : "guide";
  const tab = gather || name === "playlist" ? "library" : from ? (from.opened ? "library" : "home") : name === "tree" || name === "compare" || picking ? section(cameFrom)
    : name === "camellia" ? section(flowerFrom) : name === "camellias" ? "guide" : name === "play" || name === "score" ? "quiz" : name;
  document.querySelectorAll(".tabs a").forEach(a => a.hash === "#" + tab ? a.setAttribute("aria-current", "page") : a.removeAttribute("aria-current"));
  const drawn = ({ home: drawRecent, result: drawResult, compare: drawCompare, library: drawLibrary, playlist: drawPlaylist, guide: drawGuide, tree: drawTree, camellias: drawCamellias, camellia: drawCamellia, quiz: drawQuiz, play: drawPlay, score: drawScore, settings: drawNumbers })[name]();
  if (!same) {
    scrollTo(0, 0);
    // Back to a list: to where it was left.
    if ((name === "library" && ["result", "playlist"].includes(shown)) || (name === "playlist" && ["tree", "camellia", "result"].includes(shown)) || (name === "guide" && ["tree", "camellias", "camellia"].includes(shown) && !picking) || (name === "camellias" && shown === "camellia")) Promise.resolve(drawn).then(() => scrollTo(0, places[name] || 0));
    const h = document.querySelector("#view-" + name + " h1");
    if (shown && h) h.focus({ preventScroll: true });
  }
  shown = name;
}
addEventListener("hashchange", route);
// The Identify tab starts with a new tree once the last one has its result.
document.querySelector(".tabs a").addEventListener("click", () => { if (current && !busy) { startOver(); current = null; } });
// The Guide tab always shows the full guide.
document.querySelector('.tabs a[href="#guide"]').addEventListener("click", () => {
  if (picking) picked();
  gather = null; whole();
  if (location.hash === "#guide") { route(); scrollTo(0, 0); }
});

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
  const count = () => {
    $("left").textContent = left.left == null ? T.unknown : left.left;
    $("mineleft").textContent = left.mine == null ? "" : T.outof(left.mine, left.limit);
    $("serverpics").textContent = left.all ? T.outof(left.ready, left.all) + (left.lasting ? ", " + T.ondisk : "") : "";
    $("serverflowers").textContent = left.flowers ? T.outof(left.flowers[0], left.flowers[1]) : "";
    $("tolook").textContent = left.flowers ? left.flowers[2].toLocaleString(prefs.lang) : "";
    $("mineleft").hidden = $("mineleft").previousElementSibling.hidden = left.mine == null;      // no limit on your own PC
  };
  count();
  fetch("/version", { cache: "no-store" }).then(r => r.ok ? r.json() : Promise.reject()).then(r => { left = r; count(); }).catch(() => {});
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
$("wipe").onclick = async () => { if (confirm(T.wipesure)) { await store.clear(); dropFinds(() => true); if (current && current.saved) current = null; drawNumbers(); } };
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
# origin, two parts joined by a colon. In Switzerland: N native, S native in the south, A brought long ago, P planted,
#   I introduced and invasive, M grows around the Mediterranean, W not grown here outdoors or very rare, empty = not stated.
#   Home: eu Europe, al Alps, me Mediterranean, wa western Asia, ca Central Asia, si Siberia, hi Himalaya, in India, ea East Asia,
#   se Southeast Asia, na North America (ne east, nw west), mx Mexico, Central America and Caribbean, sa South America, af Africa,
#   mg Madagascar, sf southern Africa, au Australia and New Zealand, pa Pacific, ma Canary Islands and Madeira, ga bred in gardens
# poison: 0 no warning, 1 some parts are poisonous or irritating, 2 very poisonous
abies alba|Silver fir|Abete bianco|30-50|N:eu|0|Flat needles in two rows, two white stripes below|Aghi piatti in due file, con due strisce bianche sotto|Smooth and silvery grey, cracked with age|Liscia e grigio argento, screpolata con l'età|Upright cones that fall apart on the tree|Pigne erette che si sfaldano sull'albero|Norway spruce has sharp needles and hanging cones|L'abete rosso ha aghi pungenti e pigne pendenti|picea abies
picea abies|Norway spruce|Abete rosso|30-50|N:eu|0|Sharp four-sided needles all around the twig|Aghi pungenti a quattro lati, tutt'intorno al rametto|Reddish brown, in thin scales|Bruno-rossastra, a scaglie sottili|Hanging cones, 10–15 cm, that fall whole|Pigne pendenti di 10–15 cm, che cadono intere|Silver fir has flat blunt needles and upright cones|L'abete bianco ha aghi piatti e smussati e pigne erette|abies alba
larix decidua|European larch|Larice comune|25-45|N:eu|0|Soft needles in tufts, golden in autumn, then they fall|Aghi morbidi a ciuffi, dorati in autunno, poi cadono|Thick, reddish, deeply cracked|Spessa, rossastra, molto fessurata|Small egg-shaped cones, 2–4 cm|Piccole pigne ovali di 2–4 cm|The only native conifer that is bare in winter|L'unica conifera autoctona spoglia in inverno|larix kaempferi
pinus sylvestris|Scots pine|Pino silvestre|15-35|N:eu|0|Twisted blue-green needles in pairs, 4–7 cm|Aghi verde-azzurro ritorti, a coppie, 4–7 cm|Orange and flaking on the upper trunk|Arancione e a scaglie nella parte alta del tronco|Small hanging cones, 3–6 cm|Piccole pigne pendenti di 3–6 cm|Black pine has longer dark needles and grey bark|Il pino nero ha aghi più lunghi e scuri e corteccia grigia|pinus nigra
pinus cembra|Swiss stone pine|Pino cembro|10-25|N:eu|0|Needles in bundles of five, 5–9 cm|Aghi a mazzetti di cinque, 5–9 cm|Grey-brown, smooth, later cracked|Grigio-bruna, liscia, poi fessurata|Violet to brown cones that stay closed, with edible seeds|Pigne da violette a brune che restano chiuse, con semi commestibili|The other native pines have needles in pairs|Gli altri pini autoctoni hanno aghi a coppie|pinus sylvestris
pinus nigra|Black pine|Pino nero|20-40|P:eu|0|Stiff dark needles in pairs, 8–15 cm|Aghi rigidi e scuri, a coppie, 8–15 cm|Dark grey, in deep plates|Grigio scuro, a placche profonde|Shiny cones, 5–9 cm|Pigne lucide di 5–9 cm|Scots pine has shorter blue-green needles and an orange upper trunk|Il pino silvestre ha aghi più corti verde-azzurro e tronco arancione in alto|pinus sylvestris
pseudotsuga menziesii|Douglas fir|Douglasia|35-60|P:nw|0|Soft flat needles that smell of citrus when crushed|Aghi morbidi e piatti, che sanno di agrumi se strofinati|Thick and brown, with corky furrows|Spessa e bruna, con solchi sugherosi|Hanging cones with three-pointed tongues sticking out|Pigne pendenti con linguette a tre punte che sporgono|Silver fir has upright cones|L'abete bianco ha pigne erette|abies alba
taxus baccata|Yew|Tasso|5-20|N:eu|2|Soft dark needles, pale green below without white stripes|Aghi morbidi e scuri, sotto verde chiaro senza strisce bianche|Red-brown, peeling|Bruno-rossa, si sfoglia|Red fleshy cup around one seed|Coppa rossa carnosa attorno a un seme|Almost every part is deadly poisonous|Quasi ogni parte è velenosa e può essere mortale|juniperus communis
cedrus atlantica|Atlas cedar|Cedro dell'Atlante|25-40|P:me|0|Short stiff needles in tufts, often blue-grey|Aghi corti e rigidi a ciuffi, spesso grigio-azzurri|Grey, cracked into plates|Grigia, fessurata a placche|Upright barrel-shaped cones, 5–8 cm|Pigne erette a botticella, 5–8 cm|Deodar cedar has longer needles and drooping branch tips|Il cedro dell'Himalaya ha aghi più lunghi e punte dei rami pendenti|cedrus deodara
cedrus deodara|Deodar cedar|Cedro dell'Himalaya|30-50|P:hi|0|Soft needles in tufts, 3–5 cm, on drooping branch tips|Aghi morbidi a ciuffi, 3–5 cm, su rami con la punta pendente|Dark grey, cracked into plates|Grigio scuro, fessurata a placche|Large upright barrel-shaped cones, 7–12 cm|Grandi pigne erette a botticella, 7–12 cm|Atlas cedar has shorter stiffer needles|Il cedro dell'Atlante ha aghi più corti e rigidi|cedrus atlantica
sequoiadendron giganteum|Giant sequoia|Sequoia gigante|30-55|P:nw|0|Small pointed scales that hug the twig|Piccole squame appuntite, aderenti al rametto|Red, thick, soft and spongy|Rossa, spessa, morbida e spugnosa|Woody egg-shaped cones, 5–8 cm|Pigne legnose ovali, 5–8 cm|Coast redwood has flat needles in two rows|La sequoia sempreverde ha aghi piatti su due file|sequoia sempervirens
ginkgo biloba|Ginkgo|Ginkgo|15-35|P:ea|1|Fan-shaped, bright yellow in autumn|A ventaglio, giallo vivo in autunno|Grey-brown, with corky furrows|Grigio-bruna, con solchi sugherosi|Yellow plum-like seeds that smell bad and irritate the skin|Semi gialli simili a prugne, maleodoranti e irritanti per la pelle|The fan-shaped leaf makes it easy to tell apart|La foglia a ventaglio lo rende inconfondibile|
acer pseudoplatanus|Sycamore maple|Acero di monte|20-35|N:eu|0|Five lobes with blunt teeth, greyish below|Cinque lobi con denti smussati, grigiastra sotto|Grey, comes off in plates when old|Grigia, da vecchia si stacca a placche|Paired winged seeds at about a right angle|Semi alati a coppie, ad angolo circa retto|Norway maple has finely pointed lobes and milky sap in the leaf stalk|L'acero riccio ha lobi con punte sottili e lattice bianco nel picciolo|acer platanoides
acer platanoides|Norway maple|Acero riccio|20-30|N:eu|0|Five lobes with fine points, milky sap in the stalk|Cinque lobi con punte sottili, lattice bianco nel picciolo|Grey, finely ridged, doesn't flake|Grigia, a solchi fini, non si stacca|Winged seeds spread almost in a straight line|Semi alati aperti quasi in linea retta|Sycamore maple has blunt teeth and no milky sap|L'acero di monte ha denti smussati e niente lattice|acer pseudoplatanus
acer campestre|Field maple|Acero campestre|8-20|N:eu|0|Small, 4–10 cm, with rounded lobes|Piccola, 4–10 cm, con lobi arrotondati|Light brown, twigs often corky|Bruno chiaro, rametti spesso sugherosi|Winged seeds in a straight line|Semi alati in linea retta|Its leaves are smaller than those of the other common maples|Ha foglie più piccole degli altri aceri comuni|acer platanoides
acer opalus|Italian maple|Acero opalo|8-20|N:eu|0|Short, broad, blunt lobes|Lobi corti, larghi e smussati|Grey-pink, flaking in squares|Grigio-rosata, a placche quadrate|Paired winged seeds, fairly close together|Semi alati a coppie, piuttosto ravvicinati|Sycamore maple has deeper lobes|L'acero di monte ha lobi più profondi|acer pseudoplatanus
acer negundo|Box elder|Acero negundo|10-20|P:ne|0|Made of 3–7 leaflets|Composta da 3–7 foglioline|Grey-brown, slightly furrowed|Grigio-bruna, poco solcata|Hanging clusters of narrow paired winged seeds|Grappoli pendenti di semi alati stretti, a coppie|Ash seeds have a single wing|I semi del frassino hanno una sola ala|fraxinus excelsior
acer palmatum|Japanese maple|Acero giapponese|4-10|P:ea|0|Small, with 5–9 deep pointed lobes, often red|Piccola, con 5–9 lobi profondi e appuntiti, spesso rossa|Smooth, greenish to grey-brown|Liscia, da verdastra a grigio-bruna|Tiny paired winged seeds|Piccolissimi semi alati a coppie|Garden forms vary a lot in colour and shape|Le varietà da giardino cambiano molto per colore e forma|acer rubrum
fagus sylvatica|European beech|Faggio|25-40|N:eu|0|Oval, wavy edge, silky hairs when young|Ovale, bordo ondulato, peli setosi da giovane|Smooth and silver-grey, even when old|Liscia e grigio argento, anche da vecchio|Three-sided nuts in a bristly husk|Faggiole a tre lati in un guscio setoloso|Hornbeam has toothed leaves and a fluted trunk|Il carpino bianco ha foglie dentate e tronco scanalato|carpinus betulus
castanea sativa|Sweet chestnut|Castagno|20-35|A:me|0|Long, 10–25 cm, with sharp teeth|Lunga, 10–25 cm, con denti appuntiti|Brown, long furrows that often spiral|Bruna, lunghi solchi spesso a spirale|Edible chestnuts in a very spiny husk|Castagne commestibili in un riccio molto spinoso|Horse chestnut has hand-shaped leaves and poisonous seeds|L'ippocastano ha foglie a mano e semi velenosi|aesculus hippocastanum
quercus robur|Pedunculate oak|Farnia|20-40|N:eu|0|Rounded lobes, very short stalk, small ears at the base|Lobi arrotondati, picciolo cortissimo, orecchiette alla base|Grey-brown, deeply furrowed|Grigio-bruna, con solchi profondi|Acorns on long stalks|Ghiande su lunghi peduncoli|Sessile oak has stalked leaves and acorns without a stalk|La rovere ha foglie con picciolo e ghiande senza peduncolo|quercus petraea
quercus petraea|Sessile oak|Rovere|20-35|N:eu|0|Rounded lobes, clear leaf stalk of 1–2 cm|Lobi arrotondati, picciolo evidente di 1–2 cm|Grey-brown, furrowed lengthwise|Grigio-bruna, solcata nel senso della lunghezza|Acorns with almost no stalk|Ghiande quasi senza peduncolo|Pedunculate oak has acorns on long stalks|La farnia ha ghiande su lunghi peduncoli|quercus robur
quercus pubescens|Downy oak|Roverella|8-20|N:eu|0|Rounded lobes, downy below, dry leaves often stay on in winter|Lobi arrotondati, peluria sotto, foglie secche spesso presenti in inverno|Dark grey, rough, deeply cracked|Grigio scuro, ruvida, molto fessurata|Acorns with almost no stalk, in a downy cup|Ghiande quasi senza peduncolo, con cupola pelosa|Sessile oak has hairless twigs|La rovere ha rametti senza peli|quercus petraea
quercus rubra|Northern red oak|Quercia rossa|20-30|P:ne|0|Large, lobes ending in a bristle, red in autumn|Grande, lobi che finiscono in una setola, rossa in autunno|Smooth and grey, slightly cracked when old|Liscia e grigia, poco fessurata da vecchia|Round acorns in a flat cup|Ghiande tonde in una cupola piatta|The native oaks have rounded lobes without bristles|Le querce autoctone hanno lobi arrotondati senza setole|quercus robur
carpinus betulus|Hornbeam|Carpino bianco|15-25|N:eu|0|Oval, double-toothed, strong parallel veins|Ovale, doppiamente dentata, nervature parallele marcate|Smooth and grey, the trunk looks muscular|Liscia e grigia, il tronco sembra muscoloso|Hanging clusters, each seed on a three-lobed wing|Grappoli pendenti, ogni seme su un'ala a tre lobi|Beech has leaves without teeth|Il faggio ha foglie senza denti|fagus sylvatica
ostrya carpinifolia|Hop hornbeam|Carpino nero|10-20|S:me|0|Oval, finely double-toothed, 5–10 cm|Ovale, finemente e doppiamente dentata, 5–10 cm|Grey-brown and rough, in small scales|Grigio-bruna e ruvida, a piccole scaglie|Pale hanging clusters that look like hops|Grappoli pendenti chiari, simili al luppolo|Hornbeam has smooth bark|Il carpino bianco ha la corteccia liscia|carpinus betulus
betula pendula|Silver birch|Betulla bianca|15-25|N:eu|0|Triangular to diamond-shaped, double-toothed, 3–7 cm|Da triangolare a romboidale, doppiamente dentata, 3–7 cm|White and peeling, black cracks at the base|Bianca, si sfoglia, con fessure nere alla base|Small hanging catkins that fall apart|Piccoli amenti pendenti che si sfaldano|Downy birch has hairy twigs|La betulla pubescente ha rametti pelosi|betula pubescens
alnus glutinosa|Black alder|Ontano nero|15-25|N:eu|0|Round with a notched tip, sticky when young|Tonda con la punta incavata, appiccicosa da giovane|Dark brown, cracked|Bruno scuro, fessurata|Small woody cones that stay on all winter|Piccoli coni legnosi che restano tutto l'inverno|Grey alder has pointed leaves, grey below|L'ontano bianco ha foglie appuntite, grigie sotto|alnus incana
alnus incana|Grey alder|Ontano bianco|10-20|N:eu|0|Oval and pointed, grey and downy below|Ovale e appuntita, grigia e pelosa sotto|Smooth, light grey|Liscia, grigio chiaro|Small woody cones with hardly any stalk|Piccoli coni legnosi quasi senza peduncolo|Black alder has round leaves with a notched tip|L'ontano nero ha foglie tonde con la punta incavata|alnus glutinosa
corylus avellana|Hazel|Nocciolo|3-7|N:eu|0|Round, soft and hairy, with a short point|Tonda, morbida e pelosa, con una piccola punta|Brown and shiny, with pale pores|Bruna e lucida, con pori chiari|Hazelnuts in a leafy green cup|Nocciole in un involucro verde sfrangiato|Usually a shrub with many stems|Di solito è un arbusto con molti fusti|corylus colurna
fraxinus excelsior|European ash|Frassino maggiore|25-40|N:eu|0|Made of 9–13 toothed leaflets|Composta da 9–13 foglioline dentate|Grey and smooth, later a net of ridges|Grigia e liscia, poi con creste a rete|Hanging bunches of seeds with a single wing|Mazzi pendenti di semi con una sola ala|Its black buds give it away in winter|In inverno si riconosce dalle gemme nere|fraxinus ornus
fraxinus ornus|Manna ash|Orniello|6-15|S:me|0|Made of 5–9 leaflets on short stalks|Composta da 5–9 foglioline con un corto picciolo|Smooth and grey|Liscia e grigia|Bunches of narrow seeds with a single wing|Mazzi di semi stretti con una sola ala|White scented flowers in spring; its buds are grey-brown, not black|Fiori bianchi profumati in primavera; gemme grigio-brune, non nere|fraxinus excelsior
tilia cordata|Small-leaved lime|Tiglio selvatico|15-30|N:eu|0|Heart-shaped, 4–7 cm, tufts of rusty hairs below|A cuore, 4–7 cm, ciuffi di peli color ruggine sotto|Grey, finely furrowed|Grigia, a solchi fini|Small round nuts, almost smooth, hanging from a pale wing|Piccole noci tonde quasi lisce, appese a un'ala chiara|Large-leaved lime has bigger leaves with whitish hairs|Il tiglio nostrano ha foglie più grandi con peli biancastri|tilia platyphyllos
tilia platyphyllos|Large-leaved lime|Tiglio nostrano|20-35|N:eu|0|Heart-shaped, 7–15 cm, soft and hairy below|A cuore, 7–15 cm, morbida e pelosa sotto|Dark grey, finely furrowed|Grigio scuro, a solchi fini|Small round nuts with strong ribs, hanging from a pale wing|Piccole noci tonde con costole marcate, appese a un'ala chiara|Small-leaved lime has smaller leaves with rusty hairs|Il tiglio selvatico ha foglie più piccole con peli color ruggine|tilia cordata
ulmus glabra|Wych elm|Olmo montano|20-35|N:eu|0|Rough, uneven at the base, widest near the tip|Ruvida, asimmetrica alla base, più larga verso la punta|Grey-brown, furrowed lengthwise|Grigio-bruna, solcata nel senso della lunghezza|Flat round wing with the seed in the middle|Ala piatta e tonda con il seme al centro|Field elm has smaller leaves|L'olmo campestre ha foglie più piccole|ulmus minor
populus nigra|Black poplar|Pioppo nero|20-30|N:eu|0|Triangular to diamond-shaped, with a long tip|Da triangolare a romboidale, con punta lunga|Dark grey, deeply furrowed|Grigio scuro, con solchi profondi|Capsules with white cottony seeds|Capsule con semi cotonosi bianchi|The tall narrow Lombardy poplar is a form of it|Il pioppo cipressino, alto e stretto, è una sua forma|populus canadensis
populus tremula|Aspen|Pioppo tremulo|10-25|N:eu|0|Round, on a flat stalk, trembles in the lightest wind|Tonda, con picciolo piatto, trema al minimo vento|Smooth, greenish grey, with diamond marks|Liscia, grigio-verdastra, con segni a rombo|Hanging catkins with cottony seeds|Amenti pendenti con semi cotonosi|White poplar has leaves that are white below|Il pioppo bianco ha foglie bianche sotto|populus alba
populus alba|White poplar|Pioppo bianco|15-30|:eu|0|Lobed or toothed, thick white felt below|Lobata o dentata, con feltro bianco sotto|Whitish with dark diamond marks|Biancastra con segni scuri a rombo|Hanging catkins with cottony seeds|Amenti pendenti con semi cotonosi|Aspen leaves are green on both sides|Le foglie del pioppo tremulo sono verdi su entrambi i lati|populus tremula
salix alba|White willow|Salice bianco|10-25|N:eu|0|Narrow and pointed, silvery and silky below|Stretta e appuntita, argentata e setosa sotto|Grey, with a net of deep furrows|Grigia, con una rete di solchi profondi|Catkins with cottony seeds|Amenti con semi cotonosi|Garden weeping willows are usually hybrids of it|I salici piangenti dei giardini sono di solito suoi ibridi|salix fragilis
salix caprea|Goat willow|Salicone|3-10|N:eu|0|Broad and oval, wrinkled, grey felt below|Larga e ovale, rugosa, con feltro grigio sotto|Grey, with diamond-shaped cracks|Grigia, con fessure a rombo|Soft silver catkins in early spring, then cottony seeds|Amenti argentati a inizio primavera, poi semi cotonosi|Most other willows have narrower leaves|Quasi tutti gli altri salici hanno foglie più strette|salix alba
platanus hispanica|London plane|Platano comune|20-35|P:ga|0|3–5 lobes; the stalk covers the bud|3–5 lobi; il picciolo copre la gemma|Flakes off in cream, green and grey patches|Si stacca a chiazze crema, verdi e grigie|Bristly balls, usually two per stalk|Palline ispide, di solito due per peduncolo|Maple leaves grow in opposite pairs, plane leaves one by one|Le foglie degli aceri sono a coppie opposte, quelle dei platani singole|platanus orientalis
platanus occidentalis|American sycamore|Platano americano|25-40|P:ne|0|Very broad, with shallow lobes|Molto larga, con lobi poco profondi|Flakes off, leaving the upper trunk white|Si sfoglia e lascia bianca la parte alta del tronco|Bristly balls, usually one per stalk|Palline ispide, di solito una per peduncolo|Rare in Europe, where the similar London plane is common|Raro in Europa, dove è comune il simile platano comune|platanus hispanica
platanus orientalis|Oriental plane|Platano orientale|20-30|P:wa|0|5–7 deep narrow lobes|5–7 lobi stretti e profondi|Flakes off in brown and pale patches|Si stacca a chiazze brune e chiare|Bristly balls, 3–6 per stalk|Palline ispide, 3–6 per peduncolo|London plane has shallower lobes and fewer balls|Il platano comune ha lobi meno profondi e meno palline|platanus hispanica
liriodendron tulipifera|Tulip tree|Albero dei tulipani|25-40|P:ne|0|Four lobes, the tip looks cut off|Quattro lobi, la punta sembra tagliata|Grey-brown, with regular ridges|Grigio-bruna, a creste regolari|Upright cones of winged seeds|Coni eretti di semi alati|Yellow-green flowers like tulips in early summer|A inizio estate ha fiori giallo-verdi simili a tulipani|
liquidambar styraciflua|Sweetgum|Storace americano|15-30|P:ne|0|Star with 5–7 points, scented when crushed|A stella con 5–7 punte, profumata se strofinata|Grey-brown and furrowed, twigs often with corky wings|Grigio-bruna e solcata, rametti spesso con ali sugherose|Hanging spiky woody balls|Palline legnose e spinose, pendenti|Maple leaves grow in opposite pairs, these one by one|Le foglie degli aceri sono a coppie opposte, queste singole|acer palmatum
aesculus hippocastanum|Horse chestnut|Ippocastano|15-30|P:eu|1|Hand-shaped, with 5–7 leaflets|A mano, con 5–7 foglioline|Grey-brown, flaking in plates|Grigio-bruna, a placche che si staccano|Shiny brown seeds in a green husk with few spines|Semi bruni lucidi in un guscio verde con poche spine|The seeds look like chestnuts but are poisonous|I semi sembrano castagne ma sono velenosi|aesculus carnea
juglans regia|Walnut|Noce|15-25|A:wa|0|Made of 5–9 leaflets with smooth edges, scented|Composta da 5–9 foglioline con bordo liscio, profumata|Smooth and silver-grey, cracked when old|Liscia e grigio argento, fessurata da vecchia|Walnuts in a green husk|Noci in un mallo verde|Ash has toothed leaflets and winged seeds|Il frassino ha foglioline dentate e semi alati|juglans nigra
robinia pseudoacacia|Black locust|Robinia|15-25|I:ne|1|Made of 9–19 oval leaflets, thorns at the base|Composta da 9–19 foglioline ovali, spine alla base|Thick, with deep criss-cross furrows|Spessa, con solchi profondi incrociati|Flat brown pods|Baccelli piatti e bruni|Bark, leaves and seeds are poisonous|Corteccia, foglie e semi sono velenosi|styphnolobium japonicum
ailanthus altissima|Tree of heaven|Ailanto|15-25|I:ea|1|Very long, 40–90 cm, many leaflets, smells unpleasant|Molto lunga, 40–90 cm, molte foglioline, odore sgradevole|Smooth and grey, with pale streaks|Liscia e grigia, con striature chiare|Large bunches of twisted winged seeds|Grandi mazzi di semi con ali ritorte|The sap can irritate the skin|La linfa può irritare la pelle|rhus typhina
prunus avium|Wild cherry|Ciliegio selvatico|15-25|N:eu|0|Oval and toothed, two red glands on the stalk|Ovale e dentata, due ghiandole rosse sul picciolo|Red-brown and shiny, with horizontal bands|Bruno-rossa e lucida, con bande orizzontali|Small dark red cherries|Piccole ciliegie rosso scuro|Bird cherry has flowers and fruits in long clusters|Il pado ha fiori e frutti in lunghi grappoli|prunus padus
prunus padus|Bird cherry|Pado|6-15|N:eu|1|Oval, finely toothed, matt green|Ovale, finemente dentata, verde opaco|Dark grey and smooth, smells bitter|Grigio scuro e liscia, odore amaro|Small black cherries in long clusters|Piccole ciliegie nere in lunghi grappoli|Wild cherry has fruits in small bunches|Il ciliegio selvatico ha frutti in piccoli mazzi|prunus serotina
sorbus aucuparia|Rowan|Sorbo degli uccellatori|5-15|N:eu|1|Made of 9–17 toothed leaflets|Composta da 9–17 foglioline dentate|Smooth, shiny grey|Liscia, grigio lucido|Clusters of orange-red berries, not to be eaten raw|Grappoli di bacche rosso-arancio, da non mangiare crude|Ash has winged seeds instead of berries|Il frassino ha semi alati invece di bacche|sorbus domestica
sorbus aria|Whitebeam|Sorbo montano|5-15|N:eu|0|Oval, thick white felt below|Ovale, con feltro bianco sotto|Smooth and grey|Liscia e grigia|Clusters of red berries|Grappoli di bacche rosse|From afar the crown looks silvery in the wind|Da lontano la chioma sembra argentata quando c'è vento|sorbus intermedia
ilex aquifolium|Holly|Agrifoglio|3-10|N:eu|1|Evergreen, thick and shiny, with spines|Sempreverde, spessa e lucida, con spine|Smooth and grey|Liscia e grigia|Red berries in winter, poisonous|Bacche rosse in inverno, velenose|High up on old plants the leaves can have no spines|In alto, sulle piante vecchie, le foglie possono essere senza spine|quercus ilex
celtis australis|Nettle tree|Bagolaro|15-25|S:me|0|Rough, with a long point and an uneven base|Ruvida, con punta lunga e base asimmetrica|Smooth and grey, like an elephant's leg|Liscia e grigia, come la zampa di un elefante|Small dark berries on long stalks|Piccole bacche scure su lunghi peduncoli|Elms have winged fruits instead of berries|Gli olmi hanno frutti alati invece di bacche|ulmus glabra
trachycarpus fortunei|Windmill palm|Palma di Fortune|4-12|I:ea|0|Large fans on long stalks|Grandi ventagli su lunghi piccioli|Trunk wrapped in brown fibres|Tronco avvolto da fibre brune|Bunches of small blue-black fruits|Grappoli di piccoli frutti nero-bluastri|Known as the Ticino palm, but it comes from Asia|Detta palma ticinese, ma viene dall'Asia|chamaerops humilis
paulownia tomentosa|Empress tree|Paulonia|10-20|I:ea|0|Very large, heart-shaped and downy|Molto grande, a cuore e vellutata|Grey-brown, slightly cracked|Grigio-bruna, poco fessurata|Woody capsules full of tiny winged seeds|Capsule legnose piene di minuscoli semi alati|Catalpa has long thin pods|La catalpa ha baccelli lunghi e sottili|catalpa bignonioides
magnolia grandiflora|Southern magnolia|Magnolia sempreverde|8-20|P:ne|0|Evergreen, large, thick and shiny, often rusty below|Sempreverde, grande, spessa e lucida, spesso color ruggine sotto|Smooth and grey|Liscia e grigia|Cone-like fruits with red seeds|Frutti simili a pigne con semi rossi|Most other garden magnolias are bare in winter|Quasi tutte le altre magnolie da giardino sono spoglie in inverno|prunus laurocerasus
laburnum anagyroides|Golden chain|Maggiociondolo|4-7|S:eu|2|Made of three leaflets|Composta da tre foglioline|Smooth and greenish|Liscia e verdastra|Flat, silky pods|Baccelli piatti e setosi|Every part is very poisonous, above all the seeds|Ogni parte è molto velenosa, soprattutto i semi|laburnum alpinum
cercis siliquastrum|Judas tree|Albero di Giuda|5-10|P:me|0|Round to heart-shaped, with a smooth edge|Da tonda a forma di cuore, con bordo liscio|Dark, cracked with age|Scura, fessurata con l'età|Flat reddish-brown pods|Baccelli piatti bruno-rossastri|Pink flowers grow straight from the branches and trunk|I fiori rosa nascono direttamente dai rami e dal tronco|cercidiphyllum japonicum
# The first 60 above are the most common ones. The quiz can be limited to them.
pinus mugo|Mountain pine|Pino mugo|1-6|N:eu|0|Dark needles in pairs, 3–7 cm|Aghi scuri a coppie, 3–7 cm|Grey-brown, in small scales|Grigio-bruna, a piccole scaglie|Small shiny cones, 2–5 cm|Piccole pigne lucide di 2–5 cm|Mostly a low shrub near the tree line|Di solito è un arbusto basso vicino al limite del bosco|pinus sylvestris
pinus strobus|Weymouth pine|Pino strobo|20-40|P:ne|0|Thin soft needles in bundles of five, 5–12 cm|Aghi sottili e morbidi a mazzetti di cinque, 5–12 cm|Smooth when young, later dark and furrowed|Liscia da giovane, poi scura e solcata|Long slender cones, 8–20 cm|Pigne lunghe e sottili, 8–20 cm|Swiss stone pine has round closed cones|Il pino cembro ha pigne tonde e chiuse|pinus wallichiana
pinus wallichiana|Himalayan pine|Pino dell'Himalaya|15-35|P:hi|0|Drooping needles in bundles of five, 12–20 cm|Aghi pendenti a mazzetti di cinque, 12–20 cm|Grey, cracked into small plates|Grigia, fessurata a piccole placche|Very long hanging cones, 15–30 cm|Pigne pendenti molto lunghe, 15–30 cm|Weymouth pine has shorter needles and cones|Il pino strobo ha aghi e pigne più corti|pinus strobus
pinus pinea|Stone pine|Pino domestico|12-25|P:me|0|Needles in pairs, 10–20 cm|Aghi a coppie, 10–20 cm|Red-brown, in large long plates|Bruno-rossa, a grandi placche allungate|Big round cones with edible pine nuts|Grandi pigne tonde con i pinoli|Easy to spot by its umbrella-shaped crown|Si riconosce dalla chioma a ombrello|pinus halepensis
pinus halepensis|Aleppo pine|Pino d'Aleppo|10-20|P:me|0|Thin light green needles in pairs, 6–12 cm|Aghi sottili verde chiaro a coppie, 6–12 cm|Silver-grey, later reddish and cracked|Grigio argento, poi rossastra e fessurata|Cones on short curved stalks|Pigne su corti peduncoli ricurvi|Stone pine has thicker needles and round cones|Il pino domestico ha aghi più robusti e pigne tonde|pinus pinea
abies nordmanniana|Nordmann fir|Abete del Caucaso|25-50|P:wa|0|Dense, soft, shiny needles that point forward|Aghi fitti, morbidi e lucidi, rivolti in avanti|Smooth and grey, cracked with age|Liscia e grigia, fessurata con l'età|Large upright cones, 12–18 cm|Grandi pigne erette di 12–18 cm|The usual Christmas tree that keeps its needles|È l'albero di Natale che non perde gli aghi|abies alba
abies grandis|Grand fir|Abete di Vancouver|30-60|P:nw|0|Long flat needles in two very flat rows, smell of orange|Aghi lunghi e piatti in due file molto piane, profumo d'arancia|Smooth and grey-brown with resin blisters|Liscia e grigio-bruna, con bolle di resina|Upright cones, 5–10 cm|Pigne erette di 5–10 cm|Silver fir has shorter needles without the orange scent|L'abete bianco ha aghi più corti e senza profumo d'arancia|abies alba
abies concolor|White fir|Abete del Colorado|20-40|P:nw|0|Long blue-grey needles, the same colour on both sides|Aghi lunghi grigio-azzurri, dello stesso colore sui due lati|Grey, smooth, later thick and cracked|Grigia e liscia, poi spessa e fessurata|Upright cones, 7–12 cm|Pigne erette di 7–12 cm|Blue spruce has sharp needles|L'abete blu ha aghi pungenti|picea pungens
abies koreana|Korean fir|Abete coreano|5-12|P:ea|0|Short needles, bright white below|Aghi corti, bianchissimi sotto|Smooth and grey|Liscia e grigia|Violet-blue upright cones, even on small trees|Pigne erette blu-viola, anche su piante piccole|Its many violet cones give it away|Si riconosce dalle numerose pigne viola|abies alba
picea pungens|Blue spruce|Abete blu|15-30|P:nw|0|Stiff, very sharp blue-grey needles all around the twig|Aghi rigidi e molto pungenti, grigio-azzurri, intorno al rametto|Grey-brown and scaly|Grigio-bruna, a scaglie|Hanging pale brown cones, 6–10 cm|Pigne pendenti bruno chiaro, 6–10 cm|White fir has soft flat needles|L'abete del Colorado ha aghi morbidi e piatti|abies concolor
picea omorika|Serbian spruce|Abete di Serbia|15-30|P:eu|0|Flat needles with two white stripes below|Aghi piatti con due strisce bianche sotto|Brown, in thin scales|Bruna, a scaglie sottili|Small violet-brown cones, 3–6 cm|Piccole pigne bruno-viola, 3–6 cm|Very narrow crown, like a column|Chioma molto stretta, a colonna|picea abies
larix kaempferi|Japanese larch|Larice giapponese|20-35|P:ea|0|Blue-green soft needles in tufts, fall in autumn|Aghi morbidi verde-azzurri a ciuffi, cadono in autunno|Red-brown and scaly|Bruno-rossa, a scaglie|Cones with scales that curl outwards like a rose|Pigne con squame arricciate all'infuori, come una rosa|European larch has straight cone scales|Il larice comune ha squame dritte|larix decidua
tsuga canadensis|Eastern hemlock|Tsuga del Canada|15-30|P:ne|0|Very short flat needles in two rows|Aghi piatti cortissimi in due file|Brown and furrowed|Bruna e solcata|Tiny hanging cones, 1–2 cm|Minuscole pigne pendenti, 1–2 cm|The top of the tree droops|La cima dell'albero è piegata verso il basso|picea abies
cedrus libani|Cedar of Lebanon|Cedro del Libano|20-40|P:wa|0|Short dark green needles in tufts|Aghi corti verde scuro a ciuffi|Dark grey, finely cracked|Grigio scuro, finemente fessurata|Upright barrel-shaped cones, 8–12 cm|Pigne erette a botticella, 8–12 cm|Old trees have wide, flat layers of branches|Le piante vecchie hanno rami larghi a piani orizzontali|cedrus atlantica
sequoia sempervirens|Coast redwood|Sequoia sempreverde|30-50|P:nw|0|Flat needles in two rows, white stripes below|Aghi piatti in due file, strisce bianche sotto|Red-brown, thick and fibrous|Bruno-rossa, spessa e fibrosa|Small round woody cones, 2–3 cm|Piccole pigne legnose tonde, 2–3 cm|Giant sequoia has pointed scales instead of flat needles|La sequoia gigante ha squame appuntite invece di aghi piatti|sequoiadendron giganteum
metasequoia glyptostroboides|Dawn redwood|Metasequoia|20-35|P:ea|0|Soft flat needles in opposite pairs, rust red in autumn, then they fall|Aghi morbidi e piatti a coppie opposte, rossicci in autunno, poi cadono|Red-brown and stringy, deep hollows under the branches|Bruno-rossa e sfibrata, con incavi sotto i rami|Small round cones on long stalks|Piccole pigne tonde su lunghi peduncoli|Swamp cypress has needles that alternate|Il cipresso calvo ha aghi alternati|taxodium distichum
taxodium distichum|Swamp cypress|Cipresso calvo|20-35|P:ne|0|Soft pale green needles that alternate, rust red in autumn, then they fall|Aghi morbidi verde chiaro alternati, rossicci in autunno, poi cadono|Red-brown and fibrous|Bruno-rossa e fibrosa|Round cones, 2–3 cm|Pigne tonde di 2–3 cm|Near water it grows knees of wood out of the ground|Vicino all'acqua forma «ginocchia» di legno che escono dal suolo|metasequoia glyptostroboides
cryptomeria japonica|Japanese cedar|Criptomeria|20-35|P:ea|0|Curved awl-shaped needles in spirals|Aghi a lesina ricurvi, disposti a spirale|Red-brown, peels in long strips|Bruno-rossa, si stacca in lunghe strisce|Round spiny cones, 2–3 cm|Pigne tonde e spinose, 2–3 cm|Giant sequoia has shorter needles that hug the twig|La sequoia gigante ha squame più corte e aderenti|sequoiadendron giganteum
cunninghamia lanceolata|China fir|Cunninghamia|12-25|P:ea|0|Long, wide, sharp needles, 3–7 cm|Aghi lunghi, larghi e pungenti, 3–7 cm|Brown, peels in strips|Bruna, si stacca in strisce|Round cones with pointed scales, 3–4 cm|Pigne tonde con squame appuntite, 3–4 cm|Dead brown twigs often stay in the crown|I rami secchi e bruni restano spesso nella chioma|araucaria araucana
cupressus sempervirens|Italian cypress|Cipresso comune|15-30|P:me|0|Tiny dark green scales that hug the twig|Minuscole squame verde scuro aderenti al rametto|Grey-brown, with long shallow furrows|Grigio-bruna, con lunghi solchi poco profondi|Round woody cones, 2–4 cm|Pigne legnose tonde, 2–4 cm|Often a tall narrow column|Spesso è una colonna alta e stretta|cupressus arizonica
cupressus arizonica|Arizona cypress|Cipresso dell'Arizona|10-20|P:nw|0|Blue-grey scales with a strong scent|Squame grigio-azzurre molto profumate|Reddish, smooth, peels in flakes|Rossastra e liscia, si sfoglia|Round woody cones, 2–3 cm|Pigne legnose tonde, 2–3 cm|Italian cypress is dark green|Il cipresso comune è verde scuro|cupressus sempervirens
chamaecyparis lawsoniana|Lawson cypress|Cipresso di Lawson|15-30|P:nw|1|Flat sprays of tiny scales, smell of parsley|Rametti piatti di piccole squame, odore di prezzemolo|Red-brown and fibrous|Bruno-rossa e fibrosa|Round cones the size of a pea|Pigne tonde grandi come un pisello|The top shoot droops; thujas have an upright one|La cima è pendente; nelle tuie è dritta|thuja plicata
cupressus leylandii|Leyland cypress|Cipresso di Leyland|15-30|P:ga|0|Flat to rounded sprays of green scales|Rametti di squame verdi, un po' appiattiti|Red-brown, shallow furrows|Bruno-rossa, poco solcata|Round cones, 1.5–2 cm, rarely formed|Pigne tonde di 1,5–2 cm, rare|Very common as a fast-growing hedge|Molto comune come siepe a crescita rapida|chamaecyparis lawsoniana
thuja plicata|Western red cedar|Tuia gigante|20-40|P:nw|1|Flat glossy sprays of scales, smell of fruit|Rametti piatti e lucidi di squame, profumo fruttato|Red-brown, peels in strips|Bruno-rossa, si stacca in strisce|Small oval upright cones, 1–2 cm|Piccole pigne ovali erette, 1–2 cm|Eastern white cedar is duller and smaller|La tuia occidentale è più opaca e più piccola|thuja occidentalis
thuja occidentalis|Eastern white cedar|Tuia occidentale|5-20|P:ne|1|Flat dull green sprays with a small gland on each scale|Rametti piatti verde opaco, con una ghiandola su ogni squama|Red-brown and fibrous|Bruno-rossa e fibrosa|Small oval cones, about 1 cm|Piccole pigne ovali di circa 1 cm|The classic thuja hedge|È la classica siepe di tuia|thuja plicata
platycladus orientalis|Oriental thuja|Tuia orientale|5-15|P:ea|1|Flat sprays held upright, green on both sides|Rametti piatti tenuti in verticale, verdi sui due lati|Red-brown, peels in thin strips|Bruno-rossa, si stacca in strisce sottili|Blue-green cones with small hooks|Pigne verde-azzurre con piccoli uncini|Its sprays stand like the pages of a book|I rametti stanno dritti come le pagine di un libro|thuja occidentalis
calocedrus decurrens|Incense cedar|Libocedro|20-35|P:nw|0|Flat sprays of long green scales|Rametti piatti di squame verdi allungate|Red-brown, thick and furrowed|Bruno-rossa, spessa e solcata|Narrow cones that open like a beak|Pigne strette che si aprono come un becco|Usually a dense, narrow column|Di solito è una colonna fitta e stretta|thuja plicata
juniperus communis|Common juniper|Ginepro comune|1-8|N:eu|0|Sharp needles in threes, one white stripe above|Aghi pungenti a gruppi di tre, una striscia bianca sopra|Red-brown, peels in strips|Bruno-rossa, si stacca in strisce|Blue-black berries, used as a spice|Bacche nero-bluastre, usate come spezia|Can be a flat shrub or a narrow column|Può essere un arbusto basso o una colonna stretta|taxus baccata
araucaria araucana|Monkey puzzle|Araucaria del Cile|15-30|P:sa|0|Hard, triangular, sharp leaves like scales|Foglie dure, triangolari e pungenti, come squame|Grey, wrinkled like an elephant's skin|Grigia e rugosa, come pelle d'elefante|Round cones as big as a head|Pigne tonde grandi come una testa|Nothing else here looks like it|Qui nient'altro le somiglia|cunninghamia lanceolata
sciadopitys verticillata|Umbrella pine|Pino a ombrello giapponese|5-15|P:ea|0|Long thick needles in whorls, like umbrella ribs|Aghi lunghi e spessi a raggiera, come stecche d'ombrello|Red-brown, peels in strips|Bruno-rossa, si stacca in strisce|Oval cones, 6–10 cm|Pigne ovali di 6–10 cm|Slow-growing garden tree|Albero da giardino a crescita lenta|
acer monspessulanum|Montpellier maple|Acero minore|4-10|P:me|0|Small, leathery, three rounded lobes|Piccola, coriacea, tre lobi arrotondati|Grey-brown, finely cracked|Grigio-bruna, finemente fessurata|Winged seeds almost parallel, often red|Semi alati quasi paralleli, spesso rossi|Field maple has five lobes|L'acero campestre ha cinque lobi|acer campestre
acer tataricum|Tatarian maple|Acero tatarico|4-9|P:eu|0|Oval and toothed, often without lobes|Ovale e dentata, spesso senza lobi|Smooth and brown with pale stripes|Liscia e bruna con strisce chiare|Red winged seeds, almost parallel|Semi alati rossi, quasi paralleli|Bright red in autumn|Rosso vivo in autunno|acer campestre
acer saccharinum|Silver maple|Acero argentato|20-30|P:ne|0|Five deep, sharply toothed lobes, silver below|Cinque lobi profondi e molto dentati, argentata sotto|Grey, peels in long strips when old|Grigia, da vecchia si sfoglia in lunghe strisce|Large winged seeds in late spring|Grandi semi alati a fine primavera|Red maple has shallower lobes|L'acero rosso ha lobi meno profondi|acer rubrum
acer rubrum|Red maple|Acero rosso|15-25|P:ne|0|3–5 toothed lobes, whitish below, bright red in autumn|3–5 lobi dentati, biancastra sotto, rosso vivo in autunno|Smooth and grey, later scaly|Liscia e grigia, poi a scaglie|Small red winged seeds in spring|Piccoli semi alati rossi in primavera|Its red flowers open before the leaves|I fiori rossi si aprono prima delle foglie|acer saccharinum
acer saccharum|Sugar maple|Acero da zucchero|20-30|P:ne|0|Five lobes with few long teeth, orange in autumn|Cinque lobi con pochi denti lunghi, arancione in autunno|Grey-brown, in long ridges|Grigio-bruna, a lunghe creste|Winged seeds in a U shape|Semi alati a forma di U|Norway maple has milky sap in the leaf stalk|L'acero riccio ha lattice bianco nel picciolo|acer platanoides
acer griseum|Paperbark maple|Acero dalla corteccia di carta|5-10|P:ea|0|Made of three leaflets, red in autumn|Composta da tre foglioline, rossa in autunno|Cinnamon red, peels in thin curls|Rosso cannella, si arriccia in fogli sottili|Large winged seeds|Grandi semi alati|The bark is enough to know it|Basta la corteccia per riconoscerlo|
alnus alnobetula|Green alder|Ontano verde|1-4|N:eu|0|Oval, finely toothed, slightly sticky|Ovale, finemente dentata, un po' appiccicosa|Smooth and grey-brown|Liscia e grigio-bruna|Small woody cones on stalks|Piccoli coni legnosi con peduncolo|A shrub of damp mountain slopes|È un arbusto dei pendii umidi di montagna|alnus incana
alnus cordata|Italian alder|Ontano napoletano|15-25|P:me|0|Heart-shaped, shiny, finely toothed|A cuore, lucida, finemente dentata|Grey-brown, slightly cracked|Grigio-bruna, poco fessurata|Large woody cones, 2–3 cm|Grandi coni legnosi, 2–3 cm|Black alder has a notched leaf tip|L'ontano nero ha la punta della foglia incavata|alnus glutinosa
betula pubescens|Downy birch|Betulla pubescente|10-20|N:eu|0|Rounded triangle, single teeth, downy when young|Triangolo arrotondato, denti semplici, pelosa da giovane|Greyish white, without black cracks at the base|Bianco-grigia, senza fessure nere alla base|Small hanging catkins that fall apart|Piccoli amenti pendenti che si sfaldano|Silver birch has bald, warty, hanging twigs|La betulla bianca ha rametti pendenti senza peli|betula pendula
betula utilis|Himalayan birch|Betulla dell'Himalaya|10-20|P:hi|0|Oval, toothed, with strong veins|Ovale, dentata, con nervature marcate|Pure white, peels in papery sheets|Bianchissima, si sfoglia in fogli sottili|Hanging catkins|Amenti pendenti|Whiter than silver birch and without black cracks|È più bianca della betulla bianca e senza fessure nere|betula pendula
betula nigra|River birch|Betulla nera|12-25|P:ne|0|Diamond-shaped, double-toothed|Romboidale, doppiamente dentata|Salmon to brown, peels in shaggy curls|Da salmone a bruna, si sfoglia in riccioli|Upright catkins that ripen in spring|Amenti eretti che maturano in primavera|The shaggy pinkish bark is typical|È tipica la corteccia rosata e arruffata|betula pendula
quercus cerris|Turkey oak|Cerro|20-35|S:eu|0|Long, rough, with narrow pointed lobes|Lunga, ruvida, con lobi stretti e appuntiti|Dark, deep furrows, orange at the bottom|Scura, con solchi profondi e arancioni sul fondo|Acorns in a shaggy cup|Ghiande in una cupola con lunghi ricci|The shaggy cup is unmistakable|La cupola riccia è inconfondibile|quercus robur
quercus ilex|Holm oak|Leccio|10-25|P:me|0|Evergreen, leathery, felt-white below, sometimes spiny|Sempreverde, coriacea, bianca e feltrosa sotto, a volte spinosa|Dark, in small square plates|Scura, a piccole placche quadrate|Pointed acorns, half in a grey cup|Ghiande appuntite, per metà in una cupola grigia|Holly has shiny leaves without felt|L'agrifoglio ha foglie lucide senza feltro|quercus suber
quercus suber|Cork oak|Quercia da sughero|10-20|P:me|0|Evergreen, small, grey below, few teeth|Sempreverde, piccola, grigia sotto, pochi denti|Very thick, light and corky|Molto spessa, leggera e sugherosa|Acorns, half in a scaly cup|Ghiande, per metà in una cupola a scaglie|Harvested trunks are smooth and red|I tronchi appena decorticati sono lisci e rossi|quercus ilex
quercus palustris|Pin oak|Quercia di palude|18-28|P:ne|0|Very deep lobes ending in bristles, red in autumn|Lobi molto profondi che finiscono in setole, rossa in autunno|Smooth and grey-brown for long|Liscia e grigio-bruna a lungo|Small round acorns in a flat cup|Piccole ghiande tonde in una cupola piatta|The lower branches hang down|I rami bassi pendono verso terra|quercus rubra
quercus frainetto|Hungarian oak|Farnetto|20-30|P:eu|0|Very large, many deep rounded lobes|Molto grande, con molti lobi arrotondati e profondi|Grey, finely cracked|Grigia, finemente fessurata|Acorns in a cup with loose scales|Ghiande in una cupola a scaglie larghe|Pedunculate oak has smaller leaves with few lobes|La farnia ha foglie più piccole con pochi lobi|quercus robur
corylus colurna|Turkish hazel|Nocciolo di Costantinopoli|12-22|P:wa|0|Heart-shaped, double-toothed|A cuore, doppiamente dentata|Pale brown, corky and flaking|Bruno chiaro, sugherosa, a scaglie|Clusters of nuts in fringed sticky husks|Gruppi di nocciole in involucri frangiati e appiccicosi|A real tree with one trunk, unlike common hazel|È un vero albero con un solo tronco, a differenza del nocciolo|corylus avellana
fraxinus angustifolia|Narrow-leaved ash|Frassino ossifillo|15-25|P:me|0|Made of 7–13 narrow leaflets|Composta da 7–13 foglioline strette|Dark grey, deeply cracked|Grigio scuro, molto fessurata|Bunches of seeds with a single wing|Mazzi di semi con una sola ala|European ash has black buds, this one brown|Il frassino maggiore ha gemme nere, questo brune|fraxinus excelsior
tilia tomentosa|Silver lime|Tiglio argentato|20-30|P:wa|0|Heart-shaped, white felt below|A cuore, con feltro bianco sotto|Grey, finely furrowed|Grigia, a solchi fini|Small oval nuts hanging from a pale wing|Piccole noci ovali appese a un'ala chiara|The leaves flash white in the wind|Con il vento le foglie sembrano bianche|tilia platyphyllos
tilia europaea|Common lime|Tiglio comune|20-35|N:ga|0|Heart-shaped, 6–10 cm, small pale tufts below|A cuore, 6–10 cm, piccoli ciuffi chiari sotto|Grey, finely furrowed, often with burrs|Grigia, a solchi fini, spesso con escrescenze|Small round nuts hanging from a pale wing|Piccole noci tonde appese a un'ala chiara|A natural hybrid of the two native limes|È un ibrido naturale dei due tigli autoctoni|tilia cordata
ulmus minor|Field elm|Olmo campestre|10-30|N:eu|0|Smooth above, toothed, uneven at the base|Liscia sopra, dentata, asimmetrica alla base|Grey-brown, deeply cracked; twigs often corky|Grigio-bruna, molto fessurata; rametti spesso sugherosi|Round wing with the seed near the top|Ala tonda con il seme vicino alla punta|Wych elm has large rough leaves|L'olmo montano ha foglie grandi e ruvide|ulmus glabra
ulmus laevis|European white elm|Olmo ciliato|15-30|N:eu|0|Very uneven base, hooked teeth, soft below|Base molto asimmetrica, denti a uncino, morbida sotto|Grey-brown, in broad thin flakes|Grigio-bruna, a scaglie larghe e sottili|Fringed round wings on long stalks|Ali tonde e frangiate su lunghi peduncoli|Other elms have fruits almost without stalks|Gli altri olmi hanno frutti quasi senza peduncolo|ulmus glabra
zelkova serrata|Japanese zelkova|Zelkova del Giappone|15-25|P:ea|0|Oval with large even teeth, orange-red in autumn|Ovale con grandi denti regolari, rosso-arancio in autunno|Smooth and grey, flakes with age|Liscia e grigia, si sfoglia con l'età|Tiny green nuts without wings|Minuscole noci verdi senza ali|Elms have uneven leaf bases and winged seeds|Gli olmi hanno foglie asimmetriche e semi alati|ulmus minor
populus canadensis|Hybrid black poplar|Pioppo ibrido|20-35|P:ga|0|Triangular, shiny, with a flat stalk|Triangolare, lucida, con picciolo piatto|Grey, with straight deep furrows|Grigia, con solchi dritti e profondi|Hanging catkins with cottony seeds|Amenti pendenti con semi cotonosi|Planted in straight rows for its wood|Piantato in filari per il legno|populus nigra
salix babylonica|Weeping willow|Salice piangente|8-18|P:ea|0|Narrow and pointed, 8–15 cm|Stretta e appuntita, 8–15 cm|Grey-brown, furrowed|Grigio-bruna, solcata|Small catkins in spring|Piccoli amenti in primavera|Its long twigs hang down to the ground|I lunghi rami pendono fino a terra|salix alba
salix purpurea|Purple willow|Salice rosso|2-5|N:eu|0|Narrow, blue-green, widest near the tip, often in pairs|Stretta, verde-azzurra, più larga verso la punta, spesso a coppie|Smooth and grey; young twigs reddish|Liscia e grigia; rametti giovani rossastri|Slender silky catkins|Amenti sottili e setosi|Osier has much longer leaves|Il salice da vimini ha foglie molto più lunghe|salix viminalis
salix viminalis|Osier|Salice da vimini|3-8|N:eu|0|Very long and narrow, silver and silky below|Lunghissima e stretta, argentata e setosa sotto|Grey-green, shallow furrows|Grigio-verde, poco solcata|Silky catkins before the leaves|Amenti setosi prima delle foglie|Its long rods are used for baskets|I suoi lunghi rami servono per fare cesti|salix alba
salix fragilis|Crack willow|Salice fragile|8-20|N:eu|0|Long, pointed, shiny, coarse teeth|Lunga, appuntita, lucida, con denti grossi|Grey, deeply furrowed|Grigia, con solchi profondi|Catkins with cottony seeds|Amenti con semi cotonosi|Its twigs snap off cleanly with a crack|I rametti si spezzano di netto con uno schiocco|salix alba
salix eleagnos|Hoary willow|Salice ripaiolo|2-8|N:eu|0|Very narrow like rosemary, white felt below|Strettissima come il rosmarino, con feltro bianco sotto|Grey-brown, cracked|Grigio-bruna, fessurata|Slender catkins|Amenti sottili|Typical of gravel banks along rivers|Tipico dei greti dei fiumi|salix viminalis
morus alba|White mulberry|Gelso bianco|8-15|P:ea|0|Shiny, very varied, with or without lobes|Lucida, molto variabile, con o senza lobi|Grey-brown and furrowed|Grigio-bruna e solcata|Berries like blackberries, white to violet, sweet|More bianche o viola, dolci|Once planted in Ticino to feed silkworms|In Ticino si piantava per nutrire i bachi da seta|morus nigra
morus nigra|Black mulberry|Gelso nero|6-12|P:wa|0|Rough, dark, heart-shaped, seldom lobed|Ruvida, scura, a cuore, raramente lobata|Orange-brown and rough|Bruno-arancio e ruvida|Large dark red to black berries, juicy|Grandi more da rosso scuro a nere, succose|White mulberry has shiny smooth leaves|Il gelso bianco ha foglie lucide e lisce|morus alba
ficus carica|Fig|Fico|3-8|A:me|1|Large, rough, with 3–5 deep lobes|Grande, ruvida, con 3–5 lobi profondi|Smooth and grey|Liscia e grigia|Edible figs, green to violet|Fichi commestibili, da verdi a viola|The white sap irritates the skin in the sun|Il lattice bianco irrita la pelle al sole|broussonetia papyrifera
broussonetia papyrifera|Paper mulberry|Gelso da carta|6-15|I:ea|0|Rough above, felt below, with or without lobes|Ruvida sopra, feltrosa sotto, con o senza lobi|Smooth and grey with pale stripes|Liscia e grigia con strisce chiare|Orange-red balls|Palline rosso-arancio|Mulberries have berries like blackberries|I gelsi hanno frutti simili a more|morus alba
maclura pomifera|Osage orange|Maclura|8-15|P:ne|1|Shiny, oval, with a long point; thorny twigs|Lucida, ovale, con punta lunga; rametti spinosi|Orange-brown, deeply furrowed|Bruno-arancio, con solchi profondi|Large green wrinkled balls, not edible|Grandi palle verdi rugose, non commestibili|The fruit looks like a green brain|Il frutto sembra un cervello verde|
juglans nigra|Black walnut|Noce nero|20-35|P:ne|0|Made of 11–23 toothed leaflets|Composta da 11–23 foglioline dentate|Nearly black, deeply furrowed|Quasi nera, con solchi profondi|Round nuts in a green husk that stains|Noci tonde in un mallo verde che macchia|Common walnut has 5–9 smooth-edged leaflets|Il noce comune ha 5–9 foglioline a bordo liscio|juglans regia
pterocarya fraxinifolia|Caucasian wingnut|Noce del Caucaso|15-25|P:wa|0|Very long, made of 11–25 toothed leaflets|Lunghissima, composta da 11–25 foglioline dentate|Grey, deeply furrowed|Grigia, con solchi profondi|Long hanging chains of winged nuts|Lunghe catene pendenti di noci alate|Often has several trunks near water|Spesso ha più tronchi, vicino all'acqua|juglans nigra
carya ovata|Shagbark hickory|Noce hickory|15-30|P:ne|0|Made of five large leaflets|Composta da cinque grandi foglioline|Grey, peels in long loose plates|Grigia, si stacca in lunghe placche|Round nuts in a thick four-part husk|Noci tonde in un guscio spesso in quattro parti|The shaggy trunk is typical|È tipico il tronco arruffato|juglans regia
malus sylvestris|Crab apple|Melo selvatico|4-10|N:eu|0|Oval, finely toothed, bald when mature|Ovale, finemente dentata, senza peli da adulta|Grey-brown, flaking|Grigio-bruna, a scaglie|Small hard sour apples, 2–3 cm|Piccole mele dure e aspre, 2–3 cm|Twigs often end in a thorn|I rametti spesso finiscono con una spina|malus domestica
malus domestica|Apple|Melo|3-10|A:ca|0|Oval, toothed, downy below|Ovale, dentata, pelosa sotto|Grey-brown, flaking|Grigio-bruna, a scaglie|Apples|Mele|Pear has glossy leaves and dark checked bark|Il pero ha foglie lucide e corteccia scura a quadretti|pyrus communis
pyrus communis|Pear|Pero|6-18|A:wa|0|Oval, glossy, long-stalked|Ovale, lucida, con picciolo lungo|Dark, cracked into small squares|Scura, fessurata a piccoli quadrati|Pears|Pere|White flowers with dark red stamens|Fiori bianchi con stami rosso scuro|malus domestica
pyrus calleryana|Callery pear|Pero da fiore|8-15|P:ea|0|Glossy, oval, wavy, red late in autumn|Lucida, ovale, ondulata, rossa ad autunno inoltrato|Grey-brown, finely cracked|Grigio-bruna, finemente fessurata|Tiny brown pears the size of a pea|Minuscole pere brune grandi come un pisello|Common street tree, white in early spring|Albero da viale comune, bianco a inizio primavera|pyrus communis
cydonia oblonga|Quince|Cotogno|3-6|A:wa|0|Oval, smooth edge, grey felt below|Ovale, bordo liscio, feltro grigio sotto|Grey-brown, flakes off in patches|Grigio-bruna, si stacca a chiazze|Large yellow scented fruits with down|Grandi frutti gialli, profumati e lanuginosi|Large single pink-white flowers in May|Grandi fiori singoli bianco-rosa in maggio|mespilus germanica
mespilus germanica|Medlar|Nespolo comune|2-6|A:wa|0|Long, dull, downy, 8–15 cm|Lunga, opaca, pelosa, 8–15 cm|Grey-brown, flaking|Grigio-bruna, a scaglie|Brown fruits, open at the end with five tips|Frutti bruni, aperti in fondo con cinque punte|Eaten only when very soft, after the frost|Si mangia solo molto morbida, dopo il gelo|cydonia oblonga
eriobotrya japonica|Loquat|Nespolo del Giappone|3-8|P:ea|0|Evergreen, very large, ribbed, rusty felt below|Sempreverde, molto grande, a coste, feltro rugginoso sotto|Grey-brown and rough|Grigio-bruna e ruvida|Orange fruits with large brown seeds|Frutti arancioni con grandi semi bruni|Flowers in autumn, bears fruit in spring|Fiorisce in autunno e matura in primavera|magnolia grandiflora
sorbus torminalis|Wild service tree|Ciavardello|8-20|N:eu|0|Maple-like, with pointed toothed lobes|Simile all'acero, con lobi appuntiti e dentati|Grey-brown, in small plates|Grigio-bruna, a piccole placche|Brown speckled berries|Bacche brune punteggiate|Maple leaves grow in opposite pairs, these one by one|Le foglie degli aceri sono a coppie opposte, queste singole|acer pseudoplatanus
sorbus domestica|Service tree|Sorbo domestico|10-20|N:eu|0|Made of 11–21 leaflets, toothed towards the tip|Composta da 11–21 foglioline, dentate verso la punta|Dark, cracked like that of a pear tree|Scura, fessurata come quella del pero|Fruits like tiny pears or apples, 2–3 cm|Frutti come piccole pere o mele, 2–3 cm|Rowan has smooth bark and small berries|Il sorbo degli uccellatori ha corteccia liscia e bacche piccole|sorbus aucuparia
sorbus intermedia|Swedish whitebeam|Sorbo svedese|6-15|P:eu|0|Oval with shallow rounded lobes, grey felt below|Ovale con lobi arrotondati poco profondi, feltro grigio sotto|Smooth and grey|Liscia e grigia|Clusters of orange-red berries|Grappoli di bacche rosso-arancio|Whitebeam leaves have no lobes|Le foglie del sorbo montano non hanno lobi|sorbus aria
amelanchier ovalis|Snowy mespilus|Pero corvino|1-3|N:eu|0|Small, oval, white felt below when young|Piccola, ovale, con feltro bianco sotto da giovane|Smooth and dark|Liscia e scura|Blue-black sweet berries|Bacche dolci nero-bluastre|White starry flowers on sunny rocks|Fiori bianchi a stella su rocce soleggiate|amelanchier lamarckii
amelanchier lamarckii|Juneberry|Amelanchier di Lamarck|3-8|P:ne|0|Oval, coppery when young, orange-red in autumn|Ovale, ramata da giovane, rosso-arancio in autunno|Smooth and grey|Liscia e grigia|Red to violet sweet berries in June|Bacche dolci da rosse a viola in giugno|Many loose white flowers in April|Tanti fiori bianchi leggeri in aprile|amelanchier ovalis
crataegus monogyna|Common hawthorn|Biancospino comune|2-8|N:eu|0|Small, 3–7 deep lobes|Piccola, con 3–7 lobi profondi|Brown, in small plates|Bruna, a piccole placche|Red berries with one stone|Bacche rosse con un solo nocciolo|Midland hawthorn has shallow lobes and two stones|Il biancospino selvatico ha lobi poco profondi e due noccioli|crataegus laevigata
crataegus laevigata|Midland hawthorn|Biancospino selvatico|2-6|N:eu|0|Small, 3 shallow rounded lobes|Piccola, con 3 lobi arrotondati poco profondi|Grey-brown, in small plates|Grigio-bruna, a piccole placche|Red berries with two or three stones|Bacche rosse con due o tre noccioli|Common hawthorn has deeply cut leaves|Il biancospino comune ha foglie molto incise|crataegus monogyna
prunus spinosa|Blackthorn|Prugnolo|1-4|N:eu|0|Small, oval, finely toothed|Piccola, ovale, finemente dentata|Nearly black, very thorny twigs|Quasi nera, rametti molto spinosi|Blue-black sloes, very sour|Prugnole nero-bluastre, molto aspre|White flowers before the leaves|Fiori bianchi prima delle foglie|prunus cerasifera
prunus mahaleb|Mahaleb cherry|Ciliegio canino|2-8|N:eu|0|Small, round, shiny, finely toothed|Piccola, tonda, lucida, finemente dentata|Grey-brown with horizontal marks|Grigio-bruna con segni orizzontali|Tiny black bitter cherries|Minuscole ciliegie nere e amare|Wild cherry has larger, longer leaves|Il ciliegio selvatico ha foglie più grandi e lunghe|prunus avium
prunus cerasifera|Cherry plum|Mirabolano|4-10|P:wa|0|Oval, toothed; dark red in the common garden form|Ovale, dentata; rosso scuro nella forma da giardino|Dark brown, cracked|Bruno scuro, fessurata|Round yellow or red plums, 2–3 cm|Prugne tonde gialle o rosse, 2–3 cm|One of the first trees to flower|È uno dei primi alberi a fiorire|prunus spinosa
prunus domestica|Plum|Prugno|4-10|A:wa|0|Oval, dull, wrinkled, downy below|Ovale, opaca, rugosa, pelosa sotto|Dark grey-brown, cracked|Grigio-bruno scuro, fessurata|Plums, blue, red or yellow|Prugne blu, rosse o gialle|Cherry plum has thin shiny green twigs|Il mirabolano ha rametti sottili, verdi e lucidi|prunus cerasifera
prunus serrulata|Japanese cherry|Ciliegio da fiore|4-10|P:ea|0|Oval with long bristle-like teeth|Ovale con denti lunghi e sottili|Shiny brown with horizontal bands|Bruna e lucida con bande orizzontali|Seldom any fruit|Raramente fa frutti|Grown for its pink or white, often double flowers|Coltivato per i fiori rosa o bianchi, spesso doppi|prunus avium
prunus laurocerasus|Cherry laurel|Lauroceraso|2-6|I:wa|2|Evergreen, thick, shiny, 10–18 cm|Sempreverde, spessa, lucida, 10–18 cm|Smooth and dark grey|Liscia e grigio scuro|Upright spikes of black berries, poisonous|Spighe erette di bacche nere, velenose|Crushed leaves smell of bitter almonds|Le foglie stropicciate sanno di mandorla amara|laurus nobilis
prunus armeniaca|Apricot|Albicocco|3-8|A:ea|0|Broad, nearly round, with a short tip|Larga, quasi tonda, con una punta corta|Dark red-brown, cracked|Bruno-rossa scura, fessurata|Apricots|Albicocche|In Switzerland grown above all in Valais|In Svizzera si coltiva soprattutto in Vallese|prunus persica
prunus persica|Peach|Pesco|3-7|A:ea|0|Long and narrow, 7–15 cm, often folded|Lunga e stretta, 7–15 cm, spesso piegata|Dark grey, scaly|Grigio scuro, a scaglie|Peaches with a furrowed stone|Pesche con nocciolo solcato|Almond has shorter leaves and dry green fruits|Il mandorlo ha foglie più corte e frutti verdi asciutti|prunus dulcis
prunus dulcis|Almond|Mandorlo|4-8|P:wa|1|Long, narrow, finely toothed|Lunga, stretta, finemente dentata|Dark, cracked into small plates|Scura, fessurata a piccole placche|Green velvety fruits holding the almond|Frutti verdi vellutati che contengono la mandorla|Bitter almonds are poisonous|Le mandorle amare sono velenose|prunus persica
prunus cerasus|Sour cherry|Ciliegio acido|3-8|A:wa|0|Oval, shiny, stiff, bald|Ovale, lucida, rigida, senza peli|Grey-brown with horizontal bands|Grigio-bruna con bande orizzontali|Bright red sour cherries|Ciliegie aspre rosso vivo|Wild cherry has larger, duller leaves|Il ciliegio selvatico ha foglie più grandi e opache|prunus avium
prunus serotina|Black cherry|Ciliegio tardivo|8-20|I:ne|1|Oval, leathery, very shiny|Ovale, coriacea, molto lucida|Dark, in curling plates|Scura, a placche arricciate|Long clusters of dark red to black cherries|Lunghi grappoli di ciliegie da rosso scuro a nere|Bird cherry has matt leaves|Il pado ha foglie opache|prunus padus
prunus lusitanica|Portugal laurel|Lauro del Portogallo|3-8|P:me|2|Evergreen, dark, shiny, toothed; red stalks|Sempreverde, scura, lucida, dentata; piccioli rossi|Smooth and dark grey|Liscia e grigio scuro|Long spikes of small dark berries, poisonous|Lunghe spighe di piccole bacche scure, velenose|Cherry laurel has larger leaves with green stalks|Il lauroceraso ha foglie più grandi con piccioli verdi|prunus laurocerasus
aesculus carnea|Red horse chestnut|Ippocastano rosso|10-20|P:ga|1|Hand-shaped, 5 crinkled dark leaflets|A mano, con 5 foglioline scure e increspate|Grey-green, slightly cracked|Grigio-verde, poco fessurata|Brown seeds in a husk with few or no spines|Semi bruni in un guscio con poche spine o nessuna|Pink-red flowers in May|Fiori rosso-rosa in maggio|aesculus hippocastanum
koelreuteria paniculata|Golden rain tree|Koelreuteria|6-12|P:ea|0|Made of many deeply toothed leaflets|Composta da molte foglioline molto dentate|Grey-brown, furrowed|Grigio-bruna, solcata|Papery bladders like small lanterns|Vesciche cartacee simili a piccole lanterne|Yellow flowers in midsummer|Fiori gialli in piena estate|
cotinus coggygria|Smoke tree|Scotano|2-5|S:me|1|Round, smooth-edged, on a long stalk, red in autumn|Tonda, a bordo liscio, con picciolo lungo, rossa in autunno|Grey-brown, in thin scales|Grigio-bruna, a scaglie sottili|Tiny seeds in a cloud of pinkish hairs|Minuscoli semi in una nuvola di peli rosati|In summer it looks wrapped in smoke|In estate sembra avvolto dal fumo|cercis siliquastrum
rhus typhina|Staghorn sumac|Sommacco maggiore|3-7|I:ne|1|Very long, made of 11–31 toothed leaflets, red in autumn|Lunghissima, composta da 11–31 foglioline dentate, rossa in autunno|Brown; twigs velvety like a stag's antlers|Bruna; rametti vellutati come corna di cervo|Upright dark red furry cones|Pannocchie erette, rosso scuro e pelose|It is forbidden to plant it in Switzerland|In Svizzera è vietato piantarlo|ailanthus altissima
gleditsia triacanthos|Honey locust|Spino di Giuda|15-30|P:ne|0|Made of many tiny leaflets|Composta da molte foglioline minuscole|Grey; often with bunches of long thorns|Grigia; spesso con mazzi di lunghe spine|Long, twisted, dark brown pods, 20–40 cm|Lunghi baccelli ritorti bruno scuro, 20–40 cm|Black locust has round leaflets and short pods|La robinia ha foglioline tonde e baccelli corti|robinia pseudoacacia
styphnolobium japonicum|Pagoda tree|Sofora del Giappone|12-25|P:ea|1|Made of 7–17 pointed leaflets|Composta da 7–17 foglioline appuntite|Grey-brown, furrowed; green twigs|Grigio-bruna, solcata; rametti verdi|Pods pinched between the seeds like beads|Baccelli strozzati fra i semi, come perle|Flowers in August, when few trees do|Fiorisce in agosto, quando pochi alberi lo fanno|robinia pseudoacacia
albizia julibrissin|Silk tree|Albizia|5-10|P:ea|0|Feathery, with tiny leaflets that fold at night|Piumosa, con minuscole foglioline che si chiudono di notte|Smooth and grey|Liscia e grigia|Flat straw-coloured pods|Baccelli piatti color paglia|Pink flowers like powder brushes|Fiori rosa come pennelli da cipria|acacia dealbata
gymnocladus dioicus|Kentucky coffee tree|Albero del caffè del Kentucky|12-25|P:ne|1|Huge, up to 90 cm, with many leaflets|Enorme, fino a 90 cm, con molte foglioline|Grey, with thin raised ridges|Grigia, con sottili creste rialzate|Thick brown pods with hard seeds|Baccelli bruni e spessi con semi duri|In winter it has only few thick twigs|In inverno ha solo pochi rametti grossi|gleditsia triacanthos
cercidiphyllum japonicum|Katsura|Katsura|8-20|P:ea|0|Round to heart-shaped, in pairs, yellow to pink in autumn|Da tonda a cuore, a coppie, da gialla a rosa in autunno|Grey-brown, peels in strips|Grigio-bruna, si stacca in strisce|Bunches of tiny banana-shaped pods|Mazzetti di piccoli baccelli a forma di banana|Falling leaves smell of caramel|Le foglie che cadono sanno di caramello|cercis siliquastrum
laburnum alpinum|Alpine laburnum|Maggiociondolo alpino|4-10|S:eu|2|Made of three leaflets, bald, light green|Composta da tre foglioline senza peli, verde chiaro|Smooth and greenish|Liscia e verdastra|Flat bald pods with a thin wing|Baccelli piatti senza peli, con un bordo sottile|Every part is very poisonous|Ogni parte è molto velenosa|laburnum anagyroides
acacia dealbata|Mimosa|Mimosa|5-15|I:au|0|Silver-green and feathery, evergreen|Verde argento e piumosa, sempreverde|Smooth and grey-green|Liscia e grigio-verde|Flat brown pods|Baccelli piatti e bruni|Yellow flower balls in late winter|Fiori a palline gialle a fine inverno|albizia julibrissin
catalpa bignonioides|Indian bean tree|Catalpa|8-15|P:ne|0|Very large, heart-shaped, light green|Molto grande, a cuore, verde chiaro|Grey-brown, in thin scales|Grigio-bruna, a scaglie sottili|Pods like long thin cigars, 20–40 cm|Baccelli come sigari lunghi e sottili, 20–40 cm|Empress tree has oval capsules and downy leaves|La paulonia ha capsule ovali e foglie vellutate|paulownia tomentosa
davidia involucrata|Handkerchief tree|Albero dei fazzoletti|8-18|P:ea|0|Heart-shaped, sharply toothed, like a lime leaf|A cuore, molto dentata, simile a quella del tiglio|Brown, in small scales|Bruna, a piccole scaglie|Hard round fruits hanging singly|Frutti duri e tondi, pendenti e singoli|In May it seems hung with white handkerchiefs|In maggio sembra coperto di fazzoletti bianchi|tilia platyphyllos
cornus mas|Cornelian cherry|Corniolo|2-7|N:eu|0|Oval, with curved veins|Ovale, con nervature ricurve|Yellow-brown, in small scales|Giallo-bruna, a piccole scaglie|Oblong red edible fruits|Frutti rossi allungati, commestibili|Yellow flowers in March, before the leaves|Fiori gialli in marzo, prima delle foglie|cornus sanguinea
cornus sanguinea|Common dogwood|Sanguinella|1-4|N:eu|0|Oval, with 3–4 pairs of curved veins, red in autumn|Ovale, con 3–4 coppie di nervature ricurve, rossa in autunno|Grey-brown; twigs red in the sun|Grigio-bruna; rametti rossi al sole|Black berries in flat clusters|Bacche nere in grappoli piatti|Cornelian cherry has red fruits|Il corniolo ha frutti rossi|cornus mas
cornus kousa|Kousa dogwood|Corniolo giapponese|4-7|P:ea|0|Oval, wavy, with curved veins|Ovale, ondulata, con nervature ricurve|Flakes off in grey and brown patches|Si stacca a chiazze grigie e brune|Red fruits like raspberries on long stalks|Frutti rossi simili a lamponi su lunghi peduncoli|Four pointed white petals in June|Quattro petali bianchi appuntiti in giugno|cornus florida
cornus florida|Flowering dogwood|Corniolo da fiore|4-8|P:ne|1|Oval, with curved veins, red in autumn|Ovale, con nervature ricurve, rossa in autunno|Dark, in small squares like alligator skin|Scura, a piccoli quadrati come pelle di coccodrillo|Tight clusters of shiny red berries, not edible|Gruppi di bacche rosse lucide, non commestibili|Four white or pink petals with a notch, in April|Quattro petali bianchi o rosa intaccati, in aprile|cornus kousa
nyssa sylvatica|Black tupelo|Nissa silvestre|10-20|P:ne|0|Oval, shiny, smooth-edged, scarlet in autumn|Ovale, lucida, a bordo liscio, scarlatta in autunno|Grey-brown, deeply cracked into blocks|Grigio-bruna, molto fessurata a blocchi|Small blue-black fruits|Piccoli frutti nero-bluastri|One of the brightest trees in autumn|È uno degli alberi più accesi in autunno|diospyros lotus
magnolia soulangeana|Saucer magnolia|Magnolia di Soulange|4-8|P:ga|0|Large, oval, widest near the tip, falls in autumn|Grande, ovale, più larga verso la punta, cade in autunno|Smooth and light grey|Liscia e grigio chiaro|Knobbly cones with red seeds|Frutti bitorzoluti con semi rossi|Large pink goblets before the leaves|Grandi calici rosa prima delle foglie|magnolia kobus
magnolia kobus|Kobus magnolia|Magnolia kobus|6-12|P:ea|0|Oval, widest near the tip, falls in autumn|Ovale, più larga verso la punta, cade in autunno|Smooth and grey|Liscia e grigia|Knobbly pink fruits with red seeds|Frutti rosa bitorzoluti con semi rossi|White flowers with six petals before the leaves|Fiori bianchi con sei petali prima delle foglie|magnolia stellata
magnolia stellata|Star magnolia|Magnolia stellata|2-4|P:ea|0|Narrow oval, 5–10 cm, falls in autumn|Ovale stretta, 5–10 cm, cade in autunno|Smooth and silver-grey|Liscia e grigio argento|Small twisted fruits, seldom formed|Piccoli frutti contorti, rari|White flowers with 12–18 narrow petals|Fiori bianchi con 12–18 petali stretti|magnolia kobus
parrotia persica|Persian ironwood|Parrozia|5-12|P:wa|0|Oval, wavy, yellow to purple in autumn|Ovale, ondulata, da gialla a porpora in autunno|Flakes off like that of a plane tree|Si stacca a chiazze come nel platano|Small woody capsules|Piccole capsule legnose|Beech has leaves with a smoother edge and grey bark|Il faggio ha foglie dal bordo più liscio e corteccia grigia|fagus sylvatica
olea europaea|Olive|Olivo|3-10|P:me|0|Evergreen, narrow, silver below|Sempreverde, stretta, argentata sotto|Grey, gnarled and full of hollows when old|Grigia, nodosa e piena di cavità da vecchia|Olives, green to black|Olive, da verdi a nere|Grown on sunny slopes in Ticino|Si coltiva sui pendii soleggiati del Ticino|elaeagnus angustifolia
ligustrum lucidum|Chinese privet|Ligustro lucido|4-10|P:ea|1|Evergreen, thick, shiny, pointed, in pairs|Sempreverde, spessa, lucida, appuntita, a coppie|Smooth and grey|Liscia e grigia|Large clusters of blue-black berries, poisonous|Grandi grappoli di bacche nero-bluastre, velenose|Camphor tree leaves are scented and grow singly|Le foglie della canfora sono profumate e singole|cinnamomum camphora
syringa vulgaris|Lilac|Lillà|2-6|P:eu|0|Heart-shaped, smooth edge, in pairs|A cuore, bordo liscio, a coppie|Grey-brown, peels in strips|Grigio-bruna, si stacca in strisce|Brown pointed capsules|Capsule brune e appuntite|Scented violet or white flower clusters in May|Grappoli di fiori profumati viola o bianchi in maggio|catalpa bignonioides
osmanthus fragrans|Sweet osmanthus|Osmanto odoroso|3-8|P:ea|0|Evergreen, leathery, in pairs, sometimes toothed|Sempreverde, coriacea, a coppie, a volte dentata|Smooth and grey|Liscia e grigia|Small violet olives, seldom formed|Piccole olive viola, rare|In autumn it scents whole gardens around the lakes|In autunno profuma interi giardini lungo i laghi|laurus nobilis
laurus nobilis|Bay laurel|Alloro|3-10|:me|0|Evergreen, wavy edge, smells of the kitchen spice|Sempreverde, bordo ondulato, profumo di cucina|Smooth and dark grey|Liscia e grigio scuro|Black berries, 1–1.5 cm|Bacche nere di 1–1,5 cm|Cherry laurel is poisonous and smells of almond|Il lauroceraso è velenoso e sa di mandorla|prunus laurocerasus
cinnamomum camphora|Camphor tree|Albero della canfora|10-20|P:ea|1|Evergreen, shiny, three main veins, smells of camphor|Sempreverde, lucida, tre nervature principali, odore di canfora|Grey-brown, furrowed lengthwise|Grigio-bruna, solcata nel senso della lunghezza|Small black berries|Piccole bacche nere|Runs wild around Lake Maggiore and Lake Lugano|Si inselvatichisce attorno al Verbano e al Ceresio|laurus nobilis
arbutus unedo|Strawberry tree|Corbezzolo|2-8|P:me|0|Evergreen, shiny, toothed, red stalk|Sempreverde, lucida, dentata, picciolo rosso|Red-brown, peels in thin strips|Bruno-rossa, si stacca in strisce sottili|Red warty balls, edible|Palline rosse granulose, commestibili|Flowers and fruits together in autumn|In autunno porta insieme fiori e frutti|laurus nobilis
eucalyptus globulus|Blue gum|Eucalipto|20-40|P:au|1|Long, curved like a sickle, strong scent|Lunga, ricurva a falce, molto profumata|Peels in long strips, smooth and pale below|Si stacca in lunghe strisce, sotto è liscia e chiara|Hard blue-grey capsules like small tops|Capsule dure grigio-azzurre a forma di trottola|Young leaves are round and blue-grey|Le foglie giovani sono tonde e grigio-azzurre|
lagerstroemia indica|Crape myrtle|Lagerstroemia|3-7|P:ea|0|Small, oval, smooth-edged, red in autumn|Piccola, ovale, a bordo liscio, rossa in autunno|Very smooth, beige to pinkish, flakes off|Molto liscia, da beige a rosata, si sfoglia|Brown round capsules|Capsule brune e tonde|Crinkled pink or red flowers in late summer|Fiori rosa o rossi increspati a fine estate|parrotia persica
punica granatum|Pomegranate|Melograno|2-6|P:wa|0|Narrow, shiny, smooth-edged|Stretta, lucida, a bordo liscio|Grey-brown, cracked|Grigio-bruna, fessurata|Large red fruits full of seeds|Grandi frutti rossi pieni di semi|Bright orange-red flowers in summer|Fiori rosso-arancio vivo in estate|
diospyros kaki|Persimmon|Cachi|4-10|P:ea|0|Large, shiny, oval, orange-red in autumn|Grande, lucida, ovale, rosso-arancio in autunno|Dark, cracked into small blocks|Scura, fessurata a piccoli blocchi|Orange fruits that stay on after the leaves fall|Frutti arancioni che restano dopo la caduta delle foglie|A typical garden tree in Ticino|È un tipico albero da giardino in Ticino|diospyros lotus
diospyros lotus|Date plum|Falso loto|6-12|I:wa|0|Oval, pointed, shiny, smooth-edged|Ovale, appuntita, lucida, a bordo liscio|Dark, cracked into small squares|Scura, fessurata a piccoli quadrati|Small yellow to blue-black fruits, 1–2 cm|Piccoli frutti da gialli a nero-bluastri, 1–2 cm|Runs wild in Ticino|In Ticino si inselvatichisce|diospyros kaki
tamarix gallica|Tamarisk|Tamerice|2-6|P:me|0|Tiny blue-green scales on thin twigs|Minuscole squame verde-azzurre su rametti sottili|Dark brown, furrowed|Bruno scuro, solcata|Tiny capsules with hairy seeds|Minuscole capsule con semi piumosi|Clouds of small pink flowers|Nuvole di piccoli fiori rosa|juniperus communis
buxus sempervirens|Box|Bosso|1-6|N:eu|1|Evergreen, tiny, thick, shiny, in pairs|Sempreverde, minuscola, spessa, lucida, a coppie|Yellow-grey, finely cracked|Giallo-grigia, finemente fessurata|Small capsules with three horns|Piccole capsule con tre cornetti|Often damaged by the box tree moth|Spesso è danneggiato dalla piralide|
euonymus europaeus|Spindle|Berretta del prete|2-6|N:eu|2|Oval, finely toothed, in pairs, pink-red in autumn|Ovale, finemente dentata, a coppie, rosso-rosa in autunno|Grey-green; young twigs square and green|Grigio-verde; rametti giovani quadrangolari e verdi|Pink four-part capsules with orange seeds, poisonous|Capsule rosa a quattro parti con semi arancioni, velenose|The fruits look like a priest's hat|I frutti sembrano il cappello di un prete|
frangula alnus|Alder buckthorn|Frangola|1-5|N:eu|1|Oval, smooth edge, straight parallel veins|Ovale, bordo liscio, nervature dritte e parallele|Dark with pale dots|Scura con puntini chiari|Berries from red to black, poisonous|Bacche da rosse a nere, velenose|Common buckthorn has toothed leaves and thorns|Lo spinocervino ha foglie dentate e spine|rhamnus cathartica
rhamnus cathartica|Common buckthorn|Spinocervino|2-5|N:eu|1|Oval, finely toothed, curved veins|Ovale, finemente dentata, nervature ricurve|Dark, peels in rings|Scura, si stacca ad anelli|Black berries, poisonous|Bacche nere, velenose|Many twigs end in a thorn|Molti rametti finiscono con una spina|frangula alnus
hippophae rhamnoides|Sea buckthorn|Olivello spinoso|1-5|N:eu|0|Narrow, silver-grey|Stretta, grigio argento|Brown; twigs with strong thorns|Bruna; rametti con forti spine|Many orange berries, sour and edible|Tante bacche arancioni, aspre e commestibili|Grows on gravel banks|Cresce sui greti|elaeagnus angustifolia
elaeagnus angustifolia|Russian olive|Olivagno|3-7|P:wa|0|Narrow, dull green above, silver below|Stretta, verde opaco sopra, argentata sotto|Dark red-brown, peels in strips|Bruno-rossa scura, si stacca in strisce|Small yellowish fruits like olives|Piccoli frutti giallastri simili a olive|Olive is evergreen|L'olivo è sempreverde|olea europaea
sambucus nigra|Elder|Sambuco nero|2-7|N:eu|1|Made of 5–7 toothed leaflets, smells strong|Composta da 5–7 foglioline dentate, odore forte|Grey-brown, corky, deeply cracked|Grigio-bruna, sugherosa, molto fessurata|Flat clusters of black berries, to be cooked|Grappoli piatti di bacche nere, da cuocere|Raw berries, leaves and bark are poisonous|Bacche crude, foglie e corteccia sono velenose|sambucus racemosa
sambucus racemosa|Red elder|Sambuco rosso|1-4|N:eu|1|Made of 5–7 narrow toothed leaflets|Composta da 5–7 foglioline strette e dentate|Grey-brown with corky pores|Grigio-bruna con pori sugherosi|Egg-shaped clusters of red berries|Grappoli ovali di bacche rosse|A shrub of mountain forests|È un arbusto dei boschi di montagna|sambucus nigra
viburnum opulus|Guelder rose|Pallone di maggio|2-4|N:eu|1|Three lobes, like a small maple leaf|Tre lobi, simile a una piccola foglia d'acero|Grey-brown, thin|Grigio-bruna, sottile|Hanging clusters of glassy red berries|Grappoli pendenti di bacche rosse e lucenti|The leaf stalk has small cup-shaped glands|Il picciolo ha piccole ghiandole a coppa|acer campestre
viburnum lantana|Wayfaring tree|Lantana|1-4|N:eu|1|Oval, wrinkled, grey felt below|Ovale, rugosa, feltro grigio sotto|Grey-brown; young twigs felted|Grigio-bruna; rametti giovani feltrosi|Berries that turn from red to black|Bacche che passano dal rosso al nero|In winter its buds have no scales|In inverno le gemme sono senza squame|sorbus aria
staphylea pinnata|Bladdernut|Borsolo|2-5|N:eu|0|Made of 5–7 finely toothed leaflets|Composta da 5–7 foglioline finemente dentate|Grey-brown with pale stripes|Grigio-bruna con strisce chiare|Puffy green bladders with hard seeds|Vesciche verdi gonfie con semi duri|Its seeds used to be made into rosaries|Con i semi si facevano rosari|sambucus nigra
erica arborea|Tree heath|Erica arborea|1-4|S:me|0|Tiny dark green needles all around the twig|Minuscoli aghi verde scuro intorno al rametto|Red-brown, peels in thin strips|Bruno-rossa, si stacca in strisce sottili|Tiny dry capsules|Minuscole capsule secche|White flowers in spring, on sunny slopes in Ticino|Fiori bianchi in primavera, sui pendii soleggiati del Ticino|juniperus communis
ligustrum vulgare|Wild privet|Ligustro comune|1-4|N:eu|1|Narrow, smooth-edged, in pairs|Stretta, a bordo liscio, a coppie|Smooth and grey-brown|Liscia e grigio-bruna|Clusters of shiny black berries, poisonous|Grappoli di bacche nere lucide, velenose|Common in hedges|Comune nelle siepi|ligustrum lucidum
melia azedarach|Chinaberry|Albero dei rosari|6-12|P:in|2|Made of many toothed leaflets, twice divided|Composta da molte foglioline dentate, divisa due volte|Dark, furrowed|Scura, solcata|Yellow berries that stay on all winter, poisonous|Bacche gialle che restano tutto l'inverno, velenose|Lilac-scented violet flowers in May|Fiori viola che profumano di lillà in maggio|koelreuteria paniculata
citrus trifoliata|Trifoliate orange|Arancio trifogliato|2-5|P:ea|0|Made of three leaflets with a winged stalk|Composta da tre foglioline con picciolo alato|Green twigs with very long thorns|Rametti verdi con spine lunghissime|Small downy oranges, very bitter|Piccole arance pelose, molto amare|The hardiest citrus, bare in winter|È l'agrume più resistente al freddo, spoglio in inverno|
camellia japonica|Camellia|Camelia|2-7|P:ea|0|Evergreen, thick, very shiny, finely toothed|Sempreverde, spessa, lucidissima, finemente dentata|Smooth and grey-beige|Liscia e grigio-beige|Round woody capsules with large seeds|Capsule legnose tonde con grandi semi|Flowers from winter to spring around Lake Maggiore|Fiorisce dall'inverno alla primavera attorno al Verbano|osmanthus fragrans
chamaerops humilis|Dwarf fan palm|Palma nana|1-4|P:me|0|Stiff fans on thorny stalks|Ventagli rigidi su piccioli spinosi|Several short trunks wrapped in fibres|Più tronchi corti avvolti da fibre|Bunches of red-brown fruits|Grappoli di frutti bruno-rossi|Windmill palm has one trunk and no thorns|La palma di Fortune ha un solo tronco e niente spine|trachycarpus fortunei
phoenix canariensis|Canary Island date palm|Palma delle Canarie|8-15|P:ma|0|Huge arching feathers, spines at the base|Enormi foglie piumate ad arco, spine alla base|Thick trunk with diamond-shaped scars|Tronco grosso con cicatrici a rombo|Large bunches of orange fruits|Grandi grappoli di frutti arancioni|Windmill palm has fans instead of feathers|La palma di Fortune ha ventagli invece di piume|chamaerops humilis
buddleja davidii|Butterfly bush|Buddleia|1-4|I:ea|0|Long and narrow, white felt below|Lunga e stretta, feltro bianco sotto|Pale brown, peels in strips|Bruno chiaro, si stacca in strisce|Narrow brown capsules with countless seeds|Capsule brune e strette con innumerevoli semi|Long violet flower spikes, loved by butterflies|Lunghe spighe di fiori viola, amate dalle farfalle|salix caprea
# Added on 23 December 2026: rarer natives, park and garden trees, the Mediterranean and the rest of the world
abies balsamea|Balsam fir|Abete balsamico|12-20|P:ne|0|Short flat needles that smell strongly of balsam|Aghi corti e piatti dal forte profumo di balsamo|Smooth and grey with resin blisters|Liscia e grigia, con bolle di resina|Upright violet cones, 5–9 cm, that fall apart|Pigne violette erette, 5–9 cm, che si sfaldano|Rub a needle: the scent is the best clue|Strofina un ago: il profumo è l'indizio migliore|abies fraseri
abies fraseri|Fraser fir|Abete di Fraser|9-18|P:ne|0|Short dark needles, silvery white below|Aghi corti e scuri, bianco argento sotto|Grey-brown with resin blisters|Grigio-bruna, con bolle di resina|Upright cones with long bent bracts that stick out|Pigne erette con lunghe brattee piegate che sporgono|A favourite Christmas tree, narrow and dense|Un abete di Natale molto amato, stretto e fitto|abies balsamea
abies procera|Noble fir|Abete nobile|40-70|P:nw|0|Blue-green needles that curve upwards like a brush|Aghi verde-azzurro che curvano verso l'alto come una spazzola|Silvery grey, smooth, later cracked|Grigio argento, liscia, poi screpolata|Huge upright cones, 12–22 cm, covered with shaggy bracts|Enormi pigne erette, 12–22 cm, coperte di brattee arruffate|Often sold as cut branches for wreaths|I suoi rami si usano spesso per le corone dell'Avvento|abies concolor
abies pinsapo|Spanish fir|Abete di Spagna|20-25|P:me|0|Stiff short needles all around the twig, like a bottle brush|Aghi corti e rigidi tutt'intorno al rametto, come uno scovolino|Smooth and grey, rough with age|Liscia e grigia, ruvida con l'età|Upright pinkish-brown cones, 9–18 cm|Pigne erette bruno-rosate, 9–18 cm|No other fir has needles standing out so evenly on all sides|Nessun altro abete ha gli aghi così regolari su tutti i lati|abies cephalonica
abies cephalonica|Greek fir|Abete greco|20-35|P:me|0|Sharp shiny needles all around the twig|Aghi lucidi e pungenti tutt'intorno al rametto|Grey-brown, cracked in small plates|Grigio-bruna, screpolata in piccole placche|Upright resinous cones, 10–20 cm|Pigne erette e resinose, 10–20 cm|Firs rarely prick: this one does|Gli abeti di solito non pungono: questo sì|abies pinsapo
abies lasiocarpa|Subalpine fir|Abete subalpino|15-30|P:nw|0|Blue-grey needles with white lines on both sides|Aghi grigio-azzurri con linee bianche su entrambi i lati|Ash grey, smooth; corky and pale in the variety from Arizona|Grigio cenere, liscia; chiara e sugherosa nella varietà dell'Arizona|Dark violet upright cones, 6–12 cm|Pigne erette viola scuro, 6–12 cm|Very narrow, like a church spire|Molto stretto, come la guglia di una chiesa|abies concolor
abies veitchii|Veitch's fir|Abete di Veitch|15-25|P:ea|0|Soft needles, chalk white below, pointing forward|Aghi morbidi, bianco gesso sotto, rivolti in avanti|Smooth and grey with rings under the branches|Liscia e grigia, con anelli sotto i rami|Small violet-blue upright cones, 4–7 cm|Piccole pigne erette blu-violetto, 4–7 cm|The trunk is often fluted below the branches|Il tronco ha spesso solchi sotto i rami|abies koreana
abies homolepis|Nikko fir|Abete di Nikko|20-30|P:ea|0|Needles in a V shape, on pale twigs with deep grooves|Aghi disposti a V, su rametti chiari con solchi profondi|Pinkish grey and flaking|Grigio-rosata, a scagliette|Violet upright cones, 7–12 cm|Pigne erette violette, 7–12 cm|It copes with city air better than most firs|Sopporta l'aria di città meglio di molti abeti|abies nordmanniana
abies numidica|Algerian fir|Abete di Numidia|20-35|P:me|0|Short, broad, blunt needles, very dense|Aghi corti, larghi e smussati, molto fitti|Grey-violet, flaking with age|Grigio-violetta, a scaglie con l'età|Upright brownish cones, 10–20 cm|Pigne erette brunastre, 10–20 cm|In the wild it lives only on a few mountains in Algeria|In natura vive solo su pochi monti dell'Algeria|abies pinsapo
abies amabilis|Pacific silver fir|Abete amabile|25-45|P:nw|0|Shiny dark needles that press forward over the twig, silver below|Aghi scuri e lucidi che coprono il rametto in avanti, argentei sotto|Pale grey with resin blisters|Grigio chiaro, con bolle di resina|Deep violet upright cones, 8–15 cm|Pigne erette viola intenso, 8–15 cm|Crushed needles smell of tangerine|Gli aghi strofinati profumano di mandarino|abies grandis
abies magnifica|Red fir|Abete magnifico|40-60|P:nw|0|Four-sided blue-green needles that curve upwards|Aghi verde-azzurro a quattro lati, curvati verso l'alto|Red-brown and deeply furrowed when old|Bruno-rossa e a solchi profondi da vecchia|Very large upright cones, 14–21 cm|Pigne erette molto grandi, 14–21 cm|The needles roll between your fingers, unlike the flat ones of most firs|Gli aghi rotolano tra le dita, mentre quelli di molti abeti sono piatti|abies procera
abies cilicica|Cilician fir|Abete di Cilicia|20-35|P:wa|0|Long light-green needles in a loose V|Aghi lunghi verde chiaro, disposti a V larga|Ash grey, scaly when old|Grigio cenere, a scaglie da vecchia|Large upright cones, 15–25 cm|Grandi pigne erette, 15–25 cm|It grows in the mountains together with the Lebanon cedar|Cresce in montagna insieme al cedro del Libano|abies nordmanniana
picea orientalis|Caucasian spruce|Abete orientale|30-50|P:wa|0|Very short blunt shiny needles, under 1 cm|Aghi cortissimi, smussati e lucidi, sotto 1 cm|Brown-grey in small scales|Grigio-bruna, a piccole scaglie|Slim hanging cones, 5–9 cm, violet at first|Pigne sottili pendenti, 5–9 cm, prima violette|The shortest needles of all the spruces in parks|Gli aghi più corti tra le picee dei parchi|picea abies
picea sitchensis|Sitka spruce|Abete di Sitka|40-70|P:nw|0|Flat, stiff, very sharp needles, blue-white below|Aghi piatti, rigidi e molto pungenti, bianco-azzurri sotto|Grey, peeling in round thin plates|Grigia, si stacca in sottili placche tonde|Light cones with papery wavy scales, 5–10 cm|Pigne leggere con squame cartacee ondulate, 5–10 cm|You can't hold a twig without being pricked|Non puoi stringere un rametto senza pungerti|picea pungens
picea engelmannii|Engelmann spruce|Abete di Engelmann|25-40|P:nw|0|Soft blue-green needles that smell unpleasant when crushed|Aghi verde-azzurro flessibili, di odore sgradevole se strofinati|Thin, red-brown and scaly|Sottile, bruno-rossa, a scaglie|Cones with papery scales, 3–8 cm|Pigne con squame cartacee, 3–8 cm|Like a blue spruce whose needles hardly prick|Come un abete blu che quasi non punge|picea pungens
picea glauca|White spruce|Abete bianco del Canada|15-30|P:na|0|Blue-green needles with a strong smell|Aghi verde-azzurro dall'odore forte|Thin and grey-brown, in scales|Sottile, grigio-bruna, a scaglie|Small slim cones, 3–6 cm|Pigne piccole e sottili, 3–6 cm|The little cone-shaped spruces in pots are its dwarf form 'Conica'|Gli abetini a cono venduti in vaso sono la sua forma nana 'Conica'|picea abies
picea mariana|Black spruce|Abete nero|5-15|P:na|0|Short blunt blue-green needles|Aghi corti e smussati, verde-azzurro|Thin, dark and scaly|Sottile, scura, a scaglie|Round cones, 2–4 cm, that stay for years|Pigne rotonde, 2–4 cm, che restano per anni|Old cones gather in a thick club at the top|Le vecchie pigne formano una clava fitta in cima|picea glauca
picea breweriana|Brewer's weeping spruce|Abete piangente di Brewer|20-35|P:nw|0|Flattish dark needles on long hanging twigs|Aghi scuri e un po' piatti su lunghi rametti pendenti|Pinkish grey, in thin scales|Grigio-rosata, a scaglie sottili|Slim hanging cones, 8–14 cm|Pigne sottili pendenti, 8–14 cm|The twigs hang like curtains, up to 2 m long|I rametti pendono come tende, lunghi fino a 2 m|picea smithiana
picea smithiana|Morinda spruce|Abete dell'Himalaya|30-50|P:hi|0|The longest needles of the spruces, 3–5 cm|Gli aghi più lunghi tra le picee, 3–5 cm|Grey, in small round plates|Grigia, a piccole placche tonde|Shiny hanging cones, 10–18 cm|Pigne lucide pendenti, 10–18 cm|A weeping spruce with needles as long as a pine's|Una picea piangente con aghi lunghi quasi come un pino|picea breweriana
larix sibirica|Siberian larch|Larice siberiano|25-40|P:si|0|Soft tufts of needles up to 5 cm, yellow in autumn|Ciuffi di aghi morbidi fino a 5 cm, gialli in autunno|Red-brown and thick at the base|Bruno-rossa e spessa alla base|Cones with downy scales, 2–4 cm|Pigne con squame lanose, 2–4 cm|Its wood is popular for terraces and cladding|Il suo legno è usato per terrazze e rivestimenti|larix decidua
larix laricina|Tamarack|Larice americano|10-20|P:na|0|Short blue-green tufts, golden in autumn|Ciuffetti corti verde-azzurro, dorati in autunno|Thin, pinkish, in small scales|Sottile, rosata, a piccole scaglie|Tiny round cones, 1–2 cm|Pigne minuscole e tonde, 1–2 cm|The smallest cones of all larches|Le pigne più piccole tra tutti i larici|larix decidua
larix occidentalis|Western larch|Larice occidentale|30-60|P:nw|0|Tufts of light-green needles, yellow in autumn|Ciuffi di aghi verde chiaro, gialli in autunno|Orange-brown in thick plates|Bruno-aranciata, a placche spesse|Cones with thin bracts that stick out, 2–4 cm|Pigne con brattee sottili che sporgono, 2–4 cm|The tallest of the larches|Il più alto dei larici|larix decidua
pseudolarix amabilis|Golden larch|Larice dorato|15-30|P:ea|0|Long soft needles in flat stars, pure gold in autumn|Aghi lunghi e morbidi a stella piatta, color oro in autunno|Grey-brown, cracked in small squares|Grigio-bruna, screpolata in piccoli quadrati|Cones like little artichokes that fall apart|Pigne come piccoli carciofi, che si sfaldano|It isn't a true larch: larch cones stay whole for years|Non è un vero larice: le pigne dei larici restano intere per anni|larix kaempferi
pinus uncinata|Upright mountain pine|Pino uncinato|10-20|N:eu|0|Dark needles in pairs, 3–7 cm|Aghi scuri a coppie, 3–7 cm|Dark grey, in small plates|Grigio scuro, a piccole placche|Lopsided cones with hooked scales|Pigne asimmetriche con squame a uncino|Like a mountain pine, but a real tree with one trunk|Come il pino mugo, ma un vero albero con un solo tronco|pinus mugo
pinus pinaster|Maritime pine|Pino marittimo|20-35|M:me|0|Thick stiff needles in pairs, 12–25 cm|Aghi grossi e rigidi a coppie, 12–25 cm|Red-brown in deep plates|Bruno-rossa, a placche profonde|Big shiny cones, 9–18 cm, in clusters|Grosse pigne lucide, 9–18 cm, a gruppi|The longest and thickest needles among the pines by the Mediterranean|Gli aghi più lunghi e grossi tra i pini del Mediterraneo|pinus halepensis
pinus heldreichii|Bosnian pine|Pino loricato|15-25|P:me|0|Stiff dark needles in pairs, pressed forward along the twig|Aghi rigidi e scuri a coppie, rivolti in avanti lungo il rametto|Pale grey plates, like armour|Placche grigio chiaro, come una corazza|Cones that are deep blue when young|Pigne blu intenso da giovani|Famous on Mount Pollino, where some are over 1000 years old|Famoso sul Pollino, dove alcuni superano i 1000 anni|pinus nigra
pinus ponderosa|Ponderosa pine|Pino giallo|30-60|P:nw|0|Needles in threes, 12–25 cm, in tufts at the tips|Aghi a tre a tre, 12–25 cm, a ciuffi in cima ai rametti|Orange plates like a jigsaw that smell of vanilla|Placche arancioni come un puzzle, che sanno di vaniglia|Prickly cones, 7–15 cm|Pigne spinose, 7–15 cm|Put your nose to the bark on a warm day|Annusa la corteccia in una giornata calda|pinus jeffreyi
pinus jeffreyi|Jeffrey pine|Pino di Jeffrey|25-45|P:nw|0|Grey-green needles in threes, 12–22 cm|Aghi grigio-verdi a tre a tre, 12–22 cm|Red-brown plates that smell of vanilla or pineapple|Placche bruno-rosse che sanno di vaniglia o ananas|Large cones, 12–25 cm, whose thorns turn inwards|Pigne grandi, 12–25 cm, con spine rivolte all'interno|Hold a cone: this one doesn't prick, ponderosa does|Prendi una pigna in mano: questa non punge, quella del pino giallo sì|pinus ponderosa
pinus coulteri|Coulter pine|Pino di Coulter|15-25|P:nw|0|Very long stiff needles in threes, 15–30 cm|Aghi rigidi lunghissimi, a tre a tre, 15–30 cm|Dark and furrowed|Scura e solcata|The heaviest cones of all pines, 20–35 cm and up to 4 kg, with claws|Le pigne più pesanti tra tutti i pini, 20–35 cm e fino a 4 kg, con uncini|Don't sit under it when the cones fall|Non sederti sotto quando cadono le pigne|pinus sabiniana
pinus sabiniana|Gray pine|Pino di Sabine|12-20|P:nw|0|Sparse drooping grey-green needles in threes, 20–30 cm|Aghi radi, grigio-verdi e pendenti, a tre a tre, 20–30 cm|Dark grey-brown with orange cracks|Grigio-bruna scura, con fessure arancioni|Heavy cones, 15–25 cm, with hooked scales|Pigne pesanti, 15–25 cm, con squame a uncino|The crown is so thin that it gives hardly any shade|La chioma è così rada che quasi non fa ombra|pinus coulteri
pinus contorta|Lodgepole pine|Pino contorto|10-30|P:nw|0|Short twisted needles in pairs, 3–7 cm|Aghi corti e ritorti a coppie, 3–7 cm|Thin and scaly|Sottile, a scaglie|Small lopsided cones that stay closed for years|Piccole pigne asimmetriche che restano chiuse per anni|Many cones open only after a forest fire|Molte pigne si aprono solo dopo un incendio|pinus banksiana
pinus banksiana|Jack pine|Pino di Banks|10-20|P:na|0|Very short needles in pairs that spread apart, 2–4 cm|Aghi cortissimi a coppie divaricate, 2–4 cm|Dark, thin and scaly|Scura, sottile, a scaglie|Curved cones, 3–5 cm, that point to the tip of the branch|Pigne ricurve, 3–5 cm, rivolte verso la punta del ramo|The shortest needles among the common two-needled pines|Gli aghi più corti tra i comuni pini a due aghi|pinus contorta
pinus radiata|Monterey pine|Pino di Monterey|20-40|M:nw|0|Soft bright-green needles in threes, 10–15 cm|Aghi morbidi verde vivo a tre a tre, 10–15 cm|Dark brown and deeply furrowed|Bruno scuro, a solchi profondi|Large lopsided cones that stay on the branch for years|Grandi pigne asimmetriche che restano per anni sul ramo|Rare in its home, but one of the most planted timber trees in the world|Raro in patria, ma tra gli alberi da legno più piantati al mondo|pinus pinaster
pinus brutia|Turkish pine|Pino turco|15-30|M:me|0|Needles in pairs, 10–16 cm, darker than the Aleppo pine|Aghi a coppie, 10–16 cm, più scuri di quelli del pino d'Aleppo|Orange-red above, thick and cracked below|Rosso-aranciata in alto, spessa e fessurata in basso|Cones that sit straight on the branch, without bending back|Pigne dritte sul ramo, non piegate all'indietro|The common pine along the Turkish coast, Cyprus and Crete|Il pino comune della costa turca, di Cipro e di Creta|pinus halepensis
pinus canariensis|Canary Island pine|Pino delle Canarie|25-45|M:ma|0|Fine hanging needles in threes, 15–30 cm|Aghi sottili e pendenti a tre a tre, 15–30 cm|Thick, red-brown, in layers|Spessa, bruno-rossa, a strati|Shiny cones, 10–20 cm|Pigne lucide, 10–20 cm|It sprouts again from the trunk after a fire, which pines hardly ever do|Dopo un incendio ricaccia dal tronco, cosa rarissima tra i pini|pinus brutia
pinus peuce|Macedonian pine|Pino di Macedonia|20-35|P:eu|0|Grey-green needles in fives, 6–10 cm, on smooth green twigs|Aghi grigio-verdi a cinque a cinque, 6–10 cm, su rametti verdi e lisci|Grey, in small plates|Grigia, a piccole placche|Slim resinous cones, 9–16 cm|Pigne sottili e resinose, 9–16 cm|Like a dense, narrow white pine|Come un pino strobo fitto e stretto|pinus strobus
pinus parviflora|Japanese white pine|Pino bianco del Giappone|6-20|P:ea|0|Short twisted blue-white needles in fives|Aghi corti e ritorti bianco-azzurri, a cinque a cinque|Smooth and grey, scaly when old|Liscia e grigia, a scaglie da vecchia|Many small upright cones that stay for years|Molte piccole pigne erette che restano per anni|A favourite for Japanese gardens and bonsai|Molto usato nei giardini giapponesi e per i bonsai|pinus cembra
pinus densiflora|Japanese red pine|Pino rosso del Giappone|15-30|P:ea|0|Soft bright-green needles in pairs, 8–12 cm|Aghi morbidi verde vivo a coppie, 8–12 cm|Orange-red, flaking|Rosso-aranciata, a scaglie|Small cones, 3–5 cm|Piccole pigne di 3–5 cm|In gardens you mostly see the umbrella-shaped form 'Umbraculifera'|Nei giardini si vede soprattutto la forma a ombrello 'Umbraculifera'|pinus sylvestris
pinus thunbergii|Japanese black pine|Pino nero del Giappone|10-30|P:ea|0|Stiff dark needles in pairs, 7–12 cm, with white buds|Aghi rigidi e scuri a coppie, 7–12 cm, con gemme bianche|Blackish, in plates|Nerastra, a placche|Cones of 4–7 cm|Pigne di 4–7 cm|Look for the silky white buds in winter|In inverno cerca le gemme bianche e setose|pinus nigra
pinus koraiensis|Korean pine|Pino di Corea|20-35|P:ea|0|Rough blue-green needles in fives, 7–12 cm|Aghi ruvidi verde-azzurro a cinque a cinque, 7–12 cm|Grey-brown, flaking|Grigio-bruna, a scaglie|Large cones, 8–17 cm, with edible seeds|Grandi pigne, 8–17 cm, con semi commestibili|Many pine nuts sold in shops come from this tree|Molti pinoli in commercio vengono da questo albero|pinus cembra
pinus armandii|Chinese white pine|Pino di Armand|15-30|P:ea|0|Thin hanging needles in fives, 8–15 cm, often bent at the base|Aghi sottili e pendenti a cinque a cinque, 8–15 cm, spesso piegati alla base|Grey, in small plates|Grigia, a piccole placche|Thick cones, 8–18 cm, with large seeds|Pigne grosse, 8–18 cm, con semi grandi|Its seeds sometimes leave a bitter taste in the mouth for days|I suoi semi a volte lasciano in bocca un gusto amaro per giorni|pinus wallichiana
pinus bungeana|Lacebark pine|Pino di Bunge|10-25|P:ea|0|Stiff needles in threes, 5–10 cm|Aghi rigidi a tre a tre, 5–10 cm|Peels in patches of green, white and violet, like a plane tree|Si stacca a chiazze verdi, bianche e viola, come un platano|Small cones, 5–7 cm|Piccole pigne di 5–7 cm|The only pine with a trunk like camouflage|L'unico pino con il tronco mimetico|platanus hispanica
pinus resinosa|Red pine|Pino rosso americano|20-35|P:ne|0|Long needles in pairs, 10–17 cm, that snap when bent|Aghi lunghi a coppie, 10–17 cm, che si spezzano se piegati|Orange-red, in thin plates|Rosso-aranciata, a placche sottili|Egg-shaped cones, 4–6 cm|Pigne ovali, 4–6 cm|Bend a needle: black pine needles bend, these break|Piega un ago: quelli del pino nero si piegano, questi si spezzano|pinus nigra
pinus rigida|Pitch pine|Pino rigido|10-25|P:ne|0|Twisted stiff needles in threes, 7–12 cm|Aghi rigidi e ritorti a tre a tre, 7–12 cm|Thick and dark, with tufts of needles on the trunk|Spessa e scura, con ciuffi di aghi sul tronco|Prickly cones, 4–8 cm|Pigne spinose, 4–8 cm|Tufts of needles growing straight from the trunk|Ciuffi di aghi che spuntano direttamente dal tronco|pinus ponderosa
pinus taeda|Loblolly pine|Pino da incenso|25-40|W:ne|0|Needles in threes, 12–22 cm|Aghi a tre a tre, 12–22 cm|Red-brown, in big plates|Bruno-rossa, a grandi placche|Prickly cones, 7–13 cm|Pigne spinose, 7–13 cm|The most planted timber pine in the south of the USA|Il pino da legno più piantato nel sud degli USA|pinus ponderosa
pinus lambertiana|Sugar pine|Pino da zucchero|40-65|W:nw|0|Needles in fives, 5–10 cm|Aghi a cinque a cinque, 5–10 cm|Red-brown, in long plates|Bruno-rossa, a placche lunghe|The longest cones of all trees, 25–50 cm|Le pigne più lunghe del mondo, 25–50 cm|The tallest of all pines|Il più alto di tutti i pini|pinus strobus
pinus longaeva|Bristlecone pine|Pino dai coni setolosi|5-15|W:nw|0|Short curved needles in fives, dense like a fox tail|Aghi corti e curvi a cinque a cinque, fitti come una coda di volpe|Red-brown; old trunks are mostly bare twisted wood|Bruno-rossa; i vecchi tronchi sono quasi solo legno nudo e contorto|Cones with a thin bristle on each scale|Pigne con una setola sottile su ogni squama|One in California is over 4800 years old|Uno in California ha più di 4800 anni|pinus flexilis
pinus flexilis|Limber pine|Pino flessibile|10-20|P:nw|0|Needles in fives, 4–9 cm, at the ends of the twigs|Aghi a cinque a cinque, 4–9 cm, in punta ai rametti|Pale grey, dark and cracked with age|Grigio chiaro, scura e fessurata con l'età|Thick cones, 7–15 cm|Pigne grosse, 7–15 cm|The twigs are so flexible that you can tie a knot in them|I rametti sono così flessibili che si possono annodare|pinus cembra
pinus patula|Patula pine|Pino messicano|15-30|W:mx|0|Thin needles in threes, 15–25 cm, hanging like hair|Aghi sottili a tre a tre, 15–25 cm, che pendono come capelli|Reddish and papery above|Rossastra e cartacea in alto|Lopsided cones in clusters|Pigne asimmetriche a gruppi|It looks combed downwards|Sembra pettinato verso il basso|pinus wallichiana
tsuga heterophylla|Western hemlock|Tsuga occidentale|40-60|P:nw|0|Small flat needles of very different lengths, white below|Piccoli aghi piatti di lunghezze molto diverse, bianchi sotto|Thin, brown and furrowed|Sottile, bruna e solcata|Tiny hanging cones, 2–3 cm|Pigne minuscole pendenti, 2–3 cm|The top shoot hangs over like a fishing rod|La cima pende come una canna da pesca|tsuga canadensis
tsuga mertensiana|Mountain hemlock|Tsuga di Mertens|15-35|P:nw|0|Blue-grey needles all around the twig, like stars|Aghi grigio-azzurri tutt'intorno al rametto, a stella|Dark red-brown, furrowed|Bruno-rossa scura, solcata|Cones of 3–8 cm, larger than other hemlocks|Pigne di 3–8 cm, più grandi delle altre tsughe|From afar it looks like a small blue cedar|Da lontano sembra un piccolo cedro azzurro|tsuga heterophylla
cupressus macrocarpa|Monterey cypress|Cipresso di Monterey|20-35|M:nw|0|Scale leaves on thick round twigs, smelling of lemon|Foglie a squama su rametti rotondi e spessi, profumo di limone|Grey-brown with ridges|Grigio-bruna, con creste|Shiny round cones, 2–4 cm|Coni tondi e lucidi, 2–4 cm|The yellow-green potted cypress that smells of lemon is its form 'Goldcrest'|Il cipressino giallo-verde in vaso che sa di limone è la sua forma 'Goldcrest'|cupressus sempervirens
cupressus nootkatensis|Nootka cypress|Cipresso di Nootka|20-35|P:nw|0|Drooping scale leaves, rough if you stroke them backwards|Foglie a squama pendenti, ruvide se accarezzate al contrario|Grey-brown, in strips|Grigio-bruna, a strisce|Round cones with a hook on each scale, 1 cm|Coni tondi con un uncino su ogni squama, 1 cm|The branches hang like wet washing|I rami pendono come panni bagnati|chamaecyparis lawsoniana
chamaecyparis obtusa|Hinoki cypress|Cipresso hinoki|10-35|P:ea|1|Blunt scale leaves in shell-shaped fans, white X marks below|Foglie a squama smussate, in ventagli a conchiglia, con X bianche sotto|Red-brown, peeling in long strips|Bruno-rossa, si stacca in lunghe strisce|Round brown cones, 1 cm|Coni tondi e bruni, 1 cm|Its fragrant wood is used for Japanese temples and baths|Con il suo legno profumato si fanno templi e vasche giapponesi|chamaecyparis pisifera
chamaecyparis pisifera|Sawara cypress|Cipresso sawara|10-35|P:ea|1|Pointed scale leaves; garden forms are feathery or thread-like|Foglie a squama appuntite; nei giardini ci sono forme piumose o filiformi|Red-brown, in thin strips|Bruno-rossa, a strisce sottili|Pea-sized cones|Coni grandi come un pisello|The cones are the size of a pea, as its Latin name says|I coni sono grandi come un pisello, come dice il nome latino|chamaecyparis obtusa
thujopsis dolabrata|Hiba|Tuiopside|10-30|P:ea|1|Broad thick scale leaves with bright white patches below|Foglie a squama larghe e spesse, con macchie bianche sotto|Red-brown, in fine strips|Bruno-rossa, a strisce sottili|Small round cones, 1–2 cm|Piccoli coni tondi, 1–2 cm|Turn a twig over: it looks like lizard skin painted white|Gira un rametto: sembra pelle di lucertola dipinta di bianco|thuja plicata
juniperus virginiana|Eastern red cedar|Ginepro della Virginia|10-20|P:ne|1|Mostly scale leaves, some sharp needles on young twigs|Quasi solo foglie a squama, qualche ago pungente sui rametti giovani|Red-brown, peeling in strips|Bruno-rossa, si stacca a strisce|Blue berry-like cones, 4–6 mm|Coni blu simili a bacche, 4–6 mm|Its scented wood was used for pencils|Con il suo legno profumato si facevano le matite|juniperus chinensis
juniperus chinensis|Chinese juniper|Ginepro cinese|5-20|P:ea|1|Scale leaves and prickly needles on the same plant|Foglie a squama e aghi pungenti sulla stessa pianta|Brown, in thin strips|Bruna, a strisce sottili|Whitish-blue berry-like cones, 6–9 mm|Coni bianco-azzurri simili a bacche, 6–9 mm|Very common in gardens, hedges and as a bonsai|Molto comune nei giardini, nelle siepi e come bonsai|juniperus virginiana
juniperus oxycedrus|Prickly juniper|Ginepro rosso|3-10|M:me|0|Sharp needles with two white lines above|Aghi pungenti con due linee bianche sopra|Grey-brown, in fibres|Grigio-bruna, fibrosa|Red-brown berry-like cones, about 1 cm|Coni bruno-rossi simili a bacche, circa 1 cm|Common juniper has only one white line and blue-black cones|Il ginepro comune ha una sola linea bianca e coni blu-nero|juniperus communis
juniperus phoenicea|Phoenician juniper|Ginepro fenicio|2-8|M:me|1|Tiny scale leaves on thin round twigs|Minuscole foglie a squama su rametti tondi e sottili|Red-brown, in strips|Bruno-rossa, a strisce|Shiny dark red berry-like cones, 8–12 mm|Coni rosso scuro lucidi simili a bacche, 8–12 mm|It grows on rocks and dunes by the sea|Cresce su rocce e dune vicino al mare|cupressus sempervirens
juniperus thurifera|Spanish juniper|Ginepro turifero|5-15|M:me|1|Grey-green scale leaves with a strong scent|Foglie a squama grigio-verdi, molto profumate|Grey-brown, in strips|Grigio-bruna, a strisce|Dark blue berry-like cones, 7–10 mm|Coni blu scuro simili a bacche, 7–10 mm|A few very old ones grow in the dry valleys of the French Alps|Alcuni molto vecchi crescono nelle valli aride delle Alpi francesi|juniperus phoenicea
taxodium mucronatum|Montezuma cypress|Cipresso di Montezuma|20-40|W:mx|0|Soft feathery leaves that stay on almost all winter|Foglie morbide e piumose, che restano quasi tutto l'inverno|Red-brown, in fibres|Bruno-rossa, fibrosa|Round grey-green cones, 2–3 cm|Coni tondi grigio-verdi, 2–3 cm|The tree of Tule in Mexico has one of the thickest trunks in the world|L'albero di Tule, in Messico, ha uno dei tronchi più grossi del mondo|taxodium distichum
taxus cuspidata|Japanese yew|Tasso giapponese|3-15|P:ea|2|Dark needles in a V, yellowish below|Aghi scuri disposti a V, giallastri sotto|Red-brown, peeling|Bruno-rossa, si sfalda|Seeds in a soft red cup|Semi in una coppa rossa e morbida|Very poisonous, seeds included, like the common yew|Molto velenoso, semi compresi, come il tasso comune|taxus baccata
cephalotaxus harringtonii|Plum yew|Cefalotasso|3-8|P:ea|1|Long soft yew-like needles, 3–5 cm, with two pale bands below|Aghi morbidi e lunghi simili al tasso, 3–5 cm, con due bande chiare sotto|Grey-brown, in strips|Grigio-bruna, a strisce|Brown-green seeds like small plums, 2–3 cm|Semi verde-bruni come piccole prugne, 2–3 cm|Needles twice as long as a yew's|Aghi lunghi il doppio di quelli del tasso|taxus baccata
torreya nucifera|Japanese nutmeg yew|Torreya del Giappone|10-25|P:ea|0|Stiff needles with a very sharp tip, strong smell|Aghi rigidi dalla punta molto pungente, odore forte|Red-brown, smooth, in strips|Bruno-rossa, liscia, a strisce|Green seeds like small plums|Semi verdi come piccole prugne|It looks like a yew that pricks|Sembra un tasso che punge|cephalotaxus harringtonii
podocarpus macrophyllus|Buddhist pine|Podocarpo|5-15|M:ea|1|Long narrow leathery leaves, 6–12 cm, in dense spirals|Foglie lunghe, strette e coriacee, 6–12 cm, a spirale fitta|Grey-brown, in thin strips|Grigio-bruna, a strisce sottili|A green seed on a fleshy red-violet foot|Un seme verde su un piede carnoso rosso-viola|A conifer without needles: the leaves are flat straps|Una conifera senza aghi: le foglie sono nastri piatti|cephalotaxus harringtonii
araucaria heterophylla|Norfolk Island pine|Pino di Norfolk|30-60|M:pa|0|Soft curved needles on flat fan-shaped branches|Aghi morbidi e curvi su rami piatti a ventaglio|Grey-brown, peeling in thin flakes|Grigio-bruna, si stacca a scagliette|Round cones as large as a grapefruit|Coni tondi grandi come un pompelmo|Perfectly regular tiers, on seafronts and as a houseplant|Piani di rami perfettamente regolari, sui lungomari e come pianta da interni|araucaria araucana
araucaria bidwillii|Bunya pine|Pino bunya|25-45|M:au|0|Flat, stiff, sharp leaves in two rows|Foglie piatte, rigide e pungenti in due file|Dark, thick and rough|Scura, spessa e ruvida|Huge cones up to 10 kg, with edible seeds|Coni enormi fino a 10 kg, con semi commestibili|Keep away when the cones fall: they weigh as much as a bowling ball|Stai lontano quando cadono i coni: pesano come una palla da bowling|araucaria araucana
araucaria angustifolia|Paraná pine|Pino del Paraná|25-40|W:sa|0|Stiff triangular pointed leaves|Foglie rigide, triangolari e appuntite|Thick, rough, with horizontal rings|Spessa e ruvida, con anelli orizzontali|Round cones as big as a head, with edible seeds|Coni tondi grandi come una testa, con semi commestibili|Old trees look like a candlestick|Da vecchio sembra un candelabro|araucaria araucana
agathis australis|Kauri|Kauri|30-50|W:au|0|Thick oblong leaves without needles, 3–8 cm|Foglie spesse e allungate, non aghi, 3–8 cm|Grey, smooth, in thick flakes|Grigia, liscia, a scaglie spesse|Round cones, 5–8 cm|Coni tondi, 5–8 cm|A giant of New Zealand with a trunk like a column|Un gigante della Nuova Zelanda con il tronco come una colonna|podocarpus macrophyllus
wollemia nobilis|Wollemi pine|Pino di Wollemi|20-40|P:au|0|Fern-like twigs with flat leaves in two to four rows|Rametti simili a felci, con foglie piatte in due o quattro file|Brown and bubbly, like chocolate puffs|Bruna e a bolle, come cereali al cioccolato|Round spiny cones at the tips|Coni tondi e spinosi in punta ai rami|Known only from fossils until it was found in a canyon in 1994|Noto solo da fossili finché fu trovato in un canyon nel 1994|araucaria araucana
fitzroya cupressoides|Alerce|Alerce|20-50|W:sa|0|Small blunt leaves in threes, with white dots|Piccole foglie smussate a tre a tre, con punti bianchi|Red-brown, thick, in fibres|Bruno-rossa, spessa, fibrosa|Tiny round cones, under 1 cm|Coni tondi minuscoli, sotto 1 cm|In Chile some are over 3600 years old|In Cile alcuni superano i 3600 anni|cupressus nootkatensis
tetraclinis articulata|Sandarac|Tuia di Barberia|6-15|M:me|0|Tiny scale leaves on jointed twigs|Minuscole foglie a squama su rametti articolati|Grey-brown, furrowed|Grigio-bruna, solcata|Cones with only four woody scales|Coni con solo quattro squame legnose|In Europe it grows wild only in Malta and near Cartagena in Spain|In Europa cresce spontaneo solo a Malta e vicino a Cartagena, in Spagna|platycladus orientalis
cedrus brevifolia|Cyprus cedar|Cedro di Cipro|15-25|P:me|0|Tufts of very short needles, under 1.5 cm|Ciuffi di aghi cortissimi, sotto 1,5 cm|Dark grey, cracked|Grigio scuro, screpolata|Upright barrel-shaped cones, 5–10 cm|Coni eretti a botticella, 5–10 cm|The shortest needles of the four cedars|Gli aghi più corti dei quattro cedri|cedrus libani
acer cappadocicum|Cappadocian maple|Acero di Cappadocia|15-25|P:wa|0|Five to seven lobes with smooth edges and thread-like tips|Cinque-sette lobi dal bordo liscio e punte filiformi|Grey, smooth, lightly furrowed|Grigia, liscia, poco solcata|Winged seeds in a wide angle|Semi alati ad angolo largo|A broken leaf stalk gives milky sap, like the Norway maple|Il picciolo spezzato dà un latte bianco, come nell'acero riccio|acer platanoides
acer japonicum|Fullmoon maple|Acero giapponese a foglie di vite|5-10|P:ea|0|Round leaves with 7–11 toothed lobes, red in autumn|Foglie tonde con 7–11 lobi dentati, rosse in autunno|Smooth and grey|Liscia e grigia|Winged seeds almost in a straight line|Semi alati quasi in linea retta|Red flowers hang below the young leaves in spring|In primavera fiori rossi pendono sotto le foglie giovani|acer palmatum
acer shirasawanum|Shirasawa maple|Acero di Shirasawa|4-12|P:ea|0|Round leaves with 9–11 lobes; golden yellow in 'Aureum'|Foglie tonde con 9–11 lobi; giallo oro in 'Aureum'|Smooth, grey-green|Liscia, grigio-verde|Winged seeds that stand up above the leaves|Semi alati che stanno dritti sopra le foglie|The seeds point upwards: in similar maples they hang|I semi puntano verso l'alto: negli aceri simili pendono|acer japonicum
acer davidii|Père David's maple|Acero di David|8-15|P:ea|0|Oval leaves with teeth and hardly any lobes|Foglie ovali e dentate, quasi senza lobi|Green with white stripes, like a snake|Verde con strisce bianche, come un serpente|Long chains of winged seeds|Lunghe catene di semi alati|A snakebark maple whose leaves hardly look like maple|Un acero dalla corteccia a serpente con foglie poco da acero|acer capillipes
acer capillipes|Red snakebark maple|Acero dai piccioli rossi|8-12|P:ea|0|Three lobes, the middle one long, on red stalks|Tre lobi, quello centrale lungo, su piccioli rossi|Green with white stripes|Verde con strisce bianche|Many small winged seeds in hanging chains|Molti piccoli semi alati in catene pendenti|Red leaf stalks and striped bark together|Piccioli rossi e corteccia a strisce insieme|acer davidii
acer rufinerve|Grey-budded snakebark maple|Acero a nervature rosse|8-15|P:ea|0|Three broad lobes with rusty hairs along the veins below|Tre lobi larghi con peli color ruggine lungo le nervature sotto|Green-grey with pale stripes|Grigio-verde con strisce chiare|Winged seeds in upright then hanging clusters|Semi alati in grappoli prima eretti, poi pendenti|The young twigs have a blue-white bloom|I rametti giovani hanno una patina bianco-azzurra|acer capillipes
acer pensylvanicum|Striped maple|Acero striato|5-12|P:ne|0|Large leaves with three forward-pointing lobes, yellow in autumn|Foglie grandi con tre lobi rivolti in avanti, gialle in autunno|Green with bright white stripes|Verde con strisce bianche evidenti|Long hanging chains of winged seeds|Lunghe catene pendenti di semi alati|The only snakebark maple from America|L'unico acero dalla corteccia a serpente che viene dall'America|acer rufinerve
acer buergerianum|Trident maple|Acero tridente|6-15|P:ea|0|Small leaves with three short lobes pointing forward|Foglie piccole con tre lobi corti rivolti in avanti|Flakes off in orange-brown plates|Si stacca a placche bruno-aranciate|Small winged seeds, almost parallel|Piccoli semi alati, quasi paralleli|A classic for bonsai|Un classico per i bonsai|acer monspessulanum
acer ginnala|Amur maple|Acero di Ginnala|4-8|P:ea|0|Three lobes, the middle one much longer, bright red in autumn|Tre lobi, quello centrale molto più lungo, rosso vivo in autunno|Smooth, grey-brown|Liscia, grigio-bruna|Reddish winged seeds, nearly parallel|Semi alati rossastri, quasi paralleli|One of the first trees to turn red|Tra i primi alberi a diventare rossi|acer tataricum
acer macrophyllum|Bigleaf maple|Acero dalle foglie grandi|15-30|P:nw|0|The largest maple leaves, up to 30 cm wide, with deep lobes|Le foglie d'acero più grandi, fino a 30 cm, a lobi profondi|Grey-brown, furrowed|Grigio-bruna, solcata|Winged seeds with stiff golden hairs|Semi alati con peli rigidi dorati|Compare the leaf with your head: they're about the same size|Confronta la foglia con la tua testa: sono grandi circa uguali|acer platanoides
acer circinatum|Vine maple|Acero circinato|4-8|P:nw|0|Round leaves with 7–9 short lobes, orange in autumn|Foglie tonde con 7–9 lobi corti, arancioni in autunno|Smooth, greenish|Liscia, verdastra|Red winged seeds in a straight line|Semi alati rossi in linea retta|Like a Japanese maple, but from the woods of Oregon|Come un acero giapponese, ma viene dai boschi dell'Oregon|acer japonicum
acer sempervirens|Cretan maple|Acero di Creta|2-8|M:me|0|Tiny leathery leaves, with three lobes or none, often evergreen|Foglie minuscole e coriacee, con tre lobi o nessuno, spesso sempreverdi|Dark grey, furrowed|Grigio scuro, solcata|Small reddish winged seeds|Piccoli semi alati rossastri|The only evergreen maple in Europe|L'unico acero sempreverde d'Europa|acer monspessulanum
acer freemanii|Freeman's maple|Acero di Freeman|12-20|P:ga|0|Deep five-lobed leaves, silvery below, fiery red in autumn|Foglie a cinque lobi profondi, argentee sotto, rosso fuoco in autunno|Smooth and grey, furrowed with age|Liscia e grigia, solcata con l'età|Few winged seeds, early in the season|Pochi semi alati, presto nella stagione|A cross between red and silver maple, now common along streets|Un incrocio tra acero rosso e argenteo, oggi comune nei viali|acer rubrum
acer triflorum|Three-flowered maple|Acero dai tre fiori|6-12|P:ea|0|Three separate leaflets, orange in autumn|Tre foglioline separate, arancioni in autunno|Pale brown, peeling in curls lengthwise|Bruno chiaro, si arriccia in senso verticale|Hairy winged seeds in groups of three|Semi alati pelosi a gruppi di tre|Paperbark maple has red-brown bark peeling sideways|L'acero griseo ha corteccia bruno-rossa che si stacca in orizzontale|acer griseum
acer carpinifolium|Hornbeam maple|Acero a foglie di carpino|6-10|P:ea|0|Long toothed leaves without lobes, like a hornbeam|Foglie lunghe e dentate senza lobi, come il carpino|Smooth and grey|Liscia e grigia|Winged seeds: the proof that it's a maple|Semi alati: la prova che è un acero|The leaves sit in pairs; on a hornbeam they alternate|Le foglie sono a coppie; nel carpino sono alterne|carpinus betulus
acer truncatum|Shantung maple|Acero di Shantung|8-12|P:ea|0|Five to seven pointed lobes, with a leaf base cut straight|Cinque-sette lobi appuntiti, con la base della foglia tagliata dritta|Grey-brown, cracked|Grigio-bruna, screpolata|Winged seeds with short wide wings|Semi con ali corte e larghe|A small street tree that stands dry summers|Un piccolo albero da viale che sopporta le estati secche|acer cappadocicum
betula ermanii|Erman's birch|Betulla di Erman|10-20|P:ea|0|Broad leaves with 7–11 pairs of deep veins|Foglie larghe con 7–11 paia di nervature marcate|Creamy white to pinkish, peeling in sheets|Bianco crema o rosata, si stacca a fogli|Upright egg-shaped catkins|Amenti ovali, eretti|The trunk stays pale down to the ground|Il tronco resta chiaro fino a terra|betula utilis
betula papyrifera|Paper birch|Betulla da carta|15-25|P:na|0|Oval leaves, 5–10 cm, coarsely toothed|Foglie ovali, 5–10 cm, a denti grossi|White and papery, peeling in wide strips|Bianca come carta, si stacca in larghe strisce|Hanging catkins, 3–5 cm|Amenti pendenti, 3–5 cm|Native Americans made canoes from its bark|Con la sua corteccia i nativi americani facevano canoe|betula pendula
betula lenta|Sweet birch|Betulla lenta|15-20|P:ne|0|Oval pointed leaves with fine teeth, golden in autumn|Foglie ovali e appuntite, a denti fini, dorate in autunno|Dark and smooth like a cherry's, not white|Scura e liscia come quella del ciliegio, non bianca|Upright stubby catkins|Amenti tozzi ed eretti|Scratch a twig: it smells of wintergreen, like sports ointment|Gratta un rametto: sa di balsamo per i muscoli|betula alleghaniensis
betula alleghaniensis|Yellow birch|Betulla gialla|18-25|P:ne|0|Oval pointed leaves, 6–12 cm|Foglie ovali e appuntite, 6–12 cm|Shiny golden bronze, in thin curls|Bronzo dorato lucido, a riccioli sottili|Upright catkins, 2–3 cm|Amenti eretti, 2–3 cm|A birch with a golden trunk|Una betulla dal tronco dorato|betula lenta
betula albosinensis|Chinese red birch|Betulla rossa cinese|15-25|P:ea|0|Oval pointed leaves, 4–9 cm|Foglie ovali e appuntite, 4–9 cm|Orange-red to copper, peeling in thin sheets|Rosso-aranciata o ramata, si stacca a fogli sottili|Hanging catkins|Amenti pendenti|The new bark has a white bloom, like a dusted apricot|La corteccia nuova ha una patina bianca, come un'albicocca infarinata|betula utilis
betula nana|Dwarf birch|Betulla nana|1|N:eu|0|Tiny round leaves, about 1 cm, with blunt teeth|Foglie minuscole e tonde, circa 1 cm, a denti smussati|Dark, thin and smooth|Scura, sottile e liscia|Upright catkins, about 1 cm|Amenti eretti, circa 1 cm|A rare relic of the ice age in the bogs of the Jura|Un raro relitto dell'era glaciale nelle torbiere del Giura|betula pubescens
alnus rubra|Red alder|Ontano rosso|15-25|P:nw|0|Oval leaves with edges rolled under|Foglie ovali con il bordo arrotolato in giù|Pale grey, often with white lichens|Grigio chiaro, spesso con licheni bianchi|Small woody cones|Piccoli coni legnosi|Fresh cuts in the bark turn rusty red|I tagli freschi nella corteccia diventano rosso ruggine|alnus incana
alnus spaethii|Späth's alder|Ontano di Späth|12-20|P:ga|0|Long shiny leaves, violet when young, green until December|Foglie lunghe e lucide, violette da giovani, verdi fino a dicembre|Smooth, grey-brown|Liscia, grigio-bruna|Woody cones, larger than those of the black alder|Coni legnosi, più grandi di quelli dell'ontano nero|A modern street tree that copes with heat|Un albero da viale moderno che sopporta il caldo|alnus cordata
carpinus orientalis|Oriental hornbeam|Carpinella|4-10|M:me|0|Small neat toothed leaves, 2–5 cm|Piccole foglie dentate e ordinate, 2–5 cm|Smooth and grey|Liscia e grigia|Seeds under a toothed bract without lobes|Semi sotto una brattea dentata, senza lobi|Like a hornbeam at half size|Come un carpino bianco in miniatura|carpinus betulus
carpinus caroliniana|American hornbeam|Carpino americano|6-12|P:ne|0|Oval toothed leaves, orange to red in autumn|Foglie ovali e dentate, arancio-rosse in autunno|Smooth, blue-grey, rippled like muscles|Liscia, grigio-azzurra, ondulata come muscoli|Seeds under three-lobed bracts|Semi sotto brattee a tre lobi|In America they call it musclewood|In America lo chiamano 'legno muscoloso'|carpinus betulus
carpinus japonica|Japanese hornbeam|Carpino giapponese|8-15|P:ea|0|Long leaves with 20–24 pairs of deep veins|Foglie lunghe con 20–24 paia di nervature marcate|Smooth, dark, with fine lines|Liscia, scura, con linee sottili|Fat hanging clusters like hops|Grossi grappoli pendenti come il luppolo|Count the veins: the common hornbeam has only 10–14 pairs|Conta le nervature: il carpino bianco ne ha solo 10–14 paia|ostrya carpinifolia
corylus maxima|Filbert|Nocciolo di Dalmazia|4-8|P:eu|0|Round soft leaves; dark red in the garden form 'Purpurea'|Foglie tonde e morbide; rosso scuro nella forma da giardino 'Purpurea'|Grey-brown, smooth|Grigio-bruna, liscia|Nuts hidden in a long tube|Nocciole nascoste in un lungo tubo|The husk is much longer than the nut; on a hazel it's about the same length|L'involucro è molto più lungo della nocciola; nel nocciolo comune è lungo uguale|corylus avellana
fagus orientalis|Oriental beech|Faggio orientale|20-35|P:wa|0|Like the common beech but larger, with 7–12 pairs of veins|Come il faggio ma più grandi, con 7–12 paia di nervature|Smooth and grey|Liscia e grigia|Triangular nuts in a husk with leafy lower scales|Faggiole in un involucro con squame basse a forma di foglia|Planted in trials as a beech for a drier climate|Piantato in prova come faggio per un clima più secco|fagus sylvatica
fagus grandifolia|American beech|Faggio americano|20-30|P:ne|0|Long leaves with a tooth at the end of every vein|Foglie lunghe con un dente alla fine di ogni nervatura|Smooth, pale blue-grey|Liscia, grigio-azzurro chiaro|Small triangular nuts in a prickly husk|Piccole faggiole triangolari in un involucro spinoso|The teeth tell it from the common beech, whose edge is only wavy|I denti la distinguono dal faggio, che ha il bordo solo ondulato|fagus sylvatica
castanea crenata|Japanese chestnut|Castagno giapponese|8-15|P:ea|0|Long leaves with teeth ending in bristles|Foglie lunghe con denti che finiscono in una setola|Dark grey, furrowed|Grigio scuro, solcata|Very large chestnuts in prickly husks|Castagne molto grandi in ricci spinosi|Crossed with the sweet chestnut because it resists disease|Incrociato con il castagno perché resiste alle malattie|castanea sativa
castanea dentata|American chestnut|Castagno americano|5-30|W:ne|0|Long narrow leaves with hooked teeth|Foglie lunghe e strette con denti a uncino|Dark, in flat ridges|Scura, a creste piatte|Small sweet chestnuts|Castagne piccole e dolci|A fungus killed about 4 billion of them in the last century|Un fungo ne ha uccisi circa 4 miliardi nel secolo scorso|castanea sativa
nothofagus antarctica|Antarctic beech|Faggio antartico|6-20|P:sa|0|Small crinkled leaves, 2–3 cm|Piccole foglie increspate, 2–3 cm|Dark with white horizontal lines|Scura con linee bianche orizzontali|Tiny nuts in a four-part husk|Noci minuscole in un involucro a quattro parti|It grows as far south as Cape Horn|Cresce fino a Capo Horn|betula nana
tilia americana|American basswood|Tiglio americano|18-30|P:ne|0|Very large leaves, up to 20 cm, green on both sides|Foglie molto grandi, fino a 20 cm, verdi su entrambi i lati|Grey, furrowed|Grigia, solcata|Round nutlets under a papery wing|Nucule tonde sotto un'ala cartacea|The largest leaves of the common limes|Le foglie più grandi tra i tigli comuni|tilia platyphyllos
tilia henryana|Henry's lime|Tiglio di Henry|8-15|P:ea|0|Leaves edged with long bristles like eyelashes, reddish in spring|Foglie bordate di lunghe setole come ciglia, rossastre in primavera|Pale grey, cracked|Grigio chiaro, screpolata|Small ridged nutlets|Piccole nucule con creste|It flowers in late summer, when other limes are long over|Fiorisce a fine estate, quando gli altri tigli hanno finito da tempo|tilia cordata
tilia mongolica|Mongolian lime|Tiglio della Mongolia|8-15|P:ea|0|Small leaves with coarse teeth, almost lobed like a vine|Foglie piccole a denti grossi, quasi lobate come la vite|Grey-brown, cracked in small plates|Grigio-bruna, a piccole placche|Small round nutlets under a wing|Piccole nucule tonde sotto un'ala|You could take the leaves for a birch or a vine|Le foglie sembrano di betulla o di vite|tilia cordata
tilia euchlora|Caucasian lime|Tiglio di Crimea|15-20|P:ga|0|Very shiny dark leaves, with rusty tufts below|Foglie scure molto lucide, con ciuffi color ruggine sotto|Smooth and grey|Liscia e grigia|Oval nutlets under a wing|Nucule ovali sotto un'ala|The lower branches hang down to the ground|I rami bassi pendono fino a terra|tilia cordata
ulmus parvifolia|Chinese elm|Olmo cinese|8-18|P:ea|0|Small leathery shiny leaves, 2–5 cm|Piccole foglie coriacee e lucide, 2–5 cm|Flakes in orange, grey and green patches|Si stacca a chiazze arancioni, grigie e verdi|Small winged seeds in autumn, not in spring|Piccoli semi alati in autunno, non in primavera|The most sold bonsai tree|Il bonsai più venduto|zelkova serrata
ulmus pumila|Siberian elm|Olmo siberiano|10-20|P:ea|0|Narrow leaves, 2–7 cm, almost even at the base|Foglie strette, 2–7 cm, quasi simmetriche alla base|Grey-brown, rough, deeply furrowed|Grigio-bruna, ruvida, a solchi profondi|Round winged seeds early in spring|Semi alati tondi a inizio primavera|It resists Dutch elm disease|Resiste alla grafiosi dell'olmo|ulmus minor
ulmus americana|American elm|Olmo americano|20-35|P:ne|0|Large rough leaves with a lopsided base|Foglie grandi e ruvide dalla base asimmetrica|Grey, in flat ridges|Grigia, a creste piatte|Round winged seeds with a fringe of hairs|Semi alati tondi con frangia di peli|The crown opens like a vase|La chioma si apre come un vaso|ulmus laevis
ulmus hollandica|Dutch elm|Olmo olandese|20-30|P:ga|0|Shiny pointed leaves with a lopsided base|Foglie lucide e appuntite dalla base asimmetrica|Brown, in small plates|Bruna, a piccole placche|Winged seeds in spring|Semi alati in primavera|A natural cross between wych elm and field elm|Un incrocio naturale tra olmo montano e olmo campestre|ulmus glabra
zelkova carpinifolia|Caucasian elm|Zelkova del Caucaso|15-30|P:wa|0|Oval leaves with large rounded teeth|Foglie ovali con grandi denti arrotondati|Smooth and grey, with orange patches|Liscia e grigia, con chiazze arancioni|Small dry fruits without wings|Piccoli frutti secchi senza ali|Dozens of upright branches start from a short trunk, like a broom|Decine di rami eretti partono da un tronco corto, come una scopa|zelkova serrata
celtis occidentalis|Hackberry|Bagolaro occidentale|15-25|P:ne|0|Toothed leaves with a lopsided base and three main veins|Foglie dentate dalla base asimmetrica, con tre nervature principali|Grey with corky warts and ridges|Grigia, con verruche e creste sugherose|Dark red to violet berries, sweet and thin|Bacche da rosso scuro a violette, dolci e sottili|The bark is warty: the southern nettle tree is smooth like an elephant's leg|La corteccia ha verruche: il bagolaro comune è liscio come una zampa d'elefante|celtis australis
populus balsamifera|Balsam poplar|Pioppo balsamico|15-30|P:na|0|Leathery leaves, whitish with resin stains below|Foglie coriacee, biancastre con macchie di resina sotto|Smooth, later dark and furrowed|Liscia, poi scura e solcata|Capsules with cottony seeds|Capsule con semi cotonosi|In spring the sticky buds fill the air with balsam scent|In primavera le gemme appiccicose profumano l'aria di balsamo|populus trichocarpa
populus trichocarpa|Black cottonwood|Pioppo balsamico occidentale|25-50|P:nw|0|Large leaves, dark above and silvery white below|Foglie grandi, scure sopra e bianco argento sotto|Yellow-grey, furrowed|Grigio-giallastra, solcata|Hairy capsules with cottony seeds|Capsule pelose con semi cotonosi|The first tree whose genes were fully read, in 2006|Il primo albero di cui è stato letto tutto il genoma, nel 2006|populus balsamifera
populus deltoides|Eastern cottonwood|Pioppo nero americano|20-35|P:ne|0|Large triangular leaves with curved teeth|Grandi foglie triangolari a denti curvi|Grey, very deeply furrowed|Grigia, a solchi molto profondi|Long strings of capsules with cotton|Lunghe file di capsule con cotone|One parent of the poplars planted in rows for timber|Un genitore dei pioppi piantati in file per il legno|populus canadensis
populus canescens|Grey poplar|Pioppo grigio|20-35|N:eu|0|Round toothed leaves with a thin grey felt below|Foglie tonde e dentate con un sottile feltro grigio sotto|Pale with black diamonds|Chiara con rombi neri|Capsules with cottony seeds|Capsule con semi cotonosi|A natural cross between white poplar and aspen|Un incrocio naturale tra pioppo bianco e pioppo tremulo|populus alba
populus simonii|Simon's poplar|Pioppo di Simon|10-20|P:ea|0|Diamond-shaped leaves, widest above the middle|Foglie a rombo, più larghe sopra la metà|Smooth and greenish, furrowed at the base|Liscia e verdastra, solcata alla base|Capsules with cottony seeds|Capsule con semi cotonosi|It comes into leaf earlier than all other poplars|Mette le foglie prima di tutti gli altri pioppi|populus nigra
populus lasiocarpa|Chinese necklace poplar|Pioppo cinese a foglie grandi|12-20|P:ea|0|Heart-shaped leaves up to 30 cm, with red veins and stalks|Foglie a cuore fino a 30 cm, con nervature e piccioli rossi|Grey-brown, furrowed|Grigio-bruna, solcata|Thick strings of woolly capsules|Grosse file di capsule lanose|The largest leaves of all poplars|Le foglie più grandi di tutti i pioppi|populus trichocarpa
populus tremuloides|Quaking aspen|Pioppo tremulo americano|15-25|P:na|0|Small round leaves with fine teeth that tremble in the wind|Piccole foglie tonde a denti fini, che tremano al vento|Smooth, greenish white, with black scars|Liscia, bianco-verdastra, con cicatrici nere|Small capsules with cotton|Piccole capsule con cotone|A single clone in Utah, 'Pando', covers over 40 hectares|Un solo clone nello Utah, 'Pando', copre più di 40 ettari|populus tremula
salix daphnoides|Violet willow|Salice dafnoide|4-10|N:eu|0|Long shiny leaves, blue-green below|Foglie lunghe e lucide, verde-azzurro sotto|Smooth, grey, yellow inside|Liscia, grigia, gialla all'interno|Large silky catkins, very early in spring|Grandi amenti setosi, a inizio primavera|The violet twigs have a white bloom you can wipe off|I rametti viola hanno una patina bianca che si toglie con il dito|salix purpurea
salix triandra|Almond willow|Salice da ceste|3-8|N:eu|0|Shiny long leaves like an almond's|Foglie lunghe e lucide come quelle del mandorlo|Flakes off in patches like a plane tree|Si stacca a chiazze come il platano|Slim catkins with the leaves|Amenti sottili insieme alle foglie|Its flexible twigs are used for baskets|Con i suoi rametti flessibili si fanno ceste|salix fragilis
salix pentandra|Bay willow|Salice odoroso|4-12|N:eu|0|Broad shiny leaves like a laurel's, slightly sticky when young|Foglie larghe e lucide come l'alloro, un po' appiccicose da giovani|Grey-brown, furrowed|Grigio-bruna, solcata|Capsules with cotton that stay into winter|Capsule con cotone che restano fino all'inverno|The young leaves smell of balsam|Le foglie giovani profumano di balsamo|laurus nobilis
salix cinerea|Grey willow|Salice cinereo|3-8|N:eu|0|Oval leaves, widest above the middle, grey and downy below|Foglie ovali, più larghe sopra la metà, grigie e vellutate sotto|Grey; the wood has long ridges under the bark|Grigia; il legno ha lunghe creste sotto la corteccia|Silky catkins before the leaves|Amenti setosi prima delle foglie|The young twigs feel like velvet|I rametti giovani sembrano di velluto|salix caprea
salix aurita|Eared willow|Salice orecchiuto|1-3|N:eu|0|Small wrinkled leaves with two ear-like leaflets at the base|Piccole foglie rugose con due foglioline a orecchio alla base|Dark brown, smooth|Bruno scuro, liscia|Small round catkins|Piccoli amenti tondi|Look for the little ears at the foot of the leaf|Cerca le piccole orecchie alla base della foglia|salix cinerea
salix appendiculata|Large-leaved willow|Salice stipolato|2-6|N:eu|0|Large wrinkled leaves, widest near the tip|Foglie grandi e rugose, più larghe verso la punta|Grey, smooth|Grigia, liscia|Slim catkins in spring|Amenti sottili in primavera|The goat willow of avalanche slopes and mountain gullies|Il salicone dei canaloni e dei pendii da valanga|salix caprea
salix myrsinifolia|Dark-leaved willow|Salice nerastro|1-4|N:eu|0|Oval leaves that turn black when they dry|Foglie ovali che diventano nere seccando|Dark, smooth|Scura, liscia|Catkins together with the young leaves|Amenti insieme alle foglie giovani|Press a leaf in a book: next day it's black|Metti una foglia in un libro: il giorno dopo è nera|salix cinerea
salix matsudana|Corkscrew willow|Salice tortuoso|10-20|P:ea|0|Narrow twisted leaves|Foglie strette e ritorte|Grey, furrowed|Grigia, solcata|Small catkins|Piccoli amenti|The twigs grow in corkscrews; the garden form is 'Tortuosa'|I rametti crescono a cavatappi; la forma da giardino è 'Tortuosa'|salix babylonica
salix sepulcralis|Golden weeping willow|Salice piangente dorato|12-20|P:ga|0|Long narrow leaves, silky when young|Foglie lunghe e strette, setose da giovani|Pale brown, furrowed|Bruno chiaro, solcata|Slim curved catkins|Amenti sottili e curvi|The usual weeping willow in Swiss parks, with golden yellow twigs|Il salice piangente più comune nei parchi svizzeri, con rametti giallo oro|salix babylonica
salix integra|Dappled willow|Salice nishiki|2-4|P:ea|0|Leaves speckled white and pink in 'Hakuro-nishiki'|Foglie screziate di bianco e rosa in 'Hakuro-nishiki'|Smooth, greenish|Liscia, verdastra|Slim catkins in spring|Amenti sottili in primavera|In gardens it's usually grafted on a stem like a lollipop|Nei giardini di solito è innestato su un fusto, come un lecca-lecca|salix purpurea
quercus coccifera|Kermes oak|Quercia spinosa|1-6|M:me|0|Small stiff shiny leaves with sharp spines, green on both sides|Piccole foglie rigide e lucide con spine, verdi su entrambi i lati|Smooth and grey, later cracked|Liscia e grigia, poi screpolata|Acorns in a cup with spiny scales|Ghiande in una cupola con squame spinose|A red dye was once made from the insects living on it|Dagli insetti che ci vivono si ricavava un colorante rosso|quercus ilex
quercus coccinea|Scarlet oak|Quercia scarlatta|18-25|P:ne|0|Deeply cut leaves with pointed lobes, scarlet in autumn|Foglie molto incise a lobi appuntiti, scarlatte in autunno|Grey-brown, finely cracked|Grigio-bruna, screpolature sottili|Acorns half covered by a shiny cup|Ghiande per metà coperte da una cupola lucida|Among the reds, the one with the brightest autumn colour|Tra le querce rosse è quella dal rosso più acceso|quercus palustris
quercus velutina|Black oak|Quercia nera orientale|18-30|P:ne|0|Large shiny leaves with pointed lobes and rusty hairs below|Foglie grandi e lucide a lobi appuntiti, con peli ruggine sotto|Almost black and rough; yellow-orange inside|Quasi nera e ruvida; giallo-arancio all'interno|Acorns in a deep cup with loose scales|Ghiande in una cupola profonda con squame staccate|The inner bark gave a strong yellow dye|La corteccia interna dava un colorante giallo|quercus rubra
quercus alba|White oak|Quercia bianca americana|18-30|P:ne|0|Leaves with 7–9 rounded, deep, even lobes|Foglie con 7–9 lobi arrotondati, profondi e regolari|Pale grey, in scales|Grigio chiaro, a scaglie|Acorns in a shallow warty cup|Ghiande in una cupola bassa e verrucosa|Whisky and wine barrels are made from its wood|Con il suo legno si fanno botti per whisky e vino|quercus robur
quercus macrocarpa|Bur oak|Quercia a ghiande grandi|15-30|P:na|0|Fiddle-shaped leaves, much broader towards the tip|Foglie a forma di violino, molto più larghe verso la punta|Thick, grey, deeply furrowed|Spessa, grigia, a solchi profondi|Large acorns in a cup with a shaggy fringe|Grandi ghiande in una cupola con frangia arruffata|The fringe on the cup looks like a fur hat|La frangia della cupola sembra un colbacco|quercus robur
quercus bicolor|Swamp white oak|Quercia bicolore|15-25|P:ne|0|Shallow-lobed leaves, dark above and white-felted below|Foglie a lobi poco profondi, scure sopra e feltrate di bianco sotto|Grey-brown, peeling in flakes|Grigio-bruna, si stacca a scaglie|Acorns in pairs on a long stalk|Ghiande a coppie su un lungo peduncolo|Turn a leaf over: the two sides have clearly different colours|Gira una foglia: i due lati hanno colori ben diversi|quercus robur
quercus phellos|Willow oak|Quercia salice|15-25|P:ne|0|Narrow leaves without lobes, like a willow's|Foglie strette senza lobi, come quelle di un salice|Grey-brown, smooth, then cracked|Grigio-bruna, liscia, poi screpolata|Tiny round acorns|Ghiande minuscole e tonde|Only the acorns give away that it's an oak|Solo le ghiande tradiscono che è una quercia|quercus imbricaria
quercus imbricaria|Shingle oak|Quercia embricata|12-20|P:ne|0|Oblong shiny leaves with smooth edges|Foglie allungate e lucide dal bordo liscio|Grey-brown, lightly furrowed|Grigio-bruna, poco solcata|Small round acorns|Piccole ghiande tonde|Dry brown leaves often stay on all winter|Le foglie secche restano spesso tutto l'inverno|quercus phellos
quercus nigra|Water oak|Quercia d'acqua|15-25|P:ne|0|Spoon-shaped leaves, wide at the tip, often with three weak lobes|Foglie a cucchiaio, larghe in punta, spesso con tre lobi appena accennati|Smooth, dark, with rough patches|Liscia, scura, con zone ruvide|Small round acorns in a flat cup|Piccole ghiande tonde in una cupola piatta|The leaf looks like a drop of water upside down|La foglia sembra una goccia rovesciata|quercus imbricaria
quercus virginiana|Southern live oak|Quercia della Virginia|12-20|W:ne|0|Leathery evergreen leaves, dark above and grey below|Foglie coriacee sempreverdi, scure sopra e grigie sotto|Dark, thick, furrowed|Scura, spessa, solcata|Narrow dark acorns|Ghiande strette e scure|The wide oaks hung with grey moss in the American South|Le querce larghissime del sud degli USA, con il muschio grigio pendente|quercus ilex
quercus shumardii|Shumard oak|Quercia di Shumard|18-30|P:ne|0|Large deep-cut leaves with many bristle tips|Grandi foglie molto incise con molte punte a setola|Grey, smooth, then furrowed|Grigia, liscia, poi solcata|Large acorns in a flat cup|Grandi ghiande in una cupola piatta|Tufts of hair where the veins meet, on the lower side|Ciuffi di peli all'incrocio delle nervature, sotto|quercus rubra
quercus falcata|Southern red oak|Quercia falcata|18-25|W:ne|0|Leaves with a long curved end lobe like a sickle|Foglie con un lungo lobo finale curvo come una falce|Dark, deeply furrowed|Scura, a solchi profondi|Small round acorns|Piccole ghiande tonde|The base of the leaf is rounded like a bell|La base della foglia è tonda come una campana|quercus velutina
quercus garryana|Oregon white oak|Quercia dell'Oregon|10-25|W:nw|0|Dark shiny leaves with deep rounded lobes|Foglie scure e lucide a lobi arrotondati e profondi|Pale grey, in scaly ridges|Grigio chiaro, a creste squamose|Large acorns in a shallow cup|Grandi ghiande in una cupola bassa|The only native oak in much of the Pacific Northwest|L'unica quercia autoctona in gran parte del Nord-ovest americano|quercus robur
quercus agrifolia|Coast live oak|Quercia della California|10-20|W:nw|0|Small cupped holly-like leaves|Piccole foglie incurvate simili all'agrifoglio|Smooth and grey, furrowed when old|Liscia e grigia, solcata da vecchia|Long pointed acorns|Ghiande lunghe e appuntite|The leaves are curved like little boats|Le foglie sono curve come barchette|quercus ilex
quercus lobata|Valley oak|Quercia delle valli|15-30|W:nw|0|Deeply lobed leaves with rounded lobes|Foglie a lobi arrotondati e profondi|Thick, in small squares like alligator skin|Spessa, a quadratini come pelle di alligatore|Very long slim acorns, 3–6 cm|Ghiande molto lunghe e sottili, 3–6 cm|The largest of the oaks in North America|La più grande delle querce nordamericane|quercus garryana
quercus pyrenaica|Pyrenean oak|Quercia dei Pirenei|12-20|M:me|0|Deeply lobed leaves, velvety on both sides|Foglie a lobi profondi, vellutate su entrambi i lati|Grey, thick, cracked|Grigia, spessa, screpolata|Large acorns in soft scaly cups|Grandi ghiande in cupole a squame morbide|The leaves feel like cloth|Al tatto le foglie sembrano stoffa|quercus pubescens
quercus canariensis|Algerian oak|Quercia di Mirbeck|15-30|P:me|0|Large leaves with 9–14 pairs of shallow even lobes|Foglie grandi con 9–14 paia di lobi bassi e regolari|Dark, thick, furrowed|Scura, spessa, solcata|Acorns in clusters, almost without stalk|Ghiande a gruppi, quasi senza peduncolo|Green until January, though it isn't evergreen|Verde fino a gennaio, anche se non è sempreverde|quercus petraea
quercus macranthera|Caucasian oak|Quercia del Caucaso|15-25|P:wa|0|Large leaves with 8–12 pairs of rounded lobes, downy below|Foglie grandi con 8–12 paia di lobi arrotondati, vellutate sotto|Purple-grey, thick, flaking|Grigio-violacea, spessa, a scaglie|Acorns in a hairy cup with narrow scales|Ghiande in una cupola pelosa a squame strette|Thick twigs covered with felt|Rametti grossi coperti di feltro|quercus frainetto
quercus castaneifolia|Chestnut-leaved oak|Quercia a foglie di castagno|25-35|P:wa|0|Leaves like a sweet chestnut's, with large triangular teeth|Foglie come quelle del castagno, a grandi denti triangolari|Grey, with narrow furrows|Grigia, con solchi stretti|Acorns in a cup with curled scales|Ghiande in una cupola a squame arricciate|The giant of Kew Gardens in London, planted in 1846|Il gigante dei Kew Gardens di Londra, piantato nel 1846|quercus cerris
quercus libani|Lebanon oak|Quercia del Libano|7-10|P:wa|0|Slim shiny leaves with triangular bristle-tipped teeth|Foglie sottili e lucide a denti triangolari con setola|Dark grey, orange in the cracks|Grigio scuro, arancione nelle fessure|Large acorns almost hidden in the cup|Grandi ghiande quasi nascoste nella cupola|Like a sawtooth oak, but half its height|Come la quercia dai denti a sega, ma alta la metà|quercus acutissima
quercus trojana|Macedonian oak|Fragno|8-15|M:me|0|Stiff leaves with pointed teeth like a small saw|Foglie rigide a denti appuntiti come una piccola sega|Grey-brown, cracked in plates|Grigio-bruna, a placche|Acorns more than half covered by the cup|Ghiande coperte per più di metà dalla cupola|In Italy it grows only in Puglia and Basilicata|In Italia cresce solo in Puglia e Basilicata|quercus cerris
quercus ithaburensis|Vallonea oak|Quercia vallonea|8-20|M:me|0|Leathery leaves with large bristle-tipped teeth, felted below|Foglie coriacee a grandi denti con setola, feltrate sotto|Dark, deeply cracked|Scura, a fessure profonde|Huge acorns in a cup with thick scales, up to 6 cm wide|Enormi ghiande in una cupola a squame grosse, larga fino a 6 cm|The cups were used for centuries to tan leather|Le cupole sono servite per secoli a conciare il cuoio|quercus cerris
quercus dentata|Daimyo oak|Quercia daimio|10-20|P:ea|0|Huge leaves up to 30 cm, broad at the tip, with rounded lobes|Foglie enormi fino a 30 cm, larghe in punta, a lobi arrotondati|Dark, thick, furrowed|Scura, spessa, solcata|Acorns in a cup with long papery scales|Ghiande in una cupola a lunghe squame cartacee|In Japan rice cakes are wrapped in its leaves|In Giappone con le foglie si avvolgono dolci di riso|quercus frainetto
quercus acutissima|Sawtooth oak|Quercia dai denti a sega|12-20|P:ea|0|Long shiny chestnut-like leaves with bristle-tipped teeth|Foglie lunghe e lucide simili al castagno, a denti con setola|Dark grey with deep ridges|Grigio scuro a creste profonde|Round acorns in a shaggy cup|Ghiande tonde in una cupola arruffata|You could take it for a sweet chestnut: look for the acorns|Sembra un castagno: cerca le ghiande|castanea sativa
quercus variabilis|Chinese cork oak|Quercia da sughero cinese|15-25|P:ea|0|Chestnut-like leaves, whitish below|Foglie simili al castagno, biancastre sotto|Thick, corky, in ridges|Spessa, sugherosa, a creste|Round acorns in a cup with long curled scales|Ghiande tonde in una cupola a lunghe squame arricciate|White below: the sawtooth oak is green on both sides|Bianca sotto: la quercia dai denti a sega è verde su entrambi i lati|quercus acutissima
quercus mongolica|Mongolian oak|Quercia della Mongolia|15-25|P:ea|0|Leaves with 7–10 pairs of blunt teeth, crowded at the tip of the twig|Foglie con 7–10 paia di denti smussati, raccolte in punta al rametto|Grey-brown, furrowed|Grigio-bruna, solcata|Acorns in a warty cup|Ghiande in una cupola verrucosa|A parent of the mizunara oak barrels for Japanese whisky|Parente della quercia mizunara delle botti di whisky giapponese|quercus petraea
quercus glauca|Ring-cupped oak|Quercia glauca|10-20|M:ea|0|Leathery evergreen leaves toothed only near the tip, blue-green below|Foglie coriacee sempreverdi, dentate solo verso la punta, verde-azzurro sotto|Smooth and dark grey|Liscia, grigio scuro|Acorns in a cup with rings|Ghiande in una cupola ad anelli|The cup looks turned on a lathe, ring by ring|La cupola sembra fatta al tornio, anello dopo anello|quercus myrsinifolia
quercus myrsinifolia|Bamboo-leaf oak|Quercia a foglie di bambù|8-15|P:ea|0|Slim evergreen leaves, purple when young|Foglie sottili sempreverdi, violacee da giovani|Smooth and dark grey|Liscia, grigio scuro|Small acorns in a cup with rings|Piccole ghiande in una cupola ad anelli|One of the hardiest evergreen oaks for gardens|Tra le querce sempreverdi più resistenti al freddo|quercus glauca
quercus hispanica|Lucombe oak|Cerrosughera|15-30|P:ga|0|Shiny toothed leaves that stay on most of the winter|Foglie lucide e dentate che restano quasi tutto l'inverno|Grey and somewhat corky|Grigia e un po' sugherosa|Acorns in a cup with loose scales|Ghiande in una cupola a squame staccate|A cross between Turkey oak and cork oak|Un incrocio tra cerro e quercia da sughero|quercus cerris
juglans cinerea|Butternut|Noce cinereo|12-20|P:ne|0|Long leaves with 11–17 sticky hairy leaflets|Foglie lunghe con 11–17 foglioline appiccicose e pelose|Pale grey with flat ridges|Grigio chiaro a creste piatte|Oblong sticky nuts with sharp ridges|Noci allungate e appiccicose con creste taglienti|The nuts are long like lemons, not round|Le noci sono allungate come limoni, non tonde|juglans nigra
juglans ailantifolia|Japanese walnut|Noce del Giappone|10-20|P:ea|0|Huge leaves up to 90 cm, with 11–17 leaflets|Foglie enormi fino a 90 cm, con 11–17 foglioline|Pale grey, furrowed|Grigio chiaro, solcata|Round nuts in long hanging strings|Noci tonde in lunghi grappoli pendenti|In one form the nut is shaped like a heart|In una forma la noce è a cuore|juglans cinerea
carya illinoinensis|Pecan|Noce pecan|20-35|P:ne|0|Leaves with 9–17 curved leaflets|Foglie con 9–17 foglioline curve|Grey-brown, in scaly ridges|Grigio-bruna, a creste squamose|Oblong thin-shelled nuts, the pecans|Noci allungate a guscio sottile, le noci pecan|The husk opens in four, like all the hickories|L'involucro si apre in quattro, come in tutte le carie|juglans regia
carya cordiformis|Bitternut hickory|Hickory amaro|15-25|P:ne|0|Leaves with 7–9 slim leaflets|Foglie con 7–9 foglioline sottili|Grey, with a fine network of ridges|Grigia, con una fine rete di creste|Thin-husked bitter nuts|Noci amare dall'involucro sottile|In winter: bright sulphur-yellow buds|In inverno: gemme giallo zolfo|carya ovata
carya glabra|Pignut hickory|Hickory glabro|18-25|P:ne|0|Leaves usually with five smooth leaflets|Foglie di solito con cinque foglioline lisce|Grey, in tight diamond ridges|Grigia, a creste a rombo aderenti|Pear-shaped husks with bitter nuts|Involucri a pera con noci amare|Tight bark, while the shagbark's peels off|Corteccia aderente, mentre quella della carya ovata si stacca|carya ovata
carya laciniosa|Shellbark hickory|Hickory laciniato|18-30|P:ne|0|Large leaves with seven leaflets|Foglie grandi con sette foglioline|Peels in long shaggy strips|Si stacca in lunghe strisce arruffate|The largest hickory nuts, up to 6 cm with the husk|Le noci più grandi del genere, fino a 6 cm con l'involucro|Seven leaflets; the shagbark usually has five|Sette foglioline; la carya ovata di solito ne ha cinque|carya ovata
pterocarya stenoptera|Chinese wingnut|Pterocaria cinese|15-25|P:ea|0|Compound leaves whose stalk has green wings|Foglie composte con ali verdi lungo il picciolo|Grey, deeply furrowed|Grigia, a solchi profondi|Long chains of nuts with two narrow wings|Lunghe catene di noci con due ali strette|Look at the leaf stalk between the leaflets: it has wings|Guarda il picciolo tra le foglioline: ha le ali|pterocarya fraxinifolia
malus floribunda|Japanese crab apple|Melo da fiore|4-9|P:ea|0|Oval toothed leaves, sometimes lobed|Foglie ovali e dentate, a volte lobate|Grey-brown, flaking|Grigio-bruna, a scaglie|Yellow-red apples as small as a pea|Meline giallo-rosse grandi come un pisello|Crimson buds open into white flowers: two colours at once|Boccioli cremisi che si aprono in fiori bianchi: due colori insieme|malus toringo
malus baccata|Siberian crab apple|Melo siberiano|5-12|P:ea|0|Oval pointed leaves, finely toothed|Foglie ovali e appuntite, a denti fini|Brown, in thin flakes|Bruna, a scagliette sottili|Red or yellow apples about 1 cm wide, like berries|Meline rosse o gialle di circa 1 cm, come bacche|It survives the frost of Siberia, down to -40 °C|Resiste al gelo della Siberia, fino a -40 °C|malus floribunda
malus toringo|Toringo crab apple|Melo toringo|2-6|P:ea|0|Leaves partly with three to five lobes|Foglie in parte con tre-cinque lobi|Grey-brown|Grigio-bruna|Tiny yellow or red apples without the dry crown at the tip|Meline minuscole gialle o rosse, senza corona secca in punta|Lobed leaves on an apple tree: a rare sight|Foglie lobate su un melo: una rarità|malus floribunda
malus hupehensis|Hupeh crab apple|Melo di Hupeh|5-10|P:ea|0|Dark leaves, purplish when young|Foglie scure, violacee da giovani|Brown, flaking|Bruna, a scaglie|Small apples, greenish yellow to red|Piccole mele, da giallo-verdi a rosse|In parts of China the leaves are used as tea|In alcune zone della Cina le foglie si usano come tè|malus baccata
malus tschonoskii|Pillar crab apple|Melo di Tschonoski|8-15|P:ea|0|Broad leaves, white-felted when young, orange to purple in autumn|Foglie larghe, feltrate di bianco da giovani, dall'arancio al viola in autunno|Dark, smooth|Scura, liscia|Few yellow-green apples, 2–3 cm|Poche mele giallo-verdi, 2–3 cm|Narrow like a flame, common along streets|Stretto come una fiamma, comune nei viali|pyrus calleryana
pyrus pyraster|Wild pear|Pero selvatico|8-20|N:eu|0|Round shiny leaves on a long stalk|Foglie tonde e lucide su un lungo picciolo|Dark, in small squares|Scura, a piccoli quadrati|Small hard round pears, 1–3 cm, sour until soft|Piccole pere dure e tonde, 1–3 cm, aspre finché non si ammorbidiscono|Thorny twigs and tiny pears: the garden pear has neither|Rametti spinosi e pere minuscole: il pero coltivato non li ha|pyrus communis
pyrus salicifolia|Weeping silver pear|Pero salicifolio|4-8|P:wa|0|Narrow silvery-grey leaves like an olive's|Foglie strette grigio-argento come quelle dell'olivo|Dark, cracked|Scura, screpolata|Small hard green pears|Piccole pere dure e verdi|Silvery and weeping: often mistaken for an olive tree|Argenteo e piangente: spesso scambiato per un olivo|olea europaea
pyrus pyrifolia|Nashi pear|Nashi|5-12|P:ea|0|Large oval leaves with bristly teeth, bronze when young|Grandi foglie ovali a denti setolosi, bronzee da giovani|Dark, cracked|Scura, screpolata|Round crisp juicy pears that look like apples|Pere tonde, croccanti e succose che sembrano mele|An apple on the outside, a pear on the inside|Mela fuori, pera dentro|pyrus communis
pyrus spinosa|Almond-leaved pear|Pero mandorlino|3-6|M:me|0|Slim grey-green leaves|Foglie sottili grigio-verdi|Dark grey, cracked|Grigio scuro, screpolata|Small round yellow-brown pears|Piccole pere tonde bruno-gialle|A thorny pear of dry hills in Italy and Greece|Un pero spinoso delle colline aride di Italia e Grecia|pyrus pyraster
sorbus mougeotii|Mougeot's whitebeam|Sorbo di Mougeot|5-15|N:al|0|Oval leaves with shallow lobes, grey-white below|Foglie ovali a lobi poco profondi, bianco-grigie sotto|Smooth and grey|Liscia e grigia|Red berries, 1 cm|Bacche rosse, 1 cm|A mountain tree of the Jura and the western Alps|Un albero di montagna del Giura e delle Alpi occidentali|sorbus aria
sorbus latifolia|Broad-leaved whitebeam|Sorbo a foglie larghe|10-18|N:eu|0|Broad leaves with triangular lobes, grey felt below|Foglie larghe a lobi triangolari, feltro grigio sotto|Grey, scaly with age|Grigia, a scaglie con l'età|Yellow-brown to orange berries|Bacche da bruno-gialle ad arancioni|It began as a cross between whitebeam and wild service tree|È nato da un incrocio tra sorbo montano e ciavardello|sorbus torminalis
sorbus chamaemespilus|Dwarf whitebeam|Sorbo alpino|1-2|N:al|0|Shiny leathery leaves, green on both sides|Foglie coriacee e lucide, verdi su entrambi i lati|Dark brown, smooth|Bruno scuro, liscia|Orange-red berries|Bacche rosso-aranciate|The only rowan here with pink flowers|L'unico sorbo di qui con i fiori rosa|sorbus aria
sorbus commixta|Japanese rowan|Sorbo giapponese|6-12|P:ea|0|Leaves with 11–15 long pointed leaflets, purple-red in autumn|Foglie con 11–15 foglioline lunghe e appuntite, rosso porpora in autunno|Smooth, grey-brown|Liscia, grigio-bruna|Orange-red berries|Bacche rosso-aranciate|Shiny sticky buds; those of our rowan are woolly|Gemme lucide e appiccicose; quelle del nostro sorbo sono pelose|sorbus aucuparia
sorbus cashmiriana|Kashmir rowan|Sorbo del Kashmir|4-8|P:hi|0|Leaves with 17–19 leaflets|Foglie con 17–19 foglioline|Smooth, grey to reddish|Liscia, da grigia a rossastra|Large pure white berries that stay into winter|Grandi bacche bianche che restano fino all'inverno|White berries like marbles|Bacche bianche come biglie|sorbus vilmorinii
sorbus vilmorinii|Vilmorin's rowan|Sorbo di Vilmorin|3-6|P:ea|0|Fern-like leaves with up to 29 tiny leaflets|Foglie simili a felci, con fino a 29 foglioline minuscole|Smooth, grey-brown|Liscia, grigio-bruna|Berries that fade from dark red to pink to almost white|Bacche che sbiadiscono da rosso scuro a rosa a quasi bianco|The berries change colour week by week|Le bacche cambiano colore di settimana in settimana|sorbus cashmiriana
sorbus hybrida|Finnish whitebeam|Sorbo finlandese|7-12|P:eu|0|Leaves with one or two pairs of free leaflets and a lobed end|Foglie con una o due paia di foglioline libere e l'estremità lobata|Smooth and grey|Liscia e grigia|Red berries|Bacche rosse|Half rowan, half whitebeam, on the same leaf|Mezzo sorbo degli uccellatori e mezzo sorbo montano sulla stessa foglia|sorbus intermedia
amelanchier canadensis|Shadblow serviceberry|Pero corvino canadese|3-8|P:ne|0|Oval leaves, white and downy when young|Foglie ovali, bianche e vellutate da giovani|Smooth and grey|Liscia e grigia|Sweet dark berries in June|Bacche scure e dolci a giugno|It grows as a shrub with many upright stems|Cresce come arbusto con molti fusti eretti|amelanchier lamarckii
amelanchier laevis|Allegheny serviceberry|Pero corvino liscio|5-10|P:ne|0|Bronze young leaves, smooth from the start|Foglie giovani bronzee, lisce fin dall'inizio|Smooth, grey with darker lines|Liscia, grigia con linee più scure|Sweet black-purple berries|Bacche dolci nero-violacee|The young leaves are bare and coppery, not woolly|Le foglie giovani sono nude e ramate, non pelose|amelanchier lamarckii
amelanchier alnifolia|Saskatoon|Saskatoon|2-6|P:nw|0|Almost round leaves, toothed only on the upper half|Foglie quasi tonde, dentate solo nella metà superiore|Smooth and grey|Liscia e grigia|Large blue-black berries, good for jam|Grandi bacche blu-nere, buone per la marmellata|Grown for its fruit; in Canada they make pies with it|Coltivato per i frutti; in Canada ci fanno le torte|amelanchier ovalis
crataegus crus-galli|Cockspur hawthorn|Biancospino piè di gallo|5-9|P:ne|0|Shiny spoon-shaped leaves without lobes, orange in autumn|Foglie lucide a spatola senza lobi, arancioni in autunno|Grey-brown, scaly|Grigio-bruna, a scaglie|Dull red berries that last into winter|Bacche rosso opaco che durano fino all'inverno|Thorns up to 8 cm long: keep your distance|Spine lunghe fino a 8 cm: tieni le distanze|crataegus persimilis
crataegus persimilis|Plum-leaved hawthorn|Biancospino a foglie di susino|5-8|P:ne|0|Shiny broad oval leaves, fiery in autumn|Foglie larghe, ovali e lucide, infuocate in autunno|Grey-brown, scaly|Grigio-bruna, a scaglie|Bright red berries that fall early|Bacche rosso vivo che cadono presto|The street form is 'Prunifolia Splendens'|La forma da viale è 'Prunifolia Splendens'|crataegus crus-galli
crataegus lavalleei|Lavallée's hawthorn|Biancospino di Lavallée|5-7|P:ga|0|Dark shiny leaves that stay green until December|Foglie scure e lucide, verdi fino a dicembre|Grey, scaly|Grigia, a scaglie|Large orange-red berries that stay all winter|Grandi bacche rosso-aranciate che restano tutto l'inverno|Orange berries on bare branches at Christmas|Bacche arancioni sui rami nudi a Natale|crataegus persimilis
crataegus azarolus|Azarole|Azzeruolo|4-8|M:me|0|Small grey-green leaves with three to five lobes|Piccole foglie grigio-verdi con tre-cinque lobi|Grey-brown, cracked|Grigio-bruna, screpolata|Yellow or red fruits like tiny apples, 2–3 cm|Frutti gialli o rossi come piccole mele, 2–3 cm|An almost forgotten orchard tree of Italy|Un albero da frutto italiano quasi dimenticato|crataegus monogyna
crataegus coccinea|Scarlet hawthorn|Biancospino scarlatto|4-8|P:ne|0|Broad leaves with many shallow toothed lobes|Foglie larghe con molti lobi bassi e dentati|Grey, scaly|Grigia, a scaglie|Large scarlet berries, over 1 cm|Grandi bacche scarlatte, oltre 1 cm|Leaves and berries twice the size of our hawthorn's|Foglie e bacche grandi il doppio del nostro biancospino|crataegus laevigata
prunus salicina|Japanese plum|Susino cino-giapponese|4-9|P:ea|0|Long shiny leaves, widest near the tip|Foglie lunghe e lucide, più larghe verso la punta|Dark, cracked|Scura, screpolata|Large round juicy plums, red, yellow or black|Grosse susine tonde e succose, rosse, gialle o nere|Most of the round plums in supermarkets come from it|Vengono da qui quasi tutte le susine tonde dei supermercati|prunus domestica
prunus mume|Japanese apricot|Albicocco giapponese|4-9|P:ea|0|Oval leaves with a long thin tip|Foglie ovali con una lunga punta sottile|Dark grey, twigs green|Grigio scuro, rametti verdi|Small yellow sour fruits, the ume|Piccoli frutti gialli e aspri, gli ume|It flowers in February, sometimes in the snow|Fiorisce a febbraio, a volte sotto la neve|prunus armeniaca
prunus sargentii|Sargent's cherry|Ciliegio di Sargent|8-15|P:ea|0|Red-bronze young leaves, orange-red as early as September|Foglie giovani rosso-bronzo, rosso-aranciate già a settembre|Shiny dark brown with horizontal lines|Bruno scuro lucido con linee orizzontali|Small shiny black cherries|Piccole ciliegie nere e lucide|Among the first trees to colour in autumn|Tra i primi alberi a colorarsi in autunno|prunus serrulata
prunus subhirtella|Winter-flowering cherry|Ciliegio invernale|4-10|P:ea|0|Small leaves with sharp double teeth|Piccole foglie a doppi denti appuntiti|Grey-brown with horizontal lines|Grigio-bruna con linee orizzontali|Tiny black cherries|Minuscole ciliegie nere|'Autumnalis' flowers from November to April in mild spells|'Autumnalis' fiorisce da novembre ad aprile nei periodi miti|prunus yedoensis
prunus yedoensis|Yoshino cherry|Ciliegio di Yoshino|6-15|P:ga|0|Oval toothed leaves with a long tip|Foglie ovali e dentate con una lunga punta|Grey-brown with horizontal lines|Grigio-bruna con linee orizzontali|Small bitter black cherries|Piccole ciliegie nere e amare|The cherry of Japan's blossom season: a white cloud before the leaves|Il ciliegio della fioritura giapponese: una nuvola bianca prima delle foglie|prunus subhirtella
prunus maackii|Manchurian cherry|Ciliegio di Manciuria|8-12|P:ea|0|Oval toothed leaves with a pointed tip|Foglie ovali, dentate e appuntite|Shiny golden brown, peeling in thin rolls like a birch|Bruno dorato lucido, a riccioli sottili come una betulla|Tiny black cherries|Minuscole ciliegie nere|The trunk shines like varnished honey|Il tronco brilla come miele laccato|prunus serrula
prunus serrula|Tibetan cherry|Ciliegio del Tibet|6-10|P:ea|0|Narrow willow-like leaves|Foglie strette simili al salice|Polished mahogany red, like a mirror|Rosso mogano lucidissimo, come uno specchio|Small red cherries|Piccole ciliegie rosse|Everybody wants to touch its trunk|Tutti vogliono toccarne il tronco|prunus maackii
prunus virginiana|Chokecherry|Ciliegio della Virginia|3-9|P:na|1|Broad oval leaves with fine sharp teeth|Foglie larghe e ovali a denti fini e acuti|Grey-brown with small pores|Grigio-bruna con piccoli pori|Dark red to black cherries that dry out the mouth|Ciliegie da rosso scuro a nere che allappano|Leaves, twigs and stones are poisonous|Foglie, rametti e noccioli sono velenosi|prunus padus
prunus triloba|Flowering almond|Mandorlo da fiore|2-4|P:ea|0|Leaves often with three small lobes at the tip|Foglie spesso con tre piccoli lobi in punta|Dark brown|Bruno scuro|Small hairy red fruits, seldom formed|Piccoli frutti rossi e pelosi, rari|Double pink pompons along bare twigs in April|Pompon rosa doppi lungo i rametti nudi ad aprile|prunus persica
prunus incisa|Fuji cherry|Ciliegio del Fuji|2-8|P:ea|0|Small deeply toothed leaves, red in autumn|Piccole foglie a denti profondi, rosse in autunno|Dark grey|Grigio scuro|Tiny purple-black cherries|Minuscole ciliegie nero-violacee|It grows on the slopes of Mount Fuji|Cresce sulle pendici del monte Fuji|prunus subhirtella
prunus brigantina|Briançon apricot|Albicocco di Briançon|2-6|M:al|0|Oval leaves with deep double teeth|Foglie ovali a doppi denti profondi|Dark brown|Bruno scuro|Smooth yellow fruits like small plums|Frutti gialli e lisci come piccole prugne|From its seeds comes the 'marmot oil' of the French Alps|Dai semi si ricava l'olio di marmotta delle Alpi francesi|prunus armeniaca
photinia fraseri|Red robin|Fotinia|2-5|P:ga|1|Leathery evergreen leaves, bright red when young|Foglie coriacee sempreverdi, rosso vivo da giovani|Dark grey, scaly|Grigio scuro, a scaglie|Few small red berries|Poche piccole bacche rosse|The hedge with red tips in spring|La siepe dalle punte rosse in primavera|prunus laurocerasus
photinia serratifolia|Chinese photinia|Fotinia cinese|5-12|P:ea|1|Long leathery leaves with small saw teeth, up to 18 cm|Foglie lunghe e coriacee a denti piccoli, fino a 18 cm|Dark, peeling in plates|Scura, si stacca a placche|Large clusters of small red berries|Grandi grappoli di piccole bacche rosse|White flower heads as wide as a plate|Infiorescenze bianche larghe come un piatto|photinia fraseri
pyracantha coccinea|Firethorn|Agazzino|2-5|P:me|1|Small shiny evergreen leaves with fine teeth|Piccole foglie lucide sempreverdi a denti fini|Dark, with long thorns on the twigs|Scura, con lunghe spine sui rametti|Masses of orange, red or yellow berries|Masse di bacche arancioni, rosse o gialle|Long thorns and hundreds of berries in autumn|Lunghe spine e centinaia di bacche in autunno|crataegus monogyna
pseudocydonia sinensis|Chinese quince|Cotogno cinese|6-15|P:ea|0|Oval shiny leaves with fine teeth, red in autumn|Foglie ovali e lucide a denti fini, rosse in autunno|Peels in green, orange and grey patches|Si stacca a chiazze verdi, arancioni e grigie|Large yellow scented fruits, hard as wood|Grandi frutti gialli e profumati, duri come il legno|A quince with the trunk of a plane tree|Un cotogno con il tronco da platano|cydonia oblonga
cercis canadensis|Eastern redbud|Albero di Giuda americano|5-10|P:ne|0|Heart-shaped leaves with a pointed tip|Foglie a cuore con la punta|Dark brown, in small scales|Bruno scuro, a piccole scaglie|Flat brown pods, 6–10 cm|Baccelli piatti e bruni, 6–10 cm|The common Judas tree has round leaves without a tip|L'albero di Giuda comune ha foglie tonde senza punta|cercis siliquastrum
cladrastis kentukea|Yellowwood|Legno giallo|8-15|P:ne|0|Leaves with 7–9 broad leaflets that alternate|Foglie con 7–9 foglioline larghe e alterne|Smooth and grey like a beech|Liscia e grigia come il faggio|Flat thin pods, 5–8 cm|Baccelli piatti e sottili, 5–8 cm|Long white scented flower clusters in June, but not every year|Lunghi grappoli bianchi e profumati a giugno, ma non tutti gli anni|styphnolobium japonicum
caragana arborescens|Siberian pea tree|Caragana|2-6|P:si|1|Leaves with 8–12 small soft leaflets, without an end leaflet|Foglie con 8–12 piccole foglioline morbide, senza quella finale|Smooth, olive green with fine lines|Liscia, verde oliva con linee sottili|Thin pods that burst open with a crack|Baccelli sottili che si aprono con uno schiocco|Yellow pea flowers in May|Fiori gialli da pisello a maggio|laburnum anagyroides
robinia hispida|Rose acacia|Robinia rosa|2-6|P:ne|1|Leaves with 7–13 rounded leaflets|Foglie con 7–13 foglioline arrotondate|Grey-brown; the young twigs have red bristles|Grigio-bruna; i rametti giovani hanno setole rosse|Bristly pods, seldom formed|Baccelli setolosi, rari|Large pink flowers and twigs like a hedgehog|Grandi fiori rosa e rametti come un riccio|robinia pseudoacacia
acacia melanoxylon|Australian blackwood|Acacia dal legno nero|10-30|M:au|0|Flat sickle-shaped 'leaves'; young plants also have feathery ones|'Foglie' piatte a falce; le piante giovani ne hanno anche di piumose|Dark, furrowed|Scura, solcata|Curled reddish pods|Baccelli arricciati e rossastri|Feathery and flat leaves side by side on young shoots|Foglie piumose e piatte insieme sui rami giovani|acacia dealbata
acacia saligna|Coojong|Mimosa a foglie blu|3-8|M:au|0|Long narrow blue-green hanging 'leaves'|'Foglie' lunghe, strette e pendenti, verde-azzurro|Grey, smooth, then furrowed|Grigia, liscia, poi solcata|Long narrow pods with dark seeds|Baccelli lunghi e stretti con semi scuri|Golden pompons along southern beaches, where it crowds out other plants|Pompon dorati sulle spiagge del sud, dove soffoca le altre piante|acacia dealbata
vachellia tortilis|Umbrella thorn|Acacia a ombrello|4-15|W:af|0|Tiny feathery leaves|Minuscole foglie piumose|Grey-black, cracked|Nero-grigia, screpolata|Pods twisted like a corkscrew|Baccelli attorcigliati come un cavatappi|The flat-topped tree of every safari picture|L'albero dalla chioma piatta di tutte le foto di safari|albizia julibrissin
ceratonia siliqua|Carob|Carrubo|5-12|M:me|0|Leathery evergreen leaves with 4–10 round leaflets|Foglie coriacee sempreverdi con 4–10 foglioline tonde|Grey-brown, smooth, cracked with age|Grigio-bruna, liscia, screpolata con l'età|Long brown sweet pods, 10–25 cm|Lunghi baccelli bruni e dolci, 10–25 cm|The carat for diamonds takes its name from carob seeds|Il carato dei diamanti prende il nome dai semi di carruba|pistacia lentiscus
erythrina crista-galli|Cockspur coral tree|Albero del corallo|3-8|M:sa|1|Leaves with three leathery leaflets and small thorns|Foglie con tre foglioline coriacee e piccole spine|Grey-brown, deeply cracked|Grigio-bruna, a fessure profonde|Dark curved pods|Baccelli scuri e curvi|Waxy coral-red flowers; the national flower of Argentina|Fiori cerosi rosso corallo; è il fiore nazionale dell'Argentina|cercis siliquastrum
delonix regia|Flame tree|Albero di fuoco|8-15|W:mg|0|Feathery leaves with hundreds of tiny leaflets|Foglie piumose con centinaia di foglioline|Smooth and grey|Liscia e grigia|Flat woody pods up to 60 cm|Baccelli piatti e legnosi fino a 60 cm|An umbrella of scarlet flowers|Un ombrello di fiori scarlatti|jacaranda mimosifolia
bauhinia variegata|Orchid tree|Albero delle orchidee|5-12|M:in|0|Leaves with two lobes, like a camel's footprint|Foglie a due lobi, come l'orma di un cammello|Grey, smooth, then cracked|Grigia, liscia, poi screpolata|Flat pods, 15–25 cm|Baccelli piatti, 15–25 cm|Pink flowers like orchids along streets in Sicily and Spain|Fiori rosa simili a orchidee nei viali di Sicilia e Spagna|cercis siliquastrum
tipuana tipu|Tipu tree|Tipuana|10-25|M:sa|0|Leaves with 11–25 oblong leaflets|Foglie con 11–25 foglioline allungate|Dark, in small plates, with red sap|Scura, a piccole placche, con linfa rossa|Winged seeds like a maple's, but single|Semi alati come quelli dell'acero, ma singoli|Orange-yellow flowers carpet the streets in June|A giugno i fiori giallo-arancio coprono le strade|robinia pseudoacacia
tamarindus indica|Tamarind|Tamarindo|12-25|W:af|0|Feathery leaves with 20–40 small leaflets|Foglie piumose con 20–40 piccole foglioline|Dark grey, rough|Grigio scuro, ruvida|Brown pods with sweet-sour pulp|Baccelli bruni con polpa agrodolce|The pulp gives Worcestershire sauce its sour taste|La polpa dà il gusto aspro alla salsa Worcestershire|delonix regia
samanea saman|Rain tree|Albero della pioggia|15-25|W:sa|0|Leaves that fold up at night and before rain|Foglie che si chiudono di notte e prima della pioggia|Dark, furrowed|Scura, solcata|Dark sweet pods, 10–20 cm|Baccelli scuri e dolci, 10–20 cm|The crown can be over 50 metres wide|La chioma può superare i 50 metri di larghezza|albizia julibrissin
parkinsonia aculeata|Jerusalem thorn|Spina di Gerusalemme|3-9|M:mx|0|Long green ribbons with tiny leaflets that soon drop|Lunghi nastri verdi con foglioline minuscole che cadono presto|Green and smooth, with thorns|Verde e liscia, con spine|Light brown pods narrowed between the seeds|Baccelli bruno chiaro, strozzati tra i semi|Trunk and twigs are green and do the work of the leaves|Tronco e rametti sono verdi e lavorano al posto delle foglie|caragana arborescens
leucaena leucocephala|White leadtree|Leucena|5-15|W:mx|1|Feathery grey-green leaves|Foglie piumose grigio-verdi|Grey-brown with small pores|Grigio-bruna con piccoli pori|Bundles of flat brown pods|Fasci di baccelli piatti e bruni|White pompons; it spreads quickly in warm countries|Pompon bianchi; si diffonde in fretta nei paesi caldi|albizia julibrissin
cassia fistula|Golden shower tree|Cassia dorata|8-15|W:in|1|Leaves with 6–16 large oval leaflets|Foglie con 6–16 grandi foglioline ovali|Smooth and grey, rough with age|Liscia e grigia, ruvida con l'età|Black round pods like sticks, up to 60 cm|Baccelli neri e tondi come bastoni, fino a 60 cm|Golden flower chains; the national flower of Thailand|Catene di fiori dorati; è il fiore nazionale della Thailandia|laburnum anagyroides
maackia amurensis|Amur maackia|Maackia dell'Amur|6-12|P:ea|0|Leaves with 7–11 leaflets, silvery when they unfold|Foglie con 7–11 foglioline, argentee quando si aprono|Shiny bronze, peeling in thin curls|Bronzo lucido, a riccioli sottili|Flat pods, 3–5 cm|Baccelli piatti, 3–5 cm|Its unfolding leaves look frosted with silver|Le foglie che si aprono sembrano coperte di brina|cladrastis kentukea
laburnum watereri|Golden chain tree|Maggiociondolo ibrido|5-8|P:ga|2|Three oval leaflets|Tre foglioline ovali|Smooth, olive green|Liscia, verde oliva|Few small pods|Pochi piccoli baccelli|The garden laburnum, with flower chains up to 50 cm. All parts are very poisonous|Il maggiociondolo dei giardini, con grappoli fino a 50 cm. È tutto molto velenoso|laburnum anagyroides
genista aetnensis|Mount Etna broom|Ginestra dell'Etna|3-10|M:me|1|Almost leafless green rush-like twigs|Rametti verdi come giunchi, quasi senza foglie|Grey-brown, furrowed|Grigio-bruna, solcata|Small pods with two or three seeds|Piccoli baccelli con due o tre semi|A tree of brooms on the black lava of Etna|Una ginestra alta come un albero, sulla lava nera dell'Etna|spartium junceum
spartium junceum|Spanish broom|Ginestra odorosa|2-4|M:me|2|Green rush-like stems with few tiny leaves|Fusti verdi come giunchi, con poche foglie minuscole|Green, brown and cracked at the base|Verde, bruna e screpolata alla base|Flat dark pods, 5–8 cm|Baccelli piatti e scuri, 5–8 cm|Scented yellow flowers along Italian motorways in June. Poisonous|Fiori gialli profumati lungo le autostrade italiane a giugno. Velenosa|genista aetnensis
colutea arborescens|Bladder senna|Vescicaria|1-4|N:me|1|Leaves with 7–13 soft oval leaflets|Foglie con 7–13 foglioline ovali e morbide|Grey-brown, in strips|Grigio-bruna, a strisce|Pods blown up like balloons|Baccelli gonfi come palloncini|Squeeze a pod: it pops|Schiaccia un baccello: scoppia|caragana arborescens
magnolia denudata|Yulan magnolia|Magnolia yulan|6-15|P:ea|0|Broad leaves with a short sudden tip|Foglie larghe con una breve punta netta|Smooth and grey|Liscia e grigia|Pink cone-like fruits with red seeds|Frutti rosa a forma di pigna con semi rossi|Pure white goblets on bare branches in March|Calici bianchi sui rami nudi a marzo|magnolia soulangeana
magnolia liliiflora|Lily magnolia|Magnolia a fiore di giglio|2-4|P:ea|0|Oval leaves, wedge-shaped at the base|Foglie ovali, a cuneo alla base|Smooth, grey-brown|Liscia, grigio-bruna|Small cone-like fruits|Piccoli frutti a forma di pigna|Slim purple flowers, white inside, together with the leaves|Fiori viola e snelli, bianchi dentro, insieme alle foglie|magnolia soulangeana
magnolia obovata|Japanese bigleaf magnolia|Magnolia giapponese a foglie grandi|10-25|P:ea|0|Leaves up to 40 cm, in rosettes at the end of the twigs|Foglie fino a 40 cm, a rosetta in punta ai rametti|Smooth, grey|Liscia, grigia|Red cone-like fruits up to 20 cm|Frutti rossi a pigna, fino a 20 cm|Cream flowers as wide as a plate, smelling of melon|Fiori crema larghi come un piatto, che sanno di melone|magnolia tripetala
magnolia acuminata|Cucumber tree|Magnolia acuminata|15-25|P:ne|0|Large pointed leaves, 10–25 cm|Grandi foglie appuntite, 10–25 cm|Brown, furrowed, unlike other magnolias|Bruna e solcata, a differenza delle altre magnolie|Fruits like small cucumbers, green then red|Frutti come cetriolini, prima verdi poi rossi|The tallest and hardiest magnolia|La magnolia più alta e più resistente al freddo|liriodendron tulipifera
magnolia tripetala|Umbrella magnolia|Magnolia a ombrello|6-12|P:ne|0|Leaves up to 60 cm, arranged like an umbrella|Foglie fino a 60 cm, disposte a ombrello|Smooth, pale grey|Liscia, grigio chiaro|Pink-red cone-like fruits, 7–10 cm|Frutti rosa-rossi a pigna, 7–10 cm|Beautiful flowers with a bad smell|Bei fiori dal cattivo odore|magnolia obovata
magnolia macrophylla|Bigleaf magnolia|Magnolia a foglie grandi|8-15|P:ne|0|Leaves up to 80 cm with two ears at the base|Foglie fino a 80 cm con due orecchie alla base|Smooth, pale grey|Liscia, grigio chiaro|Round red fruits|Frutti rossi e tondi|The largest simple leaves of any hardy tree|Le foglie intere più grandi tra gli alberi resistenti al freddo|magnolia tripetala
magnolia virginiana|Sweetbay magnolia|Magnolia della Virginia|4-20|P:ne|0|Shiny leaves, blue-white below, partly evergreen|Foglie lucide, bianco-azzurre sotto, in parte sempreverdi|Smooth and grey|Liscia e grigia|Small red cone-like fruits|Piccoli frutti rossi a pigna|Small cream flowers with a strong lemon scent all summer|Piccoli fiori crema che profumano di limone tutta l'estate|laurus nobilis
magnolia loebneri|Loebner magnolia|Magnolia di Loebner|4-9|P:ga|0|Narrow oval leaves|Foglie ovali e strette|Smooth and grey|Liscia e grigia|Small twisted fruits with red seeds|Piccoli frutti contorti con semi rossi|A star magnolia grown into a tree, with 12–15 white or pink petals|Una magnolia stellata cresciuta ad albero, con 12–15 petali bianchi o rosa|magnolia stellata
magnolia sieboldii|Siebold's magnolia|Magnolia di Siebold|3-7|P:ea|0|Oval leaves, blue-green below|Foglie ovali, verde-azzurro sotto|Smooth, grey|Liscia, grigia|Pink fruits with orange seeds|Frutti rosa con semi arancioni|Hanging white cups with a crimson centre in early summer|Coppe bianche pendenti con centro cremisi a inizio estate|magnolia denudata
magnolia campbellii|Campbell's magnolia|Magnolia di Campbell|12-25|M:hi|0|Large oval leaves, 15–30 cm|Grandi foglie ovali, 15–30 cm|Smooth and grey|Liscia e grigia|Long cone-like fruits with red seeds|Lunghi frutti a pigna con semi rossi|Pink flowers as big as a soup plate. Famous at the gardens of Lake Maggiore|Fiori rosa grandi come un piatto fondo. Famosa nei giardini del Lago Maggiore|magnolia soulangeana
liriodendron chinense|Chinese tulip tree|Albero dei tulipani cinese|15-35|P:ea|0|Leaves with a deep waist, as if cut with scissors|Foglie con una vita molto stretta, come tagliate con le forbici|Grey, furrowed|Grigia, solcata|Upright cones of winged seeds|Coni eretti di semi alati|Deeper cut leaves and smaller flowers than the American one, without orange|Foglie più incise e fiori più piccoli di quello americano, senza arancione|liriodendron tulipifera
asimina triloba|Pawpaw|Asimina|3-9|P:ne|1|Large hanging leaves, 15–30 cm, widest near the tip|Grandi foglie pendenti, 15–30 cm, più larghe verso la punta|Smooth, grey-brown|Liscia, grigio-bruna|Soft green-yellow fruits that taste of banana and mango|Frutti morbidi giallo-verdi che sanno di banana e mango|Tropical taste, but it survives -25 °C|Sapore tropicale, ma resiste a -25 °C|diospyros kaki
cornus controversa|Wedding cake tree|Corniolo controverso|8-15|P:ea|0|Oval leaves that alternate, with curved veins|Foglie ovali alterne, a nervature curve|Smooth, grey, finely furrowed|Liscia, grigia, solchi sottili|Blue-black berries|Bacche blu-nere|Flat tiers like a wedding cake, white-edged in 'Variegata'|Piani orizzontali come una torta nuziale, bordati di bianco in 'Variegata'|cornus alternifolia
cornus alternifolia|Pagoda dogwood|Corniolo a foglie alterne|3-8|P:ne|0|Alternate leaves gathered at the end of the twigs|Foglie alterne raccolte in punta ai rametti|Smooth, green to red-brown|Liscia, da verde a bruno-rossa|Blue-black berries on red stalks|Bacche blu-nere su peduncoli rossi|Almost all other dogwoods have leaves in pairs|Quasi tutti gli altri cornioli hanno foglie a coppie|cornus controversa
cornus nuttallii|Pacific dogwood|Corniolo del Pacifico|6-15|P:nw|0|Oval leaves in pairs, red in autumn|Foglie ovali a coppie, rosse in autunno|Smooth, grey|Liscia, grigia|Dense clusters of red berries|Fitti gruppi di bacche rosse|Four to eight white 'petals' as wide as a hand|Da quattro a otto 'petali' bianchi larghi come una mano|cornus florida
cornus officinalis|Japanese cornel|Corniolo officinale|4-8|P:ea|0|Oval leaves with rusty tufts in the corners of the veins below|Foglie ovali con ciuffi color ruggine agli angoli delle nervature sotto|Peels in orange-brown flakes|Si stacca a scaglie bruno-aranciate|Shiny red fruits like small olives|Frutti rossi e lucidi come piccole olive|Like a cornelian cherry, but the trunk peels|Come il corniolo, ma il tronco si sfoglia|cornus mas
cornus alba|Red-barked dogwood|Corniolo bianco|2-3|P:si|0|Oval leaves in pairs, often edged with white|Foglie ovali a coppie, spesso bordate di bianco|Twigs bright coral red in winter|Rametti rosso corallo in inverno|White to bluish berries|Bacche da bianche ad azzurrine|The red winter twigs you see in parks and car parks|I rametti rossi d'inverno che si vedono in parchi e parcheggi|cornus sericea
cornus sericea|Red osier dogwood|Corniolo stolonifero|2-3|I:na|0|Oval leaves in pairs, pale below|Foglie ovali a coppie, chiare sotto|Dark red twigs; yellow-green in 'Flaviramea'|Rametti rosso scuro; giallo-verdi in 'Flaviramea'|White berries|Bacche bianche|It spreads with runners along rivers and pushes out native plants|Si allarga con gli stoloni lungo i fiumi e scaccia le piante autoctone|cornus alba
aesculus flava|Yellow buckeye|Ippocastano giallo|15-25|P:ne|1|Five leaflets on short stalks, orange in autumn|Cinque foglioline con picciolo corto, arancioni in autunno|Grey-brown, in large scales|Grigio-bruna, a grandi scaglie|Smooth husks without spines, with 1–2 nuts|Ricci lisci senza spine, con 1–2 castagne|Pale yellow flowers. The leafminer moth leaves it alone|Fiori giallo pallido. La farfallina minatrice lo lascia in pace|aesculus hippocastanum
aesculus pavia|Red buckeye|Pavia rossa|3-8|P:ne|1|Five slim shiny leaflets|Cinque foglioline sottili e lucide|Smooth, grey-brown|Liscia, grigio-bruna|Smooth husks with shiny nuts|Ricci lisci con castagne lucide|Narrow red flowers that hardly open|Fiori rossi e stretti che si aprono appena|aesculus carnea
aesculus parviflora|Bottlebrush buckeye|Ippocastano a fiori piccoli|2-4|P:ne|1|Five to seven leaflets, bronze when young|Cinque-sette foglioline, bronzee da giovani|Smooth, grey|Liscia, grigia|Smooth husks, seldom formed|Ricci lisci, rari|A wide shrub with white flower brushes in July|Un largo arbusto con spazzole di fiori bianchi a luglio|aesculus pavia
aesculus indica|Indian horse chestnut|Ippocastano dell'Himalaya|10-25|P:hi|1|Seven slim leaflets on stalks, bronze in spring|Sette foglioline sottili con picciolo, bronzee in primavera|Grey, smooth, then in strips|Grigia, liscia, poi a strisce|Husks without spines, dark nuts|Ricci senza spine, castagne scure|It flowers a month after the common horse chestnut|Fiorisce un mese dopo l'ippocastano comune|aesculus hippocastanum
aesculus glabra|Ohio buckeye|Ippocastano dell'Ohio|8-15|P:ne|1|Five leaflets that smell bad when crushed|Cinque foglioline di cattivo odore se strofinate|Grey, corky, in plates|Grigia, sugherosa, a placche|Slightly prickly husks|Ricci un po' spinosi|The state tree of Ohio; people carry its nut as a lucky charm|L'albero simbolo dell'Ohio; la sua castagna si porta in tasca come portafortuna|aesculus flava
xanthoceras sorbifolium|Yellowhorn|Xanthoceras|3-7|P:ea|0|Leaves with 9–17 toothed leaflets, like a rowan|Foglie con 9–17 foglioline dentate, come il sorbo|Grey-brown, furrowed|Grigio-bruna, solcata|Green round capsules with seeds like peas|Capsule tonde e verdi con semi come piselli|White flowers with a centre that turns from yellow to red|Fiori bianchi con il centro che passa dal giallo al rosso|koelreuteria paniculata
litchi chinensis|Lychee|Litchi|8-20|W:ea|0|Leaves with 4–8 leathery shiny leaflets|Foglie con 4–8 foglioline coriacee e lucide|Smooth, grey-black|Liscia, nero-grigia|Red rough-skinned fruits with white flesh|Frutti rossi dalla buccia ruvida e polpa bianca|The young leaves are coppery red|Le foglie giovani sono rosso rame|nephelium lappaceum
nephelium lappaceum|Rambutan|Rambutan|10-20|W:se|0|Leaves with 2–8 oval leaflets|Foglie con 2–8 foglioline ovali|Grey-brown, smooth|Grigio-bruna, liscia|Red fruits covered with soft hairs|Frutti rossi coperti di peli morbidi|A lychee with a wild hairstyle|Un litchi spettinato|litchi chinensis
pistacia lentiscus|Mastic tree|Lentisco|1-5|M:me|0|Evergreen leaves with 8–12 leaflets and a winged stalk, no end leaflet|Foglie sempreverdi con 8–12 foglioline e picciolo alato, senza quella finale|Grey, scaly, with scented resin|Grigia, a scaglie, con resina profumata|Small red berries that turn black|Piccole bacche rosse che diventano nere|Strong resin smell; the Greek chewing gum mastiha comes from it|Forte odore di resina; ne viene la mastice greca da masticare|pistacia terebinthus
pistacia terebinthus|Terebinth|Terebinto|2-6|M:me|0|Leaves with 5–11 shiny leaflets, red in autumn|Foglie con 5–11 foglioline lucide, rosse in autunno|Grey-brown, cracked|Grigio-bruna, screpolata|Small red berries that turn blue-brown|Piccole bacche rosse che diventano bruno-azzurre|Often with horn-shaped galls full of aphids|Spesso ha galle a forma di corno piene di afidi|pistacia lentiscus
pistacia vera|Pistachio|Pistacchio|4-9|M:ca|0|Leaves with three to five large leathery leaflets|Foglie con tre-cinque grandi foglioline coriacee|Grey, rough|Grigia, ruvida|Clusters of reddish fruits with the pistachio inside|Grappoli di frutti rossastri con dentro il pistacchio|Male and female trees: only the female ones bear nuts|Alberi maschi e femmine: solo le femmine fanno pistacchi|pistacia terebinthus
pistacia chinensis|Chinese pistache|Pistacchio cinese|10-20|P:ea|0|Leaves with 10–16 slim leaflets, blazing red in autumn|Foglie con 10–16 foglioline sottili, rosso fuoco in autunno|Grey, flaking, salmon pink below|Grigia, a scaglie, rosa salmone sotto|Tiny red and blue berries|Minuscole bacche rosse e azzurre|A street tree for hot cities|Un albero da viale per città calde|ailanthus altissima
rhus coriaria|Tanner's sumac|Sommacco siciliano|1-4|M:me|1|Leaves with 9–15 coarsely toothed soft leaflets|Foglie con 9–15 foglioline morbide a denti grossi|Brown, hairy when young|Bruna, pelosa da giovane|Dense clusters of dark red hairy berries|Fitti grappoli di bacche pelose rosso scuro|The ground berries are the sour spice sumac|Le bacche macinate sono la spezia acidula sommacco|rhus typhina
schinus molle|Peruvian pepper tree|Falso pepe|5-15|M:sa|1|Hanging leaves with many narrow leaflets that smell of pepper|Foglie pendenti con molte foglioline strette che sanno di pepe|Brown, rough, peeling in strips|Bruna, ruvida, si stacca a strisce|Hanging clusters of pink berries|Grappoli pendenti di bacche rosa|It weeps like a willow along southern seafronts|Piange come un salice sui lungomari del sud|pistacia lentiscus
schinus terebinthifolia|Brazilian pepper tree|Pepe rosa|3-10|M:sa|1|Leaves with 5–9 broad shiny leaflets|Foglie con 5–9 foglioline larghe e lucide|Grey, furrowed|Grigia, solcata|Dense clusters of bright red berries|Fitti grappoli di bacche rosso vivo|Pink peppercorns are its dried berries|Il pepe rosa in grani sono le sue bacche secche|schinus molle
mangifera indica|Mango|Mango|10-30|W:in|1|Long leathery leaves, coppery red when young|Lunghe foglie coriacee, rosso rame da giovani|Dark grey, cracked|Grigio scuro, screpolata|The mangoes hang on long strings|I manghi pendono da lunghi fili|The sap can irritate the skin like poison ivy|La linfa può irritare la pelle|persea americana
anacardium occidentale|Cashew|Anacardio|5-12|W:sa|1|Round-tipped leathery leaves|Foglie coriacee dalla punta tonda|Grey-brown, cracked|Grigio-bruna, screpolata|A red or yellow 'apple' with the nut hanging below|Una 'mela' rossa o gialla con la noce appesa sotto|The raw shell burns the skin: never open it by hand|Il guscio crudo ustiona la pelle: mai aprirlo con le mani|mangifera indica
toxicodendron vernicifluum|Lacquer tree|Albero della lacca|8-20|P:ea|2|Leaves with 7–19 leaflets, red in autumn|Foglie con 7–19 foglioline, rosse in autunno|Grey, cracked, with milky sap|Grigia, screpolata, con lattice|Hanging clusters of small yellowish berries|Grappoli pendenti di piccole bacche giallastre|Don't touch: the sap causes severe rashes|Non toccarlo: la linfa causa forti irritazioni della pelle|rhus typhina
phellodendron amurense|Amur cork tree|Albero del sughero dell'Amur|8-15|P:ea|0|Leaves in pairs with 5–13 leaflets, yellow in autumn|Foglie a coppie con 5–13 foglioline, gialle in autunno|Soft, corky, deeply furrowed; bright yellow inside|Morbida, sugherosa, a solchi profondi; giallo vivo all'interno|Black aromatic berries|Bacche nere e aromatiche|Press the bark: it gives way like a bottle cork|Premi la corteccia: cede come un tappo di sughero|tetradium daniellii
tetradium daniellii|Bee-bee tree|Albero del miele|8-15|P:ea|0|Leaves in pairs with 7–11 shiny leaflets|Foglie a coppie con 7–11 foglioline lucide|Smooth and grey like a beech|Liscia e grigia come il faggio|Red pods with shiny black seeds|Piccoli frutti rossi con semi neri e lucidi|In August, when little else flowers, it hums with bees|Ad agosto, quando fiorisce poco altro, ronza di api|phellodendron amurense
ptelea trifoliata|Hop tree|Ptelea|3-8|P:ne|0|Three leaflets that smell of hops when crushed|Tre foglioline che sanno di luppolo se strofinate|Red-brown, smooth, warty|Bruno-rossa, liscia, verrucosa|Round flat winged fruits like coins|Frutti alati, tondi e piatti come monete|The fruits look like large elm seeds|I frutti sembrano grandi semi di olmo|laburnum anagyroides
zanthoxylum simulans|Sichuan pepper|Pepe di Sichuan|2-6|P:ea|0|Leaves with 7–11 leaflets and prickles on the stalk|Foglie con 7–11 foglioline e spine sul picciolo|Grey with large knobbly thorns|Grigia con grosse spine a bottone|Small red-brown warty husks|Piccoli gusci verrucosi bruno-rossi|The husks make your tongue tingle|I gusci fanno formicolare la lingua|xanthoceras sorbifolium
citrus limon|Lemon|Limone|3-6|M:ga|0|Oval pointed leaves that smell of lemon, reddish when young|Foglie ovali e appuntite che sanno di limone, rossastre da giovani|Grey, smooth; thorny twigs|Grigia, liscia; rametti spinosi|Lemons, often together with flowers|Limoni, spesso insieme ai fiori|Flowers violet outside; those of the orange are white|Fiori viola all'esterno; quelli dell'arancio sono bianchi|citrus medica
citrus sinensis|Sweet orange|Arancio dolce|4-9|M:ga|0|Dark shiny leaves with a narrowly winged stalk|Foglie scure e lucide con picciolo appena alato|Grey-brown, smooth|Grigio-bruna, liscia|Oranges, ripe in winter|Arance, mature d'inverno|Bitter orange has a broad wing on the leaf stalk|L'arancio amaro ha un'ala larga sul picciolo|citrus aurantium
citrus aurantium|Bitter orange|Arancio amaro|4-9|M:ga|0|Leaves with a broad heart-shaped wing on the stalk|Foglie con una larga ala a cuore sul picciolo|Grey-green, with thorns|Grigio-verde, con spine|Rough orange fruits, bitter and sour|Frutti arancioni e ruvidi, amari e aspri|The orange trees along streets in Seville and Rome|Gli aranci lungo le strade di Siviglia e Roma|citrus sinensis
citrus reticulata|Mandarin|Mandarino|2-6|M:ga|0|Slim small leaves with a hardly winged stalk|Foglie piccole e sottili, picciolo quasi senza ali|Grey-brown, smooth|Grigio-bruna, liscia|Flat fruits that peel easily|Frutti schiacciati facili da sbucciare|Narrower leaves than an orange|Foglie più strette di quelle dell'arancio|citrus sinensis
citrus paradisi|Grapefruit|Pompelmo|5-10|M:ga|0|Large leaves with a broadly winged stalk|Foglie grandi con picciolo molto alato|Grey, smooth|Grigia, liscia|Yellow or pink fruits in clusters like grapes|Frutti gialli o rosa a grappoli come l'uva|A cross between orange and pomelo. It changes the effect of many medicines|Un incrocio tra arancio e pomelo. Cambia l'effetto di molti medicinali|citrus sinensis
citrus medica|Citron|Cedro|2-5|M:in|0|Long leaves with a round tip and no winged stalk|Foglie lunghe dalla punta tonda e picciolo senza ali|Grey, with long thorns|Grigia, con lunghe spine|Very large bumpy yellow fruits, mostly peel|Frutti gialli molto grandi e bitorzoluti, quasi solo scorza|Its peel becomes the candied citron in panettone|La sua scorza diventa il cedro candito del panettone|citrus limon
citrus japonica|Kumquat|Kumquat|2-4|M:ea|0|Small dark leaves, paler below|Piccole foglie scure, più chiare sotto|Grey-green, smooth|Grigio-verde, liscia|Orange fruits as big as an olive, eaten with the peel|Frutti arancioni grandi come un'oliva, si mangiano con la buccia|One of the hardiest citrus fruits in pots|Tra gli agrumi in vaso più resistenti|citrus reticulata
toona sinensis|Chinese mahogany|Cedrela|10-20|P:ea|0|Leaves with 10–22 leaflets that smell of onion; pink when young in 'Flamingo'|Foglie con 10–22 foglioline che sanno di cipolla; rosa da giovani in 'Flamingo'|Brown, peeling in long strips|Bruna, si stacca in lunghe strisce|Capsules that open into woody stars|Capsule che si aprono a stella legnosa|Like a tree of heaven, but the smell is of onion soup|Come un ailanto, ma sa di zuppa di cipolle|ailanthus altissima
swietenia macrophylla|Big-leaf mahogany|Mogano|30-45|W:mx|0|Leaves with 6–12 large shiny leaflets|Foglie con 6–12 grandi foglioline lucide|Dark, rough, in scales|Scura, ruvida, a scaglie|Woody capsules as big as a fist, with winged seeds|Capsule legnose grandi come un pugno, con semi alati|Prized red wood; trade in it is controlled worldwide|Legno rosso pregiato; il suo commercio è controllato in tutto il mondo|toona sinensis
azadirachta indica|Neem|Neem|12-20|W:in|1|Leaves with 20–30 curved toothed leaflets|Foglie con 20–30 foglioline curve e dentate|Dark, cracked|Scura, screpolata|Yellow fruits like small olives|Frutti gialli come piccole olive|Its oil is used against insects in gardens|Il suo olio si usa contro gli insetti nell'orto|melia azedarach
fraxinus americana|White ash|Frassino bianco|18-30|P:ne|0|Leaves with 5–9 stalked leaflets, whitish below, yellow to violet in autumn|Foglie con 5–9 foglioline con picciolo, biancastre sotto, dal giallo al viola in autunno|Grey, in a pattern of diamonds|Grigia, con un disegno a rombi|Winged seeds whose wing starts at the tip of the seed|Semi alati la cui ala parte dalla punta del seme|Baseball bats are made from its wood|Con il suo legno si fanno le mazze da baseball|fraxinus pennsylvanica
fraxinus pennsylvanica|Red ash|Frassino rosso|12-25|P:ne|0|Leaves with 5–9 leaflets, green and often downy below|Foglie con 5–9 foglioline, verdi e spesso pelose sotto|Grey-brown, in narrow ridges|Grigio-bruna, a creste strette|Slim winged seeds|Semi alati sottili|Brown buds; the common ash has black ones|Gemme brune; il frassino comune le ha nere|fraxinus excelsior
phillyrea latifolia|Mock privet|Ilatro|3-8|M:me|0|Small stiff shiny evergreen leaves in pairs|Piccole foglie rigide e lucide sempreverdi, a coppie|Grey, smooth, in small plates with age|Grigia, liscia, a piccole placche con l'età|Small blue-black berries|Piccole bacche blu-nere|From afar like a holm oak, but the leaves sit in pairs|Da lontano sembra un leccio, ma le foglie sono a coppie|quercus ilex
chionanthus virginicus|White fringetree|Albero della neve|3-8|P:ne|0|Large oval leaves in pairs, yellow in autumn|Grandi foglie ovali a coppie, gialle in autunno|Grey-brown, scaly|Grigio-bruna, a scaglie|Dark blue fruits like olives|Frutti blu scuro come olive|White flowers like shredded paper|Fiori bianchi come carta tagliuzzata|chionanthus retusus
chionanthus retusus|Chinese fringetree|Albero della neve cinese|4-15|P:ea|0|Small shiny oval leaves in pairs|Piccole foglie ovali e lucide a coppie|Peels in curls, grey-brown|Si stacca a riccioli, grigio-bruna|Blue-black fruits like small olives|Frutti blu-neri come piccole olive|In May it looks covered in fresh snow|A maggio sembra coperto di neve fresca|chionanthus virginicus
ligustrum japonicum|Japanese privet|Ligustro giapponese|2-5|M:ea|1|Thick shiny evergreen leaves in pairs, 4–8 cm|Foglie spesse, lucide e sempreverdi a coppie, 4–8 cm|Grey-brown, smooth with pores|Grigio-bruna, liscia con pori|Black berries|Bacche nere|Smaller, thicker leaves than the Chinese privet|Foglie più piccole e spesse del ligustro lucido|ligustrum lucidum
ligustrum ovalifolium|Garden privet|Ligustro da siepe|2-5|P:ea|1|Oval shiny leaves in pairs, partly evergreen; yellow-edged in 'Aureum'|Foglie ovali e lucide a coppie, in parte sempreverdi; bordate di giallo in 'Aureum'|Grey, smooth|Grigia, liscia|Shiny black berries|Bacche nere e lucide|The usual privet hedge. The wild one has narrower leaves|La comune siepe di ligustro. Quello selvatico ha foglie più strette|ligustrum vulgare
syringa reticulata|Japanese tree lilac|Lillà del Giappone|6-10|P:ea|0|Broad oval leaves in pairs|Foglie larghe e ovali a coppie|Shiny red-brown with horizontal lines, like a cherry|Bruno-rossa lucida con linee orizzontali, come un ciliegio|Small dry capsules|Piccole capsule secche|Cream flower heads in June, a month after the other lilacs|Infiorescenze crema a giugno, un mese dopo gli altri lillà|syringa vulgaris
osmanthus heterophyllus|Holly olive|Osmanto a foglie d'agrifoglio|2-6|P:ea|0|Spiny holly-like leaves in pairs; old plants have smooth ones|Foglie spinose simili all'agrifoglio, a coppie; le piante vecchie le hanno lisce|Grey, smooth|Grigia, liscia|Blue-black berries|Bacche blu-nere|Leaves in pairs: holly leaves alternate|Foglie a coppie: quelle dell'agrifoglio sono alterne|ilex aquifolium
catalpa speciosa|Northern catalpa|Catalpa del Nord|15-25|P:ne|0|Large heart-shaped leaves with a long tip, without bad smell|Grandi foglie a cuore con punta lunga, senza cattivo odore|Grey-brown, furrowed|Grigio-bruna, solcata|Long thick pods like cigars, up to 45 cm|Lunghi baccelli grossi come sigari, fino a 45 cm|Taller, with larger flowers and thicker pods than the common catalpa|Più alta, con fiori più grandi e baccelli più grossi della catalpa comune|catalpa bignonioides
catalpa ovata|Yellow catalpa|Catalpa cinese|6-12|P:ea|0|Broad leaves with three to five pointed corners|Foglie larghe con tre-cinque angoli appuntiti|Grey-brown, cracked|Grigio-bruna, screpolata|Thin pods, 20–30 cm|Baccelli sottili, 20–30 cm|Small yellowish flowers; those of the common catalpa are white|Piccoli fiori giallastri; quelli della catalpa comune sono bianchi|catalpa bignonioides
jacaranda mimosifolia|Jacaranda|Jacaranda|8-15|M:sa|0|Fern-like leaves with hundreds of tiny leaflets|Foglie come felci con centinaia di minuscole foglioline|Grey-brown, smooth, then scaly|Grigio-bruna, liscia, poi a scaglie|Flat woody capsules like castanets|Capsule legnose e piatte come nacchere|Whole streets turn blue-violet in Lisbon and Palermo in early summer|A inizio estate intere strade di Lisbona e Palermo diventano blu-viola|albizia julibrissin
handroanthus impetiginosus|Pink ipê|Lapacho rosa|10-30|W:sa|0|Leaves like a hand with five leaflets|Foglie a mano con cinque foglioline|Grey, furrowed|Grigia, solcata|Long thin pods|Baccelli lunghi e sottili|Pink balls of flowers on bare branches|Palle di fiori rosa sui rami nudi|jacaranda mimosifolia
spathodea campanulata|African tulip tree|Albero dei tulipani africano|10-25|W:af|0|Leaves with 9–15 large leaflets|Foglie con 9–15 grandi foglioline|Pale grey-brown, smooth|Grigio-bruna chiara, liscia|Boat-shaped pods with winged seeds|Capsule a barchetta con semi alati|Orange-red cups; the closed buds squirt water|Coppe rosso-arancio; i boccioli chiusi spruzzano acqua|delonix regia
kigelia africana|Sausage tree|Albero delle salsicce|8-20|W:af|1|Leaves with 7–9 stiff leaflets|Foglie con 7–9 foglioline rigide|Grey, smooth, peeling|Grigia, liscia, si sfoglia|Fruits like huge sausages, up to 1 m and 7 kg|Frutti come enormi salsicce, fino a 1 m e 7 kg|The fruits hang on long ropes. Unripe they are poisonous|I frutti pendono da lunghe corde. Acerbi sono velenosi|spathodea campanulata
arbutus andrachne|Greek strawberry tree|Corbezzolo greco|3-10|M:me|0|Oval evergreen leaves with mostly smooth edges|Foglie ovali sempreverdi, di solito dal bordo liscio|Smooth, orange-red, peeling every summer|Liscia, rosso-aranciata, si sfoglia ogni estate|Small orange berries|Piccole bacche arancioni|It flowers in spring; the common strawberry tree in autumn|Fiorisce in primavera; il corbezzolo comune in autunno|arbutus unedo
arbutus menziesii|Pacific madrone|Corbezzolo del Pacifico|10-25|P:nw|0|Large oval leathery leaves, blue-grey below|Grandi foglie ovali e coriacee, grigio-azzurre sotto|Red-brown, peels to a smooth green skin|Bruno-rossa, si sfoglia e scopre una pelle liscia e verde|Clusters of small orange-red berries|Grappoli di piccole bacche rosso-aranciate|The new bark is smooth and cool: Americans call it the refrigerator tree|La corteccia nuova è liscia e fresca al tatto|arbutus andrachne
oxydendrum arboreum|Sourwood|Albero dell'acetosella|5-15|P:ne|0|Long pointed sour-tasting leaves, deep red in autumn|Foglie lunghe e appuntite dal gusto acido, rosso scuro in autunno|Grey, deeply cracked|Grigia, a fessure profonde|Small dry capsules on drooping sprays|Piccole capsule secche su rametti ricadenti|White sprays like lily of the valley in July|A luglio spighe bianche come mughetti|nyssa sylvatica
rhododendron ponticum|Common rhododendron|Rododendro pontico|2-6|P:wa|2|Long leathery dark evergreen leaves|Lunghe foglie scure e coriacee sempreverdi|Grey-brown, thin|Grigio-bruna, sottile|Dry capsules|Capsule secche|Violet flowers in June. The honey can be poisonous too|Fiori viola a giugno. Anche il miele può essere velenoso|prunus laurocerasus
rhododendron arboreum|Tree rhododendron|Rododendro arboreo|6-15|M:hi|2|Long leathery leaves, silvery or brown below|Lunghe foglie coriacee, argentee o brune sotto|Red-brown, flaking|Bruno-rossa, a scaglie|Dry capsules|Capsule secche|Blood-red flowers; the national flower of Nepal|Fiori rosso sangue; è il fiore nazionale del Nepal|rhododendron ponticum
kalmia latifolia|Mountain laurel|Kalmia|2-6|P:ne|2|Leathery shiny evergreen leaves|Foglie coriacee e lucide sempreverdi|Brown, in thin strips|Bruna, a strisce sottili|Small round dry capsules|Piccole capsule tonde e secche|Pink buds like cake decorations. Very poisonous|Boccioli rosa come decorazioni di zucchero. Molto velenoso|rhododendron ponticum
stewartia pseudocamellia|Japanese stewartia|Stewartia|5-12|P:ea|0|Oval leaves, orange and red in autumn|Foglie ovali, arancioni e rosse in autunno|Peels in patches of grey, orange and pink|Si stacca a chiazze grigie, arancioni e rosa|Woody pointed capsules|Capsule legnose e appuntite|White camellia-like flowers in July and a painted trunk|Fiori bianchi da camelia a luglio e un tronco dipinto|parrotia persica
camellia sinensis|Tea plant|Pianta del tè|1-5|M:ea|0|Leathery shiny toothed evergreen leaves|Foglie coriacee, lucide e dentate, sempreverdi|Grey-brown, smooth|Grigio-bruna, liscia|Capsules with one to four round seeds|Capsule con uno-quattro semi tondi|Green and black tea come from this one plant. It grows on Monte Verità in Ticino|Tè verde e tè nero vengono da questa stessa pianta. Cresce al Monte Verità, in Ticino|camellia sasanqua
camellia sasanqua|Sasanqua camellia|Camelia sasanqua|2-5|P:ea|0|Small shiny evergreen leaves, 3–7 cm|Piccole foglie lucide sempreverdi, 3–7 cm|Smooth, grey-brown|Liscia, grigio-bruna|Small round capsules|Piccole capsule tonde|It flowers in autumn and drops its petals one by one|Fiorisce in autunno e perde i petali uno a uno|camellia japonica
franklinia alatamaha|Franklin tree|Franklinia|3-7|P:ne|0|Long shiny leaves, red in autumn|Foglie lunghe e lucide, rosse in autunno|Grey with pale lines|Grigia con linee chiare|Round woody capsules|Capsule legnose e tonde|Extinct in the wild since 1803: all living trees come from one garden|Estinta in natura dal 1803: tutte vengono da un solo giardino|stewartia pseudocamellia
styrax japonicus|Japanese snowbell|Storace giapponese|5-9|P:ea|1|Small shiny oval leaves|Piccole foglie ovali e lucide|Dark grey with orange cracks|Grigio scuro con fessure arancioni|Small grey egg-shaped fruits|Piccoli frutti grigi a forma di uovo|White bells hang below the branches in June|A giugno campanelle bianche pendono sotto i rami|halesia carolina
styrax officinalis|Snowdrop bush|Storace|2-6|M:me|1|Round soft leaves, white below|Foglie tonde e morbide, bianche sotto|Grey, smooth|Grigia, liscia|White woolly fruits like cherries|Frutti bianchi e lanosi come ciliegie|In Italy it grows wild around Tivoli near Rome|In Italia cresce spontaneo vicino a Tivoli|cydonia oblonga
halesia carolina|Silverbell|Albero dei bucaneve|6-12|P:ne|0|Oval pointed leaves, yellow in autumn|Foglie ovali e appuntite, gialle in autunno|Grey with pale stripes|Grigia con strisce chiare|Fruits with four wings|Frutti con quattro ali|White bells in April and four-winged fruits|Campanelle bianche ad aprile e frutti a quattro ali|styrax japonicus
pterostyrax hispidus|Epaulette tree|Pterostirace|6-12|P:ea|0|Large finely toothed leaves, up to 17 cm|Grandi foglie a denti fini, fino a 17 cm|Pale grey-brown, peeling|Grigio-bruna chiara, si sfoglia|Hairy ribbed fruits in long tassels|Frutti pelosi e scanalati in lunghe nappe|White fringes hang like the epaulettes of a uniform|Le frange bianche pendono come le spalline di una divisa|halesia carolina
hamamelis virginiana|Witch hazel|Amamelide|3-6|P:ne|0|Broad wavy leaves like a hazel's, yellow in autumn|Foglie larghe e ondulate come il nocciolo, gialle in autunno|Smooth, grey-brown|Liscia, grigio-bruna|Woody capsules that shoot out their seeds|Capsule legnose che lanciano i semi|Yellow spider flowers in October, as the leaves fall|Fiori gialli a ragnetto a ottobre, mentre cadono le foglie|hamamelis intermedia
hamamelis intermedia|Hybrid witch hazel|Amamelide ibrido|2-4|P:ga|0|Broad leaves with a lopsided base, orange in autumn|Foglie larghe dalla base asimmetrica, arancioni in autunno|Smooth and grey|Liscia e grigia|Small woody capsules|Piccole capsule legnose|Yellow, orange or red ribbons in January, even in the snow|Nastrini gialli, arancioni o rossi a gennaio, anche nella neve|hamamelis virginiana
liquidambar orientalis|Oriental sweetgum|Storace orientale|10-25|M:wa|0|Small leaves with five lobes that have lobes themselves|Foglie piccole con cinque lobi a loro volta lobati|Dark, in thick plates|Scura, a placche spesse|Small spiky balls|Piccole palline spinose|It grows wild only in south-west Turkey and on Rhodes|Cresce spontaneo solo nel sud-ovest della Turchia e a Rodi|liquidambar styraciflua
liquidambar formosana|Formosan gum|Liquidambar di Formosa|15-30|P:ea|0|Leaves with three lobes, violet when young|Foglie con tre lobi, violette da giovani|Grey, cracked|Grigia, screpolata|Balls with soft bristles|Palline con setole morbide|Three lobes instead of five|Tre lobi invece di cinque|liquidambar styraciflua
eucommia ulmoides|Hardy rubber tree|Albero della guttaperca|10-18|P:ea|0|Shiny elm-like leaves|Foglie lucide simili all'olmo|Grey-brown, furrowed|Grigio-bruna, solcata|Flat winged seeds|Semi piatti e alati|Tear a leaf slowly: the halves hang together by rubber threads|Strappa piano una foglia: le metà restano unite da fili di gomma|ulmus glabra
idesia polycarpa|Igiri tree|Idesia|8-15|P:ea|0|Large heart-shaped leaves on long red stalks|Grandi foglie a cuore su lunghi piccioli rossi|Smooth, grey-white with pores|Liscia, bianco-grigia con pori|Long clusters of red berries, like grapes|Lunghi grappoli di bacche rosse, come l'uva|The berries stay on the bare tree in winter|Le bacche restano sull'albero nudo in inverno|catalpa bignonioides
hovenia dulcis|Japanese raisin tree|Albero dell'uva passa|8-20|P:ea|0|Broad oval leaves with three main veins|Foglie larghe e ovali con tre nervature principali|Grey, furrowed|Grigia, solcata|Swollen twisted fruit stalks that taste of raisins|Peduncoli gonfi e contorti che sanno di uva passa|You eat the stalk, not the fruit|Si mangia il peduncolo, non il frutto|ziziphus jujuba
ziziphus jujuba|Jujube|Giuggiolo|4-10|M:ea|0|Small shiny leaves with three veins, in neat rows|Piccole foglie lucide con tre nervature, in file ordinate|Dark, deeply cracked; thorny twigs|Scura, a fessure profonde; rametti spinosi|Red-brown fruits like dates, with an apple taste|Frutti bruno-rossi come datteri, dal gusto di mela|'Brodo di giuggiole', the Italian phrase for bliss, comes from its liqueur|Da qui viene il 'brodo di giuggiole'|paliurus spina-christi
paliurus spina-christi|Christ's thorn|Marruca|2-4|M:me|0|Small leaves with three veins and two thorns at the base, one hooked|Piccole foglie con tre nervature e due spine alla base, una a uncino|Grey-brown, smooth|Grigio-bruna, liscia|Dry fruits like tiny flying saucers|Frutti secchi come minuscoli dischi volanti|The round winged fruits look like little hats|I frutti tondi e alati sembrano cappellini|ziziphus jujuba
rhamnus alaternus|Mediterranean buckthorn|Alaterno|1-5|M:me|1|Leathery shiny evergreen leaves with a pale edge, alternate|Foglie coriacee e lucide sempreverdi con bordo chiaro, alterne|Dark grey-brown, cracked|Grigio-bruna scura, screpolata|Red berries that turn black|Bacche rosse che diventano nere|Crushed leaves smell unpleasant|Le foglie strofinate hanno un odore sgradevole|phillyrea latifolia
rhamnus alpina|Alpine buckthorn|Ranno alpino|1-3|N:al|1|Leaves with 9–20 pairs of straight parallel veins|Foglie con 9–20 paia di nervature dritte e parallele|Grey-brown, smooth|Grigio-bruna, liscia|Small black berries|Piccole bacche nere|Count the veins: no other local shrub has so many|Conta le nervature: nessun altro arbusto di qui ne ha tante|rhamnus cathartica
elaeagnus umbellata|Autumn olive|Eleagno ombrellato|2-5|P:ea|0|Oval leaves, silvery below|Foglie ovali, argentee sotto|Grey-brown, with some thorns|Grigio-bruna, con qualche spina|Red berries speckled with silver|Bacche rosse punteggiate d'argento|Tart berries, good for jam|Bacche acidule, buone per la marmellata|elaeagnus angustifolia
elaeagnus submacrophylla|Ebbinge's silverberry|Eleagno di Ebbinge|2-5|P:ga|0|Leathery evergreen leaves, silvery scales below|Foglie coriacee sempreverdi, con squame argentee sotto|Brown, scaly twigs|Bruna, rametti squamosi|Orange-red fruits in spring|Frutti rosso-aranciati in primavera|Tiny hidden flowers scent the hedge in October|Fiorellini nascosti profumano la siepe a ottobre|elaeagnus umbellata
euonymus latifolius|Broad-leaved spindle|Fusaggine maggiore|2-5|N:eu|2|Larger, broader leaves than the spindle, up to 14 cm|Foglie più grandi e larghe della berretta del prete, fino a 14 cm|Smooth, olive green|Liscia, verde oliva|Hanging pink fruits with five wings and orange seeds|Frutti rosa pendenti con cinque ali e semi arancioni|Five-winged fruits and long pointed buds. Poisonous|Frutti a cinque ali e gemme lunghe e appuntite. Velenoso|euonymus europaeus
euonymus alatus|Winged spindle|Fusaggine alata|1-3|P:ea|2|Small leaves in pairs, neon pink-red in autumn|Piccole foglie a coppie, rosso-rosa acceso in autunno|Twigs with corky wings|Rametti con ali di sughero|Small red-purple capsules with orange seeds|Piccole capsule rosso-violacee con semi arancioni|The burning bush of gardens. Poisonous|Il 'roveto ardente' dei giardini. Velenoso|euonymus europaeus
euonymus japonicus|Japanese spindle|Evonimo giapponese|1-5|M:ea|2|Leathery shiny evergreen leaves in pairs, often edged with yellow or white|Foglie coriacee e lucide sempreverdi a coppie, spesso bordate di giallo o bianco|Green, then grey-brown|Verde, poi grigio-bruna|Pink capsules with orange seeds|Capsule rosa con semi arancioni|A common hedge by the sea. Poisonous|Siepe comune al mare. Velenoso|euonymus europaeus
ilex opaca|American holly|Agrifoglio americano|8-15|P:ne|1|Dull green spiny evergreen leaves|Foglie sempreverdi e spinose, verde opaco|Pale grey, smooth, warty|Grigio chiaro, liscia, verrucosa|Red berries|Bacche rosse|Our holly has shiny leaves, this one dull ones|Il nostro agrifoglio ha foglie lucide, questo opache|ilex aquifolium
ilex crenata|Japanese holly|Agrifoglio giapponese|1-4|P:ea|1|Tiny evergreen leaves without spines, like box|Foglie minuscole sempreverdi senza spine, come il bosso|Grey, smooth|Grigia, liscia|Small black berries|Piccole bacche nere|Used instead of box. Holly leaves alternate, box leaves sit in pairs|Usato al posto del bosso. Qui le foglie sono alterne, nel bosso a coppie|buxus sempervirens
ilex altaclerensis|Highclere holly|Agrifoglio di Highclere|6-15|P:ga|1|Large flattish evergreen leaves with few spines|Grandi foglie sempreverdi, quasi piatte, con poche spine|Grey, smooth|Grigia, liscia|Large red berries|Grandi bacche rosse|Holly leaves with hardly any spines, often edged with yellow|Foglie di agrifoglio quasi senza spine, spesso bordate di giallo|ilex aquifolium
ilex paraguariensis|Yerba mate|Mate|4-15|W:sa|0|Leathery toothed evergreen leaves|Foglie coriacee e dentate sempreverdi|Pale grey, smooth|Grigio chiaro, liscia|Small red berries|Piccole bacche rosse|The dried leaves are the drink mate|Con le foglie secche si prepara il mate|camellia sinensis
daphne mezereum|Mezereon|Fior di stecco|1|N:eu|2|Soft narrow leaves in tufts at the tips|Foglie strette e morbide, a ciuffi in punta|Grey-brown, smooth and tough|Grigio-bruna, liscia e tenace|Shiny red berries along the stem|Bacche rosse e lucide lungo il fusto|Pink scented flowers on bare stems in March. A few berries can kill|Fiori rosa profumati sui fusti nudi a marzo. Poche bacche possono uccidere|ribes alpinum
lonicera xylosteum|Fly honeysuckle|Caprifoglio peloso|1-3|N:eu|1|Soft downy oval leaves in pairs|Foglie ovali morbide e vellutate, a coppie|Grey, in thin strips|Grigia, a strisce sottili|Red shiny berries in pairs|Bacche rosse e lucide a coppie|The commonest honeysuckle bush in Swiss woods|Il caprifoglio ad arbusto più comune nei boschi svizzeri|lonicera maackii
lonicera maackii|Amur honeysuckle|Caprifoglio di Maack|3-6|P:ea|1|Oval leaves with a long tip, in pairs|Foglie ovali con lunga punta, a coppie|Grey-brown, in strips|Grigio-bruna, a strisce|Dark red berries in pairs|Bacche rosso scuro a coppie|White flowers that turn yellow, in rows along the branch|Fiori bianchi che ingialliscono, in fila lungo il ramo|lonicera xylosteum
lonicera alpigena|Alpine honeysuckle|Caprifoglio alpino|1-2|N:al|1|Large shiny pointed leaves in pairs|Grandi foglie lucide e appuntite, a coppie|Grey, in strips|Grigia, a strisce|Two red berries grown together, like a cherry with two eyes|Due bacche rosse saldate, come una ciliegia con due occhi|The double berry with two dots is unmistakable|La bacca doppia con due punti è inconfondibile|lonicera xylosteum
lonicera nigra|Black honeysuckle|Caprifoglio nero|1-2|N:al|1|Oval bald leaves in pairs|Foglie ovali senza peli, a coppie|Grey-brown, in strips|Grigio-bruna, a strisce|Blue-black berries in pairs on a long stalk|Bacche blu-nere a coppie su un lungo peduncolo|Two black berries, joined only at the base|Due bacche nere, unite solo alla base|lonicera alpigena
viburnum tinus|Laurustinus|Lentaggine|1-4|M:me|1|Dark oval evergreen leaves in pairs|Foglie scure, ovali e sempreverdi, a coppie|Grey-brown, smooth; red twigs|Grigio-bruna, liscia; rametti rossi|Shiny metallic blue berries|Bacche blu metallico|White flowers in the middle of winter|Fiori bianchi in pieno inverno|phillyrea latifolia
viburnum rhytidophyllum|Leatherleaf viburnum|Viburno rugoso|2-5|I:ea|1|Long, deeply wrinkled evergreen leaves, felted below|Lunghe foglie sempreverdi molto rugose, feltrate sotto|Grey-brown, felted twigs|Grigio-bruna, rametti feltrati|Red berries that turn black|Bacche rosse che diventano nere|The leaves look like crumpled leather|Le foglie sembrano cuoio stropicciato|viburnum lantana
viburnum plicatum|Japanese snowball|Viburno giapponese|2-4|P:ea|1|Pleated toothed leaves in pairs|Foglie pieghettate e dentate, a coppie|Grey-brown, smooth|Grigio-bruna, liscia|Red berries that turn black|Bacche rosse che diventano nere|White flowers in flat rows along the branches|Fiori bianchi in file orizzontali lungo i rami|viburnum opulus
heptacodium miconioides|Seven-son flower|Eptacodio|3-6|P:ea|0|Long curved leaves in pairs with three deep veins|Foglie lunghe e curve a coppie, con tre nervature profonde|Pale, peeling in long strips|Chiara, si stacca in lunghe strisce|Small fruits with bright pink crowns|Piccoli frutti con corone rosa vivo|White flowers in September, then pink calyces in October|Fiori bianchi a settembre, poi calici rosa a ottobre|lagerstroemia indica
philadelphus coronarius|Mock orange|Fiore d'angelo|1-3|P:eu|0|Oval leaves in pairs with small teeth|Foglie ovali a coppie, con piccoli denti|Brown, peeling|Bruna, si sfoglia|Dry capsules with four points|Capsule secche con quattro punte|White flowers that smell of orange blossom in June|Fiori bianchi che profumano di zagara a giugno|cornus sanguinea
berberis vulgaris|Barberry|Crespino|1-3|N:eu|1|Tufts of small bristly toothed leaves|Ciuffi di piccole foglie a denti setolosi|Grey, with three-part thorns; yellow inside|Grigia, con spine a tre punte; gialla all'interno|Hanging red oblong berries, very sour|Bacche rosse allungate e pendenti, molto aspre|Once removed from farmland because it carries wheat rust|Un tempo estirpato dai campi perché trasmette la ruggine del grano|pyracantha coccinea
mahonia aquifolium|Oregon grape|Maonia|1-2|P:nw|1|Spiny shiny evergreen leaflets, bronze in winter|Foglioline spinose e lucide sempreverdi, bronzee in inverno|Grey-brown; yellow inside|Grigio-bruna; gialla all'interno|Blue frosted berries like small grapes|Bacche azzurre come piccoli acini|Yellow flowers in March. It often escapes from gardens into the woods|Fiori gialli a marzo. Spesso scappa dai giardini ai boschi|ilex aquifolium
ribes alpinum|Alpine currant|Ribes alpino|1-2|N:eu|0|Small leaves with three to five lobes|Piccole foglie con tre-cinque lobi|Grey, peeling in strips|Grigia, si stacca a strisce|Red tasteless berries|Bacche rosse insipide|One of the first shrubs to turn green in spring|Tra i primi arbusti a rinverdire in primavera|viburnum opulus
myricaria germanica|German tamarisk|Tamerice alpino|1-2|N:eu|0|Tiny grey-green scale leaves|Minuscole foglie a squama grigio-verdi|Yellow-brown, smooth|Bruno-giallastra, liscia|Capsules with white-haired seeds|Capsule con semi dai peli bianchi|A sign of a wild river: it needs fresh gravel to grow|Segno di un fiume libero: ha bisogno di ghiaia fresca|tamarix gallica
tamarix ramosissima|Saltcedar|Tamerice a rami lunghi|2-5|P:ca|0|Tiny feathery blue-green scale leaves|Minuscole foglie a squama piumose, verde-azzurro|Red-brown, furrowed|Bruno-rossa, solcata|Tiny capsules with hairy seeds|Capsule minuscole con semi pelosi|Pink plumes in late summer; other tamarisks flower in spring|Pennacchi rosa a fine estate; altri tamerici fioriscono in primavera|tamarix gallica
clerodendrum trichotomum|Harlequin glorybower|Clerodendro giapponese|2-7|P:ea|0|Large heart-shaped leaves that smell of peanuts when crushed|Grandi foglie a cuore che sanno di arachidi se strofinate|Grey-brown, smooth|Grigio-bruna, liscia|Turquoise berries in a crimson star|Bacche turchesi in una stella cremisi|No other tree has turquoise berries on red stars|Nessun altro albero ha bacche turchesi su stelle rosse|catalpa bignonioides
vitex agnus-castus|Chaste tree|Agnocasto|2-5|M:me|0|Leaves like a hand with 5–7 narrow leaflets, white below|Foglie a mano con 5–7 foglioline strette, bianche sotto|Grey-brown, cracked|Grigio-bruna, screpolata|Small round fruits like peppercorns|Piccoli frutti tondi come grani di pepe|The leaves look like hemp, the flowers like lavender|Le foglie sembrano di canapa, i fiori di lavanda|buddleja davidii
hibiscus syriacus|Rose of Sharon|Ibisco cinese|2-4|P:ea|0|Leaves with three lobes and coarse teeth|Foglie a tre lobi con denti grossi|Grey, smooth|Grigia, liscia|Dry capsules with hairy seeds|Capsule secche con semi pelosi|Large mallow flowers from July to September|Grandi fiori da malva da luglio a settembre|nerium oleander
nerium oleander|Oleander|Oleandro|2-5|M:me|2|Long narrow leathery leaves in threes|Foglie lunghe, strette e coriacee a tre a tre|Grey, smooth|Grigia, liscia|Long narrow pods with fluffy seeds|Baccelli lunghi e stretti con semi piumosi|Common in pots in Ticino. All parts are deadly poisonous|Comune in vaso in Ticino. Ogni parte è velenosa, anche mortale|olea europaea
myrtus communis|Myrtle|Mirto|1-4|M:me|0|Small shiny evergreen leaves in pairs, scented|Piccole foglie lucide sempreverdi a coppie, profumate|Red-brown, peeling|Bruno-rossa, si sfoglia|Blue-black berries|Bacche blu-nere|Sardinian mirto liqueur is made from its berries|Con le bacche si fa il liquore di mirto sardo|phillyrea latifolia
acca sellowiana|Feijoa|Feijoa|2-5|M:sa|0|Oval evergreen leaves in pairs, white-felted below|Foglie ovali sempreverdi a coppie, feltrate di bianco sotto|Pale brown, flaking|Bruno chiaro, a scaglie|Green egg-shaped fruits that taste of pineapple and strawberry|Frutti verdi ovali che sanno di ananas e fragola|The thick white petals are edible too|Anche i petali bianchi e carnosi si mangiano|psidium guajava
pittosporum tobira|Japanese pittosporum|Pitosforo|2-8|M:ea|0|Leathery shiny leaves, rounded at the tip, in rosettes|Foglie coriacee e lucide, tonde in punta, a rosetta|Grey-brown, smooth|Grigio-bruna, liscia|Capsules with sticky orange-red seeds|Capsule con semi rosso-aranciati appiccicosi|The scented hedge of Italian beaches in May|La siepe profumata delle spiagge italiane a maggio|euonymus japonicus
pittosporum tenuifolium|Kohuhu|Pitosforo a foglie sottili|3-8|M:au|0|Small wavy pale-green leaves on black twigs|Piccole foglie ondulate verde chiaro su rametti neri|Dark grey, smooth|Grigio scuro, liscia|Black capsules with sticky seeds|Capsule nere con semi appiccicosi|Florists use the branches with wavy leaves in bouquets|I fioristi ne usano i rami dalle foglie ondulate|pittosporum tobira
trochodendron aralioides|Wheel tree|Albero ruota|5-15|P:ea|0|Leathery shiny toothed leaves in whorls|Foglie coriacee, lucide e dentate a verticillo|Dark brown, aromatic|Bruno scuro, aromatica|Small dry fruits in a ring|Piccoli frutti secchi ad anello|Green flowers like small wheels with spokes|Fiori verdi come piccole ruote con i raggi|photinia serratifolia
drimys winteri|Winter's bark|Canelo|5-15|M:sa|0|Long leathery aromatic leaves, blue-white below|Foglie lunghe, coriacee e aromatiche, bianco-azzurre sotto|Smooth, grey-brown, peppery|Liscia, grigio-bruna, pepata|Small black berries|Piccole bacche nere|Sailors ate its bark against scurvy|I marinai ne mangiavano la corteccia contro lo scorbuto|magnolia virginiana
sassafras albidum|Sassafras|Sassofrasso|8-18|P:ne|1|Three kinds of leaves on one tree: oval, mitten-shaped and three-lobed|Tre tipi di foglie sullo stesso albero: ovali, a muffola e a tre lobi|Red-brown, deeply furrowed, aromatic|Bruno-rossa, a solchi profondi, aromatica|Dark blue berries on red stalks|Bacche blu scuro su peduncoli rossi|Look for the leaf shaped like a mitten|Cerca la foglia a forma di muffola|lindera obtusiloba
lindera obtusiloba|Japanese spicebush|Lindera|3-7|P:ea|0|Leaves with three blunt lobes, butter yellow in autumn|Foglie con tre lobi smussati, giallo burro in autunno|Smooth, grey|Liscia, grigia|Small red then black berries|Piccole bacche prima rosse poi nere|The clearest yellow of all autumn trees|Il giallo più puro dell'autunno|sassafras albidum
umbellularia californica|California laurel|Alloro della California|8-20|M:nw|1|Long shiny evergreen leaves with a very strong smell|Foglie lunghe e lucide sempreverdi dall'odore fortissimo|Dark brown, scaly|Bruno scuro, a scaglie|Green to purple fruits like small avocados|Frutti da verdi a viola come piccoli avocado|Sniffing a crushed leaf can give you a headache|Annusare una foglia strofinata può far venire mal di testa|laurus nobilis
eucalyptus gunnii|Cider gum|Eucalipto di Gunn|10-25|P:au|0|Round blue-silver young leaves; long narrow ones on older branches|Foglie giovani tonde azzurro-argento; lunghe e strette sui rami vecchi|Peels in strips, cream and grey|Si stacca a strisce, crema e grigia|Small woody cups in threes|Piccole coppe legnose a gruppi di tre|The hardiest eucalyptus in gardens, and the silver green in bouquets|L'eucalipto da giardino più resistente, e il verde argento dei bouquet|eucalyptus globulus
eucalyptus camaldulensis|River red gum|Eucalipto rosso|20-40|M:au|0|Long hanging sickle-shaped grey-green leaves|Lunghe foglie pendenti a falce, grigio-verdi|Peels in patches of white, grey and red-brown|Si stacca a chiazze bianche, grigie e bruno-rosse|Tiny woody capsules with four teeth|Minuscole capsule legnose con quattro denti|The usual eucalyptus along roads in Sardinia and Sicily|Il comune eucalipto lungo le strade di Sardegna e Sicilia|eucalyptus globulus
eucalyptus deglupta|Rainbow eucalyptus|Eucalipto arcobaleno|30-60|W:se|0|Broad pointed leaves|Foglie larghe e appuntite|Stripes of green, blue, orange and violet|Strisce verdi, blu, arancioni e viola|Tiny woody capsules|Minuscole capsule legnose|The most colourful trunk in the world|Il tronco più colorato del mondo|corymbia citriodora
corymbia citriodora|Lemon-scented gum|Eucalipto limone|20-40|M:au|0|Long narrow leaves with a strong lemon scent|Foglie lunghe e strette dal forte profumo di limone|Smooth, white to pinkish, like powder|Liscia, da bianca a rosata, come cipria|Urn-shaped woody capsules|Capsule legnose a forma di urna|Its oil goes into natural mosquito sprays|Il suo olio si usa negli spray naturali contro le zanzare|eucalyptus camaldulensis
callistemon citrinus|Bottlebrush|Callistemone|2-5|M:au|0|Stiff narrow leaves that smell of lemon|Foglie rigide e strette che sanno di limone|Grey, furrowed|Grigia, solcata|Woody buttons that sit on the twig for years|Bottoni legnosi che restano per anni sul rametto|Red flowers exactly like a brush for bottles|Fiori rossi identici a uno scovolino per bottiglie|metrosideros excelsa
metrosideros excelsa|Pohutukawa|Pohutukawa|8-20|M:au|0|Leathery leaves in pairs, white-felted below|Foglie coriacee a coppie, feltrate di bianco sotto|Grey, thick, furrowed|Grigia, spessa, solcata|Small woolly capsules|Piccole capsule lanose|New Zealand's Christmas tree: red flowers in December|L'albero di Natale della Nuova Zelanda: fiori rossi a dicembre|callistemon citrinus
melaleuca quinquenervia|Paperbark|Melaleuca|8-20|W:au|0|Stiff leaves with five parallel veins|Foglie rigide con cinque nervature parallele|White, thick and spongy, in many paper layers|Bianca, spessa e spugnosa, a molti strati di carta|Woody capsules around the twig|Capsule legnose attorno al rametto|You can peel the bark like the pages of a book|La corteccia si sfoglia come le pagine di un libro|callistemon citrinus
psidium guajava|Guava|Guava|3-8|W:mx|0|Oval leaves in pairs with deep veins|Foglie ovali a coppie con nervature profonde|Smooth, copper and green patches|Liscia, a chiazze rame e verdi|Round yellow fruits with pink or white flesh|Frutti gialli e tondi con polpa rosa o bianca|The smell of the ripe fruit fills a whole room|Il profumo del frutto maturo riempie una stanza|acca sellowiana
syzygium aromaticum|Clove tree|Chiodi di garofano|8-15|W:se|0|Leathery shiny leaves in pairs that smell of cloves|Foglie coriacee e lucide a coppie che sanno di chiodi di garofano|Grey, smooth|Grigia, liscia|Dark red oblong berries|Bacche allungate rosso scuro|Cloves are its dried flower buds|I chiodi di garofano sono i suoi boccioli secchi|myrtus communis
persea americana|Avocado|Avocado|8-20|M:mx|1|Large oval leaves, dark above and paler below|Grandi foglie ovali, scure sopra e più chiare sotto|Grey-brown, cracked|Grigio-bruna, screpolata|Avocados on long stalks|Avocado su lunghi peduncoli|Now grown in Sicily too. The leaves are poisonous for animals|Oggi si coltiva anche in Sicilia. Le foglie sono velenose per gli animali|laurus nobilis
cinnamomum verum|Cinnamon|Cannella|8-15|W:in|0|Leathery leaves with three main veins, red when young|Foglie coriacee con tre nervature principali, rosse da giovani|Smooth, pale brown and aromatic|Liscia, bruno chiaro e aromatica|Small dark purple berries|Piccole bacche viola scuro|Cinnamon sticks are the rolled inner bark|I bastoncini di cannella sono la corteccia interna arrotolata|cinnamomum camphora
ficus benjamina|Weeping fig|Ficus benjamin|10-25|M:se|1|Small shiny pointed leaves on hanging twigs|Piccole foglie lucide e appuntite su rametti pendenti|Smooth, pale grey|Liscia, grigio chiaro|Small orange-red figs|Piccoli fichi rosso-aranciati|The office plant, in its real size. The milky sap irritates the skin|La pianta da ufficio, a grandezza naturale. Il lattice irrita la pelle|ficus microcarpa
ficus elastica|Rubber fig|Ficus elastica|15-30|M:se|1|Large thick shiny leaves with a red sheath at the tip|Grandi foglie spesse e lucide con una guaina rossa in punta|Grey, with roots hanging from the branches|Grigia, con radici che scendono dai rami|Small yellow-green figs|Piccoli fichi giallo-verdi|A houseplant that becomes a giant in southern Italy|Una pianta da salotto che nel sud Italia diventa gigante|ficus macrophylla
ficus microcarpa|Indian laurel|Ficus microcarpa|8-20|M:se|1|Small thick shiny leaves, 4–8 cm|Piccole foglie spesse e lucide, 4–8 cm|Smooth, pale grey|Liscia, grigio chiaro|Tiny figs, yellow then purple|Fichi minuscoli, gialli poi viola|The shady street tree of southern cities, and the bonsai sold as 'Ginseng'|L'albero ombroso delle città del sud, e il bonsai venduto come 'Ginseng'|ficus benjamina
ficus macrophylla|Moreton Bay fig|Ficus magnolioide|15-30|M:au|1|Large leathery leaves, rusty below|Grandi foglie coriacee, color ruggine sotto|Grey, with giant roots like walls|Grigia, con enormi radici come muri|Purple figs with pale dots|Fichi viola con puntini chiari|One in Palermo is among the largest trees in Europe|Quello di Palermo è tra gli alberi più grandi d'Europa|ficus elastica
ficus benghalensis|Banyan|Baniano|15-25|W:in|1|Large oval leathery leaves|Grandi foglie ovali e coriacee|Pale grey, with many hanging roots|Grigio chiaro, con molte radici pendenti|Small red figs in pairs|Piccoli fichi rossi a coppie|Its hanging roots become new trunks: one tree can be a forest|Le radici pendenti diventano tronchi: un solo albero può essere una foresta|ficus religiosa
ficus religiosa|Sacred fig|Fico sacro|15-30|W:in|1|Heart-shaped leaves with a very long thin tip|Foglie a cuore con una punta lunghissima e sottile|Pale grey, smooth|Grigio chiaro, liscia|Small dark purple figs|Piccoli fichi viola scuro|Buddha found enlightenment under one|Sotto un albero come questo il Buddha raggiunse l'illuminazione|populus nigra
ficus sycomorus|Sycamore fig|Sicomoro|10-20|W:af|1|Rough heart-shaped leaves|Foglie ruvide a cuore|Yellowish to orange, smooth and peeling|Da giallastra ad arancione, liscia, si sfoglia|Small orange-red figs straight on the trunk|Piccoli fichi rosso-aranciati direttamente sul tronco|The sycamore of the Bible|Il sicomoro della Bibbia|ficus carica
artocarpus altilis|Breadfruit|Albero del pane|12-20|W:pa|0|Huge deeply cut shiny leaves|Foglie enormi, lucide e molto incise|Grey-brown, smooth, with milky sap|Grigio-bruna, liscia, con lattice|Round green fruits as big as a head|Frutti verdi e tondi grandi come una testa|Baked, the fruit tastes of fresh bread|Cotto al forno, il frutto sa di pane fresco|artocarpus heterophyllus
artocarpus heterophyllus|Jackfruit|Giaca|8-20|W:in|0|Oval shiny leaves with smooth edges|Foglie ovali e lucide dal bordo liscio|Grey-brown, rough, with milky sap|Grigio-bruna, ruvida, con lattice|The largest tree fruits in the world, up to 40 kg, straight on the trunk|I frutti d'albero più grandi del mondo, fino a 40 kg, direttamente sul tronco|Cooked unripe, it replaces pulled pork|Cotto acerbo, sostituisce la carne sfilacciata|artocarpus altilis
cecropia peltata|Trumpet tree|Cecropia|8-20|W:mx|0|Umbrella-shaped leaves with 7–11 lobes, white below|Foglie a ombrello con 7–11 lobi, bianche sotto|Pale grey with rings|Grigio chiaro con anelli|Finger-like fruits|Frutti a forma di dita|The hollow trunk houses ants that defend it|Il tronco cavo ospita formiche che lo difendono|carica papaya
grevillea robusta|Silky oak|Grevillea|12-30|M:au|1|Fern-like leaves, silvery below|Foglie come felci, argentee sotto|Dark grey, furrowed|Grigio scuro, solcata|Boat-shaped pods|Frutti a barchetta|Golden combs full of nectar in May|Pettini dorati pieni di nettare a maggio|jacaranda mimosifolia
macadamia integrifolia|Macadamia|Macadamia|8-15|W:au|0|Stiff leaves in threes with a wavy edge|Foglie rigide a tre a tre, dal bordo ondulato|Brown, rough|Bruna, ruvida|Round nuts with one of the hardest shells|Noci tonde con uno dei gusci più duri|The nuts are poisonous for dogs|Le noci sono velenose per i cani|grevillea robusta
brachychiton acerifolius|Illawarra flame tree|Albero di fuoco australiano|10-25|M:au|0|Maple-like leaves with three to seven deep lobes|Foglie simili all'acero con tre-sette lobi profondi|Green-grey, smooth|Grigio-verde, liscia|Dark boat-shaped pods with itchy hairs|Capsule scure a barchetta con peli pruriginosi|Red bells on an almost bare tree|Campanelle rosse su un albero quasi nudo|brachychiton populneus
brachychiton populneus|Kurrajong|Brachichito|6-15|M:au|0|Shiny leaves, some like a poplar's, some lobed|Foglie lucide, alcune come il pioppo, altre lobate|Grey, thick, with a bottle-shaped trunk|Grigia, spessa, con tronco a bottiglia|Woody boat-shaped pods with itchy hairs|Capsule legnose a barchetta con peli pruriginosi|A street tree in Sicily and southern Spain|Un albero da viale in Sicilia e nel sud della Spagna|brachychiton acerifolius
ceiba speciosa|Silk floss tree|Falso kapok|10-20|M:sa|0|Leaves like a hand with 5–7 toothed leaflets|Foglie a mano con 5–7 foglioline dentate|Green, bottle-shaped, with thick thorns|Verde, a bottiglia, con grosse spine|Large pods full of silky cotton|Grandi capsule piene di cotone setoso|A swollen thorny trunk and pink flowers in autumn|Tronco gonfio e spinoso e fiori rosa in autunno|ceiba pentandra
ceiba pentandra|Kapok|Kapok|30-60|W:mx|0|Leaves like a hand with 5–9 leaflets|Foglie a mano con 5–9 foglioline|Grey, thorny when young, with huge plank roots|Grigia, spinosa da giovane, con enormi radici a tavola|Pods full of cotton-like fibre|Capsule piene di fibra simile al cotone|The fibre filled life jackets and pillows; sacred to the Maya|La fibra riempiva giubbotti di salvataggio e cuscini; sacro per i Maya|ceiba speciosa
bombax ceiba|Red silk-cotton tree|Albero del cotone rosso|15-30|W:in|0|Leaves like a hand with 5–7 leaflets|Foglie a mano con 5–7 foglioline|Grey, with cone-shaped thorns|Grigia, con spine coniche|Pods with silky cotton|Capsule con cotone setoso|Heavy waxy red flowers on bare branches|Pesanti fiori rossi e cerosi sui rami nudi|ceiba pentandra
ochroma pyramidale|Balsa|Balsa|15-30|W:sa|0|Large heart-shaped leaves with weak lobes|Grandi foglie a cuore con lobi appena accennati|Smooth, pale grey|Liscia, grigio chiaro|Long pods with brown wool, like a hare's foot|Lunghe capsule con lana bruna, come una zampa di lepre|The lightest commercial wood; a tree can grow 4 m in a year|Il legno commerciale più leggero; può crescere 4 m in un anno|ceiba pentandra
adansonia digitata|African baobab|Baobab africano|8-25|W:af|0|Leaves like a hand with 5–7 leaflets, only in the rainy season|Foglie a mano con 5–7 foglioline, solo nella stagione delle piogge|Smooth, grey to pinkish, on a gigantic trunk|Liscia, da grigia a rosata, su un tronco gigantesco|Velvety pods with sour white pulp|Frutti vellutati con polpa bianca acidula|It stores thousands of litres of water and can live 2000 years|Conserva migliaia di litri d'acqua e può vivere 2000 anni|adansonia grandidieri
adansonia grandidieri|Grandidier's baobab|Baobab di Grandidier|20-30|W:mg|0|Leaves like a hand with 9–11 blue-green leaflets|Foglie a mano con 9–11 foglioline verde-azzurro|Smooth, red-grey, on a trunk like a column|Liscia, grigio-rossastra, su un tronco a colonna|Oval velvety fruits|Frutti ovali e vellutati|The trees of the Avenue of the Baobabs in Madagascar|Gli alberi del Viale dei Baobab in Madagascar|adansonia digitata
theobroma cacao|Cacao|Cacao|4-8|W:sa|0|Long hanging leaves, reddish when young|Lunghe foglie pendenti, rossastre da giovani|Dark brown, rough|Bruno scuro, ruvida|Ribbed pods, yellow to red, straight on the trunk|Frutti scanalati, da gialli a rossi, direttamente sul tronco|A pod makes about one or two bars of chocolate|Da un frutto si ricavano circa una o due tavolette di cioccolato|coffea arabica
coffea arabica|Arabica coffee|Caffè|2-8|W:af|0|Dark shiny wavy leaves in pairs|Foglie scure, lucide e ondulate, a coppie|Grey-brown, thin|Grigio-bruna, sottile|Red 'cherries' with two beans each|'Ciliegie' rosse con due chicchi ciascuna|White flowers that smell of jasmine|Fiori bianchi che profumano di gelsomino|camellia sinensis
firmiana simplex|Chinese parasol tree|Albero parasole cinese|8-16|P:ea|0|Very large leaves with three to five lobes, up to 30 cm|Foglie molto grandi con tre-cinque lobi, fino a 30 cm|Smooth and green, even on the trunk|Liscia e verde, anche sul tronco|Papery boats with seeds on the edge|Barchette di carta con i semi sul bordo|The trunk stays bright green for years|Il tronco resta verde vivo per anni|paulownia tomentosa
durio zibethinus|Durian|Durian|20-40|W:se|0|Oblong leaves, golden-bronze below|Foglie allungate, bronzo dorato sotto|Red-brown, peeling|Bruno-rossa, si sfoglia|Spiny fruits as big as a football with a famous smell|Frutti spinosi grandi come un pallone, dall'odore famoso|Banned in many hotels and trains in Asia because of its smell|Vietato in molti hotel e treni in Asia per l'odore|artocarpus heterophyllus
pachira aquatica|Money tree|Pachira|5-18|W:sa|1|Leaves like a hand with 5–9 shiny leaflets|Foglie a mano con 5–9 foglioline lucide|Green to grey, smooth, swollen at the base|Da verde a grigia, liscia, gonfia alla base|Large woody pods|Grandi capsule legnose|The houseplant with the braided trunk|La pianta da appartamento con il tronco intrecciato|ceiba speciosa
hevea brasiliensis|Rubber tree|Albero della gomma|20-35|W:sa|1|Three pointed leaflets|Tre foglioline appuntite|Smooth, pale grey, with white milk when cut|Liscia, grigio chiaro, con latte bianco se incisa|Capsules that explode and shoot out the seeds|Capsule che esplodono e lanciano i semi|Car tyres still need its natural rubber|Per gli pneumatici serve ancora la sua gomma naturale|ficus elastica
ricinus communis|Castor bean|Ricino|2-5|P:af|2|Large star-shaped leaves with 5–11 lobes, often red|Grandi foglie a stella con 5–11 lobi, spesso rosse|Smooth, green to red, hollow|Liscia, da verde a rossa, cava|Spiny red capsules with speckled seeds|Capsule rosse e spinose con semi screziati|A garden plant whose seeds contain ricin: a few can kill|Pianta da giardino i cui semi contengono ricina: pochi possono uccidere|firmiana simplex
hippomane mancinella|Manchineel|Mancinella|5-12|W:mx|2|Shiny oval leaves on long stalks|Foglie ovali e lucide su lunghi piccioli|Grey, cracked|Grigia, screpolata|Small green apples that smell sweet|Piccole mele verdi dal profumo dolce|The most dangerous tree in the world: don't touch it, eat its fruit or shelter under it in the rain|L'albero più pericoloso del mondo: non toccarlo, non mangiarne i frutti e non ripararti sotto quando piove|terminalia catappa
aleurites moluccanus|Candlenut|Noce delle Molucche|10-25|W:se|1|Pale lobed leaves that look dusted with flour|Foglie lobate chiare, come infarinate|Grey-brown, smooth|Grigio-bruna, liscia|Round nuts so oily that they burn like candles|Noci tonde così oleose che bruciano come candele|The state tree of Hawaii. The raw nuts are poisonous|L'albero simbolo delle Hawaii. Le noci crude sono velenose|jatropha curcas
triadica sebifera|Chinese tallow|Albero del sego|6-15|M:ea|1|Small diamond-shaped leaves like a poplar's, red in autumn|Piccole foglie a rombo simili al pioppo, rosse in autunno|Grey, furrowed, with milky sap|Grigia, solcata, con lattice|White waxy seeds like popcorn|Semi bianchi e cerosi come popcorn|Autumn colour of a maple in warm towns|Colori d'autunno da acero nelle città calde|populus nigra
jatropha curcas|Physic nut|Jatropha|2-6|W:mx|2|Pale leaves with three to five blunt corners|Foglie chiare con tre-cinque angoli smussati|Smooth, papery, greenish grey|Liscia, cartacea, grigio-verdastra|Yellow then black capsules with three seeds|Capsule gialle poi nere con tre semi|Its seeds give fuel oil and are very poisonous|I semi danno olio combustibile e sono molto velenosi|aleurites moluccanus
casuarina equisetifolia|Beach she-oak|Casuarina|8-30|W:au|0|Thin green jointed twigs like horsetail, no visible leaves|Rametti verdi sottili e articolati come la coda cavallina, senza foglie visibili|Grey-brown, rough|Grigio-bruna, ruvida|Small prickly cones|Piccoli coni spinosi|It looks like a pine on tropical beaches, but it's a flowering tree|Sembra un pino sulle spiagge tropicali, ma è una pianta con fiori|pinus halepensis
carica papaya|Papaya|Papaya|3-9|W:mx|0|Huge deeply cut leaves on long hollow stalks|Foglie enormi e molto incise su lunghi piccioli cavi|Soft, green-grey, with scars of old leaves|Morbida, grigio-verde, con le cicatrici delle vecchie foglie|Papayas in a cluster below the crown|Papaie a grappolo sotto la chioma|A giant herb rather than a tree|Più un'erba gigante che un albero|cecropia peltata
moringa oleifera|Moringa|Moringa|5-12|W:in|0|Feathery leaves with small round leaflets|Foglie piumose con piccole foglioline tonde|Pale grey, corky|Grigio chiaro, sugherosa|Long three-sided pods like drumsticks|Lunghi baccelli a tre lati come bacchette di tamburo|The leaves are so nutritious that it's called the miracle tree|Le foglie sono così nutrienti che lo chiamano albero dei miracoli|robinia pseudoacacia
annona cherimola|Cherimoya|Cirimoia|4-9|M:sa|1|Oval leaves, velvety below|Foglie ovali, vellutate sotto|Grey, smooth|Grigia, liscia|Green heart-shaped fruits with a scale pattern|Frutti verdi a cuore con un disegno a squame|Grown near Granada and Reggio Calabria. The seeds are poisonous|Si coltiva vicino a Granada e a Reggio Calabria. I semi sono velenosi|annona muricata
annona muricata|Soursop|Guanabana|4-9|W:mx|1|Shiny oval leaves|Foglie ovali e lucide|Brown-grey, smooth|Grigio-bruna, liscia|Large green fruits with soft spines|Grandi frutti verdi con spine morbide|Used for juice and ice cream. The seeds are poisonous|Si usa per succhi e gelati. I semi sono velenosi|annona cherimola
averrhoa carambola|Starfruit|Carambola|4-9|W:se|1|Leaves with 5–11 leaflets that fold at night|Foglie con 5–11 foglioline che si chiudono di notte|Grey-brown, smooth|Grigio-bruna, liscia|Yellow fruits with five ribs|Frutti gialli con cinque costole|Cut it across: you get stars. Dangerous for people with kidney disease|Tagliala di traverso: ottieni stelle. Pericolosa per chi ha malattie ai reni|litchi chinensis
garcinia mangostana|Mangosteen|Mangostano|6-20|W:se|0|Large thick shiny leaves in pairs|Grandi foglie spesse e lucide a coppie|Dark, rough, with yellow sap|Scura, ruvida, con linfa gialla|Dark purple fruits with white segments inside|Frutti viola scuro con spicchi bianchi all'interno|Count the points of the flower scar: that's the number of segments|Conta le punte sotto il frutto: tanti sono gli spicchi|durio zibethinus
manilkara zapota|Sapodilla|Sapodilla|10-25|W:mx|0|Shiny oval leaves at the tips of the twigs|Foglie ovali e lucide in punta ai rametti|Dark, cracked, with white milk|Scura, screpolata, con latte bianco|Brown fruits that taste of caramel|Frutti bruni che sanno di caramello|Its milk, chicle, was the first chewing gum|Il suo latte, il chicle, fu la prima gomma da masticare|argania spinosa
argania spinosa|Argan|Argan|5-10|W:af|0|Small narrow leaves in tufts, thorny twigs|Piccole foglie strette a ciuffi, rametti spinosi|Grey, cracked like snakeskin|Grigia, screpolata come pelle di serpente|Yellow fruits like large olives|Frutti gialli come grosse olive|In Morocco goats climb into it to eat the fruits|In Marocco le capre ci salgono per mangiarne i frutti|olea europaea
vitellaria paradoxa|Shea tree|Albero del karité|7-15|W:af|0|Long wavy leaves in tufts at the tips|Lunghe foglie ondulate a ciuffi in punta|Dark, in thick squares|Scura, a spessi quadrati|Green fruits with a large shiny nut|Frutti verdi con una grossa noce lucida|Shea butter comes from its nuts|Dalle sue noci si ricava il burro di karité|manilkara zapota
diospyros virginiana|American persimmon|Kaki americano|10-20|P:ne|0|Oval shiny leaves, yellow-red in autumn|Foglie ovali e lucide, giallo-rosse in autunno|Black, in small thick squares like charcoal|Nera, a piccoli quadrati spessi come carbone|Orange fruits, 2–5 cm, sweet only when very soft|Frutti arancioni, 2–5 cm, dolci solo quando sono molto morbidi|The bark looks like a grilled barbecue|La corteccia sembra carbonella|diospyros kaki
phytolacca dioica|Ombú|Fitolacca arborea|8-15|M:sa|1|Oval soft leaves with a red midrib|Foglie ovali e morbide con nervatura rossa|Grey, soft, on a hugely swollen base|Grigia, morbida, su una base enormemente gonfia|Hanging chains of dark juicy berries|Catene pendenti di bacche scure e succose|The foot of the trunk looks like an elephant sitting down|La base del tronco sembra un elefante seduto|schinus molle
coccoloba uvifera|Sea grape|Uva di mare|2-8|W:mx|0|Large round leathery leaves with red veins|Grandi foglie tonde e coriacee con nervature rosse|Smooth, grey, peeling in patches|Liscia, grigia, si stacca a chiazze|Hanging clusters of purple 'grapes'|Grappoli pendenti di 'uva' viola|Leaves as round as plates on Caribbean beaches|Foglie tonde come piatti sulle spiagge dei Caraibi|terminalia catappa
rhizophora mangle|Red mangrove|Mangrovia rossa|4-20|W:mx|0|Thick shiny oval leaves in pairs|Foglie spesse, ovali e lucide a coppie|Grey, on arching stilt roots|Grigia, su radici ad arco come trampoli|Seeds that sprout on the tree, like green cigars|Semi che germogliano sull'albero, come sigari verdi|It walks into the sea on its roots|Sembra camminare nel mare sulle radici|coccoloba uvifera
terminalia catappa|Sea almond|Mandorlo indiano|10-25|W:se|0|Large shiny leaves widest at the tip, red before falling|Grandi foglie lucide più larghe in punta, rosse prima di cadere|Grey, cracked|Grigia, screpolata|Flat almond-shaped fruits that float|Frutti piatti a mandorla che galleggiano|Flat tiers of branches on tropical beaches|Piani orizzontali di rami sulle spiagge tropicali|coccoloba uvifera
santalum album|Sandalwood|Sandalo|4-9|W:in|0|Oval leaves in pairs|Foglie ovali a coppie|Dark, cracked|Scura, screpolata|Small black berries|Piccole bacche nere|A thief: its roots tap those of its neighbours|Un ladro: le sue radici succhiano da quelle dei vicini|olea europaea
plumeria rubra|Frangipani|Plumeria|3-8|M:mx|1|Large pointed leaves at the tips of thick branches|Grandi foglie appuntite in punta a rami grossi|Smooth, grey, with milky sap|Liscia, grigia, con lattice|Paired leathery pods|Baccelli coriacei a coppie|The flower of Hawaiian garlands, and a symbol of Palermo|Il fiore delle collane hawaiane, e un simbolo di Palermo|cascabela thevetia
cascabela thevetia|Yellow oleander|Oleandro giallo|2-8|M:mx|2|Long narrow shiny leaves|Foglie lunghe, strette e lucide|Pale brown, smooth, with milky sap|Bruno chiaro, liscia, con lattice|Green angular fruits that turn black|Frutti verdi e spigolosi che diventano neri|Yellow bells. All parts are deadly poisonous|Campanelle gialle. Ogni parte è velenosa, anche mortale|nerium oleander
boswellia sacra|Frankincense|Albero dell'incenso|2-8|W:af|0|Crinkled leaflets in tufts at the tips|Foglioline increspate a ciuffi in punta|Papery, peeling|Cartacea, si sfoglia|Small red-brown capsules|Piccole capsule bruno-rosse|Its dried resin is the frankincense of churches|La sua resina secca è l'incenso delle chiese|commiphora myrrha
commiphora myrrha|Myrrh|Albero della mirra|2-4|W:af|0|Tiny leaves with three leaflets on thorny twigs|Foglie minuscole a tre foglioline su rametti spinosi|Silvery to bluish, papery|Da argentea ad azzurrina, cartacea|Small brown egg-shaped fruits|Piccoli frutti bruni ovali|Myrrh, one of the gifts of the Three Kings, is its resin|La mirra, uno dei doni dei Re Magi, è la sua resina|boswellia sacra
dracaena draco|Dragon tree|Dracena del drago|3-15|M:ma|0|Stiff blue-green sword leaves in tufts|Rigide foglie a spada verde-azzurro, a ciuffi|Smooth, grey; the cut bark bleeds dark red resin|Liscia, grigia; se incisa sanguina una resina rosso scuro|Orange berries|Bacche arancioni|An upside-down umbrella from the Canary Islands|Un ombrello rovesciato delle Canarie|yucca gigantea
yucca brevifolia|Joshua tree|Albero di Giosuè|5-12|W:nw|1|Stiff dagger leaves, 15–35 cm|Rigide foglie a pugnale, 15–35 cm|Brown, in small plates|Bruna, a piccole placche|Green oval fruits|Frutti verdi ovali|The tree of the Mojave desert|L'albero del deserto del Mojave|yucca gigantea
yucca gigantea|Spineless yucca|Yucca gigante|3-9|M:mx|1|Long soft sword leaves without a sharp tip|Lunghe foglie a spada senza punta pungente|Grey, rough, thick at the base|Grigia, ruvida, grossa alla base|Fleshy hanging fruits|Frutti carnosi pendenti|The yucca from the living room, grown up|La yucca da salotto, diventata grande|dracaena draco
cordyline australis|Cabbage tree|Cordiline|3-12|M:au|0|Long narrow arching leaves in thick tufts|Foglie lunghe, strette e arcuate in ciuffi fitti|Pale, corky, cracked|Chiara, sugherosa, screpolata|Small white berries|Piccole bacche bianche|People call it a palm, but it's a relative of asparagus|Sembra una palma, ma è parente degli asparagi|dracaena draco
aloidendron dichotomum|Quiver tree|Albero faretra|3-8|W:sf|0|Fleshy blue-green leaves in rosettes|Foglie carnose verde-azzurro a rosetta|Golden brown, in sharp smooth plates|Bruno dorato, a placche lisce e taglienti|Small dry capsules|Piccole capsule secche|San hunters made quivers from its hollow branches|I cacciatori San facevano faretre con i suoi rami cavi|dracaena draco
beaucarnea recurvata|Ponytail palm|Piede d'elefante|2-8|M:mx|0|Long thin leaves that hang like a ponytail|Foglie lunghe e sottili che pendono come una coda di cavallo|Grey, cracked, on a swollen base|Grigia, screpolata, su una base gonfia|Small papery fruits|Piccoli frutti cartacei|Not a palm: it stores water in its fat foot|Non è una palma: conserva l'acqua nel piede gonfio|cordyline australis
ravenala madagascariensis|Traveller's tree|Albero del viaggiatore|7-15|W:mg|0|Banana-like leaves in one flat fan|Foglie simili al banano in un unico ventaglio piatto|Smooth, ringed like a palm|Liscia, ad anelli come una palma|Brown capsules with bright blue seeds|Capsule brune con semi blu vivo|Rainwater gathers at the foot of the leaves|L'acqua piovana si raccoglie alla base delle foglie|musa basjoo
musa basjoo|Japanese banana|Banano giapponese|2-5|P:ea|0|Bright green leaves up to 2 m, torn by the wind|Foglie verde vivo fino a 2 m, strappate dal vento|A false trunk of rolled leaf sheaths|Un finto tronco di guaine arrotolate|Small green bananas full of seeds|Piccole banane verdi piene di semi|The banana in Swiss gardens: wrapped up, the root survives the winter|Il banano dei giardini svizzeri: ben coperta, la radice supera l'inverno|ravenala madagascariensis
dicksonia antarctica|Soft tree fern|Felce arborea|2-6|M:au|0|Fern fronds up to 3 m in a crown|Fronde di felce fino a 3 m, a corona|A trunk of dark matted roots|Un tronco di radici scure intrecciate|No fruits: brown spores below the fronds|Niente frutti: spore brune sotto le fronde|Ferns like this grew before the dinosaurs|Felci così crescevano già prima dei dinosauri|cycas revoluta
cycas revoluta|Sago palm|Cicas|1-5|M:ea|2|Stiff shiny feather leaves with sharp narrow leaflets|Rigide foglie a piuma, lucide, con segmenti stretti e pungenti|Brown, covered with old leaf bases|Bruna, coperta dalle basi delle vecchie foglie|Orange-red seeds in a felted nest|Semi rosso-aranciati in un nido feltrato|Not a palm but much older. Very poisonous, for dogs too|Non è una palma, è molto più antica. Molto velenosa, anche per i cani|phoenix canariensis
cocos nucifera|Coconut palm|Palma da cocco|15-30|W:pa|0|Feather leaves up to 6 m|Foglie a piuma fino a 6 m|Smooth, grey, ringed, often leaning|Liscia, grigia, ad anelli, spesso inclinata|Coconuts|Noci di cocco|The nuts can float across the sea for months and still sprout|Le noci galleggiano in mare per mesi e poi germogliano ancora|phoenix dactylifera
phoenix dactylifera|Date palm|Palma da datteri|15-30|M:af|0|Grey-green feather leaves with sharp spines at the base|Foglie a piuma grigio-verdi con spine pungenti alla base|Rough with old leaf bases, slim|Ruvida per le basi delle vecchie foglie, snella|Dates in heavy bunches|Datteri in pesanti grappoli|Slimmer and greyer than the Canary palm, often with side shoots|Più snella e grigia della palma delle Canarie, spesso con polloni|phoenix canariensis
washingtonia filifera|California fan palm|Washingtonia della California|10-20|M:nw|0|Grey-green fans with many white threads|Ventagli grigio-verdi con molti fili bianchi|Thick grey column|Grossa colonna grigia|Small black berries on long arching stalks|Piccole bacche nere su lunghi steli arcuati|Thick trunk; its Mexican sister is thin and very tall|Tronco grosso; la sorella messicana è sottile e altissima|washingtonia robusta
washingtonia robusta|Mexican fan palm|Washingtonia messicana|15-30|M:mx|0|Bright green shiny fans with red-brown stalk bases|Ventagli verde vivo e lucidi con base del picciolo bruno-rossa|Thin and very tall, with a skirt of dry leaves|Sottile e altissima, con una gonna di foglie secche|Small black berries|Piccole bacche nere|The skinny palms of Los Angeles boulevards|Le palme magre dei viali di Los Angeles|washingtonia filifera
butia odorata|Jelly palm|Palma della gelatina|3-6|M:sa|0|Blue-grey feather leaves that curve down to the trunk|Foglie a piuma grigio-azzurre che curvano fino al tronco|Thick, with old leaf bases|Grossa, con le basi delle vecchie foglie|Yellow-orange fruits that taste of apricot|Frutti giallo-arancio che sanno di albicocca|The hardiest feather palm in Ticino gardens|La palma a piuma più resistente nei giardini ticinesi|phoenix canariensis
brahea armata|Mexican blue palm|Palma blu del Messico|5-12|M:mx|0|Stiff silver-blue fans|Ventagli rigidi blu argento|Thick, grey, ringed|Grossa, grigia, ad anelli|Brown round fruits on stalks up to 5 m long|Frutti bruni e tondi su steli lunghi fino a 5 m|The bluest of the palms|La più azzurra delle palme|chamaerops humilis
jubaea chilensis|Chilean wine palm|Palma del Cile|10-25|M:sa|0|Dull green feather leaves|Foglie a piuma verde opaco|Smooth grey trunk over 1 m thick, like an elephant's leg|Tronco grigio e liscio spesso oltre 1 m, come una zampa d'elefante|Orange fruits with a tiny coconut inside|Frutti arancioni con dentro un minuscolo cocco|The thickest trunk of all palms|Il tronco più grosso di tutte le palme|phoenix canariensis
syagrus romanzoffiana|Queen palm|Palma regina|8-15|M:sa|0|Soft plume-like feather leaves|Foglie a piuma morbide come pennacchi|Smooth, grey, ringed|Liscia, grigia, ad anelli|Orange fruits in heavy bunches|Frutti arancioni in pesanti grappoli|The leaflets point in all directions, like a feather duster|Le foglioline vanno in tutte le direzioni, come un piumino|cocos nucifera
roystonea regia|Royal palm|Palma reale|15-25|W:mx|0|Large feather leaves above a smooth green shaft|Grandi foglie a piuma sopra un fusto verde e liscio|Smooth, pale grey like concrete, swollen in the middle|Liscia, grigio chiaro come cemento, gonfia a metà|Small red to purple fruits|Piccoli frutti da rossi a viola|The national tree of Cuba|L'albero nazionale di Cuba|cocos nucifera
elaeis guineensis|Oil palm|Palma da olio|8-20|W:af|0|Feather leaves with leaflets pointing in different directions|Foglie a piuma con segmenti in direzioni diverse|Rough with old leaf bases|Ruvida per le basi delle vecchie foglie|Dense bunches of orange-red oily fruits|Fitti grappoli di frutti oleosi rosso-aranciati|Palm oil is in about half of supermarket products|L'olio di palma è in circa metà dei prodotti del supermercato|phoenix dactylifera
areca catechu|Betel palm|Palma da betel|10-20|W:se|1|Few arching feather leaves above a green shaft|Poche foglie a piuma arcuate sopra un fusto verde|Slim, green to grey, ringed|Sottile, da verde a grigia, ad anelli|Orange fruits as big as an egg|Frutti arancioni grandi come un uovo|The nut is chewed in Asia and causes cancer|La noce si mastica in Asia e provoca il cancro|syagrus romanzoffiana
howea forsteriana|Kentia palm|Kentia|6-15|M:pa|0|Dark arching feather leaves with drooping leaflets|Foglie a piuma scure e arcuate con segmenti ricadenti|Slim, green then grey, ringed|Sottile, verde poi grigia, ad anelli|Oval fruits, yellow-green to red|Frutti ovali, da giallo-verdi a rossi|The palm of hotel lobbies, from a tiny island near Australia|La palma delle hall d'albergo, da un'isoletta vicino all'Australia|syagrus romanzoffiana
sabal palmetto|Cabbage palmetto|Palma palmetto|8-20|W:ne|0|Fans with a strongly curved midrib|Ventagli con la nervatura centrale molto curva|Grey, with crossed old leaf bases like a lattice|Grigia, con vecchie basi incrociate come una grata|Small black berries|Piccole bacche nere|The state tree of Florida|L'albero simbolo della Florida|washingtonia robusta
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
abies balsamea|28298487|37446632,89630692|316566|20975318,10872550
abies fraseri|27692144,6077017,62696040||6076881|3289282
abies procera|51512367|81631919,81631931,47940989|6812477,50735643,76223412|43406860,50735589
abies pinsapo|28986383,72638903|118772881,118772898|7578246,52884311|152617390
abies cephalonica|48672030,78841183,98089306|96009504|98089448,132116040|
abies lasiocarpa|180667990,27656930,27967315|68774694|27423857,27423860|7443116
abies veitchii|50840279,134692429,134692433|64147296,19615518|134692431,134692434,65403834|
abies homolepis|28299127,98316262|155237986,175177103|22673289,175177104,155237973|27463599
abies numidica|15383252|18744914|18745146|27463592,27463597
abies amabilis|25226311,2859329||358843|2865039
abies magnifica|9720553,6115890,9721207|18778178,68911192|82083390,422797,422798|6115952
abies cilicica|27676379,15383251,83063440|18744916,83063581|27676378,83063594|27903140,27903142
picea orientalis|7638283,90804848,90804849|53647539|26970001,72037567,72039721|38720003,26970002
picea sitchensis|8801811,13390405|7856516|155766368,51518401|50866685,71321826,14578586
picea engelmannii|27359463,27359464,27359559||10281632|28975429,27359537
picea glauca|53194222|30048240,6814271|7492260,7638152|1281259,6017488
picea mariana|51382215|167504878,170158282|28299138,166742282,170158273|17076253,249642
picea breweriana|58224315,136375995|11310456|19971013,52425887|6801144,8130547
picea smithiana|71833783,59916870|76749779,71833705|76223846,128799825,71833700|179317299,25490939,71833701
larix sibirica|50342700,10102363|106199169|24318105|70642059
larix laricina|39795455|321194,127880503|81068296|137421990,5307365,30001314
larix occidentalis|1348163|67149796|20314961,88758184|20314960,1348175
pseudolarix amabilis|22381492,15983147|68829529|148233789,148233790|90159333
pinus uncinata|2675298,2383226,5969148|64560931|48223121,137918090|2675300,48223119,20793571
pinus pinaster|17365845|64896190,14892347,75368434|71936924|21495913
pinus heldreichii|203753353,164621012,203770005|45093091,387750|164621151|52426779,164620945,52370023
pinus ponderosa|26272198,5968674|198083514,763096,158707818|11049119,99834967|37251438,50721255,41694095
pinus jeffreyi|10907644,10907748,1798299|6078438,37151443|71908958,5968002|8453337,15382947,10696921
pinus coulteri|71908902,71908940,20365141|2242281|130437609,39552901|20550625,3050709
pinus sabiniana|37678443,15180820,198072115||25022071,76223837|11136842,25054842
pinus contorta|423250,10912276,11107256||10912292|33780727,84328853
pinus banksiana|48740394|49883758|49883759,6323399|21157050
pinus radiata|118267304,56905112|154801898|52342846|6571336,49679202
pinus brutia|56167994,1125322|64917786,48465055|203116828|3513089
pinus canariensis|27387018,76161931,203220532|2782383|54954902,203222432,151410845|78189983,87984225,37695269
pinus peuce|41612644,10907804|103579467,4148016|52425865,1410208|8843591
pinus parviflora|27676411|3527544,61024998|54945152|3935543,2210579
pinus densiflora|88225318|82651355,144382068|27676409,144382067|134240112
pinus thunbergii|64887204|52200161,110899388|101242426|8477212,134830388
pinus koraiensis|28314171|5855472,75867227|27692152|53792585
pinus armandii|16140498|199872514|10911491,199874101|6989436
pinus bungeana|98125153,194471436|31365100,4374739|200436799,200445114|50721244,200447676
pinus resinosa|29730635|29577352|72639409,6344631|49883765,54871128
pinus rigida|26271889,106830014|104985287,104985288|11045255|6430888
pinus taeda|16939933|61530342,61625004|24578176|6315401
pinus lambertiana|28948541,20989273|28069155,52199880|52425918,52425912|52340579,20989283
pinus longaeva|11172996,166536004,166536067|16225472|45066214|200674964,11040597
pinus flexilis|67194909,8961664|28301761,6071522|321406,45116511|321414,6083248
pinus patula|118285136|76749783,6123095|71936695|35862854,30216297
tsuga heterophylla|8773705|124764149|10642790,9570368|11141725
tsuga mertensiana|95259220,79374083,53650384|37528822,3032805,11041137|11041450|8983453,4469582
cupressus macrocarpa|10808582,42415|71775506|71887337,71887357,71882111|75304783,139644464
cupressus nootkatensis|12676000,12676482|52341849,6981763|6210084,9932169|40079762
chamaecyparis obtusa|26273210,28299361,58012797|37536952,37536957|4508425|
chamaecyparis pisifera|7576060,7635071,16140419|2564822,47846145|46386309,15320939,7576848|
thujopsis dolabrata|27674655,18619117,79737491||65403852,103680679,2470981|76223827
juniperus virginiana|86672062,52678249,86669221|93113011|81068306,99834962|203400109,1685290,25395699
juniperus chinensis|20452421,144484011|110944980,98509504|71889968,71889987,88999834|177840901
juniperus oxycedrus|10116621,19407516,126957443||25679010,9744841|196517594,37352192,51475336
juniperus phoenicea|129457540,174892429,81749689|39396200|39396198,18338677,315659|315651,76916155
juniperus thurifera|67749822|73726887|76223656|67396997,67397015
taxodium mucronatum|19240834,8991044,21847629|196898675,81121791,19240933|147122686|3841497
taxus cuspidata|19425248,52410915|1805340,61093227|1805342,155766373,52410913|25410323
cephalotaxus harringtonii|92099800,92099802||74488381,49383672,74488380|
torreya nucifera|98167625|37154141,119301211|117068923,117068924|15776957
podocarpus macrophyllus|50400409,15039114|50021842|115807785|50021828,50021829
araucaria heterophylla|19434775|71836707,38234227|38234226,166825641|91913983,99679339
araucaria bidwillii|37695274,58249410|6571089|2584593,17494666|18204033,19925556
araucaria angustifolia|3887649|80383904,54443433|3599139,1574058|148356861,30867988
agathis australis|69433592|17023635|8681368|1512710
wollemia nobilis|143533312|1541677,13621925|1541658,1541660|9942293
fitzroya cupressoides|37089357,200926154,194281110|107797410,79592951|22831696,194281238,37089307|
tetraclinis articulata|136523893|36332046,36318636|31273325|38754908,9481821
cedrus brevifolia|76581247,76581251,99002537|200895911,200895917|52425946,200895900,200895905|200895290,200895899,200895910
acer cappadocicum|88964945|75115197,75115203,77243327|88964944,77243328,20454260|75115204,85813962,85813935
acer japonicum|1348240,196596729|67010751,67010757|10563601,22687535,108581720|
acer shirasawanum|176232332,67010781,116965510|72101639|64795031,4741968|
acer davidii|22314458,91912583|533556,64718871,60738280|533558,75168112|75168131
acer capillipes|70313300,50817252|75115195,2190700|75115194,75115196|70313298,75115193
acer rufinerve|37425412,80470350,17651261|15786745,132488152,92365588|2891121,2891122,17651290|
acer pensylvanicum|76340121|99958874,50735089|757093,130833177|25214693
acer buergerianum|27675900|75115174,3460180|88925436,2866134|88925435,127389782
acer ginnala|23478746,66449168,2667975||1008734|88733481,1008737,91916134
acer macrophyllum|70475881,797337|352427|10052618,20077003|172213835
acer circinatum|37089339|75141005|59263161|6604534,50680075
acer sempervirens|44956889||75363569,78587486,1530260|44956890,77106417
acer freemanii|29806801,43557313,50993261|63072778,34995925|8654953,476677,97384967|
acer triflorum|10102315,90590082,2866305|28314165,2866311,99685659|99685656,63170458,2866306|189562461
acer carpinifolium|1207903,15559137||1161488,20459484,23075529|
acer truncatum|27674635,1207908,894498|75295095,1207904,1856228|2652393,894503,129417593|
betula ermanii|15779658,58039442|22631656,58039437,65069137|65069138|90107060,90107061
betula papyrifera|88386838|75873432,29788673|97746052,12083422,48853620|127740965,127740927
betula lenta|88630351,79280787,88630214|75444656,18211469|19614816,107686167|19614815
betula alleghaniensis|61602102|34187562,110525437|91496862,52385494,59357629|127740683
betula albosinensis|58012783,58039436,87481306|50817251|61167411,2647731,58012782|14947888
betula nana|3107831,117505119,49571815||29599221,91183886|117505145,117505121
alnus rubra|125048871|125048882|97572772,125048872|196752059
alnus spaethii|4682866||184666372,61038948,38754560|
carpinus orientalis|45439606,19424514,30627247|30627249,30627251|141742148,45439614,10117672|29843966,33027809,10117710
carpinus caroliniana|27519292,30046419|62338244,30046500|36247932,29353127|5322400
carpinus japonica|99680524,5763354,66450302|75713553|64949314,33046780,75713552|75713565,13269617,66450299
corylus maxima|79783546,89378240|89378589|6808601,90422022,8346578|2698180,2698190
fagus orientalis|29831834,15876628,15877330||167713337,151795585|
fagus grandifolia|194463774|37536916|30046875,44362450|67669927,103835149
castanea crenata|39811884,34078055||34075001,1997931|47466195,61550420,107022879
castanea dentata|6802749,7599672,2830027|51366832|21210971,2781964,6984211|34876647,7599680
nothofagus antarctica|5007578,5007935,40827435||93834767,117510215|117510225
tilia americana|10102538|36189270,29978962|71825837,123201293|165209337
tilia henryana|35017014,152429027,26366208|68733180|20896315,68733181,205173120|205173119
tilia mongolica|147890593,95184394,25947289||91912399,95184386,26366206|
tilia euchlora|20454301|91301099|168421418|4544753
ulmus parvifolia|16939983,28314173,26621134|16939959,37536943,109817917|26621179,20912924,20912929|
ulmus pumila|12917067|6910411,20912934|12917559,1355203|83801296,312299
ulmus americana|143858821,148328400|25042901,99980127|19892908,22758147|49936887,128066759
ulmus hollandica|53406111,26924851|52181809,50901030|214808,54896177|58435136,60228917,64844195
zelkova carpinifolia|194136299,194136368,26231828|68626632,19681118,119984543|59529166,156221126|
celtis occidentalis|69610810|51678766,123549064,34869774|18213625,27948936|140427003
populus balsamifera|91419071,80309287|19561210|89775268,22760322|
populus trichocarpa|61538897,67352475,24754382|24754599,7381942,4369276|20099842|
populus deltoides|118285185,18493650|50871852|132334164|148929803,148929804
populus canescens|6862248,17204332,81917385|93383477,93383479,81917846|17204422|
populus simonii|4606187||201540297,201540298,201540303|
populus lasiocarpa|2918615,2664791,1979094|2918618,2547155|2918616,2918617,2547162|
populus tremuloides|1377157,122692170,27865175|12227242,850892|24664216,50580602|
salix daphnoides|197606477||75951150,10858295|
salix triandra|48972069,103131787||15674254,6651429,122115265|
salix pentandra|103131946,363556,363555||73450827,7936269,122480452|
salix cinerea|2004824,17223580|38885905,38887462|33214574,51482754|15339602
salix aurita|155052915,199881015,155052916||2637120|
salix appendiculata||88149913|1605495,18624882,18624888|18625019,18624947,18624960
salix myrsinifolia|71273690,71273691||18660359,44254608,18660380|18660376,18660386,18660393
salix matsudana|53944553,138166939|2236274,61024354|89488513,89488512,89488511|
salix sepulcralis|150625494,164134461|2562658,2562665|3532946|
salix integra|124624002,2048026,36156032||2057808,27694746,2048022|
quercus coccifera|41984105,193668848,1348572||196166551,11522468,193668846|31930357
quercus coccinea|118265201,65686465|10611242,51512470|60229616|51512542,60229635
quercus velutina|2851893|60569268,81223855|33582909|33583261,60232913
quercus alba|24852508,49872746|1166409|17302906,91921175|52162743,2690646
quercus macrocarpa|23478883|77144511,152639152|37466304,105875370|60233189,18991804
quercus bicolor|4551162,4551175|47846482|4551165,4551168|162554292
quercus phellos|80043848,23478902|48376066,48376067|5314333,138314174|1057637,136611642
quercus imbricaria|23478835,176710256,87622746|176710258,17230006,176710261|23478843,92169719|
quercus nigra|28120394,149686674|21866034|28120388,84392446|199516647,1079280
quercus virginiana|114918387,1723904,14780325|61960480,61960247|490485|
quercus shumardii|4544888|66466852,77144417|9790526,77144416|38397269,60231674
quercus falcata|153247797|16473213|1038812,1038785|1038821,29504370
quercus garryana|19444901,8701741,19444711||7522480,121458017,25235590|
quercus agrifolia|4578807|193803024,193803029|160262,6374527|25021856
quercus lobata|54795925|76750258,27420068,191845184|1307755,5500420|198901275
quercus pyrenaica|87551629,8852504|61887758|8708143,5768907|11647785,17216475
quercus canariensis|76750108,12931133,76907338|76907336|76907335|12930231,66734137
quercus macranthera|79763852,83429584,16203704|10611325,10611348,83429670|20454341,20454342,20454340|
quercus castaneifolia|4838011,112240532,49354988|204274178|66466919,4839532,49354989|
quercus libani|66467337,2583043||66467338,66467339|21110991,2582884,21111076
quercus trojana|28816444,28816469||31382015,138317163,144358811|5176796,17007684
quercus ithaburensis|33668226,100575778,50856669||9647513,68836098,106963954|20595959,187564858
quercus dentata|28314172,17230071,80504030||27943785,4544890,15181039|
quercus acutissima|8316743|77739971,1805189,163307291|1805186,138351339|2915454,54960238
quercus variabilis|37418136,203052913|792368,203052905,203052906|203052910,203052908|53241481,203052916
quercus mongolica|27674648,29831844,27674650|37427208|149112663,1256222,66480857|
quercus glauca|17655795,66451664,66451669|1340541|1308357,165097632,135532326|25286979
quercus myrsinifolia|70948433,137896187,177839089||1979086,18991811,61206233|
quercus hispanica|142988745,137284858,137284727|57299716|171749029,3169717|
juglans cinerea|105567458|38534131,137740064|83450438,1253202,5317739|12633555,12637884
juglans ailantifolia|5054112,59419512,59419522|147213663,147213664|99437454|113262980,19614821
carya illinoinensis|49990347|6910398,71877351|85387692,71877281|24712883,71884636
carya cordiformis|22314589|16400826,32440103|16696121,90517944|58243446,84938763
carya glabra|149686721|48376072,30047642|75725394,90517958,150608939|90466451,16381332
carya laciniosa|35093805|106079893,138419344,155173905|90467486,35092478,106080167|90467490,90467488
pterocarya stenoptera|19756312,37427238|19756311|99971494,19756314|32322804,32322936
malus floribunda|64882691,20435714,69305172|||200662811,200662815
malus baccata|43248213|18210989|176190532|58289306,174238697
malus toringo|1824064|99734081|55905806,1824071|99734083
malus hupehensis|20014689,10102405|84938851,84939146|51479772|
malus tschonoskii|22631690,36309190,140082694|26171678|22631666,26171613|140083301,140522771
pyrus pyraster|97010292,19423022|37696327,100217219|138948760|137694124
pyrus salicifolia|12096373,12096402||162870520,12096385,33325143|30302608,16953431
pyrus pyrifolia|65263153|59272449,59272514|61219449,61219475|59088200
pyrus spinosa|105393720,113778997,74706966||79210729,153503202|113998793
sorbus mougeotii|||49008860,49008861,49008862|5124403,5124404,2968759
sorbus latifolia|2993913||146038846,68637681,6815395|44989439
sorbus chamaemespilus|48877250||71549743,96278606,96652751|96652730,96652733,96652741
sorbus commixta|22631671,50549931,2250583||76526019,33046850,22631672|95146614,55906700,55878969
sorbus cashmiriana|||152322959,52443750,76526576|
sorbus vilmorinii||||4823310
sorbus hybrida|||144571070,77656040,51452424|2968972
amelanchier canadensis|6590574|18210432,6590567|167869887|49500787,47345272
amelanchier laevis|176662337,29353122,83450031|176662339|60875085,29353121|
amelanchier alnifolia|6856172||82177225,25138675,6856193|21087019
crataegus crus-galli|88967839,93305304,79355374|88967912|23319743,91516634,91516697|82243535
crataegus persimilis|58585208,125403337||125403335,125403336|
crataegus lavalleei||66456887,59807329,11320628|59807326,11320669,59807325|133292906,9751215
crataegus azarolus|||9751192,48458947,48896523|81361821,81361906,9751199
crataegus coccinea|68648447,11233594,33314578||33314579,33314582|9751236,11233560
prunus salicina|44564117|3565075|75655063,38193959|593334,98827544
prunus mume|81063712,155403171,114253074|||27750371,54492218
prunus sargentii|73458242,89635059||177299306|
prunus subhirtella|10102461,68745602,68747170|16400208,37537027|60851419,91921184|
prunus yedoensis|27676413,48213144,67945004|97417574,59368041,59368051|92323896,61034380,137958402|
prunus maackii|200988029,200988031|55661001,200988038,200988040|200988050,10394733,19478178|
prunus serrula|60070927,85018597,158383347|82297879,53722906,36691721|158383350,158383351|
prunus virginiana|28672524,29353754,29353755||22758375|10952008
prunus triloba|78026201,26567951||90404356,90404345,90404354|
prunus incisa|58012808,68324935,131072026|61095662|61095675|
prunus brigantina|78164255||24754746|41143965,73137744
photinia fraseri|117479455,188791954,1824248||47914939,87924320,1824253|
photinia serratifolia|10895261,17796951,27883606||3980265|179590967
pyracantha coccinea|31476220,79220959||96354077|96353929,17481806,9169431
pseudocydonia sinensis|70948420,1942698|103676867,3564881,77011152|77011150,65242583,119891910|60244018,7373920,77011154
cercis canadensis|5523200,5523250|759578,60842139|149839360,79292322,71880351|113371358
cladrastis kentukea|9983472|1158049,186123930|1158050,1643321|61034087
caragana arborescens|20021122,123401399,4595064|79190575,184667969|57831447,4523012,13268019|26619211,13267973,93053547
robinia hispida|90901165,79936014||27531275|27531276
acacia melanoxylon|71842221,71842266|71842301,71842306|71811663,38232516|71842241
acacia saligna|11826059,160445316,130181790||32772280,160445383|43274850
vachellia tortilis|24858656,133208060,24901720||163430806|47409813,163430802
ceratonia siliqua|26725047|33060864|51549672,109414784,3823000|24632596,43437075
erythrina crista-galli|132942232,91851927,12446059||4487304|43306161
delonix regia|169288727,169288730,15552637|51473168|65182557,6810225|189320351,91001262
bauhinia variegata|84022568|116057942|22682597,2804634|29754238
tipuana tipu|84022249,84022250|64882320,33462834,200755744||1140197,68641538
tamarindus indica|168752957|92684987,186826186|94095792,97271523|116397868,71902110
samanea saman|65175346,67270121|66835116|61988367,71883942|93895775,57233673
parkinsonia aculeata|3852727,6107435|20213133|6107778,6107430|20213267,134221831
leucaena leucocephala||51472435,51569463|122990173,123560225|29631103,71830044
cassia fistula|121469769,147713675|118634883|38565601,63407162|16280127,12788464
maackia amurensis|27676402,10441960|18210370|18212506,134442897|124147351
laburnum watereri|26086062,26086106,22811587|66302300,25863545,32321248|113363258|7435703,113363257,113363259
genista aetnensis|40977061,41170402,68997245|130406824|130406832|
spartium junceum|5043744,136492126||23047747,224231|76421135,20850509
colutea arborescens|41903178,170461424|32812043|97338955|35226223,41322177,91928564
magnolia denudata|7356385|72091299,153403394|69913608,153403388,153403391|1259993
magnolia liliiflora|43459147,115084833||175656,173180|123135209
magnolia obovata|57548316,88811561,4001735||783720|79804783,79804782
magnolia acuminata|22381422,79766105|5042375,15890928|7423979|110803491
magnolia tripetala|98681849|17499162,98681850,98681853|61641385|89162710
magnolia macrophylla|8316727,89141498,91106916|91107176|84938695,89141818|89141119,64889893
magnolia virginiana|60853582,60853604|60851567|37745771,60851543|89163252,89163332,55244966
magnolia loebneri|72619099||61031712|89183475
magnolia sieboldii|50798122|76903201|50342494,76903200|89160006,99672349
magnolia campbellii|38511455,22533959,15326234|77925491|76737656,61205392,76737658|3744077
liriodendron chinense|37419880,60966938|16159833,76858176|6617816,60966942,76858181|36703253
asimina triloba|86016641|13258725,180743180|17066455,71340155|123852197
cornus controversa|16939908,59619029,4551072|43615496,4551071|7398557|
cornus alternifolia|43182820,76353353|2083212,2083214|2083198,2076996|2438126
cornus nuttallii|2820356,2026078|76708735|71775357,76708741|
cornus officinalis|129541633,42243278|129539897,2110894|4083931|150089983,73138854
cornus alba|17481790|31099086,45908360|31646777,29877574,39746319|36685137,1281242,42574603
cornus sericea|90038647|83415053|92618291,105932981,35996970|105938505,75728706
aesculus flava|23478769,27676392,20679308|113620921|8663627,64162541|41996848,41996857
aesculus pavia|27519287,66457681,66457682||2085526,2087731,83450112|55260227,63072842
aesculus parviflora|176207623,19949934,150978835||7399288,4176802|4164418
aesculus indica|150076040|75295660|64929036|18679324,64930284
aesculus glabra|23478792|14986298,18211088|28298708,14986329,28298709|1145121
xanthoceras sorbifolium|19397828,99756055|171974418|190372105,171974417|7917459,7917504,7917543
litchi chinensis|29978383,70445674,71880817||71875507,70445667,26583446|132438077,70445669
nephelium lappaceum|56883533||74563230,186804405|123061957,23174381
pistacia lentiscus|155428381,8799193|91036226,74435752|47250934,51638260|11714992,44185980
pistacia terebinthus|37192382,11765477,129805132|70098712|167189014,61818264|11715052,35775174
pistacia vera|193165719|51548085|56897465|11278572
pistacia chinensis|31136596,7879927,610482|51638494,40702613|7879911,51638493|87073377
rhus coriaria|156554824,23331227,39491992||77650784|11930092
schinus molle|71810219|203277877|44454473,72015778|43617169,128637926
schinus terebinthifolia|55240785||47283921,70451139,90195603|72958543,71811749
mangifera indica|146595304,87549941,132193647|201420737,201422346|6172902|150165775,3511788,90155041
anacardium occidentale|71832692,131174317,64082857|29009532,48854974|171283156,50205194,27363474|26079741,25003302
toxicodendron vernicifluum|136375418,103584172,7087075|113026211|36024445,36024446,7608739|36024452
phellodendron amurense|20519785,22886546|26477400,75554130|75554135,169368891|169368888
tetradium daniellii|171663204,18213196|162872596,18211670,171663207|171663197|25540019,84938482,84938485
ptelea trifoliata|94834328,2272148||96639152,75204607,15098721|75204605,146929752,94834329
zanthoxylum simulans|1771306,99757798|99757795,84939290|84938702,95580950,84939291|95580951,99757797
citrus limon|181912195||70771075|181911743,19014618,53815990
citrus sinensis|69980828,6140537,20068104||149737158|26619335,19304008,54215884
citrus aurantium|64874860,146465281||21519977,39523194,39523184|17094048
citrus reticulata|68484116,39766402,164425184||26642294|10413445,18365873
citrus paradisi|65160118|||10595254
citrus medica|32664201|||44212099,34186060,34186059
citrus japonica|76526170,71878246,75619123||95565267,51508209,26719691|47315375,96722796
toona sinensis|37424694|16140560,6860450,66363401|203941321,99982509|28956377
swietenia macrophylla|39696263|27563619|71850598|54170957,55393714
azadirachta indica|64247580|24280343,59638305|30882071|26478290,61607988
fraxinus americana|23478821|37537019,48340199|89311299,92600169|70087906,5314671
fraxinus pennsylvanica|149735977|2574092,100036183|145647023,7452863,5325287|100036191,100032520
phillyrea latifolia|135415937|50408048|162832006,39664535,156525875|39664534
chionanthus virginicus|22314742|176231645,176231648|33327880,2208378|57112656,135801298
chionanthus retusus|14947144,33358603,54553691|33345618,2254939,111408532|61167984,141530657|33345743
ligustrum japonicum|197812475,12438344,156221253|155434360|156221252,71879630,71879639|50627012
ligustrum ovalifolium|7566504||93891291,93891771,106402287|203692808,203692809
syringa reticulata|176226876,83447788,176226877|176226882|171972594,176226880,171972592|
osmanthus heterophyllus|21247624,70948416,23295228||2489087,64353127|78308736,78308738
catalpa speciosa|111925522,953086|1892519|61856817,21115473|899232,62472507
catalpa ovata|17394269,141697604,212998||169457582,66482988|173632296
jacaranda mimosifolia|85163407|7524488|137336655|71485547,71485545
handroanthus impetiginosus|19582770,178389299|19582763|126562400,1065156,178381664|
spathodea campanulata|31454917|25694671|71817830,71817832|4804896
kigelia africana|40724876,32408752|25956694,66089551|34479954|40727245,3534659,23139925
arbutus andrachne|118283837,5267541|19925429,33415417|5267524|18003154
arbutus menziesii|161463695,52852101|2426875,1730676|59287500|75257259
oxydendrum arboreum|120090522,133959867|3140121,154599237,77011680|77011679,96213882,6984398|60855591
rhododendron ponticum|58043583,123192456||95614371,135429954|70671185
rhododendron arboreum|50840306,44825346|76750270|65085559,50840305|55893549
kalmia latifolia|113013505,6852588||49376204,64969400|
stewartia pseudocamellia|79981168|80089455,113114577|77122140|1158062,113141371
camellia sinensis|35334640||203609714,203609769,165454393|51166792
camellia sasanqua|53507258,53508929|1684421|91539472,133342103|
franklinia alatamaha|76233565,150330429|76345147,1208121|148971679,1208116,1208117|56380520
styrax japonicus|176227045,190403491,3090334|176227043,104902541|176227042|74060694
styrax officinalis|16958615,4668499||140172976,44989632|11262930
halesia carolina|104890381,43315930,6763711|111138192,74120349||20145786,62896781
pterostyrax hispidus|84939897|55245451|151188623,84939431,84939902|84939428,84939429,10950561
hamamelis virginiana|25310254,61603194|2083441|149189847,2079420,81068339|49939300
hamamelis intermedia|129541226,128727792,129541237||1078114|
liquidambar orientalis|153278020,14946761,64852084|86735731|37654687,37654684,78841435|
liquidambar formosana|110844528|110844526|113361446|190832808
eucommia ulmoides|57548305,112335341,37089349|162868824|37089318,37089320|
idesia polycarpa|15180772,19631254|157118701|157118587,157118665|157117418,598359
hovenia dulcis|37174954|76737331,105512002,105512003|58306482,72091290,64708836|3348105,64201816,9804813
ziziphus jujuba|39233689,74739424||32380266,71280300,69284065|41428430,15231782
paliurus spina-christi|44979939,44979940|72092032,72092033,72092035|51635371,4511825,11234756|21675381,87861971
rhamnus alaternus|7054994,44597510,7508469||155875048,1614774,1614778|45269568,6926894
rhamnus alpina|71268480||4544780,4544767,77650648|69121753
elaeagnus umbellata|58041477,58263711,2064200||27914435,107098767|75443532,1217927
elaeagnus submacrophylla|155927275,44967985||99756712,71393337,99756713|9636714,9662190,44967987
euonymus latifolius|65591913||170924032,7617573|15827705,175163252,15827715
euonymus alatus|91281190|22753197,39113422|91921163,12008902|110866603,83871542
euonymus japonicus|8764134,77927210,3412887|64888843|59135717,91938767,2953205|8764054,71493940
ilex opaca|25042764,130500038|18211811,76345681|81068278|3140473,101020893
ilex crenata|21247717,158972894,1232391||1232390,47465046,60892016|1735656
ilex altaclerensis|66450656||91905479,37104341,6581173|66461309
ilex paraguariensis|64238299||157220,10459782,154818073|83473174,10018940
daphne mezereum|87740459,547418,6899485||6274029,7748566|43598257,12658550,79601785
lonicera xylosteum|27244887|27244873|27244886,113598615|3535449,34846141
lonicera maackii|26258878,2665578,4173855|131009180|141544833,179290645|38287588,38287587
lonicera alpigena|102433332||53942102,53942105,89085947|48324173,37286307,48324174
lonicera nigra|60451850||53942802,34635261,53942804|24722554,18337559
viburnum tinus|64874395,15779955,3815923||31597599,134473686|40725666,77416279
viburnum rhytidophyllum|56905130,58011892|100050025|108055006,2946259|108055001
viburnum plicatum|99673440,106540081,189730193||84003955|22216104,47464626,196687831
heptacodium miconioides|40121109,131693221|16174259,4033634,87720665|16464172|175908403,175908680
philadelphus coronarius|41469823,118196142|49781411|90214567|110712969,143964899
berberis vulgaris|44424817|101768805|93187936,99768916|20397907,32924734
mahonia aquifolium|116431626,26063657,100049492||52426531,62490404|60110231,7425217
ribes alpinum|22631578,151363433,19407301||96639164|262522,55539294
myricaria germanica|82187325,1242656,1242797||1242819|82187326,82187329,82187331
tamarix ramosissima|28298718,32884035,136840511||61065555|61857144
clerodendrum trichotomum|2879269|64041544|61842336,64041528|64434661,99766106
vitex agnus-castus|42926804,12735472,7810443|12735481|1111953,12735478|118984077,120490846
hibiscus syriacus|107204851||45065721|85548809
nerium oleander|203808204,62331978,79879165||15016022,105643596|39482352
myrtus communis|174964372,71838478||71875349,71892166,12387523|39548834,5086156
acca sellowiana|15208813,38457903|1892157|32780468,53807264|29529627,190700494
pittosporum tobira|3857257,20452411,43577091||8955786,71886420,60732785|69260402,69260403
pittosporum tenuifolium|78086822,162105364,19061995||77171424,139210852|98523740
trochodendron aralioides|84941264||48872990,48919418,84941124|6396838
drimys winteri|66462302|66462308|37387709|11407883
sassafras albidum|28299532,94850743|1164764,61024660|97968328,99889473|3454590,180193318
lindera obtusiloba|51024773,130268643,66462100|18213674,72091297|4193198,18213137|
umbellularia californica|198872144|77505261,198042750|38384953,198121165|11619131
eucalyptus gunnii|57980996,86971717||61007230,57980999|
eucalyptus camaldulensis|29260641,177368447,26259111|65308650,7935461|65308646|
eucalyptus deglupta|60713250,71835311|38215603,71813367|47787860,71835310|71933434
corymbia citriodora|62747981,168309565|27238862,56295734|56295733,53789184|70469482,70469485
callistemon citrinus|33932645,32868363,114903444|38229380|36360644|38229379,60986945
metrosideros excelsa|3980193|66621984|159286677,159547566|10183360
melaleuca quinquenervia|83859092,71878489|10690882|83887580|70611824,70611847
psidium guajava|85431181||71810274,60562524,107263413|1772244,181764532
syzygium aromaticum|45497980,167477953||56155902,70613495,70613502|71830460,1030887
persea americana|56897424||115798942|2516724,58879261,57971138
cinnamomum verum|56968540|31016152|6187648,171286006,6184243|
ficus benjamina|17761430,52944937|71965270,71829198|124250833,15126766|145950021
ficus elastica|71883554|82836645|120879103,70468553|70468569
ficus microcarpa|2871638,70582908,39856467|2871827,112284316|71818183,71818191|
ficus macrophylla|20321997,98930629|27332874|71964824|71828900,71828998
ficus benghalensis|70468950,71846253|70625924|71988436,71988441|53947857,71638019
ficus religiosa|24254436,92405251|154925312|18410221|51600988,7192212
ficus sycomorus|109135245,69682099|48918664|88180034|34092478,113894799
artocarpus altilis|71849995,66091123|71980968|71835871|71849223,71852064
artocarpus heterophyllus|71848867|37949270,145733934,61162136|12346730|167546810,33666005,71948756
cecropia peltata|47365676,146517365,25117451|19375938|80465123,81585959|
grevillea robusta|37659715|51458749,486131,1895375|135405226,23839311|486135,68992599
macadamia integrifolia|53000561,71878629,71890740||71842732|71842717,71842722
brachychiton acerifolius|17610210|71908424|25780749,17025895|71908416,58211693
brachychiton populneus|32775900|4376791,145744844|145744848,145744849|98849735,20248531
ceiba speciosa|54896339|36031102|33934653,129503794|64754005,12459624
ceiba pentandra|49277603,78026650|32572526,62747056|49303202,51497834|76572313,91010445
bombax ceiba|161176518|98740203,19108592|101921311|26419552,110642868
ochroma pyramidale|71838109,71888257||71838113,71838117|71907252,71904463
adansonia digitata|74934077,34023781|34023858,20251313|6176051,6181855|34024211,34024013
adansonia grandidieri|57667706,67363565,4434442||128967485|175782946,23058816
theobroma cacao|32288167,6163324||73918661,73918729,70613810|186812507,47012852,25567294
coffea arabica|47962030,71829990||71903225|99057167,57657666
firmiana simplex|254360,129314506|4089810|15230947|29615703,2887362
durio zibethinus|3323799,31221249,7360600|30329809|14667366|22040350
pachira aquatica|33509195,71818562|71903967|6184122,71880374|18218105,7898458
hevea brasiliensis|113477748|113442505,46478388,77220575|59562215|27579197,27579201
ricinus communis|67712108,85389159,71951189||62358688,67932401|17602567,28520304
hippomane mancinella|54547905,33641238,60760517||38709019,60760527|7894318,34450198
aleurites moluccanus|48259871,183731083|118817114|43579434|4262401
triadica sebifera|4093320,54445035,60978441|||8268362
jatropha curcas|26583441,71907556||21956733,21958376|71847042,71847055
casuarina equisetifolia|11996326,71817591|51542144|46569585,653413,150580462|52841112
carica papaya|42780249,143533014|106029153|1190667,20260339|71940139,71944204
moringa oleifera|33257680,97845020||64929140,33553276,8888662|99782315,30366613
annona cherimola|6763073||115953845|12134190,1343754
annona muricata|17704282,71880742|48532243|51505831,57182598|54023524
averrhoa carambola|99590672,71848183|51597862,51598355|71880734|32425295,71948890
garcinia mangostana|56969057||72558348,72558349,6183939|23173767,23173769,15985538
manilkara zapota|66092252|10738240,106794343|56882419,56969255,196438267|70817794
argania spinosa|69174302,2791765,48976941||203376710|85469155,44456070,203376707
vitellaria paradoxa|141639482,118032033,181876894||66768201,32643451,61922057|122869761,792432
diospyros virginiana|114631883,4822298,4822341|99973453,75666027|65167453,1309318,3161022|179617873,179617776
phytolacca dioica|32692730|193666350,200432712|32765624,193665901,66777702|3518256
coccoloba uvifera|58113165|62636504,6178681|32776603|60532903,40027351
rhizophora mangle|71906316,71906324,71935841|71906345|71935823,71935857|29616190,61288672
terminalia catappa|10893598,71812065|54297786,60983612|68044457,148068413|85446735,68044562
santalum album|25504072,182949675|51716293,148975514|11886489,25504171|67744241
plumeria rubra|27467068,97813012,18258450||140583836,32772389|71898415,179654452
cascabela thevetia|65219244|130122901|124521556,134849873|50600037,65219242
boswellia sacra|71187353,159594538,19800238|116034430,30469538,173903492|12871405|19989036
commiphora myrrha|190932331|||
dracaena draco|55064976,35477302,40175422|||71902752,71902738
yucca brevifolia|69347757,87318161,32528777||89319017,89321711|32528762,4420888
yucca gigantea|30061280,30061281,15264898||51631687,1190825,1190824|
cordyline australis|37695275|76708245,1892703|1191957,15213913|7929104
aloidendron dichotomum|378173,23279099,22486968|45152157,64966251,9715722|37667925|
beaucarnea recurvata|138775671,15208876|14319876,71881718|14319922,71881627|
ravenala madagascariensis|74856630,49357295,17704423|48585842,125702657|112434472|138550,39369497
musa basjoo|51506188,38943045||61234028,61234031|
dicksonia antarctica|3457932,1928178||116039750,53340059,53340061|
cycas revoluta|64805370,58479569,19387406|6842362|46385012,15212360|79274075
cocos nucifera|4417303,3827503,71814071||63893211,71859106,71931242|94096109,61500498
phoenix dactylifera|26079742|46527527|32583593|115027962
washingtonia filifera|17951633,37667930|15459553|46335962,2751494|
washingtonia robusta|15231431,158742656|70468924,70468936|6109833,4051277|38234307,38234308
butia odorata|15263079,15942280,37088989|||15942233
brahea armata|78842141,97837173|15459486,126154021|154077885,61162815|154101586
jubaea chilensis|37667928,15209045,50292152|12039277|68875973|37601646,3488481
syagrus romanzoffiana|72941155,84672319,71893041|15458734||58904839,71876145,141561363
roystonea regia|178938683|116538684|123042342,71484913|71909184,71908983
elaeis guineensis|60623473,56883556,122881958|51566891||183738748,1483812,13809442
areca catechu|32796242,145162947|54929491|126323294|30607537,143636124,126320075
howea forsteriana|157795456,154052660|53591585|71485073,81664212|
sabal palmetto|147064578,83883682,14780488||83883683|
""")

CAMELLIAS = read_camellias(r"""# Camellia varieties: those with a free picture, and those in the plant list of the Camellia Park of Locarno.
# number in the register|name|also called|species|Japanese name|first published|country|colour|second colour|pattern|flower form|size|season|scented|in Locarno|pictures
# Colour: w white, l light pink, p pink, r red, d dark red, y yellow, v purple. Pattern: s striped, e edged, b blotched.
# Form: 1 single, s semi-double, a anemone, p peony, r rose form double, f formal double, d double. Size: m s M L V.
# Season: e early, m middle, l late. The facts come from the Dataset of Camellia Cultivar Names in the World,
# Wang et al. 2020, https://doi.org/10.5281/zenodo.4305197, CC BY 4.0. Pictures are numbers on Wikimedia Commons.
28|Ace of Hearts||japonica||1963|USA|r|||s|L|el||y|
34|Ack-Scent||japonica hybrid||1979|USA|l|||p|L|m|y|y|
22665|Adelina Patti||japonica||1889|Japan|p|w|e|1||||y|
22685|Adolphe Audusson||japonica||1910|France|d||s|s|L|||y|
22687|Adolphe Audusson Variegated||japonica||1941|USA|d|w|b|s|V|m||y|
22702|Adrien Lebrun||japonica||1843|USA|r|p|s|p|L|||y|
22742|Ai-no-izumi||rusticana|爱の泉|1975|Japan|l|||f|s|em||y|
22745|Aitonia|Rosa Simplex|japonica||1825|UK|r||s|1||||y|
22792|Akashigata||japonica|明石潟|1859|Japan|p|||s|V|em|||60986273,130047173
22800|Akatsuki-no-kaori||Higo|暁香|1964|Japan|l|||s|M|m||y|
22819|Akebono||japonica|曙|1931|Japan|l|||1|L|e||y|
22846|Aki-no-yama||japonica||1789|Japan|w|r|s|1|M|e||y|130353564
22850|Akita||rusticana||1993|USA|l|||s|M|l||y|
87|Alba Insignis||japonica||1849|New Zealand|w|||f||||y|
118|Alba Plena||japonica||1797|China|w|||d|L|||y|203609668,88175360,18506313
133|Alba Simplex||japonica||1816|Germany|w|p|s|1|M|||y|
159|Albertii||japonica||1841|China|l|p|s|p||||y|39153386,39153598,180780440
163|Albino Botti||japonica||1867|Italy|w|r|s|f|V||||43121152
189|Alexander Hunter||japonica||1941|Australia|r|||1||||y|
232|Alice Wood||japonica||1960|USA|r|||f|L|em||y|
275|Alta Gavin||japonica||1962|USA|w|p|e|s|L|ml||y|
280|Althaeiflora||japonica||1825|UK|r|||p|L||||18506233,180774423,5307350
324|Ama-no-gawa||japonica|天の川|1859|Japan|w|||s|M|ml||y|
312|Amalia||japonica||1852|Italy|p|r|s|||||y|
319|Amalia Servi||japonica||1855|Italy|r|||f|M|||y|
350|Amelia Brozzoni||japonica||1853|Italy|p|w|s|f||||y|
402|Andromeda||japonica||1952|Australia|w|r|s|s|L|||y|
411|Anemoniflora||japonica||1814|China|r|||a|M|||y|41947112,41946977,12537793
433|Angela Cocchi||japonica||1856|Italy|w|r|s|f|M|m||y|20804737
476|Ann Blair Brown Variegated||japonica||1977|USA|l|w|b|a|||||46842214
498|Anna Bruneau||japonica||1880|France|r|||f||||y|
501|Anna Frost||japonica||1849|Italy|p|||f||||y|
528|Anne de Bretagne||japonica||1993|France|w|||f||l||y|
584|Anticipation||williamsii||1962|New Zealand|p|||p|L|el|||91930633,48229580
594|Antonietta Bisi||japonica||1846|Belgium|w|||f||||y|
613|Aoi-sangoshō||japonica|青い珊瑚礁|1995|Japan|v|||1|m|m|||145975975,145975981,145975988
624|Apollo||japonica||1843|Italy|p|||f|L|||y|
638|April Blush||japonica||1993|USA|l|||s|L|m||y|
639|April Kiss||japonica||1995|USA|r|||f|s|m|||33440236,61200291,61200292
641|April Remembered||japonica||1993|USA|w|||s|V|el||y|60986233
642|April Rose||japonica||1993|USA|r|||f|M|l||y|117985130
645|April Tryst||japonica||1993|USA|r|||a|L||||61192661,61192665,60986225
692|Arciduca Carlo||japonica||1855|Italy|w|r|s|f|M|||y|
761|Asagao||japonica|朝顔|1699|Japan|l|||s||m||y|
780|Asahi-no-mai||Higo||1912|Japan|r|||1|L|m||y|
781|Asahi-no-minato||Higo|旭の湊|1912|Japan|r|||1|M|m||y|
794|Asakura||sasanqua|朝倉|1974|Japan|w|||s|L|e||y|
808|Ascona||japonica||1985|Switzerland|r|||s|M|||y|
23696|Ashton's Pride||hybrid||2008|USA|l|||1|||||61104993
822|Aspasia Macarthur||japonica||1848|Australia|w|||p|L|||y|517522
873|Auguste Delfosse||japonica||1855|Belgium|r|w|s|f||||y|820073
917|Autumn Dawn||japonica||1994|USA|p||e|p|M|||y|
23709|Autumn Spirit||hybrid||2008|USA|p|||p|s|e|||192108548
927|Ave Maria||japonica||1955|USA|p|||f||||y|
995|Baby Bear||rosiflora × tsaii||1976|New Zealand|l|||1||||y|
1000|Baby Pearl||japonica||1980|USA|w|||f|s|m||y|67197899
1067|Ballet Queen||williamsii||1976|New Zealand|p|||p|L|ml||y|
1096|Barbara Clark||saluenensis × reticulata||1958|New Zealand|p|||s|M|||y|
1103|Barbara Hillier||hybrid||1954|UK|p||||L|||y|
1106|Barbara Mary||japonica||1965|Australia|l|||p|L|em|y|y|
1116|Barbara Woodroof||japonica||1956|USA|l|||a|M|||y|1875076
1154|Baronne de Bleichroeder||japonica||1878|Belgium|w|r|s|f|L||||43014426
1156|Baronne Leguay||japonica||1873|USA|w|d|s|f||||y|
1194|Beatrice Emily||sasanqua||1957|Australia|w|||p||||y|
1255|Bella d'Etruria||japonica||1851|Italy|r|w|s|f|L|||y|
1262|Bella di Chiavari||japonica||1867|Italy|r|||f||||y|
1267|Bella di Pisa||japonica||1851|Italy|p|w|s|f||||y|
1285|Bella Lambertii|Bella Lamberti|japonica||1851|Italy|r|||f|L|||y|
1291|Bella Portuense||japonica||1872|Portugal|l|r|s|f|L|||y|
1292|Bella Romana||japonica||1856|Italy|p|r|s|f||m||y|86296066
1298|Bellbird||hybrid||1970|Australia|p|||1|s|||y|
1310|Belle Jeanette||japonica||1850|France|r|w|s|d|V|m||y|
1347|Beni-arajishi||rusticana|紅荒獅子|1859|Japan|d|||p||e||y|
1349|Benibana-cha||sinensis||1957|Japan|p|||1||e|||181798914
1351|Benibotan|Herme Pink|japonica||1859|Japan|r|||p|L|||y|
1428|Beniyuki||japonica||1957|Japan|r|||1|s|||y|
1459|Berenice Boddy||japonica||1947|USA|l|||s|M||||60986266,60986269
1461|Berenice Perfection||japonica||1965|USA|l|p|e|f|M|m||y|
1523|Bettie Patricia||sasanqua||1957|USA|p|||r||||y|
1536|Betty Cuthbert||japonica||1962|Australia|p|||f|L|m||y|63228861
1555|Betty Ridley||reticulata hybrid||1974|USA|p|||f||e|||91907678
1559|Betty Sheffield||japonica||1951|USA|w|r|s|s|L|||y|67185453
1563|Betty Sheffield Coral||japonica||1963|USA|p|||s||ml||y|
1570|Betty Sheffield Pink||japonica||1956|USA|p|||s|V|ml||y|
1594|Beverley Caffin Rosea||japonica||1947|Australia|r|||s|||||52136478,62020156
1610|Bicolor||japonica||1830|UK|p|w|s|1||||y|
1612|Bicolor de la Reine||japonica||1859|Belgium|p|||f|V||||20801523
1653|Bill Quattlebaum||japonica||1967|USA|r|||a|V|||y|
1661|Billie McFarland||japonica||1963|New Zealand|r|||s|V|||y|
1697|Black Lace||reticulata hybrid||1971|USA|d|||r|M|ml||y|53810577,1875081
1701|Black Magic||japonica||1991|USA|d|||s||ml||y|
1722|Blaze of Glory||japonica||1965|USA|r|||a|V|em||y|67197900
1726|Blood of China||japonica||1938|USA|p|r|b|p|L|ml||y|
1736|Blue Danube||williamsii||1960|USA|p|||p|M|m||y|
1751|Blush Purity||japonica||1993|USA|w|l|e|f||ml||y|
1762|Bob Hope||japonica||1972|USA|d|||s|L|ml||y|19025403
1766|Bob's Tinsie||japonica||1962|USA|r|||a|m|m||y|41946269,41946216,41945857
1781|Bokuhan||japonica|卜伴|1719|Japan|r|||a|m|m||y|41946747,41944581,41946368
1813|Bonomiana||japonica||1858|Italy|w|r|s|f|M||||20793283
1851|Botanyuki||rusticana|牡丹雪|1967|Japan|w|||s|M|l||y|
1912|Brigadoon||williamsii||1962|USA|p|||s|L|m|||3804437
1921|Brigida Rizzini||japonica||1984|Italy|w|r|s|f|M|||y|
1939|Broceliande||japonica||1993|France|d|||1||em||y|
1958|Brooksie Anderson||sasanqua||1962|USA|l|||d|s|e||y|
1979|Brushfield's Yellow||japonica||1970|Australia|w|||a|M|m||y|
2001|Buddy||japonica||1964|USA|p|||s|M||y|y|
2986|C. M. Hovey||japonica||1850|USA|r|||f||||y|
2988|C. M. Wilson||japonica||1948|USA|w|p|e|s|L||||46831676
2095|California||japonica||1942|Japan|r|||s|L|m||y|
2133|Camilla Hebert||japonica||1859|Italy|w|||r|L|||y|
2143|Campari||japonica||1972|USA|p|r|s|f|M|l||y|
2151|Campbellii (Guichard)|Campbelli|japonica||1894|USA|r|||s||l||y|
2160|Can Can||japonica||1961|Australia|l|p|e|p|s|||y|
2173|Candidissima||japonica||1833|Japan|w|||f|M|m||y|
2181|Candy Cane||japonica||1963|USA|w|r|s|d||em||y|
2183|Candy Mint||japonica||1987|USA|p|r|s|a|m|m||y|
2232|Captain Rawes||reticulata||1830|China|p|||s|V||||135512243,135512622
2235|Cara Mia||japonica||1960|USA|l|||s|V|em||y|
2255|Cardinal's Cap||japonica||1961|USA|r|||a|m|ml||y|
2280|Carlotta Grisi||japonica||1848|Italy|r|w|s|f||||y|
2285|Carlotta Pisani||japonica||1855|Italy|p|||f||||y|
2304|Carnival Princess||japonica||1971|USA|l|w|e|s|L|m||y|
2313|Carol Lynn||japonica||1957|USA|w|r|s|s|L|em||y|
2324|Carolina Franzini||japonica||1855|Italy|w|r|s|f||||y|
2375|Carter's Sunburst||japonica||1959|USA|l|p|s|s|V|ml||y|
2376|Carter's Sunburst Blush||japonica||1977|USA|l|p|s|p|V|||y|
2404|Castagnola||japonica||1852|Italy|p|||f|L|||y|
2417|Catherine Cathcart||japonica||1938|USA|p|w|b|d||l|||61201695
2473|Centifolia Alba||japonica||1846|Italy|w|||f||||y|
2522|Chandleri|Chandleri Rubra|japonica||1825|Australia|r|w|b|a||||y|816867
2548|Charles Colbert||williamsii||1959|Australia|p|||s|M|||y|157280843
2562|Charles Michael||williamsii||1951|UK|p|||1|M|||y|
2572|Charlie Bettes||japonica||1960|USA|w|||s|V|e|||160102969
2616|Cherries Jubilee||japonica||1983|USA|r|||s|L|m||y|
2632|Cheryll Lynn||japonica||1967|USA|l|||f|L|m||y|
2640|Chidan||japonica||1949|China|d|||f|M|||y|
2733|Chōjiguruma||sasanqua||1789|Japan|p|||1|s|e||y|181799812
2835|Chūbu-tsukimiguruma||japonica||1972|Japan|p|||1|M|m||y|
2880|Cinnamon Cindy||japonica × lutchuensis||1974|USA|w|||p|m|el||y|
2891|Citation||williamsii||1958|UK|l|||s|L|||y|2859413
2917|Claritas|Elegans Alba|japonica||1836|UK|w|||d||||y|
2923|Claudia Phelps||japonica||1949|USA|l|w|b|s|L|||y|
2939|Cleopatra||japonica||1839|USA|d|||a||||y|
2961|Cloisonné||japonica||1990|USA|l|||s|M|ml||y|
2965|Clotilde|Principessa Clotilde|japonica||1844|France|w|r|s|f|M|||y|
3010|Coed||japonica||1963|USA|w|||r||em||y|
3057|Commander Mulroy||japonica||1962|USA|l|w|e|f|M|m||y|
3063|Commensa|Reine des Fleurs|japonica||1843|Belgium|p|w|s|f|M|m||y|
3093|Comte de Gomer|Conte de Gomer|japonica||1860|Italy|l|r|s|f||||y|
3169|Confetti Blush||japonica||1972|USA|p|r|s|s||||y|
3173|Confucius||reticulata hybrid||1954|China|p|||s|L|m||y|
3181|Conquistador||japonica||1959|USA|p|||s|L|ml||y|
3182|Conquistador Variegated||japonica||1960|USA|p|w|b|||||y|
3183|Conrad Hilton||japonica||1955|USA|w|||p||||y|
3199|Conte Bouturlin||japonica||1853|Italy|r|||f|m|ml||y|
3206|Conte Cicogna|Conte Gian Pietro Cicogna|japonica||1852|Italy|r|w|b|||||y|
3211|Conte di Cavour|Conte Cavour|japonica||1881|Italy|r|||f|V|||y|
3241|Contessa Bouturlin||japonica||1845|Italy|p|w|s|f|V|||y|
3255|Contessa Lavinia Guicciardini|Paolina Guicciardini|japonica||1874|Italy||||||||y|
3309|Coppelia Alba||williamsii||1962|UK|w|||1|M|m||y|
3310|Coquettii||japonica||1839|France|r|||f|m|||y|116965223,116965221,25153323
3311|Coquettina||japonica||1853|Italy|w|r|s|f|L|||y|
3318|Coral Delight||williamsii||1975|USA|p|||s|M|m||y|
3355|Cornish Snow||saluenensis × cuspidata||1948|UK|w|||1|s|||y|41943994
3358|Cornish Spring||japonica × cuspidata||1973|USA|p|||1|m|||y|57513334
3376|Coronation||japonica||1872|Australia|p|w|b|s||||y|
3377|Coronation (US)||japonica||1954|USA|w|||s|V|m|||160102971
3383|Corradino||japonica||1860|Italy|l|w|s|f|||||20825011
3399|Cotton Tail||japonica||1965|USA|w|||p|m|m||y|
3410|Countess of Derby||japonica||1856|Italy|p|w|s|d|||||20804717
3426|Cover Girl||japonica||1964|USA|p|||f|M|ml||y|
3427|Covina||japonica||1934|USA|r|||s|s|m||y|194110812
3469|Crimson Candles||reticulata × fraterna||1995|USA|p|||1|M|m|||61200235,61200240,61200241
3475|Crimson King||sasanqua||1937|Japan|d|||s|L||||53810580
3476|Crimson Perfection||japonica||1839|Belgium|r|d|e|f|M||||66433102,66433103
3482|Crinkles||williamsii||1957|Australia|p|||s||m||y|
3500|Cruciata||japonica||1840|Italy|d|w|e|d|M|||y|
3516|Cup of Beauty||japonica||1857|USA|w|p|s|f||||y|
3519|Curtain Call||reticulata||1979|USA|p|||s|V|||y|134704338
3543|Dahlohnega||japonica||1986|USA|y|||f|M|m||y|21400214,156390493
3584|Daintiness||williamsii||1971|New Zealand|p|||s|L|m|||55888550
3707|Daviesii||japonica||1843|UK|r|||f|L|||y|
3713|Dawn's Early Light||japonica||1985|USA|l|||p|L|el||y|
3721|Daydream||sasanqua||1948|USA|w|p|e|1|L|||y|
3725|Dayinhong|Shot Silk|reticulata||1930|China|p|||r|m|||y|
3733|Dazzler||hiemalis||1960|USA|r|||s|M|e||y|
3738|De La Reine||japonica||1846|Belgium|w|p|s|f||||y|
3747|Dear Jenny||japonica||1957|USA|w|||s|L|el||y|
3749|Debbie||williamsii||1966|New Zealand|p|||a|M|||y|63756365,57548302,2859415
3760|Debutante||japonica||1930|USA|l|||p|M|e||y|
3826|Demi-Tasse||japonica||1962|USA|p|||s||||y|
3849|Desire||japonica||1977|USA|l|p|e|f|L|||y|
3903|Diddy's Pink Organdie||japonica||1953|USA|p|l|e|f||m||y|
3943|Dixie Knight Supreme||japonica||1962|USA|d|w|b|s||||y|
3961|Doctor Burnside||japonica||1962|USA|d|||s|V|m||y|
4063|Donation||williamsii||1941|UK|p|||s|L|m||y|106190160,106190239
4092|Donnan's Dream||japonica||1984|USA|w|||f|L|||y|
4120|Dorothy Culver||japonica||1978|USA|w|||p|V|m|||160102974
4172|Doutor Balthazar de Mello||japonica||1891|Portugal|p|w|s|f||||y|
4186|Dr. Burnside||japonica||1962|USA|d|||s|V|m||y|
4192|Dr. Clifford Parks||reticulata × japonica||1972|USA|r|||a|V|m||y|2859405,3804516,91923386
4242|Dr. Lilyan Hanchey||japonica||1976|USA|l|||f|M|m|||67197902
4271|Dr. Tinsley||japonica||1949|USA|l|||s||m||y|2247857,61216671
4284|Drama Girl||japonica||1950|USA|p|||s|V|m||y|2247866
4292|Dream Girl||sasanqua × reticulata||1966|USA|l|||s|V|e||y|
4297|Dresden China||williamsii||1980|New Zealand|l|||p||ml|||67089966
4304|Drouard Gouillon||japonica||1840|France|w|||p|M|||y|
4329|Duc de Bretagne||japonica||1846|France|p|w|s|f||||y|
4372|Duchesse d'Orleans||japonica||1839|Italy|w|r|s|f|L|||y|
4373|Duchesse de Berry||japonica||1848|Italy|w|||f|M||||3698664,3698660
4371|Duchesse de Nassau||japonica||1863|Belgium|l|||f|L|m|||45024771
4389|Duftglöckchen||japonica × lutchuensis||1990|Germany|p|||1|s||y|y|
4430|Dwarf Shishi||sasanqua||1988|USA|r|||s|s|||y|
4565|E. G. Waterhouse||williamsii||1955|USA|p|||f||ml||y|51552239,48433834,51656576
4449|Easter Morn||japonica||1966|USA|p|||s|V|ml||y|
4484|Ecume de Mer||japonica||1993|France|p|w|e|1|s|em|y|y|
4488|Ed Combatalade||japonica||1977|USA|r|||f|M|ml||y|
4509|Edith Linton||japonica||1941|USA|p|||s||||y|
4568|Egao||Higo|笑顔|1830|Japan|l|||s|M|l||y|
23632|Egao Corkscrew||vernalis||2002|USA|p|||s|s|em|||91907652
4604|Eleanor Hagood||japonica||1941|USA|l|||f|M|l||y|
4639|Elegans||japonica||1830|UK|p|||a|V|||y|60996963
4636|Elegans Champagne||japonica||1977|USA|w|||a|L|em||y|160102973
4642|Elegans Splendor||japonica||1971|USA|l|||a||||y|
4643|Elegans Supreme||japonica||1960|USA|r|||a||ml||y|
4659|Elena Nobili||japonica||1875|Italy|r|||f||||y|
4705|Elizabeth de Rothschild||williamsii||1951|UK|p|||d|L|ml||y|
4710|Elizabeth Dowd Silver||japonica||1974|USA|l|w|s|r|L|||y|
4720|Ella Ward Parsons||japonica||1968|USA|w|||f|M|||y|
4748|Ellamine||williamsii||1958|Australia|p|||1|L|m||y|
4774|Elphinstoniana||japonica||1830|UK|r|w|b||L|||y|
4779|Elsie Jury||williamsii||1964|New Zealand|p|||p|L|l||y|
4836|Emma||japonica||1838|UK|w|||d||||y|
4861|Emmett Pfingstl||japonica||1950|USA|d|||r||||y|
4872|Emperor||hybrid||1845|UK|l|w|e|r|M|||y|
4928|Erebo||japonica||1876|Italy|d|||f|L|||y|
4937|Erin Farmer||japonica||1956|USA|l|||s|L|m||y|
4946|Erminia Sevesi||japonica||1987|Italy|w|||p|m|l||y|
5005|Etoile Polaire|Stella Polare|japonica||1861|France|r|w|s|f||||y|
5015|Eugene Lizé||japonica||1894|USA|w||b|p|L|em||y|
21769|Eugenia de Montijo||japonica||1986|Spain|r|||f|M|||y|
5019|Eugenia Parlatore||japonica||1878|Italy|p|r|s|f|V|||y|
5089|Eximia||japonica||1830|UK|r|||d|m|||y|
5097|Exquisite (Waterhouse)||sasanqua||1947|Australia|l|||1|||||60433233
5098|Extravaganza||hybrid||1960|USA|w|r|s|a|L|m||y|
5105|Ezo-nishiki||Higo|蝦夷錦|1830|Japan|r|p|b|1|L|||y|113876164
5118|Fair Lass||saluenensis × reticulata||1961|New Zealand|l|||s|||||157327322
5135|Faith||japonica||1956|USA|p|||p|V|em|||45182990
5150|Fanny||japonica||1835|Italy|r|||s|L|||y|
5195|Fashionata Variegated||japonica||1967|USA|p|w|b|||||y|
5207|Fawn||japonica||1976|USA|p|||s|M|m||y|
5234|Felice Harris||hybrid||1961|USA|p|||s|L|||y|
5246|Fenejiao||reticulata||1981|China|p|||s|m|e|||24660559
5299|Ferruccio||japonica||1851|Italy|p|||f||||y|
5324|Fimbriata||japonica||1816|China|w|||f||||y|41946961,41946953
5331|Finlandia||japonica||1941|USA|w|||s|L|em||y|
5342|Fir Cone Variegated||japonica||1952|USA|d|w|b|s|m|||y|
5346|Fire Dance||japonica||1980|USA|d|||s|L|m||y|
5347|Fire Falls||japonica||1953|USA|r|||d||||y|91929904
5376|Flame||japonica||1940|Japan|r|||s|V|m||y|
5413|Floradora Girl||japonica||1961|USA|l|||s||||y|
5513|Forty-Niner||reticulata × japonica||1971|USA|r|||p|V|em||y|
5539|Fragrant Joy||rusticana × lutchuensis||1983|USA|p|||r|m||y|y|
5541|Fragrant Pink||rusticana × lutchuensis||1970|USA|p|||p||em|y|y|
5544|Fragrant Star||japonica||1958|USA|w||||L|m|y|y|
5570|Francesca da Rimini||japonica||1857|Italy|r|||f||||y|
5575|Francesco Ferruccio||japonica||1846|France|d|||f||||y|
5582|Francie L.||saluenensis × reticulata||1964|USA|p|||s|V|||y|
5592|Francofurtensis||japonica||1834|Germany|r|||f|V|||y|
5603|Frank Houser||reticulata hybrid||1962|USA|p|||s|V|em|||21400359
5610|Frankie Winn||japonica||1975|USA|p|||p|V|ml|||23452890
5614|Frans Van Damme||japonica||1878|Belgium|p|w|s|f|L|||y|
5626|Fred Sander||japonica||1913|Belgium|r|||s|V|||y|19025277
5638|Freedom Bell||hybrid||1965|USA|r|||s|M|em||y|
5659|Frost Prince||hybrid||1979|USA|p|||1|L|e||y|
5661|Frost Queen||japonica||1973|USA|w|||s||l||y|
5715|Fuji-no-yuki||hiemalis|不二の雪|1957|Japan|w|||r|L|||y|
5757|Fukurin-wabisuke||Wabisuke|覆輪佗助|1971|Japan|l|p|e|1||em||y|
5764|Fukutsuzumi||japonica||1971|Japan|d|||1||l|||45263171
5773|Fulgens d'Italie|Plutone Vera|japonica||1841|Italy|r|w|s|f||||y|
5796|Furō-an||japonica||1954|Japan|l|||1|M|||y|
5862|Galaxie||williamsii||1966|USA|w|p|s|s|M|ml|||57799530,57799532
5870|Gallant Array||japonica||1957|USA|r|||p||||y|
5886|Garden Glory||williamsii||1974|USA|p|||r|M|el||y|156860761
5910|Gauntlettii|Lotus|japonica||1909|Japan|w|||1|L|||y|
5907|Gay Baby||hybrid||1978|New Zealand|p|||s||||y|
5914|Gay Chieftain||japonica||1966|USA|p|r|s|p|V|ml||y|
5917|Gay Marmee||japonica||1959|Australia|l|||s|||||51688055,51717336,59814286
5930|Gee Homeyer||japonica||1974|USA|p|||f||m||y|
5963|General Colletti|General Coletti|japonica||1850|Italy|d|w|b|||||y|
5971|General George Patton||japonica||1946|USA|p|||f|L|||y|
5979|General Lamoricière||japonica||1909|France|l|||f||||y|
5981|General Leclerc||japonica||1920|France|d|||p|L|||y|
6078|Georges Durivault||japonica||1993|France|r|||p|L|||y|
6109|Gertrude Jekyll||japonica||1995|UK||||||||y|
6148|Giardino Santarelli||japonica||1862|Italy|r|w|s|f|V|||y|
6149|Giardino Schmitz||japonica||1861|USA|l|w|e|f||||y|
6159|Gigantea|Kelvingtonia|japonica||1830|France|p|r|b|s|L|||y|1875213
6161|Gigantea Red||japonica||1945|France|r||||V|l||y|
6202|Ginryū||vernalis|銀竜|1789|Japan|w|||s||||y|
6219|Giovanna Barbara||japonica||1991|Italy|p|||s|M|ml||y|
6271|Giuseppe Traverso||japonica||1978|Italy|p|r|s|r|M|m||y|
6274|Giuseppina Mercatelli||japonica||1881|Italy|w|r|s|f|L|||y|
6279|Glacier||japonica||1972|Australia|w|||s||||y|
6293|Gladys Wannamaker||japonica||1958|USA|l||||V|m||y|
6306|Glenn's Orbit|Glen's Orbit|williamsii||1962|UK|r|||s|M|||y|
6323|Gloire de Nantes||japonica||1894|USA|p|||s|M|e||y|
6331|Gloria del Verbano||japonica||1845|Italy|r|w|s|f||||y|
6384|Golden Fleece||williamsii||1966|USA|w|||p||ml||y|
6428|Goshozakura||sasanqua||1898|Japan|w|r|e|1|s|||y|
6442|Governor Mouton||japonica||1934|USA|r|w|b|s|L||||41946704,41946701
6476|Grady's Egao||sasanqua||1995|USA|l|||s||||y|
6482|Granada||japonica||1969|USA|r|||s|V|m||y|
6493|Grand Marshal||japonica||1988|USA|d|||a|M|||y|
6496|Grand Prix||japonica||1968|USA|r|||s|V|m||y|820081,19025548
6498|Grand Slam||japonica||1962|USA|d|||a|V|m||y|
6500|Grand Sultan|Gran Sultano|japonica||1841|USA|r|||f||||y|
6532|Granthamiana||granthamiana||1956|UK|w|||1|V||||153484025,153484028
6581|Gubijin||japonica|虞美人|1971|Japan|p|||p|M|||y|
6597|Guilio Nuccio||japonica||1955|USA|p|||s|V|em||y|
6639|Guthriana||japonica||1844|Belgium|p|v|s|f|L|||y|
6650|Gwenneth Morey||japonica||1963|Australia|w|||a|M|ml||y|160102975
6702|Hagoromo||japonica||1695|Japan|p|||s|L|||y|41947072,41944737,41947160
6732|Hakubotan||japonica|白牡丹（関東）|1879|USA|w|||p|L|l||y|
6744|Hakuhan-kujaku||japonica||1966|Japan|w|r|b|s||m||y|41943852
6758|Hakurakuten||japonica|白楽天|1934|Japan|w|||1|m|m||y|
6772|Hakusen||Higo|白扇|1964|Japan|w||||L|||y|
6778|Hakushū||japonica|伯州|1979|Japan|w|||1|M|e||y|
6783|Hakutaka|Higo-hakutaka|Higo||1800|Japan|w||||L|||y|
6836|Hanadaijin-benten||sasanqua||1983|USA|p|||1|L|e||y|
6910|Hanatachibana||japonica||1859|Japan|p|w|s|s|L|ml||y|
6940|Happy Higo||japonica||1990|USA|r|||1|V|m||y|
6941|Happy Holidays||japonica||1984|USA|l|||f|L|em||y|
6969|Harold L. Paige||japonica × reticulata||1974|USA|r|||p|V|l||y|
7025|Haru-no-utena||japonica|春の台|1841|Japan|l|p|s|s|L|l||y|
7089|Hatsukari||Wabisuke||1859|USA|p|w|s|1|s|e||y|
7123|Hatsuwarai||Higo||1956|Japan|l||||L|l||y|
7131|Hawaii||japonica||1961|USA|l|||p|V|em||y|
7218|Helen Bower||japonica||1963|USA|r|||r|V|ml||y|
7284|Henry E. Huntington||reticulata||1994|USA|p|||s|V|||y|
7496|Hi-no-hakama||sasanqua|緋の袴|1898|Japan|p|||1|M|||y|
7354|High Fragrance||hybrid||1985|New Zealand|w|||p|M|ml|y|y|91929917
7368|High Wide'n Handsome||japonica||1960|USA|p||s|s|V|||y|
7382|Higo-kyō-nishiki||Higo||1912|Japan|w|r|s||M|||y|
7390|Higo-ōzeki||Higo|肥後大関|1971|Japan|r|||1|L|||y|
7425|Hikarugenji|Herme|japonica||1859|Japan|p|w|s|p||ml||y|6761570
7441|Himatsuri||rusticana||1960|Japan|r|w|b|p|s|m||y|
7462|Hime-shirayuki||rusticana||1968|Japan|w|||s|s|ml||y|
7475|Hina-wabisuke||Wabisuke|皺佗助|1968|Japan|p|||1|s|el||y|
7507|Hinomaru||Higo|日の丸|1912|Australia|p|||1|M|l||y|
7533|Hiodoshi||Higo|緋威|1912|Japan|r|||1|L|||y|
7545|Hippolyte Thoby||japonica||1971|France|r|||f||ml||y|
7576|Hiryū-nishiki||vernalis||1935|Japan|r|w|b|r||||y|
7589|Hishikaraito||japonica|菱唐糸|1844|Japan|r|||a|M|l||y|91929303
7667|Holly Bright||japonica||1985|USA|p|||s|L|||y|
7691|Honeymoon||nitidissima hybrid||1991|USA|w|||s|M|l||y|
7793|Hopkin's Pink||japonica||1946|USA|l|r|s|p|m|ml||y|
7822|Hōsenji||japonica|宝専寺|1979|Japan|p|||1|s||||146266375,146266415
7892|Howard Asper||reticulata × japonica||1965|USA|p|||p|M|m||y|
7978|Humilis||japonica||1826|UK|w|||||||y|
8033|Ice Follies||williamsii × oleifera||1992|USA|p|||s|L|l|||106220529
8056|Ichiraku||rusticana|一楽|1966|Japan|w|||1|s|l||y|
8067|Ida Borrini||japonica||1853|Italy|p|w|e|d|M|||y|
8091|Ignea||japonica||1835|France|d|||d||||y|
8131|Il Cigno||japonica||1845|Italy|w|||f|M|m||y|
8138|Il Gioiello||japonica||1867|Italy|r|w|s|f|s|||y|
8146|Il Tramonto||japonica||1858|Italy|r|p|s|f|L||||116449502,824937
8173|Imakumagai||Higo||1912|Japan|p|||1|L|||y|
8179|Imbricata Alba||japonica||1834|UK|w|p|s|f||||y|
8194|Imbricata Rubra||japonica||1882|UK|r|||f||||y|56905105
8226|Imura||japonica||1938|USA|w|||s|V|||y|
8230|In the Pink||japonica||1971|USA|p|||f|M|ml|||64798748
8252|Incarnata||japonica||1812|China|l|||f|M|||y|
8254|Incomparabile||japonica||1928|Italy||||f||m||y|
8288|Inspiration||hybrid||1954|UK|d|||s||||y|
8294|Interval||reticulata hybrid||1972|USA|p|||s|V|||y|
8358|Isabella Spinola||japonica||1849|Italy|r|w|s|f|L|||y|
8368|Isaribi||hybrid|漁火|1982|USA|p|||s|m||||61094216
8391|Island Sunset||hybrid||2006|USA|p|||s|M|ml|||194110672
8418|Italiana||japonica||1855|Italy|r|||d|L|||y|
8498|Izumusume||japonica||1979|Japan|d|||1|s|||y|
8850|J. J. Whitfield||japonica||1950|USA|d|||s|L|||y|
8527|Jackpot||hybrid||2006|USA|p|||s||||y|
8528|Jacks||japonica||1963|USA|p|||f|M|ml||y|
8529|Jacksonii||japonica||1849|UK|r|w|s|f||||y|
8551|James Lockington||japonica||1966|New Zealand|w|||f|||||160102978
8585|Janet Waterhouse||japonica||1952|Australia|w|||s|L|||y|62066234,62271902,63228834
8606|Japanese Fantasy||hybrid||1988|USA|w|p|e|1|s||||61200208,61200213
8642|Jean Clere||japonica||1969|New Zealand|w|||p||||y|
8672|Jean-Jacques Audubon||japonica||2003|France|r|||s||||y|
8651|Jean Laborey||japonica||1995|USA|r|||1|M|em||y|
8655|Jean May||sasanqua||1951|USA|l|||s|m|||y|
8656|Jean Milhet||japonica||1949|USA|w|||d|M|||y|
8662|Jean Pursel||reticulata × japonica||1975|USA|v|||p||ml||y|
8682|Jeffrey Hood||japonica||1971|USA|p|||a||e||y|
8685|Jenefer Carlyon||williamsii||1973|UK|p|||s|L||||56905106
8799|Jingle Bells||japonica||1858|USA|r|||a||||y|
8836|Jitsugetsusei||Higo|日月星|1955|Japan|w|r|b|1|M|||y|
8839|Jiuqu||japonica||1959|Japan|r|||f|M|||y|
8935|Jonathan||japonica||1967|USA|p|||s|L|m||y|
8958|Joshua E. Youtz||japonica||1950|Japan|w|||s|L|||y|
8992|Jubilé||japonica||1891|Belgium|p|w|b||M|||y|
9040|Julia Drayton|Purple Dawn, Purple Emperor|japonica||1908|USA|d|||f|V|ml||y|60997035,60997038
9048|Julia Wilson||japonica||1968|USA|l|||s|M|||y|
9105|Jury's Yellow||williamsii||1976|New Zealand|w|||a|m|el||y|160102977,32128380
9116|Justine Heurtin||japonica||1886|France|w|||f||||y|
9168|Kagirohi||hybrid|かぎろひ|1998|Japan|y|||p|M|l|||91907664,91929897
9226|Kamakura-shibori||vernalis|鎌倉絞|1958|Japan|r|w|b|1|s|||y|
9272|Kanjirō||hiemalis|勘次郎|1954|Australia|p|||s|L|||y|53810567,53508922
9401|Kasugayama||rusticana|春日山|1966|Japan|r|w|b|s|L|||y|
9428|Kate Sheppard||japonica||1992|New Zealand|w|||a|s|el|||113078434
9438|Katherine Nuccio||japonica||1949|USA|r|||f|M|||y|
9458|Katie||japonica||1979|USA|p|||s|V|em||y|
9572|Kewpie Doll||japonica||1971|USA|l|||a|m|m||y|
9590|Kick-Off||japonica||1962|USA|l|||p|V|em||y|
9650|Kimberley||japonica||1914|USA|r|||1|m|||y|
9691|Kingyo-tsubaki||japonica||1789|USA|r|||1||||y|
9762|Kirin-no-homare||rusticana|麒麟の誉|1956|Japan|d|||p|M|m||y|
9804|Kitty||japonica||1955|USA|w|p|e|f|s|l||y|
9831|Kōbai||japonica|紅梅|1789|Japan|r|||1||||y|
10014|Konronkoku||japonica|崑崙黒|1925|Japan|d|||p|M|ml||y|
10077|Koshi-no-fubuki||rusticana|越の吹雪|1956|Japan|r||s|1|s||||22954066
10081|Koshi-no-hime||rusticana||1956|Japan|w|||1|m|m||y|
10127|Koto-no-kaori||lutchuensis hybrid|古都の香|1990|Japan|r|||1|||y|y|
10161|Kramer's Beauty||japonica||1981|USA|r|||p|M|m|y|y|
10163|Kramer's Fluted Coral||saluenensis hybrid||1984|USA|l|||s|m|ml||y|
10165|Kramer's Supreme||japonica||1957|USA|r|||p|L|m|y|y|
10196|Kumagai||Higo||1830|Japan|d|||1|V|||y|
10206|Kumasaka||japonica|熊坂|1695|Japan|p|||p|L|l||y|61189860,61189862,61189865
10221|Kuni-no-hikari||Higo|国の光|1961|Japan|r|||1|L|m||y|
10243|Kuro Delight||japonica||1999|USA|d|||s|L||||61165491
10264|Kuro-tsubaki||japonica|黒椿|1829|Japan|d|||s||l||y|
10352|L'Avvenire||japonica||1851|USA|r|||f|M|||y|
10423|La Sonnambula||japonica||1862|Italy|p|||f||||y|3804444
10461|Lady Campbell||japonica||1934|USA|r|||r|M|||y|
10492|Lady Gowrie||williamsii||1952|Australia|p|||s|V||||61777366,61646415,61646414
10508|Lady Kay||japonica||1950|USA|r|w|b|s|L|||y|91935273
10513|Lady Laura||japonica||1974|USA|p||b|p||m|||61201835,61201839,61201844
10516|Lady Loch||japonica||1889|USA|p|w|e|p||||y|
10566|Lady's Maid||williamsii||1962|Australia|l|||s|M|m||y|
10554|Lady Vansittart||japonica||1887|France|w|p|s|s|M||||58013260,92945181,58013457
10582|Lalla Rookh||japonica||1894|USA|p|w|b|f|L|||y|
10618|Lasca Beauty||reticulata × japonica||1974|USA|l|||s||m||y|
10625|Latifolia||japonica||1834|USA|r|||s|M|||y|
10671|Laurie Bray||japonica||1955|Australia|l|||s|L|em||y|
10685|Lavinia Maggi|Contessa Lavinia Maggi|japonica||1858|Italy|w|d|s|f|V|||y|87099999,189182137
10708|Le Lys||japonica||1914|Belgium|w|||r|M|||y|
10760|Lemon Drop||japonica||1981|USA|w|||f|m|||y|
10778|Leon Leguay||japonica||1941|France|r|||s|L|m||y|
10802|Leopold 1er||japonica||1848|Belgium|r|||d|||||20806254
10863|Liberty Bell||japonica||1941|USA|w|||p|L|||y|
10891|Lila Naff||reticulata hybrid||1967|USA|l|||s|L|m||y|
10952|Linda Rosazza||japonica||1858|Italy|w|||f|||||3804460
10958|Lindleyi||japonica||1830|UK|p|||s|L||||137883455,137883456
10978|Lipstick||japonica||1981|USA|d|r|e|a|m|m||y|
10999|Little Bo Peep||japonica||1982|USA|l|||f|s|m||y|
11012|Little Lavender||williamsii||1965|USA|p|||a|m|m||y|
11015|Little Man||japonica||1954|USA|w|||f|s|m||y|
11018|Little Michael||japonica||1981|USA|w|||s|s|||y|
11020|Little Pearl||sasanqua||1972|USA|w|||s|M|||y|
11065|Loki Schmidt||hybrid||2005|Germany|w|p|e|1|s|m||y|
11126|Louis Sander||japonica||1965|France|p|||p||||y|
11165|Lovelight||japonica||1962|USA|w|||s|V|m||y|67197907
11208|Lucky Star||williamsii||1995|USA|l|||s||ml||y|
11218|Lucy Hester||japonica||1960|USA|p|||s|V|m||y|
11345|Madame de Strekaloff||japonica||1853|Italy|l|p|s|f||||y|
11361|Madame Henri Cormerais||japonica||1986|France|w|||s|M|||y|
11369|Madame Lebois||japonica||1853|France|d|v|e|f|V|||y|
11374|Madame Lourmand||japonica||1910|France|w|||||||y|
11377|Madame Martin Cachet||japonica||1914|France|p|||p|L|||y|
11391|Madame Pépin||japonica||1858|Italy|r|l|e|d||||y|
11438|Madoni||japonica||1844|Italy|w|r|s|f|L|||y|
11456|Magali||japonica||1914|Belgium|p|||1||||y|71326940
11496|Mahogany Glow||japonica||1953|USA|d|||f|M||||67197905
11551|Maliflora||maliflora||1827|Japan|l|||s|m|||y|
11565|Mamithé||japonica||2003|France|r|||1||||y|
11567|Man Size||japonica||1961|USA|w|||a|m|m||y|160102979
11666|Marchesa Margherita Serra||japonica||1879|Italy|v|||f|L|||y|
11686|Marchese Tornielli||japonica||1851|Italy|p|d|s|d|L|||y|
11691|Marchioness of Exeter||japonica||1838|USA|p|||f|V|||y|25100650
11713|Margaret Davis||japonica||1963|Australia|w|p|e|p||||y|41946135,41947116
11738|Margaret Short||japonica||1956|USA|p|||s||m||y|
11743|Margaret Waterhouse||williamsii||1955|Australia|p|||s|M|m|||61568845,61778688
11760|Margherita Coleoni||japonica||1865|France|r|||f||||y|
11782|Marguerite Gouillon||japonica||1839|France|l|r|s|p|M|||y|
11796|Maria Antonietta||japonica||1843|Italy|p|r|s|f|M|||y|
11797|Maria Bagnasco||japonica||1891|Italy|l|w|e|f|L|||y|
11828|Marian Mitchell||japonica||1942|USA|r|||s|L|l||y|
11830|Mariana||japonica||1866|Australia|r||s|d||||y|
11847|Marie Bracey||japonica||1957|USA|p|||s|V|e||y|
11848|Marie Bracey Variegated||japonica||1961|USA|p|w|s|||||y|
11852|Marie Curie||japonica||1993|France|p|||s|L|m||y|
11861|Marie Mackall||japonica||1981|USA|l|||r|L|m||y|
11864|Marie Morren|Maria Morren|japonica||1847|Belgium|p|||f|L|||y|
11903|Marion Hatcher||japonica||1980|USA|r|||f|M|ml||y|
11913|Marjorie Magnificent||japonica||1949|USA|l|||s||em||y|
11923|Mark Alan||japonica||1958|USA|r|||s|V|em||y|67197908
11949|Maroon and Gold||japonica||1960|USA|d|||p|s|l||y|
12045|Mary Caroni||japonica||2005|Germany|r|||a|s|m||y|
12049|Mary Christian||williamsii||1942|UK|p|||1|s|||y|2859422
12119|Mary Phoebe Taylor||williamsii||1975|New Zealand|l|||p|V|em||y|
12137|Mary Williams||reticulata||1942|China|p|||1|V|||y|
12146|Masayoshi||japonica|正義|1788|Japan|r||s|s|L||||130353565
12154|Massee Lane||reticulata hybrid||1974|USA|r|||a|V|m|||46831266
12178|Mathotiana||japonica||1847|Belgium|r|||f||||y|747796,135260186
12179|Mathotiana Alba||japonica||1858|Belgium|w|p|s|f|L|||y|3693661
12180|Mathotiana Rosea||japonica||1874|UK|p|||f|L|l||y|
12182|Mathotiana Supreme||japonica||1951|USA|d|||s|V|||y|
12226|Matterhorn||japonica||1981|USA|w|||f|L|m||y|
12228|Mattie Cole||japonica||1955|Australia|p|||1|L|m||y|
12359|Melinda Hackett||japonica||1968|USA|p|||a|L|em||y|
12389|Memphis Belle||japonica||2006|USA|r|w|b|s|L|m||y|
12405|Mercury Supreme||japonica||1962|USA|r|w|b|s|||||46863390
12419|Merrillees||japonica||1957|Australia|w|||p|L|m|||62097462,62271774,62317283
12420|Merry Christmas||japonica||1991|USA|r|w|e|1|M|em||y|
12429|Metallica||japonica||1877|Australia|v|||f|L|m||y|
12457|Michelangelo||japonica||1855|Italy|r|w|s|f|L|||y|
12477|Midnight||japonica||1965|USA|d|||s|L|m||y|
12478|Midnight Lover||sasanqua||1995|USA|r|||1|s|m||y|175160335
12487|Midnight Magic||japonica||1986|USA|d|||p|L|l||y|
12489|Midnight Serenade||japonica||1973|USA|r|||1|M|ml||y|
12524|Mikenjaku|Nagasaki|japonica||1859|Japan|r|w|b|s|L|ml||y|
12532|Mikuni-no-homare||Higo|御国の誉|1961|Japan|p|w|s|1|L|ml||y|2247874
12542|Mile-Endi||japonica||1839|UK|r|||||||y|
12549|Milo Rowell||reticulata × japonica||1968|USA|p|||s|V|m||y|
12569|Minato-no-akebono||hybrid|港の曙|1989|Japan|r|||1|s|em|y|y|
12572|Minato-no-haru||hybrid|港の春|1987|Japan|p|||1|s|ml|y|y|
12580|Mine-no-yuki||japonica||1789|Japan|w|||d|M|||y|
12741|Miss Minnie Merritt||japonica||1873|Belgium|l|w|s|f|||||43121403
12765|Miss Tulare Variegated||reticulata||1977|USA|r|w|b||V|||y|
12766|Miss Universe||japonica||1960|USA|w|||d|L|ml||y|
12824|Miyakodori||japonica|都鳥|1841|Japan|w|||s|L|||y|
12871|Mizuyoshi||rusticana|水吉|1968|Japan|w|||d|s||y|y|
12924|Momijigari||japonica||1859|Japan|r|||d|L|m||y|
12941|Momoiro-bokuhan||japonica|桃色卜伴|1960|Japan|p||s|a|m|em||y|
12950|Momoji-no-higurashi||japonica|百路の日暮|1971|Japan|p|r|s|s|L|ml||y|
12972|Mona Jury||williamsii||1976|New Zealand|p|||p||el|||57533488
12992|Monjusu||japonica|紋襦子|1859|Japan|r|w|b|s|M|l|||55892998
13005|Monsieur Faucillon||japonica||1873|USA|p|||f||||y|
13016|Mont Blanc||japonica||1843|Belgium|w|||d||||y|
13040|Montironi|Montironi Alba|japonica||1841|USA|w|||f||||y|
13077|Morning Glow||japonica||1948|USA|w|||f|L|||y|61201792,61201800
13090|Moshio||japonica|藻汐|1788|Australia|r|||s|L|m||y|
13157|Mrs D. W. Davis||japonica||1953|USA|p|||s|V|m||y|
13158|Mrs D. W. Davis Descanso||japonica||1972|USA|l|||p||||y|
13154|Mrs Dombrain||japonica||1866|Belgium|l|||f|L||||45024648
13189|Mrs H. Boyce||japonica||1900|Australia|l|w|e|||ml||y|
13271|Mrs Tingley||japonica||1948|USA|p|||f|L|em||y|
13311|Muon-no-yuki||japonica|無音の雪|1989|Japan|l|||1|s|em|||146032664,146032699
13312|Murage||japonica|村下|1989|Japan|r|||1|s|m|||131566869,131566868
13393|My Darling||japonica||1947|USA|l|||1|s|m||y|
13516|Nanakomachi||Higo||1912|Japan|p|r|s|1|M|||y|
13520|Nanbankō||japonica||1971|Japan|d|||s|L|||y|
13523|Nancy Bird||japonica||1952|Australia|l|||s||||y|61569148
13604|Narumigata||sasanqua|鳴海潟|1898|Australia|w|r|e|1|M||y|y|
13634|Navajo||sasanqua||1956|Japan|r|w|e|s|L|||y|
13635|Nazionale Benucci|Nazionale|japonica||1851|Italy|r|w|s|f|M|||y|
13694|New Dawn||sasanqua||1993|France|p|||||e||y|
13722|Nicky Crisp||pitardii × japonica||1979|New Zealand|l|||s|L|el||y|
13733|Night Rider||hybrid||1984|New Zealand|d|||s||ml||y|
13797|Ninfa del Tebro||japonica||1858|Italy|l|p|s|f|L|||y|
13812|Nioi-fubuki||Higo|匂吹雪|1971|Japan|l|w|s|1|L|m|y|y|
13843|Nishiki-shikō||Higo|錦司香|1912|Japan|p|w|s|||l||y|
13867|Nobilissima||japonica||1836|USA|w|||p||||y|1863089,86296127
13898|Nokogiriba-tsubaki||japonica|鋸葉椿|1859|Japan|r|||1|s|||y|
13908|Nonie Haydon||pitardii hybrid||1990|New Zealand|p|||p|M|ml|||91923371
13959|November Pink||williamsii||1950|UK|p|||1||||y|58016724
13977|Nuccio's Cameo||japonica||1983|USA|p|||r|L|el||y|19025288,61201784
13979|Nuccio's Carousel||japonica||1988|USA|l|||s|L|el||y|
13980|Nuccio's Gem||japonica||1970|USA|w|||f|L|em||y|
13981|Nuccio's Jewel||japonica||1978|USA|w|||p|M|ml||y|21400218
13982|Nuccio's Pearl||japonica||1978|USA|l|||f|M|ml||y|91938786
13984|Nuccio's Ruby||reticulata||1974|USA|r|||s|V|m||y|
14037|Nymph||lutchuensis × japonica||1982|New Zealand|l|||s|m|el||y|
14276|Ō-niji||japonica||1932|Japan|p|w|b|s|L|||y|
14158|Ōkan||Higo|王冠|1982|Japan|w|||1|L|m||y|
14181|Oki-no-nami||japonica|沖の浪|1710|Japan|l|p|s|s|M|m||y|
14224|Olivetana||japonica||1851|Italy|l|w|s|f|L|||y|
14291|Onore del Monte||japonica||1857|Italy|p|w|s|f|L|||y|
14298|Oo-La-La||japonica||1991|USA|p|r|s|1|M|el||y|
14314|Orandakō||japonica|オランダ紅|1739|Japan|v|w|s|d||ml||y|
14322|Orchid Princess||williamsii||1987|USA|l|||s|L|ml||y|
14379|Oscar Borrini||japonica||1888|Italy|w|p|s|f||||y|
14389|Oshima White||japonica||1995|USA|w|||1|s|m||y|
14434|Otohime||sasanqua|乙姬|1898|Japan|p||||M|||y|
14442|Otome|Frau Minna Seidel, Pink Perfection|rusticana||1968|Japan|l|||f|s|ml||y|710687,26891138,86507713
14456|Otto Hopfer||reticulata × japonica||1972|USA|r|||s|L|m||y|
14502|Owen Henry||japonica||1965|USA|l||||V|em||y|
14566|Pale Moonlight||sasanqua||1955|Japan|v|||s|L|||y|
14574|Pallade||japonica||1841|Italy|l|p|s|p|L|||y|
14642|Paolina Maggi|Contessa Paolina Maggi|japonica||1855|Italy|w|p|s|f||||y|
14651|Papaver||sasanqua||1948|USA|l|||1|L|||y|
14666|Paradise Audrey||sasanqua||1995|Australia|p|||s|s|e||y|
14668|Paradise Barbara||sasanqua||1997|Australia|r|w|e|1|M|em||y|
14677|Paradise Gillian||sasanqua||1997|Australia|w|r|e|p|M|em||y|
14678|Paradise Glow||sasanqua||1995|Australia|p|||1|L|||y|53508927
14687|Paradise Joan||sasanqua||1995|Australia|r|||p|L|||y|
14695|Paradise Pearl||sasanqua||1992|Australia|w|||s||||y|
14702|Paradise Sayaka||sasanqua||1995|Australia|w|p|e|1||e||y|
14717|Parc de Saumarez||japonica||1993|France|p|||a|s|m||y|
14794|Paul Jones Supreme||japonica||1968|Australia|w|r|s|s||||y|
14795|Paul Maymou||japonica||1993|France|r|||s|M|m||y|
14796|Paul Plantiveau||japonica||1993|USA|p|||1|M|em|y|y|
14824|Peach Blossom||sasanqua||1958|USA|l|||s|||||47092406
14834|Pearl Harbor||japonica||1945|USA|r|||s|L|l||y|
14837|Pearl Maxwell||japonica||1948|USA|p|||f|M|ml||y|
14841|Pearl's Pet||japonica||1958|USA|r|||a|m|em||y|
14967|Pharaoh||reticulata||1972|USA|p|||p|V|m||y|
15038|Pietro Bouturlin||japonica||1867|Italy|r|||f|L||||43121571
15041|Pilida||japonica||1944|Australia|r|||a|M|m||y|61611957
15114|Pink Granthamiana||granthamiana hybrid||1993|USA|p|||1|L|||y|
15117|Pink Icicle||oleifera hybrid||1987|USA|l|||p|L|m|||61004812,61215840
15130|Pink Parade||japonica||1974|USA|l|||s||m||y|
15223|Planipetala||japonica||1851|Italy|w|||f|||||20835952
15224|Plantation Pink||sasanqua||1948|Australia|p|||1|L|||y|68518854,58008775,58030937
15249|Polar Bear||japonica||1957|Australia|w|||s|L||||63206751
15282|Pompone|Pomponia|japonica||1815|Japan|p|w|s|p|M|||y|
15301|Pomponia Rubra||japonica||2003|Italy|r|||s|M|m||y|
15349|Pozzi Vera||japonica||1851|Italy|r|l|b|f|L||||20806066
15372|Premier||japonica||1966|USA|r|||p||ml||y|
15382|Presidente Antonio Sevesi||sasanqua||1992|Italy|p|||s|s|e||y|
15394|Preston Rose||japonica||1840|France|p|||d|M|||y|
15417|Prima Ballerina||japonica||1983|USA|w|||s|L|ml||y|
15440|Prince Eugene Napoleon|Papa Pio IX|japonica||1859|Belgium|r|||f|m|m||y|
15441|Prince Frederick William||japonica||1872|Australia|l|||f||e|||37003992
15486|Princesse Baciocchi|Principessa Baciocchi|japonica||1842|Italy|d|||f||||y|
15567|Professor Sargent|Prof. Charles S. Sargent|japonica||1908|USA|d|||f|M|e||y|
15573|Professore Filippo Parlatore||japonica||1860|Italy|p|l|s|p|M|||y|
15574|Professore Giovanni Santarelli|Prof. Giovanni Santarelli|japonica||1860|Italy|w|p|s|d|M|||y|
15639|Purity||japonica||1878|Australia|w|||r||||y|
15711|Que Será Será||japonica||1982|USA|p|||s|V|m||y|
16191|R. L. Wheeler||japonica||1949|USA|p|||s|V|||y|57513337,115314983,61194594
15789|Rainbow||sasanqua||1956|Japan|w|p|e|1||||y|
15913|Red Crystal||reticulata × japonica||1984|New Zealand|r|||1|V|m||y|
15924|Red Ensign||japonica||1955|Australia|r|||1|V||||157327330
15934|Red Hot||japonica||1959|USA|r|||p|s|m||y|
15956|Red Rogue|Red Rouge|japonica||1963|USA|d|||a|V|||y|
16017|Reigyoku||rusticana|麗玉|1956|Japan|r|||1|M|m||y|
16022|Reikanji-ezo-nishiki||japonica||1972|Japan|w|r|s|1|M|||y|
16232|Robin Rise||williamsii||1982|Australia|p|||s|L|em||y|
16248|Roger Hall||japonica||1979|Australia|r|||f|s|el||y|105882954
16268|Roma Risorta||japonica||1866|Italy|p|r|s|r|L|||y|
16277|Romany||japonica||1936|Belgium|r|||d|M|m|||61201903,61201906
16366|Rose des Sables||japonica||1993|France|l|||s|L|||y|
16384|Rose Parade||williamsii||1969|USA|p|||f|M|em||y|
16392|Rose Quartz||williamsii||1984|UK|l|||s|L|||y|
16402|Rosea||japonica||1826|China|p|||p|M|||y|
16436|Rosea Superba||japonica||1843|USA|d|||f||||y|
16458|Rosendale's Beauty||japonica||1961|UK|w||||L|||y|
16462|Rosette||sasanqua||1980|USA|p|||s||l||y|
16528|Royal Velvet||japonica||1987|USA|d|||s||m||y|41944416,115314985
16531|Royalty||japonica × reticulata||1970|USA|p|||s|V|em||y|
16532|Royalty Variegated||japonica × reticulata||1981|USA|p|w|b|||||y|
16541|Rubens||japonica||1845|Belgium|p|||f||||y|
16544|Rubescens Major||japonica||1886|France|r|||f|L|||y|58017113
16548|Rubina||japonica||1841|USA|r|||1|M|||y|
16586|Ruby Wedding||williamsii||1992|New Zealand|r|||a|M|m||y|
16592|Rudolph||japonica||1982|USA|d|||p|M|em||y|
16654|Ryōmenbeni||sasanqua||1941|Japan|r|||s|M|||y|
16660|Ryūge||japonica||1971|Japan|w|||s|L|||y|
16690|Sacco|Saccoi|japonica||1839|Italy|l|p|b|f||||y|
16693|Sacco Nova||japonica||1839|Italy|p|||f||||y|
16881|San Dimas||japonica||1972|USA|d|||s|L|e||y|
16947|Santa Maria del Fiore||japonica||1867|Italy|r|||f|L|||y|
17036|Sasanqua Rubra||sasanqua||1874|Italy|p|||||||y|
17050|Satan's Robe||reticulata hybrid||1968|USA|r|||d|L|m||y|
17052|Satanella||japonica||1849|France|d|||p|L|m||y|
17080|Saturnia||japonica||1942|UK|r||s|s|M|||y|
17092|Sawada's Dream||japonica||1959|USA|w|||f|L|ml||y|
17101|Sayonara||williamsii||1965|Australia|p|||s|M|m||y|73231382
17132|Scented Sun||hybrid||1985|USA|w|p|s|s|V|m|y|y|
17134|Scented Treasure||japonica||1950|USA|r|||p||m|y||196679687
17136|Scentsation||japonica||1968|USA|p|||p|L|e|y|y|
17137|Scentuous||hybrid||1981|New Zealand|w|||s|s|ml|y|y|91907677
17161|Sea Foam||japonica||1962|USA|w|||f|L|||y|61201812,61201824
17216|Seiryūji||japonica||1979|Japan|l|||1||||y|
17233|Sekido-tarō'an||japonica||1975|Japan|p|||1|s||||3278853
17355|Sesshū||japonica|雪舟|1986|Japan|w|||1|s|em|||131566928,131566916
17363|Setsugekka||japonica|雪月花|1841|Japan|w|||1||||y|
17397|Shanghai Lady||reticulata hybrid||1982|USA|l|||s|V|em||y|
17441|Sheridan||japonica||1965|Australia|r|||1||m||y|
17460|Shibori-egao||vernalis||1974|Japan|p|w|b|s||||y|
17646|Shintsukasa-nishiki||Higo||1912|Japan|w|||1|L|l||y|
17666|Shiragiku||japonica|白菊|1681|Japan|w|||d|L|ml||y|
17690|Shiranui||Higo||1912|Japan|p|||1|M|||y|
17694|Shirataka||japonica||1941|Japan|l|||d|L|||y|
17712|Shirayuki||japonica||1972|Japan|w|||1|M|em||y|
17727|Shiro Chan||japonica||1953|USA|w|||s||m||y|45182979,61201892,61201895
17796|Shiro-osaraku||Higo|白長楽|1912|Japan|w|||1|M|||y|
17825|Shiro-tsubaki||japonica||1934|Japan|w|||1|s|m||y|
17826|Shiro-wabisuke||Wabisuke|白佗助|1844|Japan|w|||1|s|e|||3278828
17852|Shishigashira||japonica||1841|Japan|l|||p|s|m||y|
17853|Shishigashira (hiemalis)||hiemalis|獅子頭|1894|Japan|r|||s|||||1436486
17950|Show Time||japonica||1978|USA|l|||s|V|em||y|
17957|Shōwa-no-hikari||Higo|昭和の光|1960|Japan|l|p|s|1|M|||y|
17961|Shōwa-no-sakae||hiemalis|昭和の栄|1937|USA|w|l|b|s|s||y|y|
17951|Showa Supreme||hiemalis||1956|USA|p|||p||||y|
17962|Shōwa-wabisuke||Wabisuke||1938|Japan|p|||1||m||y|
17976|Shuchūka||japonica|酒中花|1841|Japan||||||||y|
18057|Silver Anniversary||japonica||1960|New Zealand|w|||s|V|em|||160983240
18064|Silver Dollar||sasanqua||1987|USA|w|||p|M|||y|
18077|Silver Tower||japonica||1988|USA|w|||s|M|m|||160102982
18078|Silver Triumph||japonica||1973|USA|w|||s|V|em||y|
18079|Silver Waves||japonica||1970|USA|w|||s|V|m||y|45182908,61002437
18195|Snow Chan||japonica||1957|USA|w|||a||||y|
18202|Snow Flurry||oleifera hybrid||1987|USA|w|||a|s|e|||61104567,61104571
18212|Snow White||japonica||1955|USA|w|||d|M|ml||y|
18214|Snowball||japonica||1932|USA|w|||p||||y|6263464
18219|Snowfall||sasanqua||1996|USA|w|||1|s|||y|
18223|Snowman||japonica||1965|USA|w|||s||||y|
18238|Softly||williamsii||1983|New Zealand|l|||f||ml|||67278761
18281|Somersby||japonica||1944|Australia|r||e|r|M|m|||3504180,62065942
18274|Something Beautiful||japonica||1983|USA|l|||f|m|||y|
18291|Songhuapian||japonica||1985|China|l|||r|||||91909794
18293|Songzi||japonica||1981|China|r|||r|||||100020515,100020512
18349|Souvenir de Bahuaud-Litou||japonica||1910|France|p|||||||y|
18356|Souvenir de Hubert Thoby||japonica||1993|USA|r|||f|L|||y|
18380|Sparkling Burgundy||hiemalis||1957|USA|v|||p|M|e||y|
18390|Speciosissima||japonica||1862|Australia|r|||p||em||y|
18434|Spofforthiana|Spoffortiana Alba|japonica||1830|UK|w|p|s|d|V|||y|
18445|Spring Awakening||hybrid||1990|USA|p||b|s|M||||61200249,61200255
18449|Spring Daze||williamsii||1990|USA|l|p|e|f|s|ml|||91929916
18452|Spring Festival||cuspidata hybrid||1976|New Zealand|p|||r|s|ml||y|104028237,91929905
18455|Spring Fling||japonica||1991|USA|r|||f|M|||y|
18456|Spring Formal||japonica||1986|USA|p|||f|M|||y|
18461|Spring Mist||japonica × lutchuensis||1982|New Zealand|l|||s|m|em|y|y|
18465|Spring Sonnet||japonica||1951|USA|l|p|e|s||||y|
18488|St. Ewe||williamsii||1947|UK|p|||1|M|||y|181801033
18484|Stacy Susan||japonica||1978|USA|l||s|f|m|ml||y|
18502|Star Above Star||vernalis||1964|USA|w|||s||m||y|
18531|Stella di Compito||japonica||1867|Italy|l|w|e|d|M|l||y|
18580|Storyi||japonica||1848|UK|p|w|e|f||||y|
18643|Sugar Babe||japonica||1959|USA|p||||m|m||y|
18646|Sugar Dream||hybrid||1984|New Zealand|p|||a|M|e|y|y|
18669|Sukiya||Wabisuke|数寄屋|1739|Japan|p|||1|s|e||y|
18735|Sunset Glory||japonica||1951|New Zealand|p|||a|V|||y|
18744|Super Star||williamsii||1984|New Zealand|w|||s|L|el||y|
18763|Surpasse Nobilissima||japonica||1886|France|w|||p||e|||87099978
18773|Surusumi||japonica|磨墨|1630|Japan|d|||1||||y|
18776|Survivor (Parks)||sasanqua × oleifera||1988|USA|w|p|e|1|L|e|||99766713
18786|Susan Shackelford||japonica||1967|USA|p|||r|L|ml||y|
18824|Suzuka-no-seki||japonica||1859|Japan|r|w|b|s||ml||y|
18832|Swan Lake (Monrovia)||japonica||1972|USA|w|||r|V|ml|||160102983
18843|Sweet Dreams||japonica||1984|USA|l|||s|L|ml||y|
18844|Sweet Emily Kate||japonica × lutchuensis||1987|Australia|l|||p|s|ml|y|y|
18847|Sweet Jane||transnokoensis hybrid||1992|Australia|l|||p|s|m||y|
18865|Sweetiana||japonica||1831|USA|w|l|s|d||||y|
18897|Tafuku-benten||japonica|多福弁天|1859|Japan|r|w|e|1|s|ml|||25153328,25153329
18910|Tahiti||japonica||1965|Australia|r|||1|M|e||y|
23579|Tai-shuhai||sasanqua|大朱盃|1972|Japan|w|r|e|1|V|em||y|
18983|Takasago||japonica|高砂|1699|Japan|d|||1|L|||y|
19017|Tama Americana||japonica||1993|USA|r|w|e|s|M|||y|61189850,61189858
19018|Tama Bambino||japonica||1993|USA|p|w|e|p|m|em||y|
19019|Tama Beauty||japonica||1993|USA|p|w|e|p||em||y|
19020|Tama Bell||japonica||1993|USA|w|||1||em||y|
19021|Tama Electra||japonica||1993|USA|d|w|e|1|s|em||y|61002443,61002440
19022|Tama Glitters||japonica||1993|USA|r|w|e|s|M|em||y|41946233,41944440
19056|Tama-ikari||japonica||1971|Japan|p|||1|M||y|y|
19078|Tama-no-ura||japonica|玉の浦|1975|Japan|r|w|e|1|M|l||y|41945469,41947200
19024|Tama Vino||japonica||1993|USA|r|w|e|s|s|em||y|60986244,60986257
19171|Tarōkaja||Wabisuke|太郎冠者|1739|Japan|p|||1|M|e|||91929924
19199|Taylor's Perfection||williamsii||1975|New Zealand|l|||s||ml|||46848793
19235|Tendresse||japonica||2003|France|p|||1||||y|
19241|Tenjū||Higo||1971|USA|p|||1|L|ml||y|
19265|Tenshi||japonica|天賜|1976|Japan|l|||1|M|||y|
19313|Terziana|Tersiana|japonica||1839|Italy|r|w|s|r||||y|
19337|The Czar||japonica||1913|Australia|r|||s|V|||y|19025268,4527425
19376|Theresa Marchesa d'Ambra|Marchesa Teresa d'Ambra|japonica||1849|Italy|l|p|s|f||||y|
23093|Tieguanyin||sinensis||1985|China|w|||1|M||y||91921151
19424|Tiffany||japonica||1962|Japan|p|||r|L|ml||y|
19441|Tinker Bell||japonica||1958|USA|r|p|s||M|||y|
19451|Tiny Bell||japonica||1968|USA|p|||s|s|ml||y|
19458|Tiny Princess||japonica × fraterna||1961|USA|w|||s||m||y|
19559|Tokyo|Tokio|Higo||1922|Australia|r|||1|M|||y|
19570|Tom Knudsen||reticulata hybrid||1967|USA|d|||r||em|||91929902
19574|Tom Thumb||japonica||1964|USA|p|w|e|f|M|m||y|
19588|Tomorrow||japonica||1954|USA|r|||s|V|em||y|86974881,86974882
19591|Tomorrow Park Hill||japonica||1964|USA|l|||s|V|em||y|
19599|Tomorrow's Dawn||japonica||1960|USA|l|w|e|s|V|em||y|
19607|Tomorrow's Tropic Dawn||japonica||1968|USA|w|r|s|p||||y|
19630|Tootsie||japonica||1968|USA|w|||f||ml||y|
19666|Tōtenko||sasanqua||1937|USA|p|||1|L|||y|
19712|Traversi||japonica||1835|Italy|v|r|s|f||||y|
19739|Tricolor|Tricolor de Siebold|japonica||1835|USA|w|l|s|s|M|||y|19025275,25799311
19741|Tricolor Imbricata Plena||japonica||1859|Italy|p|w|s|f|||||20826643
19745|Tricolor Nova||japonica||1846|Belgium|w|l|s|f||||y|
19753|Tricolor White|Leucantha|japonica||1936|USA|w|||s|L|||y|60996805,60996809
19779|Triphosa||japonica||1838|USA|w|||s||m||y|2247890
19787|Triumphans||japonica||1833|Belgium|p|r|s|p|V|||y|
19931|Tulip Time||williamsii||1981|USA|l|||1|M|m||y|
19944|Twilight||japonica||1965|USA|l|||f|L|||y|45177113
20133|Utsukushi-asahi||williamsii||1979|USA|p|||s|M|m||y|
20155|Valentine Day||reticulata × japonica||1967|USA|p|||f|M|m||y|41945504,91929888
20175|Valtevareda||japonica||1852|Italy|p|||d|M|l||y|
20196|Variegata||japonica||1797|China|p|r|s|s|m|e|||19025406,19025405
20223|Vega||japonica||1993|France|p|||p|||y|y|
20253|Vergine di Collebeato||japonica||1846|Italy|w|||f||l|||156807610
20269|Versicolor||japonica||1826|UK|r|||d|L|||y|
20342|Ville de Nantes||japonica||1897|USA|d|w|s|s|L||||46849032
20355|Violacea Superba||japonica||1835|Germany|v|||f|L|||y|
20388|Virginia Franco||japonica||1858|Italy|l|w|s|f|s|||y|
20389|Virginia Franco Rosea||japonica||1947|Italy|p|l|e|f|M|||y|
20402|Virginia Robinson||japonica||1956|USA|l|||s|L|ml||y|
20442|Vittorio Emanuele II||japonica||1861|USA|p|w|s|f|L|||y|
20489|Wakamurasaki||japonica||1979|Japan|v|w|b|1|s|||y|
20575|Wark's White Single||japonica||1948|Australia|w|||1|M||||10860160
20639|Weroona||sasanqua||1963|Australia|w|p|e|1|L|||y|89545972
20664|White by the Gate||japonica||1956|USA|w|||f|M|m|||55921556
20669|White Cleopatra||sasanqua||1979|USA|w|||s|M|||y|
20727|White Swan||japonica||1930|UK|w|||1|M|||y|
20748|Wilamina||japonica||1951|USA|l|p|e|f|M|||y|
20759|Wildfire||japonica||1963|USA|r|||s|L|em||y|
20790|William Honey||japonica||1955|Australia|w|r|s|s||e||y|
20874|Winter's Charm||sasanqua × oleifera||1988|USA|p|||p|M|e||y|
20886|Winter's Joy||oleifera hybrid||1997|USA|p|||s|M|e||y|
20894|Winter's Star||hybrid||1988|USA|p|||1|M|e||y|61187838,61187841
20925|Wonderland||japonica||1958|USA|p|||d|V|ml||y|
20945|Woodville Red||japonica||1944|USA|r|||p|V|||y|
20980|Wynne Rayner||williamsii||1966|New Zealand|p|||s|V|||y|
21070|Xueling Baozhu||japonica||1989|China|w|||s|||||58566329
21085|Yae-arare||sasanqua||1950|USA|w|p|e|s|L|||y|
21199|Yamato-nishiki||sasanqua|日本錦|1789|Japan|r|p|s|1|L|m||y|
21283|Yinfen Mudan||japonica||1990|China|p|||r|L|ml||y|
21365|Yosemite||japonica||1950|USA|r|||s|M|||y|
21441|Yukigeshiki||rusticana||1967|Japan|w|||s|M|||y|
21490|Yuletide||vernalis||1963|USA|r|||1|M|e||y|53810564,895961,25235689
21496|Yume||yuhsienensis hybrid|夢|1991|Japan|v|||1||||y|
21612|Zaotaohong||reticulata||1930|China|r|||p|m|e|||91923376
21634|Zhangjia Cha|Chang's Temple|reticulata||1950|China|l|||s|V|ml||y|
21711|Zoraide Vanzi||japonica||1866|Italy|l|w|s|d|M|||y|
""")

WILD = read_wild(r"""# Wild species of Camellia. Name, height, flower, months, altitude and places come from the Flora of China, volume 12 (2007),
# for the species that grow there. The rest is common knowledge about well-known garden plants.
# name|other names|colour|width of the flower in cm|petals|months|scented|height in m|altitude in m|places|about it in English|in Italian|pictures
# Places: codes of countries, with Chinese provinces. Pictures: numbers on Commons, or number.type:licence:author on iNaturalist.
# A ~ means that no flower is to be seen, so that the quiz leaves it out.
chrysanthoides||y|4|9|12||1.5–5|100–800|CN: Guangxi|||613582466.jpg:by-nc:江国彬;53508034
micrantha||y|1.5–2.5|6–8|12-1||2–3|100–400|CN: Guangxi|||770116111.jpg:by-nc-sa:YuHang Xue
impressinervis||y|5|11–12|1-3||1.5–5|100–500|CN: Guangxi|Waxy yellow flowers above large leaves with deeply sunken veins, which give it its name.|Fiori gialli e cerosi sopra grandi foglie con le nervature molto incavate, da cui viene il nome.|91925534;751248513.jpg:by-nc:王學哲;112993469.jpeg:by-nc-nd:Sunnetchan;129783229~
petelotii|chrysantha, nitidissima|y|5–6|10–14|11-2||1.5–5|100–900|CN: Guangxi; VN|The most famous yellow camellia: in China it's called the golden camellia. In gardens it's usually sold as C. nitidissima or C. chrysantha. Breeders have crossed it for decades to bring yellow into garden camellias.|La camelia gialla più famosa: in Cina la chiamano camelia dorata. Nei giardini si trova di solito come C. nitidissima o C. chrysantha. I vivaisti la incrociano da decenni per portare il giallo nelle camelie da giardino.|91906694;710219899.jpg:by-nc:Gaspard François;129421948;126005260
euphlebia||y||7–9|12||2–5|100–500|CN: Guangxi; VN|Yellow flowers and very large leaves. Its name means "with fine veins".|Fiori gialli e foglie molto grandi. Il nome significa "dalle belle nervature".|41946260;91925532;41947240;41943539
fascicularis||y|3.5–4.5|7–8|12||2–8|300–1800|CN: Yunnan|||394014613.jpeg:by-nc~:江国彬
huana|liberofilamenta|y|3–3.5|7–9|2||1–3|600–800|CN: Guangxi, Guizhou|||459376503.jpeg:by-nc:hm;349122209.jpeg:by-nc:江国彬;766704224.jpg:by-nc:江国彬
flavida||y||7–13|11-1||1–3.5|100–500|CN: Guangxi|||667686213.jpg:by-nc~:Stargazer
indochinensis|limonia|y|1–3.5|8–9|12-1||1–4|100–400|CN: Guangxi; VN|||67278757;455072530.jpg:by-nc-nd:梨子;613582617.jpg:by-nc:江国彬
pingguoensis||y|1.5–4.5|7–8|12-1||1–3|100–500|CN: Guangxi|||
tachangensis|quinquelocularis|w|4–6|10–13|10-1||7–15|900–2300|CN: Chongqing, Guangxi, Guizhou, Sichuan, Yunnan|||450739334.jpeg:by-nc:江国彬
grandibracteata||w|4–5|7–9|11||6–12|1700–1900|CN: Yunnan|||
kwangsiensis||w||8–10|11-12||3–6|1500–1900|CN: Guangxi, Yunnan|||
taliensis|irrawadiensis|w|5|7–10|10-11||2–8|1300–2700|CN: Yunnan; MM; TH|A close relative of the tea plant. In Yunnan its leaves are made into tea as well.|Parente stretta della pianta del tè. Nello Yunnan si fa il tè anche con le sue foglie.|150380593.jpg:by-nc:Colin Ogle;12732637;12732635
crassicolumna|makuanica|w|4–5.5|9–12|11-12||5–15|1600–2500|CN: Guizhou, Yunnan|||
gymnogyna|glaberrima|w|4|6–8|12-1||3–10|1000–1800|CN: Guangdong, Guangxi, Guizhou, Yunnan|||
costata|kwangtungensis|w||6–8|1-2||3–10|700–1100|CN: Guangdong, Guangxi, Guizhou|||458032153.jpeg:by-nc:江国彬
leptophylla||w||7–9|11-12||2–5|600–900|CN: Guangxi|||
fangchengensis||w|2–3|5–7|11-12||3–5|200–400|CN: Guangxi|||
ptilophylla||w|2.5–3|5–8|12||1–6|200–500|CN: Guangdong, Hunan|Called cocoa tea: its leaves contain theobromine, as cocoa does, and almost no caffeine.|Detta tè del cacao: le sue foglie contengono teobromina, come il cacao, e quasi niente caffeina.|
sinensis|thea, bohea|w|2.5–3.5|6–8|10-2||1–9|100–2200|CN; TW; JP; KR; IN; LA; MM; TH; VN|All true tea, green, black and oolong, is made from its leaves. The small white flowers open in autumn and winter.|Tutto il vero tè, verde, nero e oolong, si fa con le sue foglie. I piccoli fiori bianchi si aprono in autunno e in inverno.|87086.jpg:by-nc-sa:Arthur Chapman;75816.jpg:by-nc-sa:Seongbin Im;2301171.JPG:by-nc:jrazanatsoa
longipedicellata||w|4.5|9|12-2||1–2|200|CN: Guangxi|||633248375.jpg:by-nc:Guanning Liu
hekouensis||w||7|11-12||3–4.5|300–500|CN: Yunnan|||
gracilipes||w||7|11-12||1.8–3|100–300|CN: Guangxi; VN|||
longissima||w||7–8|12||3.5–5|400–500|CN: Guangxi|||
amplexifolia||y||5–6|5-6||4|1100|CN: Hainan|Tiny yellow flowers in early summer, and leaves that clasp the stem.|Minuscoli fiori gialli all'inizio dell'estate e foglie che abbracciano il ramo.|
pilosperma||w|2–2.5|5–7|1-2||1–3|100–500|CN: Guangxi|||
gilbertii||w||5–6|11-12||2||CN: Yunnan; VN|||
parviflora||w|0.8–1|5–6|4-5||3|300–500|CN: Hainan|||
xanthochroma|||1–1.2|6–8|7-8||2–4|100–200|CN: Hainan|||
stuartiana||w||5–7|2-3||2–6|1500|CN: Yunnan|||
forrestii||w|1.5–2.5|5–6|11-5||1–8|1200–3200|CN: Yunnan; VN|||622044451.jpg:by-nc:adam-morris05;355396938.jpeg:0:iNaturalist user;67089976~
crassipes||w||5–6|2-3||1.5–12|900–2500|CN: Yunnan|||67012497;67012499~
cuspidata||w|2–3|5–7|12-4||1–5|100–2200|CN|A slender shrub with small white flowers and copper young leaves. Crossed with C. saluenensis it gave the well-known 'Cornish Snow'.|Un arbusto snello con piccoli fiori bianchi e foglie giovani color rame. Incrociata con C. saluenensis ha dato la nota 'Cornish Snow'.|472212291.jpg:by-nc:JIN Pin-Tsen;128025651.jpeg:by-nc:MP Zhou;472212387.jpg:by-nc:JIN Pin-Tsen;351064860.jpg:by-nc:MP Zhou
viridicalyx|||1–2||1-3||1–3|100–900|CN: Guangxi, Guizhou, Hunan|||770111839.jpg:by-nc-sa~:YuHang Xue
glabricostata||w||5|1||1–5|200–300|CN: Guangxi; VN|||
longicalyx||w|3–3.5|5|2-3||1–4|200–300|CN: Fujian, Guangxi|||
synaptica|longicarpa|w|2–2.5|5–6|2-3||1–6|500–1700|CN: Hunan, Sichuan, Yunnan|||
costei|dubia|w||5|2-3||1.5–5|400–1500|CN: Guangxi, Guizhou, Hubei, Hunan, Sichuan, Yunnan|||422216425.jpg:by-nc~:Stargazer
tsaii||w|2.5|5|2-3||1–7.5|1500–2600|CN: Yunnan; MM; VN|Small white flowers on drooping branches, with narrow, shiny, wavy leaves.|Piccoli fiori bianchi su rami ricadenti, con foglie strette, lucide e ondulate.|176553741.jpeg:by-nc:Ben Cheah;187060339.jpg:by-nc:Nicolas Schwab;624122420.jpg:by-nc~:Libertad_Jiangtao
lutchuensis||w||5–6|1-3|y|2–3|400–1400|CN: Guangxi; HK; TW; JP|One of the most strongly scented camellias. Many scented garden varieties descend from it.|Una delle camelie più profumate. Da lei discendono molte varietà profumate da giardino.|4226009.JPG:by-nc:Phil Bendle;64940687;64940630;67197886~
rosthorniana|Cupido, Elina, buxifolia, lipoensis|w|1.2–1.5|5–7|2-3||1.5–3|600–1400|CN: Guangxi, Guizhou, Hubei, Hunan, Sichuan|In shops it's nearly always 'Cupido', also called 'Elina': a compact, upright form about 1.5 m tall, with pink buds and many small white flowers in spring. It's a good plant for a pot.|Nei vivai è quasi sempre 'Cupido', detta anche 'Elina': una forma compatta ed eretta, alta circa 1,5 m, con boccioli rosa e tanti piccoli fiori bianchi in primavera. È adatta al vaso.|342525262.jpeg:by-nc:zhangqianyi
euryoides|nokoensis, theiformis|w|1.5|5|3-5||1–4|300–1500|CN: Fujian, Guangdong, Hunan, Jiangxi, Sichuan; TW|A small-leaved shrub with little white flowers. The plants of Taiwan are also called C. nokoensis.|Un arbusto a foglie piccole con fiorellini bianchi. Le piante di Taiwan sono dette anche C. nokoensis.|113174550.jpeg:by-nc:小铖/Smalltown;187060403.jpg:by-nc:Nicolas Schwab;474075471.jpeg:by:Cheng-Te Hsu
trichoclada||w|2|5–6|11-12||1–2|200–800|CN: Fujian, Zhejiang|||653446494.jpg:by-nc:駿;382407727.jpeg:by-nc:魏伊宁;633214857.jpg:by-nc:yii
fraterna||w|2.5–4|5–6|2-3|y|1–4|300–1100|CN: Anhui, Fujian, Henan, Jiangsu, Jiangxi, Zhejiang|Clusters of small flowers along the branches. It's a parent of many garden varieties with small flowers.|Grappoli di piccoli fiori lungo i rami. È tra i genitori di molte varietà da giardino a fiore piccolo.|529169570.jpg:by-nc:Lin, Zhanyi;620178430.jpg:by-nc:Guanning Liu;2247908;624880475.jpg:by-nc-nd:利刃
transarisanensis|handelii|w|2.5|5–6|3||1.5–3|500|CN: Fujian, Guangxi, Guizhou, Hunan, Jiangxi, Yunnan; TW|A slender shrub with small leaves and small white flowers.|Un arbusto snello con foglie piccole e piccoli fiori bianchi.|347042137.jpeg:0:iNaturalist user;109804887.jpeg:by-nc:小铖/Smalltown;369670392.jpeg:by-nc:小铖/Smalltown
tsingpienensis||w||5|10-12||2–6|800–1900|CN: Guangxi, Guizhou, Yunnan; VN|||
cupiformis|||||1||3|1600|CN: Yunnan|||
elongata||w|2–2.5|5–7|10-12||2–6|1000–1800|CN: Sichuan|||
punctata||w||5–7|2||1–4|1500–2700|CN: Sichuan|||476417085.jpeg:by-nc:michael-ma
lawii||w||5|2-3||1–3|1000|CN: Guizhou, Hubei, Sichuan|||
villicarpa||w|1–1.5|5|2-3||2–4|900–1100|CN: Sichuan|||
assimiloides||w||5–8|12||3–8|800|CN: Guangdong, Hunan|||
candida||w||5–6|11||1–5|100–200|CN: Yunnan|||770114051.jpg:by-nc-sa:YuHang Xue
caudata|assimilis, axillaris|w||5–7|10-1||2–8|400–1400|CN; TW; IN; MM; NP; VN|||474075388.jpeg:by:Cheng-Te Hsu;456950898.jpeg:by-nc:alanyip;112597500.jpg:by:Toby Y
salicifolia||w||5–6|11||3–6|300–800|CN: Fujian, Guangdong, Guangxi, Jiangxi; HK; TW|Its name means "with willow leaves": they are long, narrow and softly hairy.|Il nome significa "a foglie di salice": sono lunghe, strette e coperte di peluria morbida.|474075318.jpeg:by:Cheng-Te Hsu;270078566.jpeg:by-nc:Grace Jan;357171224.jpeg:by-nc:羅元甫;469243861.jpg:by-nc:Ocean Fleskes
melliana||w|1.5|5–6|3-4||1–1.7|400–700|CN: Guangdong|||109718012.jpeg:by-nc:小铖/Smalltown;347086197.jpg:by-nc:桃子
cordifolia||w||5–7|11-1||1–8|300–1700|CN: Fujian, Guangdong, Guangxi, Guizhou, Hunan, Jiangxi, Yunnan|||152288988.jpeg:by-nc:小铖/Smalltown
pubifurfuracea||w||5–7|10-11||2–5|600–800|CN: Guangxi|||
yunnanensis|henryana|w|3–5|7–12|11-3||1–5|1100–3200|CN: Guizhou, Sichuan, Yunnan|White flowers with a broad brush of yellow stamens, on a shrub from the mountains of south-west China.|Fiori bianchi con un ampio pennello di stami gialli, su un arbusto delle montagne della Cina sud-occidentale.|344152928.jpg:by-nc-nd:James Gaither;91921155;2156649.JPG:by-nc:Phil Bendle;30162184
tenii||w|1.5|6–7|10-11||1–3|400–1500|CN: Yunnan|||
szechuanensis||w|4–5|6–8|1-3||1–4|1200–1800|CN: Sichuan|||
paucipunctata||w||6–7|12-1||6–12|300|CN: Hainan|||
gaudichaudii|||||12-1||3–5||CN: Guangxi, Hainan; VN|||
granthamiana|albogigas|w|10–14|8–10|12-1||3–9|100–300|CN: Guangdong; HK|It has some of the largest flowers of all wild camellias. It was discovered in Hong Kong in 1955 and is named after the governor of that time.|Ha fiori tra i più grandi di tutte le camelie selvatiche. Fu scoperta a Hong Kong nel 1955 e porta il nome del governatore di allora.|153484025;8952033;2380761~
crapnelliana||w|4–10|6–8|12-1||2–10|100–800|CN: Fujian, Guangdong, Guangxi, Jiangxi, Zhejiang; HK|A small tree with smooth rust-coloured bark, large white flowers, and round fruits up to 12 cm wide.|Un alberello con la corteccia liscia color ruggine, grandi fiori bianchi e frutti rotondi larghi fino a 12 cm.|336222468.jpg:by-nc-nd:James Gaither;336214309.jpeg:0:iNaturalist user;2422544~;6629614.jpeg:by-nc-nd~:Sunnetchan
furfuracea||w|2–3.5|7–10|11-12||2–7|100–1000|CN: Fujian, Guangdong, Guangxi, Hainan, Hunan, Jiangxi; TW; LA; VN|||246675138.jpeg:by-nc:H.T.Cheng;101708757.jpeg:by-nc:H.T.Cheng;650631649.jpg:by-nc~:ctt24000
wardii||w|3.5–4.5|6–8|11-12||2–6|400–2600|CN: Yunnan; MM|||
szemaoensis||w||7|2-3||2–5|700–2000|CN: Yunnan|||
pachyandra||w||5|4||5–12|1400–1900|CN: Yunnan|||
mileensis||w|2–3|7–8|3||2|1100–1300|CN: Yunnan|||
pubipetala||y|5–6|9–13|1-2||1.5–5.5|200–400|CN: Guangxi|||667692332.jpg:by-nc~:Stargazer
luteoflora||y|1–1.8|7–9|10-11||1.2–5.5|900–1100|CN: Guizhou|||
tuberculata|chungkingensis|w|4|7–8|11-12||1–5|500–800|CN: Guizhou, Sichuan|||621435218.jpg:by-nc:通通
pyxidiacea||w|5–6|6–8|11-12||2–5|700–1200|CN: Guizhou, Yunnan|||766276896.jpg:by-nc~:江国彬
anlungensis||w|4–5|9–10|11-12||2–5|400–1300|CN: Guangxi, Guizhou, Yunnan|||
ilicifolia||w||5–6|12-1||2–10|700–1300|CN: Guizhou|||462064731.jpeg:by-nc~:江国彬
rhytidocarpa|lipingensis|w|2.5–4|5–6|11||3–10|500–1500|CN: Guangxi, Guizhou, Hunan|||107498643.jpg:by-nc:roby
parvimuricata||w|3|7|12-2||1.5–3|500–1100|CN: Chongqing, Guizhou, Hubei, Hunan|||
hongkongensis||r||6–7|12-1||2–10|200–300|CN: Guangdong; HK|The only camellia with red flowers that grows wild in Hong Kong.|L'unica camelia a fiori rossi che cresce selvatica a Hong Kong.|145438360;246678333.jpeg:by-nc:H.T.Cheng;145438366;7519479
azalea|changii|r|8–10|6–9|||1–2.5|100–500|CN: Guangdong|It flowers in summer too, and on and off through most of the year, unlike nearly all other camellias. That's why breeders cross it so much. In the wild it's very rare.|Fiorisce anche d'estate, a più riprese per gran parte dell'anno, al contrario di quasi tutte le altre camelie. Per questo i vivaisti la incrociano così tanto. In natura è molto rara.|595504351.jpg:by-nc:Zhuo-Ni Chen;168182989.jpg:by-nc:Helena WANG;346202763.jpeg:by-nc-nd:Sunnetchan;458776158.jpg:by-nc:Cuifen Pui
subintegra||p|5–8|5–7|11-12||3–8|700–1100|CN: Guangdong, Hunan, Jiangxi|||
chekiangoleosa||r|7–10|6–8|11-12||3–8|500–1300|CN: Anhui, Fujian, Hunan, Jiangxi, Zhejiang|Grown in eastern China for the oil in its seeds. The large round fruits turn red like apples.|Coltivata nella Cina orientale per l'olio dei suoi semi. I grandi frutti rotondi diventano rossi come mele.|476981570.jpeg:by-nc:李博恒;620208492.jpg:by-nc:Guanning Liu;710226811.jpg:by-nc~:Guanning Liu;348880272.jpg:by-nc:cbiele413
japonica||r|6–10|6–7|1-3||1.5–6|300–1100|CN: Shandong, Zhejiang; TW; JP; KR|||114800079.jpg:by-nc:Bruno Uehara;250980259.jpg:by-nc:jessie-diver;348658060.jpg:by-nc:JODY HSIEH;52826439.png:by-nc~:onidiras-iNaturalist
semiserrata||r|6–8|6–8|1-3||7–15|200–800|CN: Guangdong, Guangxi|A tree of southern China with bright red flowers and large round red fruits. Its seeds give oil.|Un albero della Cina meridionale con fiori rosso vivo e grandi frutti rossi e rotondi. Dai semi si ricava olio.|244639542.jpeg:by-nc:michael-ma;191471411.jpeg:by-nc:小铖/Smalltown;467591782.jpg:by-nc:桃子;422557748.jpeg:by-nc~:zhangyuhong
edithae||r|5–6|5–6|1-3||2–7|200–1000|CN: Fujian, Guangdong, Jiangxi|Pink to red flowers, and leaves with a heart-shaped base and deeply sunken veins.|Fiori dal rosa al rosso e foglie con la base a cuore e le nervature molto incavate.|188247514.jpeg:by-nc~:Yao Li
saluenensis||p|3|5–7|1-3||1–4|1200–2800|CN: Guizhou, Sichuan, Yunnan|Crossed with C. japonica in Cornwall in the 1920s, it gave the williamsii camellias, which flower for months.|Incrociata con C. japonica in Cornovaglia negli anni Venti, ha dato le camelie williamsii, che fioriscono per mesi.|196947005;456722071.jpg:by:Daniel Cahen;58920281.jpeg:by-nc:jaimebraschi
pitardii||p|5–6|5–6|12-3||3–7|500–2500|CN: Guangxi, Guizhou, Hubei, Hunan, Sichuan, Yunnan|Close to C. reticulata, but smaller. Many compact garden varieties descend from it.|Vicina a C. reticulata, ma più piccola. Da lei discendono molte varietà compatte da giardino.|349121728.jpeg:by-nc:江国彬;479221006.jpeg:by-nc:江国彬;479225416.jpeg:by-nc:江国彬
reticulata||p|7–10|5–7|1-3||4–15|1000–3200|CN: Guizhou, Sichuan, Yunnan|||613574879.jpg:by-nc:江国彬;10464834.jpg:by:Jon Sullivan;616655016.jpg:by-nc:VideosConchyta
polyodonta||r|5–6|6–7|1-2||3–8|500–1000|CN: Guangdong, Guangxi, Hunan|Its name means "with many teeth", after the finely toothed edge of the leaves.|Il nome significa "dai molti denti", per il bordo finemente dentato delle foglie.|485804401.jpeg:by-nc:Lin, Zhanyi;622555461.jpg:by-nc:Guanning Liu;67215268~
mairei||d|4–6|7–9|12-2||2–8|400–1800|CN: Guangdong, Guangxi, Guizhou, Hunan, Sichuan, Yunnan|||455853373.jpeg:by-nc:江国彬;455853424.jpeg:by-nc~:江国彬;157327336~
grijsii|yuhsienensis, odorata|w|3–5|5–6|1-3|y|1–4|100–1500|CN|White scented flowers with notched petals. The plants sold as C. yuhsienensis, prized for their scent, are now counted here.|Fiori bianchi e profumati con i petali intagliati. Le piante vendute come C. yuhsienensis, apprezzate per il profumo, oggi sono contate qui.|754129586.jpg:by-nc:leekelai;22657435;17140369.jpeg:by-nc:Yao Li;705165358.jpg:by-nc:小铖/Smalltown
fluviatilis|stenophylla|w|1.5–6|5–6|10-2||1.5–3.5|100–500|CN: Guangdong, Guangxi, Hainan; IN; MM|||67089962~;67089974~
drupifera|vietnamensis, gauchowensis|w|6–7.5|5–8|12-1||2–8|100–700|CN: Guangdong, Guangxi, Hainan; VN|Grown in Vietnam and southern China for the oil in its seeds. C. vietnamensis is another name for it.|Coltivata in Vietnam e nella Cina meridionale per l'olio dei suoi semi. C. vietnamensis è un altro suo nome.|590990939.jpg:by-nc:好记性;595753073.jpg:by-nc:江国彬;29385518.jpeg:by-nc:Jacob Martin
oleifera||w|4–6|5–7|12-1||1–5|500–1800|CN; LA; MM; VN|The main source of camellia oil, which is used for cooking in China. It's also one of the hardiest camellias, so breeders use it for varieties that stand more frost.|La fonte principale dell'olio di camelia, che in Cina si usa in cucina. È anche una delle camelie più resistenti al freddo, e i vivaisti la usano per ottenere varietà che reggono più gelo.|91386304.jpeg:by-nc:MP Zhou;248218641.jpg:by-nc:Stargazer;173685150.jpeg:0~:葉子;94337816.jpeg:by-nc~:MP Zhou
kissii|kissi|w|2–3|5–8|11-12|y|1.5–5|300–2000|CN: Guangdong, Guangxi, Hainan, Yunnan; NP; BT; IN; MM; TH; LA; KH; VN|One of the most widespread wild camellias, from Nepal to Vietnam, with small scented flowers.|Una delle camelie selvatiche più diffuse, dal Nepal al Vietnam, con piccoli fiori profumati.|91921122;48370643.jpeg:by-nc-sa:James Ojascastro;12728876.jpg:by-nc:jennyshi
brevistyla|tenuiflora, puniceiflora|w|1.5–2.5|5–7|10-12||1–3.5|200–1100|CN; TW|In Taiwan the oil from its small seeds is prized for cooking.|A Taiwan l'olio dei suoi piccoli semi è molto apprezzato in cucina.|168024418.jpg:by-nc:Han-Ting Liu;205032932.jpeg:by-nc:山羌;595486618.jpg:by-nc:Xing-Xing Tang
transnokoensis|lutchuensis, Mount Noko camellia|w|3–4||2-3|y|2.5–4||TW|A slender upright shrub with clusters of small scented flowers that open from pink buds, and copper young leaves. It has the Award of Garden Merit of the British Royal Horticultural Society. Botanists now count it as C. lutchuensis.|Un arbusto snello ed eretto, con grappoli di piccoli fiori profumati che si aprono da boccioli rosa e foglie giovani color rame. Ha il premio Award of Garden Merit della Royal Horticultural Society britannica. I botanici oggi la considerano C. lutchuensis.|91908473;60342101.jpeg:by-nc:山羌;32528918.jpeg:by:Lyu yi-chi;258665834.jpg:by-nc:Shipher Wu;307632968.jpg:by-nc:jm Wu;67246343~
minutiflora|lutchuensis var. minutiflora|w|||1-2|y|||CN: Guangxi; HK|Tiny flowers, white with some pink, along arching branches. Botanists count it as a variety of C. lutchuensis.|Fiori minuscoli, bianchi con un po' di rosa, lungo rami arcuati. I botanici la considerano una varietà di C. lutchuensis.|265936469.jpeg:by-nc:龙栩川;157319745;623941942.jpg:by-nc:blackdogto
nitidissima|chrysantha, petelotii|y|5–6|10–14|11-2||1.5–5|100–900|CN: Guangxi; VN|The name under which the golden camellia is usually sold. Botanists now count it as C. petelotii.|Il nome con cui si vende di solito la camelia dorata. I botanici oggi la considerano C. petelotii.|91925537;61492703.jpeg:by-nc:manassas;61492694.jpeg:by-nc:manassas
formosensis||w|||||||TW|The wild tea of Taiwan's mountain forests.|Il tè selvatico delle foreste di montagna di Taiwan.|28421449.jpeg:0:葉子;176637643.jpeg:by-nc:lecanorchis;28421461.jpeg:0~:葉子
assamica|sinensis var. assamica|w|||||||CN: Yunnan; IN; MM; LA; TH; VN|The large-leaved tea plant of Assam and Yunnan, counted as a variety of C. sinensis. Many strong black teas come from it.|La pianta del tè a foglia grande dell'Assam e dello Yunnan, considerata una varietà di C. sinensis. Molti tè neri forti vengono da lei.|236727526.jpg:by-nc:catiscat;147710252.jpg:by-nc:SoggyBottom;765797748.jpg:by-nc~:radtklau
sasanqua||w|||10-12|y|||JP|||103517792.jpg:by-nc:macstap;41945282;41944857;25027726
rusticana||r|||||||JP|||402522944.jpeg:by-nc:Fabian A. Boetzl;6562232;6499154
rosiflora||p||||||||A low arching shrub with small pink flowers, grown in gardens since the 19th century.|Un arbusto basso e arcuato con piccoli fiori rosa, coltivato nei giardini dall'Ottocento.|155693302;155693798;155693882
amplexicaulis||r|||||||VN|In Vietnam its branches with red buds decorate homes at the lunar New Year. The name says that the base of the leaf clasps the stem.|In Vietnam i suoi rami con i boccioli rossi decorano le case per il Capodanno lunare. Il nome dice che la base della foglia abbraccia il ramo.|259793413.jpg:by-nc:leung-;395918319.jpeg:by-nc:Mathew Wan;613627723.jpg:by-nc:lichiehchung;110578019.jpeg:by-sa:Hungda
hengchunensis|brevistyla|w|||||||TW|It grows wild only near Hengchun, at the southern tip of Taiwan. The Flora of China counts it as C. brevistyla.|Cresce selvatica solo vicino a Hengchun, sulla punta meridionale di Taiwan. La Flora of China la considera C. brevistyla.|30577294.jpg:by-nc:limlee;109727272.jpeg:0:葉子;108284286.jpg:by-nc:Mei-lien Hsu;775778183.jpg:by-nc:symlpocos
flava||y|||||||VN|A yellow camellia from northern Vietnam.|Una camelia gialla del Vietnam del nord.|194143226;194143213
tonkinensis||y|||||||VN|A yellow camellia from northern Vietnam.|Una camelia gialla del Vietnam del nord.|310620378.jpeg:by-nc:Son;310620376.jpeg:by-nc:Son;310620365.jpeg:by-nc:Son
hakodae||y|||||||VN|A yellow camellia from northern Vietnam with very large leaves.|Una camelia gialla del Vietnam del nord con foglie molto grandi.|608638296.jpg:by-nc~:tuirnee
cattienensis||r|||||||VN|||612093398.jpg:by-nc:VIETNATURE
bugiamapensis||y|||||||VN|||593333078.jpg:by-nc:Khoi Thomas Tran
yokdonensis||p|||||||VN|||453305560.jpg:by-nc:Vncreatures;454613038.jpeg:by-nc:Vncreatures
chuongtsoensis||y|||||||CN: Guangxi|||697343483.jpg:by-nc:郭伯川
""")


if __name__ == "__main__":
    main()
