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

import hashlib
import hmac
import html
import json
import os
import re
import signal
import socket
import ssl
import subprocess
import sys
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
from math import sqrt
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
quota = {"left": None}                      # Pl@ntNet identifications left today, for everyone

# --- When is a result certain enough to show just one tree? ------------------
# First values, set from very few test photos. Adjust them as you try more.
SURE_SHARE = 0.75       # the best species' share of the combined result
SURE_SCORE = 0.50       # at least one service must be this confident
SURE_ALONE = 0.75       # needed when only one service knows the species
GENUS_SHARE = 0.60      # share needed to call the genus likely
WEAK_SCORE = 0.25       # below this for every genus, the photo shows too little
FLOOR = 0.002           # score assumed for a species a service left out


# --- Talking to the services -------------------------------------------------

def fetch(url, body=None, content_type=None, timeout=45):
    """Returns (HTTP status or 0, answer). The answer is a dict with "error" on failure."""
    headers = {"Accept": "application/json",
               "User-Agent": "TreeID/1.0 (personal, non-commercial tree identifier)"}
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


def ask_plantnet(images, lang):
    """Returns (list of species, organs seen in the photos, error or None)."""
    key = str(settings["plantnet_key"]).strip()
    if not key:
        return [], [], "no key"
    boundary = uuid.uuid4().hex
    body = b""
    for number, image in enumerate(images, 1):
        body += (
            '--%s\r\nContent-Disposition: form-data; name="organs"\r\n\r\nauto\r\n'
            '--%s\r\nContent-Disposition: form-data; name="images"; filename="photo%d.jpg"\r\n'
            "Content-Type: image/jpeg\r\n\r\n" % (boundary, boundary, number)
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
                    "small": image["url"]["m"], "large": image["url"]["o"],
                    "credit": image.get("citation", "Pl@ntNet"), "page": "https://identify.plantnet.org/"})
        species.append({
            "name": row["species"]["scientificNameWithoutAuthor"], "score": row["score"],
            "common": row["species"].get("commonNames") or [], "photos": photos,
            "gbif": str((row.get("gbif") or {}).get("id") or "")})
    organs = [o.get("organ") for o in answer.get("predictedOrgans", [])]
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

def pool_scores(p, f):
    """Combines two score tables into shares that add up to 1.

    Anything FlorID has no opinion on (it only knows plants found in Switzerland)
    keeps the share Pl@ntNet gave it instead of being marked down.
    """
    both = {k: sqrt(max(p.get(k, 0), FLOOR) * max(f[k], FLOOR)) for k in f}
    only_p = {k: v for k, v in p.items() if k not in f}
    total_p = sum(p.values())
    part = sum(p.get(k, 0) for k in f) / total_p if total_p else 1
    if not only_p:
        part = 1
    size, rest = sum(both.values()), sum(only_p.values())
    shares = {k: part * v / size for k, v in both.items()} if size else {}
    shares.update({k: (1 - part) * v / rest for k, v in only_p.items()} if rest else {})
    return shares


def by_genus(table):
    totals = {}
    for key, value in table.items():
        totals[key.split()[0]] = totals.get(key.split()[0], 0) + value
    return totals


def combine(plantnet, florid):
    """First settles the genus, then the species within it."""
    p = {r["key"]: r["score"] for r in plantnet}
    f = {}
    for r in florid:
        f[r["key"]] = max(r["score"], f.get(r["key"], 0))
    if not p or not f:
        alone = p or f
        total = sum(alone.values()) or 1
        shares = {k: v / total for k, v in alone.items()}
        return p, f, shares, by_genus(shares)
    genera = pool_scores(by_genus(p), by_genus(f))
    shares = {}
    for genus, share in genera.items():
        inside = lambda t: {k: v for k, v in t.items() if k.split()[0] == genus}
        for key, part in pool_scores(inside(p), inside(f)).items():
            shares[key] = share * part
    return p, f, shares, genera


def top(table):
    return max(table, key=table.get) if table else None


def confidences(p, f, shares):
    """How much to trust each species, from 0 to 1: its share of the combined
    result, lowered when neither service recognised much in the photo."""
    strength = min(1, max([*by_genus(p).values(), *by_genus(f).values()]))
    return {key: share * strength for key, share in shares.items()}


def judge(p, f, shares, genera):
    """Returns "sure", "genus", "unsure" or "weak" for the best species."""
    best = top(shares)
    genus = best.split()[0]
    if max([*by_genus(p).values(), *by_genus(f).values()]) < WEAK_SCORE:
        return "weak"
    if not p or not f:
        return "sure" if (p or f)[best] >= SURE_ALONE else "unsure"
    if best not in f:
        # FlorID can't confirm the species, but it mustn't point to another genus.
        fg = by_genus(f)
        opposed = max(fg.values()) >= 0.3 and top(fg) != genus
        if p[best] >= SURE_ALONE and not opposed:
            return "sure"
    elif (top(p) == top(f) == best and shares[best] >= SURE_SHARE
          and max(p[best], f[best]) >= SURE_SCORE):
        return "sure"
    same_genus = top(by_genus(p)) == genus and top(by_genus(f)) == genus
    return "genus" if same_genus and genera[genus] >= GENUS_SHARE else "unsure"


def identify(data):
    images = data["images"]
    if not isinstance(images, list) or not 1 <= len(images) <= 5:
        raise ValueError("Send 1 to 5 photos")
    place = None
    if data.get("lat") is not None and data.get("lon") is not None:
        place = (float(data["lat"]), float(data["lon"]))
    date = data.get("date")
    if date and not re.fullmatch(r"\d{4}-\d\d-\d\d", str(date)):
        raise ValueError("Bad date")

    plantnet, organs, plantnet_error = ask_plantnet(images, language(data.get("lang")))
    names = []
    for row in plantnet:
        genus, epithet, hybrid = split_name(row["name"])
        names.append(genus + (" ×" if hybrid else " ") + epithet)     # FlorID's spelling
    florid, florid_error = ask_florid(images, names, place, date)
    pair_synonyms(plantnet, florid)

    result = {"plantnet_error": plantnet_error, "florid_error": florid_error,
              "organs": organs, "left": quota["left"], "verdict": "none", "trees": []}
    p, f, shares, genera = combine(plantnet, florid)
    if not shares:
        return result
    result["verdict"] = judge(p, f, shares, genera)
    best = top(shares)
    result["genus"] = split_name(next(r for r in plantnet + florid if r["key"] == best)["name"])[0]

    # The best one always, then up to four more that aren't far behind.
    lang, trust = language(data.get("lang")), confidences(p, f, shares)
    ranked = sorted(shares, key=shares.get, reverse=True)
    for key in [k for k in ranked if k == best or shares[k] >= max(0.01, 0.06 * shares[best])][:5]:
        a = next((r for r in plantnet if r["key"] == key), None)
        b = next((r for r in florid if r["key"] == key), None)
        result["trees"].append({
            "name": pretty((a or b)["name"]),
            "common": merge_names(guide_names(key, lang), a["common"] if a else []),
            "names": (guide_entry(key) or {}).get("names", {}),
            "photos": a["photos"] if a else {},
            "plantnet": p.get(key), "florid": f.get(key),
            "confidence": round(trust[key], 3)})
    listing = lambda t, rows: [
        {"name": pretty(next(r for r in rows if r["key"] == k)["name"]), "score": round(v, 4)}
        for k, v in sorted(t.items(), key=lambda kv: -kv[1])[:5]]
    result["plantnet_top"], result["florid_top"] = listing(p, plantnet), listing(f, florid)
    return result


# --- The field guide -----------------------------------------------------------

def read_guide(text):
    guide = {}
    for line in text.splitlines():
        if line and not line.startswith("#"):
            key, en, it, height, origin, poison, *rest = line.split("|")
            parts = ("leaf", "bark", "fruit", "tip")
            guide[key] = {"names": {"en": en, "it": it}, "origin": origin, "poison": int(poison),
                          "height": [int(n) for n in height.split("-")],
                          "en": dict(zip(parts, rest[0::2])), "it": dict(zip(parts, rest[1::2]))}
    return guide


OTHER_NAMES = {"aria edulis": "sorbus aria", "platanus acerifolia": "platanus hispanica"}


def guide_entry(key):
    return GUIDE.get(OTHER_NAMES.get(key, key))


def guide_names(key, lang):
    entry = guide_entry(key)
    return [entry["names"].get(lang) or entry["names"]["en"]] if entry else []


def merge_names(*lists):
    """Joins lists of names without repeats that differ only in capitals or hyphens."""
    seen = {}
    for name in (n for names in lists for n in names):
        seen.setdefault(re.sub(r"[\s-]", "", name).casefold(), name)
    return list(seen.values())[:3]


# --- Pictures and text about a species ----------------------------------------

SLOTS = {
    "tree": (r"\b(habitus|habit|notable specimens|solitary trees?)\b", []),
    "bark": (r"\b(bark|trunks?)\b", ["bark"]),
    "leaf": (r"\b(leaves|leaf|foliage)\b", ["leaves"]),
    "fruit": (r"\b(fruits?|cones?|acorns?|nuts?|samaras?|berries)\b", ["fruit", "cone"]),
}


def commons(**query):
    query.update(action="query", format="json", formatversion=2)
    status, answer = fetch(COMMONS_URL + "?" + urllib.parse.urlencode(query), timeout=15)
    return answer.get("query", {}) if status == 200 else {}


def commons_photos(**query):
    pages = commons(prop="imageinfo", iiprop="url|size|mime|extmetadata", iiurlwidth=640,
                    iiextmetadatafilter="Artist|LicenseShortName", **query).get("pages", [])
    photos = []
    for page in sorted(pages, key=lambda x: x.get("index", 0)):
        info = (page.get("imageinfo") or [{}])[0]
        if info.get("mime") != "image/jpeg" or min(info["width"], info["height"]) < 500:
            continue
        meta = info.get("extmetadata", {})
        plain = lambda f: html.unescape(re.sub(r"<[^>]+>", "", meta.get(f, {}).get("value", ""))).strip()
        author = " ".join(plain("Artist").split())[:60] or "Unknown author"
        photos.append({"small": info["thumburl"],
                       "large": info.get("responsiveUrls", {}).get("2", info["thumburl"]),
                       "credit": "%s / Wikimedia Commons, %s" % (author, plain("LicenseShortName") or "see page"),
                       "page": info["descriptionurl"]})
    return photos[:4]


def slot_photos(slot, name, categories):
    pattern, words = SLOTS[slot]
    for title in categories:
        if re.search(pattern, title, re.I):
            photos = commons_photos(generator="categorymembers", gcmtitle=title, gcmtype="file", gcmlimit=15)
            if photos:
                return photos
    for word in words:
        photos = commons_photos(generator="search", gsrnamespace=6, gsrlimit=8,
                                gsrsearch='"%s" %s filetype:bitmap' % (name, word))
        if photos:
            return photos
    return []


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
    genus, epithet, hybrid = split_name(name)
    spellings = [name] if not hybrid else [name, "%s ×%s" % (genus, epithet), "%s %s" % (genus, epithet)]
    categories = []
    for spelling in spellings:
        found = commons(list="categorymembers", cmtitle="Category:" + spelling, cmtype="subcat", cmlimit=200)
        categories = [c["title"] for c in found.get("categorymembers", [])
                      if not re.search("illustration|herbari|seedling|wood|diseas", c["title"], re.I)]
        if categories:
            break
    entry = guide_entry(key_of(name))
    with ThreadPoolExecutor(7) as pool:
        photos = {slot: pool.submit(slot_photos, slot, name, categories) for slot in SLOTS}
        page, names = pool.submit(about, name, lang), pool.submit(common_names, name, lang)
        looks = None if entry else pool.submit(article, name, lang)
        photos = {slot: job.result() for slot, job in photos.items()}
        page, names = page.result(), names.result()
    link = page.get("content_urls", {}).get("mobile", {}).get("page", "")
    if page.get("originalimage") and page.get("thumbnail"):
        photos["tree"].append({"small": page["thumbnail"]["source"], "large": page["thumbnail"]["source"],
                               "credit": "Wikipedia", "page": link})
    facts = {"origin": entry["origin"], "poison": entry["poison"], "height": entry["height"],
             "guide": entry.get(lang) or entry["en"]} if entry else looks.result()
    return {"photos": photos, "about": shorten(page.get("extract", ""), 420), "about_link": link,
            "about_lang": page.get("lang", ""), "common": merge_names(guide_names(key_of(name), lang), names), **facts}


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

    def send(self, status, content, content_type, cookie=None):
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(content)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Security-Policy", CSP)
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Robots-Tag", "noindex, nofollow")
        if cookie:
            self.send_header("Set-Cookie", cookie)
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
        if self.path != "/identify":
            self.close_connection = True
            return self.send_json(404, {"error": "request"})
        if not 0 < length <= MAX_BODY:
            self.close_connection = True
            return self.send_json(413, {"error": "large"})
        body = self.rfile.read(length)
        if not busy.acquire(timeout=30):
            return self.send_json(503, {"error": "busy"})
        try:
            result = identify(json.loads(body))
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
    assert len(GUIDE) > 50 and all(len(e["en"]) == len(e["it"]) == 4 for e in GUIDE.values())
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
:root { color-scheme:light dark; --bg:#e9eee9; --card:#fbfdfb; --ink:#14201a; --soft:#526158; --line:#cbd6cd; --main:#17573f; --onmain:#fff; --doubt:#7a4a00; --doubtbg:#fbecc9; --bad:#9c2f1b; --badbg:#f9e1da; --empty:#dfe6df; --pick:#fbfdfb; --serif:ui-serif,"New York",Georgia,serif; }
:root[data-theme=light] { color-scheme:light; }
:root[data-theme=dark] { color-scheme:dark; --bg:#111814; --card:#1a231e; --ink:#e7eee9; --soft:#a0b0a6; --line:#33413a; --main:#86cfa9; --onmain:#0c2218; --doubt:#f3cd84; --doubtbg:#3a2d12; --bad:#f6a693; --badbg:#432018; --empty:#25302a; --pick:#4a5f53; }
@media (prefers-color-scheme:dark) { :root[data-theme=auto] { --bg:#111814; --card:#1a231e; --ink:#e7eee9; --soft:#a0b0a6; --line:#33413a; --main:#86cfa9; --onmain:#0c2218; --doubt:#f3cd84; --doubtbg:#3a2d12; --bad:#f6a693; --badbg:#432018; --empty:#25302a; --pick:#4a5f53; } }
* { box-sizing:border-box; }
html { -webkit-text-size-adjust:100%; }
body { margin:0; background:var(--bg); color:var(--ink); font:17px/1.5 system-ui,-apple-system,sans-serif; }
main { max-width:640px; margin:0 auto; padding:calc(20px + env(safe-area-inset-top)) 16px calc(100px + env(safe-area-inset-bottom)); }
h1,h2,h3,p,dl,dd { margin:0; }
h1 { font-size:28px; line-height:1.2; }
h1:focus { outline:none; }
.soft { color:var(--soft); font-size:15px; }
.latin { font-family:var(--serif); font-style:italic; }
a { color:var(--main); }
[hidden] { display:none !important; }
:focus-visible { outline:3px solid var(--main); outline-offset:2px; }

button,.button { display:inline-flex; align-items:center; justify-content:center; min-height:50px; padding:10px 18px; border:1.5px solid var(--main); border-radius:12px; background:transparent; color:var(--main); font:600 17px/1.2 system-ui,-apple-system,sans-serif; cursor:pointer; text-align:center; }
.button:focus-within { outline:3px solid var(--main); outline-offset:2px; }
.solid { background:var(--main); color:var(--onmain); }
button:disabled { opacity:.45; cursor:default; }
.wide { width:100%; margin-top:16px; }
.quiet { min-height:44px; padding:8px 4px; border:0; }
.top { display:flex; align-items:center; justify-content:space-between; gap:12px; min-height:44px; }

.tabs { position:fixed; z-index:5; left:0; right:0; bottom:0; display:flex; justify-content:center; background:var(--card); border-top:1px solid var(--line); padding-bottom:env(safe-area-inset-bottom); }
.tabs a { flex:1; max-width:210px; display:flex; flex-direction:column; align-items:center; gap:2px; padding:8px 4px 7px; color:var(--soft); font-size:13px; font-weight:600; line-height:1.2; text-decoration:none; }
.tabs a[aria-current] { color:var(--main); }
.tabs svg { width:26px; height:26px; }

.pick { display:grid; grid-template-columns:1fr 1fr; gap:10px; margin-top:18px; }
.pick input { position:absolute; width:1px; height:1px; opacity:0; }
#thumbs { display:grid; grid-template-columns:repeat(5,1fr); gap:8px; margin-top:14px; }
#thumbs button { position:relative; min-height:0; padding:0; border:0; aspect-ratio:1; border-radius:10px; overflow:hidden; }
#thumbs img { width:100%; height:100%; object-fit:cover; display:block; }
#thumbs span { position:absolute; right:4px; top:4px; width:22px; height:22px; border-radius:50%; background:rgba(0,0,0,.65); color:#fff; font:600 15px/22px system-ui; }
fieldset { border:0; padding:0; margin:18px 0 0; min-width:0; }
legend { padding:0; font-weight:600; margin-bottom:8px; }
.choice { display:grid; grid-template-columns:1fr 1fr; gap:4px; padding:4px; background:var(--empty); border-radius:12px; }
.choice.three { grid-template-columns:1fr 1fr 1fr; }
.choice label { position:relative; display:flex; align-items:center; justify-content:center; min-height:44px; padding:4px 8px; border-radius:9px; font-size:16px; line-height:1.25; text-align:center; cursor:pointer; }
.choice input { position:absolute; opacity:0; }
.choice label:has(:checked) { background:var(--pick); font-weight:600; box-shadow:0 1px 3px rgba(0,0,0,.18); }
.choice label:focus-within { outline:3px solid var(--main); }
#place { margin-top:10px; }
#coords { display:grid; grid-template-columns:1fr 1fr; gap:10px; margin-top:8px; }
#coords label { font-size:15px; }
#coords input { width:100%; min-height:46px; padding:8px 12px; font:inherit; color:inherit; background:var(--card); border:1px solid var(--line); border-radius:10px; }
#status { margin-top:14px; min-height:24px; }
.bad { color:var(--bad); }
footer { margin-top:28px; }

/* ---- Result ---- */
#view-result { padding-left:0; padding-right:0; }
#view-result > * { margin-left:16px; margin-right:16px; }
.note { margin-top:14px; padding:12px 14px; border-radius:14px; background:var(--doubtbg); color:var(--doubt); font-size:16px; line-height:1.4; }
.note strong { display:block; }
.note button { min-height:44px; margin-top:10px; border-color:var(--doubt); color:var(--doubt); font-size:16px; }
#view-result > .pills { display:flex; gap:8px; margin:6px 0 0; padding:3px 16px; overflow-x:auto; scrollbar-width:none; }
.pills::-webkit-scrollbar { display:none; }
.pills button { flex:none; max-width:240px; min-height:44px; gap:8px; padding:6px 14px; border:1px solid var(--line); border-radius:22px; background:var(--card); color:var(--ink); font-size:15px; font-weight:500; }
.pills button span { overflow:hidden; text-overflow:ellipsis; white-space:nowrap; }
.pills button b { font-weight:600; color:var(--soft); }
.pills button[aria-selected=true] { background:var(--main); border-color:var(--main); color:var(--onmain); font-weight:600; }
.pills button[aria-selected=true] b { color:inherit; }
#view-result > .deck { display:flex; align-items:flex-start; gap:12px; margin:12px 0 0; padding:0 16px; overflow-x:auto; overflow-y:hidden; scroll-snap-type:x mandatory; scroll-padding:0 16px; overscroll-behavior-x:contain; scrollbar-width:none; }
.deck::-webkit-scrollbar { display:none; }
.tree { flex:none; width:calc(100% - 22px); scroll-snap-align:start; background:var(--card); border:1px solid var(--line); border-radius:20px; overflow:hidden; }
.deck.single .tree { width:100%; }
.hero { position:relative; }
.hero > button { display:block; width:100%; min-height:0; padding:0; border:0; border-radius:0; aspect-ratio:1/1; max-height:460px; background:var(--empty); overflow:hidden; }
.hero img { width:100%; height:100%; object-fit:cover; display:block; }
.hero .own { position:absolute; right:12px; bottom:12px; width:92px; height:92px; min-height:0; padding:0; border:3px solid #fff; border-radius:14px; overflow:hidden; aspect-ratio:auto; box-shadow:0 2px 10px rgba(0,0,0,.4); background:#fff; }
.tag { position:absolute; left:8px; bottom:8px; padding:2px 9px; border-radius:7px; background:rgba(8,16,12,.74); color:#fff; font-size:14px; font-weight:600; line-height:1.5; }
.own .tag { left:0; right:0; bottom:0; border-radius:0; padding:1px 2px; font-size:12px; text-align:center; }
.count { left:auto; right:8px; bottom:auto; top:8px; }
.blank { display:grid; place-items:center; height:100%; padding:8px 8px 34px; color:var(--soft); font-size:15px; font-weight:400; }
.body { padding:16px 16px 18px; }
.body h2 { font-family:var(--serif); font-size:32px; font-weight:700; line-height:1.12; overflow-wrap:anywhere; }
.body .latin { font-size:20px; line-height:1.35; margin-top:2px; }
.trust { margin-top:14px; }
.trust div:first-child { display:flex; justify-content:space-between; align-items:baseline; font-weight:600; }
.trust b { font-size:22px; font-variant-numeric:tabular-nums; }
.bar { display:block; height:10px; border-radius:5px; background:var(--empty); overflow:hidden; margin-top:4px; }
.bar i { display:block; height:100%; border-radius:5px; background:var(--main); }
.l0 .bar i,.l1 .bar i { background:#c2662d; } .l2 .bar i { background:#c99a2e; }
.strip { display:grid; grid-template-columns:repeat(3,1fr); gap:8px; margin-top:18px; }
.strip button { position:relative; min-height:0; padding:0; border:0; aspect-ratio:1; border-radius:12px; background:var(--empty); overflow:hidden; }
.strip button:disabled { opacity:1; }
.strip img { width:100%; height:100%; object-fit:cover; display:block; }
.strip .tag { left:6px; bottom:6px; padding:1px 7px; font-size:13px; }
.facts { display:grid; grid-template-columns:repeat(auto-fit,minmax(130px,1fr)); gap:8px; margin-top:18px; }
.facts div { padding:10px 12px; border-radius:12px; background:var(--empty); }
.facts dt { color:var(--soft); font-size:14px; }
.facts dd { font-weight:600; line-height:1.3; }
.facts .warn { background:var(--badbg); color:var(--bad); } .facts .warn dt { color:inherit; }
.body h3 { margin-top:22px; font-size:19px; }
.how { margin-top:6px; }
.how div { display:grid; grid-template-columns:92px 1fr; gap:10px; padding:9px 0; border-top:1px solid var(--line); font-size:16px; line-height:1.4; }
.how div:first-child { border-top:0; }
.how dt { color:var(--soft); }
.body p.text { margin-top:4px; font-size:16px; }
.said { display:grid; grid-template-columns:auto 1fr auto; gap:6px 12px; align-items:center; margin-top:8px; font-size:15px; }
.said .bar { margin:0; height:8px; } .said .no { grid-column:2 / 4; color:var(--soft); }
.mine[aria-pressed=true] { background:var(--main); color:var(--onmain); }

/* ---- Library and settings ---- */
.grid { display:grid; grid-template-columns:repeat(auto-fill,minmax(150px,1fr)); gap:12px; margin-top:16px; }
.grid button { display:block; min-height:0; padding:0; border:1px solid var(--line); border-radius:16px; background:var(--card); color:var(--ink); overflow:hidden; text-align:left; font-weight:400; }
.grid img { width:100%; aspect-ratio:1; object-fit:cover; display:block; background:var(--empty); }
.grid span { display:block; padding:0 12px; }
.grid .n { padding-top:9px; font:700 18px/1.2 var(--serif); overflow-wrap:anywhere; }
.grid .d { padding-top:3px; padding-bottom:11px; font-size:14px; line-height:1.35; color:var(--soft); }
.blankpage { margin-top:48px; text-align:center; } .blankpage h2 { font-size:21px; } .blankpage p { margin:6px auto 0; max-width:320px; }
.switch { display:flex; align-items:center; justify-content:space-between; gap:16px; min-height:50px; margin-top:18px; cursor:pointer; }
.switch b { display:block; font-weight:600; line-height:1.3; }
.switch input { appearance:none; -webkit-appearance:none; flex:none; width:52px; height:32px; margin:0; border-radius:16px; background:#8b998f; position:relative; cursor:pointer; }
.switch input::after { content:""; position:absolute; left:3px; top:3px; width:26px; height:26px; border-radius:50%; background:#fff; box-shadow:0 1px 3px rgba(0,0,0,.35); transition:transform .15s; }
.switch input:checked { background:var(--main); }
.switch input:checked::after { transform:translateX(20px); }
.numbers { margin-top:24px; padding-top:16px; border-top:1px solid var(--line); display:grid; grid-template-columns:1fr auto; gap:8px 16px; font-size:16px; }
.numbers dt { color:var(--soft); } .numbers dd { text-align:right; }
.danger { border-color:var(--bad); color:var(--bad); }

dialog { width:100vw; height:100dvh; max-width:none; max-height:none; margin:0; padding:0; border:0; background:#0a0f0c; color:#fff; }
dialog[open] { display:grid; grid-template-rows:auto 1fr auto; }
dialog button { border:0; color:#fff; }
dialog .barline { display:flex; justify-content:space-between; align-items:center; padding:calc(6px + env(safe-area-inset-top)) 8px 6px 16px; font-weight:600; }
dialog img { width:100%; height:100%; min-height:0; object-fit:contain; }
dialog .foot { display:grid; grid-template-columns:auto 1fr auto; align-items:center; gap:4px; padding:6px 4px calc(10px + env(safe-area-inset-bottom)); }
dialog .foot a { color:#fff; font-size:14px; text-align:center; overflow-wrap:anywhere; }
@media (prefers-reduced-motion:no-preference) { .deck { scroll-behavior:smooth; } }
</style>
</head>
<body>
<main id="view-home">
  <h1 data-t="title" tabindex="-1"></h1>
  <p class="soft" style="margin-top:6px"><strong data-t="intro1"></strong> <span data-t="intro2"></span></p>
  <div class="pick">
    <label class="button"><span data-t="take"></span><input id="camera" type="file" accept="image/*" capture="environment"></label>
    <label class="button"><span data-t="choose"></span><input id="library" type="file" accept="image/*" multiple></label>
  </div>
  <div id="thumbs"></div>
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
  <button id="go" class="solid wide" disabled data-t="go"></button>
  <p id="status" class="soft" role="status"></p>
  <footer class="soft"><span data-t="credit"></span> <a href="https://florid.ch/">FlorID</a> (WSL, InfoFlora), <a href="https://my.plantnet.org/">Pl@ntNet API</a>. <span data-t="warning"></span></footer>
</main>

<main id="view-result" hidden></main>

<main id="view-library" hidden>
  <h1 data-t="library" tabindex="-1"></h1>
  <div id="finds"></div>
</main>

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
  <dl class="numbers"><dt data-t="left"></dt><dd id="left"></dd><dt data-t="saved"></dt><dd id="saved"></dd><dt data-t="version"></dt><dd>__VERSION__</dd></dl>
  <button id="wipe" class="wide danger" data-t="wipe" hidden></button>
  <p class="soft" style="margin-top:16px" data-t="device"></p>
</main>

<nav class="tabs">
  <a href="#home"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 21v-8M12 16l-4-3.5M12 14.500l3.500-3"/><path d="M12 3a5 5 0 0 0-4.700 3.300A4.500 4.500 0 0 0 7.500 15h9a4.500 4.500 0 0 0 .2-8.700A5 5 0 0 0 12 3z"/></svg><span data-t="identify"></span></a>
  <a href="#library"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><rect x="3.500" y="4" width="7" height="7" rx="1.500"/><rect x="13.500" y="4" width="7" height="7" rx="1.500"/><rect x="3.500" y="14" width="7" height="6.500" rx="1.500"/><rect x="13.500" y="14" width="7" height="6.500" rx="1.500"/></svg><span data-t="library"></span></a>
  <a href="#settings"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M4 7h9M19 7h1M4 17h1M11 17h9"/><circle cx="16" cy="7" r="3"/><circle cx="8" cy="17" r="3"/></svg><span data-t="settings"></span></a>
</nav>

<dialog id="viewer">
  <div class="barline"><span id="vtitle"></span><button id="vclose" data-t="close"></button></div>
  <img id="vimg" alt="">
  <div class="foot"><button id="vprev" data-label="prev">‹</button><a id="vcredit" target="_blank" rel="noopener"></a><button id="vnext" data-label="next">›</button></div>
</dialog>

<script>
const TEXT = {
en: {
  title: "Which tree is this?", intro1: "Start with one leaf, close up, filling the picture.",
  intro2: "Then add a fruit, the trunk or the whole tree if you can, up to 5 photos. In winter, use a fallen leaf.",
  take: "Take photo", choose: "Choose photos", grows: "How does it grow?", planted: "Planted or not sure", wild: "Wild, in Switzerland",
  locate: "Use my position", lat: "Latitude", lon: "Longitude", go: "Identify tree",
  credit: "Identified with the help of", warning: "Your photos are sent to both. Never eat anything based on a result.",
  identify: "Identify", library: "Library", settings: "Settings", newtree: "New tree", back: "Library", del: "Delete",
  language: "Language", look: "Appearance", auto: "Automatic", light: "Light", dark: "Dark",
  usual: "Usual choice for “How does it grow?”", scores: "Show what each service said", scores2: "The percentages from Pl@ntNet and FlorID",
  save: "Save to the library", save2: "Keeps your photos and results on this device", wipe: "Delete the whole library", wipesure: "Delete all saved trees and photos from this device?",
  delsure: "Delete this tree and its photos from the library?",
  left: "Identifications left today", unknown: "Shown after a photo", saved: "Trees in the library", version: "Version", device: "These choices apply to this device only.",
  close: "Close", prev: "Previous photo", next: "Next photo", remove: n => "Remove photo " + n,
  preparing: "Preparing photos…", asking: "Asking Pl@ntNet and FlorID…", five: "Only 5 photos fit, so the rest were left out.",
  small: "One photo is quite small, so the result may be poor. A larger one works better.",
  cantopen: "One photo can't be opened here. Save it as JPEG and try again.", cantshrink: "One photo could not be made small enough.",
  placeme: "Using your position.", placephoto: "Using the place saved in your photo.",
  placenone: "Where the tree grows helps FlorID. Your photos have no place saved.",
  placetype: "Where the tree grows helps FlorID. Your photos have no place saved, so type it here or leave it empty.",
  noposition: "Your position isn't available. You can go on without it.", badplace: "Check the latitude and longitude, or leave both empty.",
  offline: "No connection to the app. Check your internet, then try again.",
  tree: "Whole tree", bark: "Trunk", leaf: "Leaves", fruit: "Fruits", yours: "Your photo", nopicture: "No picture", loading: "Loading…",
  none: "No tree recognised.", noneboth: "Neither service gave an answer.", nonetip: "Try a sharper photo with the leaf or trunk filling the picture.",
  confidence: "Confidence", levels: ["Very low", "Low", "Medium", "High"],
  weak: "This is only a guess.", weakleaf: "Try a sharper photo of one flat leaf in good light, or add a fruit or the trunk.",
  weakfar: "The leaves are too small to recognise. Add a close-up of one leaf, filling the picture.",
  surealone: "Only one service answered, so nothing confirms this.", surepn: "This rests on Pl@ntNet alone. FlorID doesn't know this species.",
  genus: g => "Probably a " + g + ", but the exact species is uncertain.",
  unsurealone: "Only one service answered, and it isn't confident.", unsureboth: "The two services don't clearly agree.",
  tipcompare: "Compare the pictures with your tree.", tipleaf: "A close-up of a leaf would help most.",
  tipfruit: "If it has fruits or flowers, add a close-up.", tipangle: "Compare the pictures, or add a photo from another angle.",
  addphoto: "Add a photo", each: "What each service said", noanswer: "no answer", notknown: "doesn't know this species", notsuggested: "didn't suggest it", under: "under 1%",
  also: "Also called ", position: (n, of) => n + " of " + of, nexttree: "Next possibility: ", mine: "This is my tree", ismine: "Marked as your tree",
  height: "Height", metres: (a, b) => b ? a + "–" + b + " m" : "about " + a + " m", origin: "In Switzerland",
  origins: { N: "Native", S: "Native in the south", A: "Brought long ago", P: "Planted, not native", I: "Introduced, invasive" },
  poison: "Caution", poisons: ["", "Partly poisonous", "Very poisonous"],
  recognise: "How to recognise it", tip: "Good to know", about: "About this tree", nodescription: "No description found yet.",
  from: "From ", inenglish: " (in English)", aboutfailed: "The description couldn't be loaded. Check your internet.", photo: "Photo: ", of: " of ",
  empty: "No trees yet", empty2: "Every tree you identify is saved here with your photos and the result.", emptyoff: "Saving is off. You can turn it on in the settings.",
  nolibrary: "This browser doesn't allow saving here. Private windows often block it.", confirmed: "Your choice",
  safari: "Tip: add this page to your Home Screen. Safari may delete the library if you don't open the page for a week.",
  errors: { certificate: "its certificate couldn't be checked", unreachable: "it couldn't be reached", unreadable: "it sent an unreadable answer",
    key: "it refused the key", limit: "too many requests, try again later", "no key": "there is no key in settings.json yet",
    "no plant": "it didn't recognise a plant in the photo", large: "The photos are too large together.",
    busy: "The app is busy. Try again in a minute.", request: "Something in the photos or answers couldn't be read." },
  httperror: n => "it answered with error " + n,
},
it: {
  title: "Che albero è?", intro1: "Inizia con una foglia da vicino, che riempia la foto.",
  intro2: "Poi aggiungi, se puoi, un frutto, il tronco o l'albero intero, fino a 5 foto. In inverno usa una foglia caduta.",
  take: "Scatta foto", choose: "Scegli foto", grows: "Come cresce?", planted: "Piantato o non so", wild: "Selvatico, in Svizzera",
  locate: "Usa la mia posizione", lat: "Latitudine", lon: "Longitudine", go: "Riconosci l'albero",
  credit: "Riconoscimento con l'aiuto di", warning: "Le foto vengono inviate a entrambi. Non mangiare mai nulla in base a un risultato.",
  identify: "Riconosci", library: "Libreria", settings: "Impostazioni", newtree: "Nuovo albero", back: "Libreria", del: "Elimina",
  language: "Lingua", look: "Aspetto", auto: "Automatico", light: "Chiaro", dark: "Scuro",
  usual: "Scelta abituale per «Come cresce?»", scores: "Mostra cosa ha detto ogni servizio", scores2: "Le percentuali di Pl@ntNet e FlorID",
  save: "Salva nella libreria", save2: "Conserva foto e risultati su questo dispositivo", wipe: "Elimina tutta la libreria", wipesure: "Eliminare da questo dispositivo tutti gli alberi e le foto salvati?",
  delsure: "Eliminare questo albero e le sue foto dalla libreria?",
  left: "Riconoscimenti rimasti oggi", unknown: "Visibile dopo una foto", saved: "Alberi nella libreria", version: "Versione", device: "Queste scelte valgono solo per questo dispositivo.",
  close: "Chiudi", prev: "Foto precedente", next: "Foto successiva", remove: n => "Togli la foto " + n,
  preparing: "Preparo le foto…", asking: "Chiedo a Pl@ntNet e FlorID…", five: "Ci stanno solo 5 foto, le altre sono state escluse.",
  small: "Una foto è piuttosto piccola e il risultato può essere scarso. Meglio una più grande.",
  cantopen: "Una foto non si apre qui. Salvala in JPEG e riprova.", cantshrink: "Non è stato possibile ridurre abbastanza una foto.",
  placeme: "Uso la tua posizione.", placephoto: "Uso il luogo salvato nella foto.",
  placenone: "Sapere dove cresce l'albero aiuta FlorID. Le tue foto non contengono il luogo.",
  placetype: "Sapere dove cresce l'albero aiuta FlorID. Le tue foto non contengono il luogo: scrivilo qui o lascia vuoto.",
  noposition: "La posizione non è disponibile. Puoi continuare senza.", badplace: "Controlla latitudine e longitudine, oppure lasciale vuote.",
  offline: "Nessuna connessione con l'app. Controlla internet e riprova.",
  tree: "Albero intero", bark: "Tronco", leaf: "Foglie", fruit: "Frutti", yours: "La tua foto", nopicture: "Nessuna foto", loading: "Carico…",
  none: "Nessun albero riconosciuto.", noneboth: "Nessuno dei due servizi ha risposto.", nonetip: "Prova con una foto più nitida, in cui la foglia o il tronco riempia l'immagine.",
  confidence: "Sicurezza", levels: ["Molto bassa", "Bassa", "Media", "Alta"],
  weak: "È solo un'ipotesi.", weakleaf: "Prova con una foto più nitida di una sola foglia ben distesa, oppure aggiungi un frutto o il tronco.",
  weakfar: "Le foglie sono troppo piccole per riconoscerle. Aggiungi una foglia da vicino, che riempia l'immagine.",
  surealone: "Ha risposto un solo servizio, quindi manca una conferma.", surepn: "Si basa solo su Pl@ntNet. FlorID non conosce questa specie.",
  genus: g => "Probabilmente un " + g + ", ma la specie esatta è incerta.",
  unsurealone: "Ha risposto un solo servizio, e senza molta sicurezza.", unsureboth: "I due servizi non sono chiaramente d'accordo.",
  tipcompare: "Confronta le immagini con il tuo albero.", tipleaf: "Aiuterebbe soprattutto una foglia da vicino.",
  tipfruit: "Se ha frutti o fiori, aggiungi una foto da vicino.", tipangle: "Confronta le immagini o aggiungi una foto da un altro angolo.",
  addphoto: "Aggiungi una foto", each: "Cosa ha detto ogni servizio", noanswer: "nessuna risposta", notknown: "non conosce questa specie", notsuggested: "non l'ha proposta", under: "meno dell'1%",
  also: "Detto anche ", position: (n, of) => n + " di " + of, nexttree: "Altra possibilità: ", mine: "È il mio albero", ismine: "Indicato come il tuo albero",
  height: "Altezza", metres: (a, b) => b ? a + "–" + b + " m" : "circa " + a + " m", origin: "In Svizzera",
  origins: { N: "Autoctono", S: "Autoctono al sud", A: "Portato in antichità", P: "Piantato, non autoctono", I: "Introdotto, invasivo" },
  poison: "Attenzione", poisons: ["", "In parte velenoso", "Molto velenoso"],
  recognise: "Come riconoscerlo", tip: "Da sapere", about: "Informazioni", nodescription: "Ancora nessuna descrizione.",
  from: "Da ", inenglish: " (in inglese)", aboutfailed: "Non è stato possibile caricare la descrizione. Controlla internet.", photo: "Foto: ", of: " di ",
  empty: "Ancora nessun albero", empty2: "Ogni albero che riconosci viene salvato qui con le tue foto e il risultato.", emptyoff: "Il salvataggio è disattivato. Puoi attivarlo nelle impostazioni.",
  nolibrary: "Questo browser non permette di salvare qui. Spesso succede nelle finestre private.", confirmed: "La tua scelta",
  safari: "Consiglio: aggiungi questa pagina alla schermata Home. Safari può cancellare la libreria se non apri la pagina per una settimana.",
  errors: { certificate: "non è stato possibile verificare il suo certificato", unreachable: "non è raggiungibile", unreadable: "ha dato una risposta illeggibile",
    key: "ha rifiutato la chiave", limit: "troppe richieste, riprova più tardi", "no key": "manca la chiave in settings.json",
    "no plant": "non ha riconosciuto una pianta nella foto", large: "Le foto insieme sono troppo grandi.",
    busy: "L'app è occupata. Riprova tra un minuto.", request: "Qualcosa nelle foto o nelle risposte non si è potuto leggere." },
  httperror: n => "ha risposto con l'errore " + n,
} };

let T = TEXT[prefs.lang] || TEXT.en;
const explain = code => T.errors[code] || (/^http \d+$/.test(code) ? T.httperror(code.slice(5)) : T.errors.request);
const MAX_BASE64 = 1390124;        // largest photo the services accept
const SLOTS = ["tree", "bark", "leaf", "fruit"];
const $ = id => document.getElementById(id);
let photos = [], position = null, busy = false, left = null;
let current = null;                // the result on screen: { id, time, lang, result, own, chosen, saved }

const el = (tag, text, cls) => {
  const node = document.createElement(tag);
  if (text != null) node.textContent = text;
  if (cls) node.className = cls;
  return node;
};
const say = (text, bad) => { $("status").textContent = text; $("status").className = bad ? "bad" : "soft"; };
const percent = x => x >= .995 ? "99%" : x >= .01 ? Math.round(x * 100) + "%" : T.under;
const level = x => x >= .7 ? 3 : x >= .4 ? 2 : x >= .15 ? 1 : 0;
const upper = s => s.charAt(0).toUpperCase() + s.slice(1);
const nameOf = tree => (tree.names || {})[prefs.lang] || (tree.common.length ? upper(tree.common[0]) : tree.name);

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

async function add(input) {
  const files = [...input.files];
  input.value = "";
  if (!files.length || busy) return;
  const room = 5 - photos.length;
  busy = true; refresh(); say(T.preparing);
  let note = files.length > room ? T.five : "", bad = false;
  for (const file of files.slice(0, room)) {
    try { photos.push(await prepare(file)); }
    catch (err) { note = err.message; bad = true; }
  }
  if (!note && photos.some(p => p.small)) note = T.small;
  busy = false; refresh(); say(note, bad);
}
$("camera").onchange = e => add(e.target);
$("library").onchange = e => add(e.target);

function refresh() {
  $("thumbs").replaceChildren(...photos.map((p, i) => {
    const b = el("button"), img = el("img");
    b.type = "button"; b.disabled = busy; b.setAttribute("aria-label", T.remove(i + 1));
    img.src = p.url; img.alt = "";
    b.append(img, el("span", "×"));
    b.onclick = () => { photos.splice(i, 1); refresh(); };
    return b;
  }));
  $("go").disabled = busy || !photos.length;
  for (const id of ["camera", "library"]) $(id).disabled = busy || photos.length >= 5;
  refreshPlace();
}

// ---- Place ----
const wild = () => document.querySelector("[name=grows]:checked").value === "wild";
const photoPlace = () => photos.map(p => p.exif).find(e => e.lat != null);
function refreshPlace() {
  $("place").hidden = !wild();
  const canLocate = window.isSecureContext && navigator.geolocation, known = position || photoPlace();
  $("placetext").textContent = position ? T.placeme : known ? T.placephoto : canLocate ? T.placenone : T.placetype;
  $("locate").hidden = !canLocate || !!known;
  $("coords").hidden = canLocate || !!known;
}
document.querySelectorAll("[name=grows]").forEach(r => r.onchange = refreshPlace);
$("locate").onclick = () => navigator.geolocation.getCurrentPosition(
  p => { position = { lat: p.coords.latitude, lon: p.coords.longitude }; refreshPlace(); },
  () => say(T.noposition, true), { timeout: 10000 });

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

// ---- Asking ----
let adding = null;                 // set while a photo is added to an existing result
$("go").onclick = async () => {
  let where;
  try { where = place(); } catch (err) { return say(err.message, true); }
  busy = true; refresh(); say(T.asking);
  try {
    const reply = await fetch("/identify", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ images: photos.map(p => p.base64), lang: prefs.lang, ...where }) });
    if (reply.status === 401) return location.reload();        // the access code was changed
    const answer = await reply.json();
    if (!reply.ok) throw new Error(explain(answer.error));
    left = answer.left;
    if (!answer.trees.length) {
      const both = answer.plantnet_error && answer.florid_error;
      say([T.none, both ? T.noneboth : T.nonetip, ...failures(answer)].join(" "), true);
    } else {
      say("");
      current = { id: adding || Date.now(), time: Date.now(), lang: prefs.lang, result: answer, own: photos.map(p => p.url), photos: photos.slice(), chosen: null, saved: false };
      adding = null;
      const shown = current;
      go("result");
      if (prefs.save) keepFind(shown, photos.slice());
    }
  } catch (err) {
    say(err instanceof TypeError ? T.offline : err.message, true);
  }
  busy = false; refresh();
};
const failures = r => [["Pl@ntNet", r.plantnet_error], ["FlorID", r.florid_error]].filter(x => x[1]).map(x => x[0] + ": " + explain(x[1]) + ".");
function startOver() { photos = []; position = null; adding = null; say(""); refresh(); }

// ---- Result ----
function note(entry) {
  const r = entry.result, best = r.trees[0], count = entry.own.length, has = o => (r.organs || []).includes(o);
  const alone = r.plantnet_error || r.florid_error;
  const tip = count >= 5 ? T.tipcompare : !has("leaf") ? T.tipleaf : !has("fruit") ? T.tipfruit : T.tipangle;
  let head = "", text = "";
  if (r.verdict === "weak") { head = T.weak; text = has("leaf") ? T.weakleaf : T.weakfar; }
  else if (r.verdict === "genus") { head = T.genus(r.genus); text = tip; }
  else if (r.verdict === "unsure") { head = alone ? T.unsurealone : T.unsureboth; text = tip; }
  else if (alone) head = T.surealone;
  else if (best.florid == null) head = T.surepn;
  if (!head) return null;
  const box = el("div", null, "note");
  box.append(el("strong", head), [text, ...failures(r)].filter(Boolean).join(" "));
  if (r.verdict !== "sure" && count < 5) {
    const more = el("button", T.addphoto);
    more.onclick = async () => {
      adding = entry.id;
      photos = entry.photos || await Promise.all(entry.own.map(url => prepare(toFile(url))));
      refresh();
      go("home");
    };
    box.append(document.createElement("br"), more);
  }
  return box;
}

const infoCache = new Map();
function info(name) {
  const key = prefs.lang + name;
  if (!infoCache.has(key)) infoCache.set(key, fetch("/species?lang=" + prefs.lang + "&name=" + encodeURIComponent(name))
    .then(x => x.ok ? x.json() : Promise.reject()).catch(() => { infoCache.delete(key); return null; }));
  return infoCache.get(key);
}

// Fills a button with the first picture that loads.
function picture(button, all, label, title, done) {
  const tag = el("span", label, "tag");
  const blank = () => { button.disabled = true; button.replaceChildren(el("span", done ? T.nopicture : T.loading, "blank"), tag); };
  if (!all.length) return blank();
  const img = el("img");
  let at = 0;
  img.alt = label + T.of + title; img.referrerPolicy = "no-referrer";
  img.onerror = () => { all.splice(at, 1); if (all.length) img.src = all[at].small; else blank(); };
  img.src = all[0].small;
  button.disabled = false;
  button.replaceChildren(img, tag);
  button.onclick = () => view(label + ": " + title, all);
}

function card(entry, i) {
  const r = entry.result, tree = r.trees[i], total = r.trees.length;
  const box = el("article", null, "tree"), hero = el("div", null, "hero"), big = el("button"), body = el("div", null, "body");
  box.setAttribute("aria-label", T.position(i + 1, total) + ": " + nameOf(tree));
  hero.append(big);
  if (total > 1) hero.append(el("span", T.position(i + 1, total), "tag count"));
  if (entry.own.length) {
    const own = el("button", null, "own"), img = el("img");
    img.src = entry.own[0]; img.alt = T.yours;
    own.append(img, el("span", T.yours, "tag"));
    own.onclick = () => view(T.yours, entry.own.map(url => ({ small: url, large: url, credit: "" })));
    hero.append(own);
  }
  const title = el("h2"), latin = el("p", tree.name, "latin"), others = el("p", null, "soft");
  const names = () => {
    title.textContent = nameOf(tree); title.classList.toggle("latin", !tree.common.length);
    latin.hidden = !tree.common.length;
    const rest = tree.common.filter(n => upper(n) !== nameOf(tree));
    others.textContent = rest.length ? T.also + rest.join(", ") : "";
    others.hidden = !others.textContent;
  };
  names();
  const grade = level(tree.confidence), trust = el("div", null, "trust l" + grade), line = el("div"), bar = el("span", null, "bar"), fill = el("i");
  line.append(el("span", T.confidence + ": " + T.levels[grade].toLowerCase()), el("b", percent(tree.confidence)));
  fill.style.width = Math.max(2, tree.confidence * 100) + "%";
  bar.append(fill); trust.append(line, bar);
  const strip = el("div", null, "strip"), slots = {};
  for (const slot of ["leaf", "bark", "fruit"]) { slots[slot] = el("button"); strip.append(slots[slot]); }
  const details = el("div");
  const doubt = i ? null : note(entry);
  body.append(title, latin, others, trust, ...[doubt].filter(Boolean), strip, details);

  const paint = (extra, done) => {
    const list = slot => {
      const own = (tree.photos && tree.photos[slot]) || [], more = (extra && extra.photos[slot]) || [];
      return slot === "tree" ? own.concat(more) : more.concat(own);
    };
    for (const slot of ["leaf", "bark", "fruit"]) picture(slots[slot], list(slot), T[slot], nameOf(tree), done);
    // Without a picture of the whole tree, the best other one takes its place.
    const main = SLOTS.find(slot => list(slot).length && (slot === "tree" || done)) || "tree";
    picture(big, list(main), T[main], nameOf(tree), done);
  };
  paint(null, false);

  const load = async () => {
    const data = await info(tree.name);
    if (data && data.common.length && (!tree.common.length || entry.lang !== prefs.lang)) {
      tree.common = data.common; names();
      const pill = document.querySelectorAll(".pills button span")[i];
      if (pill && current === entry) pill.textContent = nameOf(tree);
    }
    paint(data, true);
    details.replaceChildren(...describe(data));
    fit();
  };
  details.append(el("p", T.loading, "soft"));

  if (prefs.scores) body.append(el("h3", T.each), said(tree, r));
  const mine = el("button", null, "wide mine"), mark = () => {
    const yes = entry.chosen === tree.name;
    mine.textContent = yes ? "✓ " + T.ismine : T.mine;
    mine.setAttribute("aria-pressed", yes);
  };
  mine.type = "button"; mark();
  mine.onclick = () => {
    entry.chosen = entry.chosen === tree.name ? null : tree.name;
    cards.forEach(c => c.mark());
    if (entry.saved) store.update(entry.id, { chosen: entry.chosen, title: titleOf(entry), confidence: confidenceOf(entry) });
  };
  body.append(mine);
  if (i + 1 < total) {
    const following = r.trees[i + 1], next = el("button", T.nexttree + nameOf(following) + " (" + percent(following.confidence) + ") ›", "wide quiet");
    next.onclick = () => { show(i + 1); scrollTo({ top: 0, behavior: "smooth" }); };
    body.append(next);
  }
  box.append(hero, body);
  return { box, load, mark };
}

function describe(data) {
  if (!data) return [el("p", T.aboutfailed, "soft")];
  const parts = [], facts = el("dl", null, "facts");
  const fact = (name, value, cls) => { const d = el("div", null, cls); d.append(el("dt", name), el("dd", value)); facts.append(d); };
  if (data.height) fact(T.height, T.metres(...data.height));
  if (data.origin) fact(T.origin, T.origins[data.origin]);
  if (data.poison) fact(T.poison, T.poisons[data.poison], "warn");
  if (facts.children.length) parts.push(facts);
  if (data.guide) {
    const how = el("dl", null, "how");
    for (const [key, label] of [["leaf", T.leaf], ["bark", T.bark], ["fruit", T.fruit], ["tip", T.tip]]) {
      const d = el("div"); d.append(el("dt", label), el("dd", data.guide[key])); how.append(d);
    }
    parts.push(el("h3", T.recognise), how);
  } else if (data.looks) parts.push(el("h3", T.recognise), el("p", data.looks, "text"), source(data, data.looks_lang));
  parts.push(el("h3", T.about), el("p", data.about || T.nodescription, "text"));
  if (data.about_link) parts.push(source(data, data.about_lang));
  return parts;
}
function source(data, lang) {
  const line = el("p", T.from, "soft"), link = el("a", "Wikipedia");
  if (/^https:/.test(data.about_link)) { link.href = data.about_link; link.target = "_blank"; link.rel = "noopener"; }
  line.append(link, (lang && lang !== prefs.lang ? T.inenglish : "") + ", CC BY-SA 4.0");
  return line;
}

function said(tree, r) {
  const grid = el("div", null, "said");
  for (const [service, score, error] of [["Pl@ntNet", tree.plantnet, r.plantnet_error], ["FlorID", tree.florid, r.florid_error]]) {
    grid.append(el("span", service));
    if (score == null) { grid.append(el("span", error ? T.noanswer : service === "FlorID" ? T.notknown : T.notsuggested, "no")); continue; }
    const bar = el("span", null, "bar"), fill = el("i");
    fill.style.width = Math.max(1, score * 100) + "%";
    bar.append(fill);
    grid.append(bar, el("span", percent(score)));
  }
  return grid;
}

let deck = null, cards = [], active = 0;
function drawResult() {
  const entry = current, box = $("view-result"), r = entry.result;
  const top = el("div", null, "top"), back = el("button", "‹ " + (entry.opened ? T.back : T.newtree), "quiet");
  back.onclick = () => { if (entry.opened) go("library"); else { startOver(); go("home"); } };
  top.append(back);
  if (entry.saved) top.append(eraser(entry));
  cards = r.trees.map((t, i) => card(entry, i));
  deck = el("div", null, "deck" + (cards.length === 1 ? " single" : ""));
  deck.append(...cards.map(c => c.box));
  const pills = el("div", null, "pills");
  pills.setAttribute("role", "tablist");
  if (cards.length > 1) pills.append(...r.trees.map((t, i) => {
    const b = el("button");
    b.setAttribute("role", "tab");
    b.append(el("span", nameOf(t)), el("b", percent(t.confidence)));
    b.onclick = () => show(i);
    return b;
  })); else pills.hidden = true;
  box.replaceChildren(top, pills, deck);
  deck.addEventListener("scroll", () => {
    const step = cards[0].box.offsetWidth + 12, i = Math.min(cards.length - 1, Math.max(0, Math.round(deck.scrollLeft / step)));
    if (i !== active) select(i);
  }, { passive: true });
  select(0);
}
function eraser(entry) {
  const b = el("button", T.del, "quiet");
  b.style.color = "var(--bad)";
  b.onclick = async () => { if (confirm(T.delsure)) { await store.remove(entry.id); entry.saved = false; go("library"); } };
  return b;
}
function show(i) { deck.scrollTo({ left: i * (cards[0].box.offsetWidth + 12) }); select(i); }
function select(i) {
  active = i;
  document.querySelectorAll(".pills button").forEach((b, n) => {
    b.setAttribute("aria-selected", n === i);
    if (n === i) b.parentNode.scrollTo({ left: b.offsetLeft - b.parentNode.offsetLeft - 48, behavior: "smooth" });
  });
  for (const n of [i, i + 1]) if (cards[n] && !cards[n].loaded) { cards[n].loaded = true; cards[n].load(); }
  fit();
}
// The deck is as tall as the card in view, so there's no empty space below a short one.
function fit() { if (deck && cards[active]) deck.style.height = cards[active].box.offsetHeight + "px"; }
new ResizeObserver(fit).observe(document.body);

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
const chosenTree = e => e.result.trees.find(t => t.name === e.chosen) || e.result.trees[0];
const titleOf = e => nameOf(chosenTree(e));
const confidenceOf = e => chosenTree(e).confidence;

const toFile = url => new File([Uint8Array.from(atob(url.split(",")[1]), c => c.charCodeAt(0))], "photo.jpg", { type: "image/jpeg" });

async function smaller(url, longest, square) {
  const img = new Image();
  img.src = url; await img.decode();
  const w = img.naturalWidth, h = img.naturalHeight, canvas = document.createElement("canvas"), side = Math.min(w, h);
  const k = Math.min(1, longest / (square ? side : Math.max(w, h)));
  canvas.width = Math.round((square ? side : w) * k); canvas.height = Math.round((square ? side : h) * k);
  canvas.getContext("2d").drawImage(img, square ? (w - side) / 2 : 0, square ? (h - side) / 2 : 0, square ? side : w, square ? side : h, 0, 0, canvas.width, canvas.height);
  return canvas.toDataURL("image/jpeg", .8);
}
async function keepFind(entry, taken) {
  try {
    const pics = [];
    for (const p of taken) pics.push(await smaller(p.url, 1280));
    await store.save({ id: entry.id, time: entry.time, lang: entry.lang, result: entry.result, chosen: entry.chosen,
      title: titleOf(entry), confidence: confidenceOf(entry), thumb: await smaller(taken[0].url, 360, true) }, pics);
    entry.saved = true;
    if (current === entry && !$("view-result").hidden) document.querySelector("#view-result .top").append(eraser(entry));
    if (navigator.storage && navigator.storage.persist) navigator.storage.persist();
  } catch (err) { console.warn("Not saved:", err); }
}
async function drawLibrary() {
  const box = $("finds");
  let finds;
  try { finds = await store.list(); } catch { return box.replaceChildren(el("p", T.nolibrary, "soft")); }
  if (!finds.length) {
    const blank = el("div", null, "blankpage");
    blank.append(el("h2", T.empty), el("p", prefs.save ? T.empty2 : T.emptyoff, "soft"));
    return box.replaceChildren(blank);
  }
  const grid = el("div", null, "grid"), day = new Intl.DateTimeFormat(prefs.lang === "en" ? "en-GB" : prefs.lang, { day: "numeric", month: "short", year: "numeric" });
  grid.append(...finds.map(f => {
    const b = el("button"), img = el("img");
    img.src = f.thumb; img.alt = ""; img.loading = "lazy";
    b.append(img, el("span", titleOf(f), "n"), el("span", day.format(f.time) + " · " + (f.chosen ? "✓ " + T.confirmed : percent(f.confidence)), "d"));
    b.onclick = async () => {
      current = { ...f, own: (await store.photos(f.id)) || [f.thumb], saved: true, opened: true };
      startOver(); go("result");
    };
    return b;
  }));
  const standalone = navigator.standalone || matchMedia("(display-mode: standalone)").matches;
  const iphone = "standalone" in navigator && !standalone;
  box.replaceChildren(...[iphone && el("p", T.safari, "soft"), grid].filter(Boolean));
}

// ---- Large photo ----
let gallery = [], index = 0;
function view(title, all) { gallery = all; index = 0; $("vtitle").textContent = title; turn(0); $("viewer").showModal(); }
function turn(step) {
  index = (index + step + gallery.length) % gallery.length;
  const p = gallery[index];
  $("vimg").onerror = () => { $("vimg").onerror = null; $("vimg").src = p.small; };
  $("vimg").src = p.large; $("vimg").alt = $("vtitle").textContent;
  $("vcredit").textContent = p.credit ? T.photo + p.credit : "";
  if (/^https:/.test(p.page || "")) $("vcredit").href = p.page; else $("vcredit").removeAttribute("href");
  $("vprev").style.visibility = $("vnext").style.visibility = gallery.length > 1 ? "" : "hidden";
}
$("vprev").onclick = () => turn(-1);
$("vnext").onclick = () => turn(1);
$("vclose").onclick = () => $("viewer").close();
$("viewer").onclose = () => $("vimg").removeAttribute("src");

// ---- Moving between the pages ----
const VIEWS = ["home", "result", "library", "settings"];
let shown = "";
function go(name) { if (location.hash === "#" + name) route(); else location.hash = name; }
function route() {
  let name = location.hash.slice(1);
  if (!VIEWS.includes(name) || (name === "result" && !current)) name = "home";
  if ($("viewer").open) $("viewer").close();
  for (const v of VIEWS) $("view-" + v).hidden = v !== name;
  const tab = name === "result" ? (current.opened ? "library" : "home") : name;
  document.querySelectorAll(".tabs a").forEach(a => a.hash === "#" + tab ? a.setAttribute("aria-current", "page") : a.removeAttribute("aria-current"));
  if (name === "result") drawResult();
  if (name === "library") drawLibrary();
  if (name === "settings") drawNumbers();
  if (name !== shown) { scrollTo(0, 0); const h = document.querySelector("#view-" + name + " h1"); if (shown && h) h.focus({ preventScroll: true }); }
  shown = name;
}
addEventListener("hashchange", route);
// The Identify tab starts with a new tree once the last one has its result.
document.querySelector(".tabs a").addEventListener("click", () => { if (current && !adding && !busy) { startOver(); current = null; } });

// ---- Settings ----
function translate() {
  T = TEXT[prefs.lang] || TEXT.en;
  document.documentElement.lang = prefs.lang;
  document.querySelectorAll("[data-t]").forEach(n => n.textContent = T[n.dataset.t]);
  document.querySelectorAll("[data-label]").forEach(n => n.setAttribute("aria-label", T[n.dataset.label]));
  refresh();
}
async function drawNumbers() {
  $("left").textContent = left == null ? T.unknown : left;
  let count = 0;
  try { count = (await store.list()).length; } catch {}
  $("saved").textContent = count;
  $("wipe").hidden = !count;
}
function keep(change) {
  Object.assign(prefs, change);
  try { localStorage.setItem("treeid", JSON.stringify(prefs)); } catch {}
}
const radios = (name, value, change) => document.getElementsByName(name).forEach(r => {
  r.checked = r.value === value;
  if (change) r.onchange = () => change(r.value);
});
radios("lang", prefs.lang, lang => { keep({ lang }); translate(); say(""); drawNumbers(); });
radios("theme", prefs.theme, theme => { keep({ theme }); document.documentElement.dataset.theme = theme; });
radios("usual", prefs.grows, grows => { keep({ grows }); radios("grows", grows); refreshPlace(); });
for (const [id, key] of [["pscores", "scores"], ["psave", "save"]]) {
  $(id).checked = prefs[key];
  $(id).onchange = e => keep({ [key]: e.target.checked });
}
$("wipe").onclick = async () => { if (confirm(T.wipesure)) { await store.clear(); if (current && current.saved) current = null; drawNumbers(); } };
radios("grows", prefs.grows);
translate();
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
# key | English | Italian | height in m | origin | poison | leaf en | leaf it | bark en | bark it | fruit en | fruit it | tip en | tip it
# origin: N native in Switzerland, S native in the south, A brought long ago, P planted, I introduced and invasive, empty = not stated
# poison: 0 no warning, 1 some parts are poisonous or irritating, 2 very poisonous
abies alba|Silver fir|Abete bianco|30-50|N|0|Flat needles in two rows, two white stripes below|Aghi piatti in due file, con due strisce bianche sotto|Smooth and silvery grey, cracked with age|Liscia e grigio argento, screpolata con l'età|Upright cones that fall apart on the tree|Pigne erette che si sfaldano sull'albero|Norway spruce has sharp needles and hanging cones|L'abete rosso ha aghi pungenti e pigne pendenti
picea abies|Norway spruce|Abete rosso|30-50|N|0|Sharp four-sided needles all around the twig|Aghi pungenti a quattro lati, tutt'intorno al rametto|Reddish brown, in thin scales|Bruno-rossastra, a scaglie sottili|Hanging cones, 10–15 cm, that fall whole|Pigne pendenti di 10–15 cm, che cadono intere|Silver fir has flat blunt needles and upright cones|L'abete bianco ha aghi piatti e smussati e pigne erette
larix decidua|European larch|Larice comune|25-45|N|0|Soft needles in tufts, golden in autumn, then they fall|Aghi morbidi a ciuffi, dorati in autunno, poi cadono|Thick, reddish, deeply cracked|Spessa, rossastra, molto fessurata|Small egg-shaped cones, 2–4 cm|Piccole pigne ovali di 2–4 cm|The only native conifer that is bare in winter|L'unica conifera autoctona spoglia in inverno
pinus sylvestris|Scots pine|Pino silvestre|15-35|N|0|Twisted blue-green needles in pairs, 4–7 cm|Aghi verde-azzurro ritorti, a coppie, 4–7 cm|Orange and flaking on the upper trunk|Arancione e a scaglie nella parte alta del tronco|Small hanging cones, 3–6 cm|Piccole pigne pendenti di 3–6 cm|Black pine has longer dark needles and grey bark|Il pino nero ha aghi più lunghi e scuri e corteccia grigia
pinus cembra|Swiss stone pine|Pino cembro|10-25|N|0|Needles in bundles of five, 5–9 cm|Aghi a mazzetti di cinque, 5–9 cm|Grey-brown, smooth, later cracked|Grigio-bruna, liscia, poi fessurata|Violet to brown cones that stay closed, with edible seeds|Pigne da violette a brune che restano chiuse, con semi commestibili|The other native pines have needles in pairs|Gli altri pini autoctoni hanno aghi a coppie
pinus nigra|Black pine|Pino nero|20-40|P|0|Stiff dark needles in pairs, 8–15 cm|Aghi rigidi e scuri, a coppie, 8–15 cm|Dark grey, in deep plates|Grigio scuro, a placche profonde|Shiny cones, 5–9 cm|Pigne lucide di 5–9 cm|Scots pine has shorter blue-green needles and an orange upper trunk|Il pino silvestre ha aghi più corti verde-azzurro e tronco arancione in alto
pseudotsuga menziesii|Douglas fir|Douglasia|35-60|P|0|Soft flat needles that smell of citrus when crushed|Aghi morbidi e piatti, che sanno di agrumi se strofinati|Thick and brown, with corky furrows|Spessa e bruna, con solchi sugherosi|Hanging cones with three-pointed tongues sticking out|Pigne pendenti con linguette a tre punte che sporgono|Silver fir has upright cones|L'abete bianco ha pigne erette
taxus baccata|Yew|Tasso|5-20|N|2|Soft dark needles, pale green below without white stripes|Aghi morbidi e scuri, sotto verde chiaro senza strisce bianche|Red-brown, peeling|Bruno-rossa, si sfoglia|Red fleshy cup around one seed|Coppa rossa carnosa attorno a un seme|Almost every part is deadly poisonous|Quasi ogni parte è velenosa e può essere mortale
cedrus atlantica|Atlas cedar|Cedro dell'Atlante|25-40|P|0|Short stiff needles in tufts, often blue-grey|Aghi corti e rigidi a ciuffi, spesso grigio-azzurri|Grey, cracked into plates|Grigia, fessurata a placche|Upright barrel-shaped cones, 5–8 cm|Pigne erette a botticella, 5–8 cm|Deodar cedar has longer needles and drooping branch tips|Il cedro dell'Himalaya ha aghi più lunghi e punte dei rami pendenti
cedrus deodara|Deodar cedar|Cedro dell'Himalaya|30-50|P|0|Soft needles in tufts, 3–5 cm, on drooping branch tips|Aghi morbidi a ciuffi, 3–5 cm, su rami con la punta pendente|Dark grey, cracked into plates|Grigio scuro, fessurata a placche|Large upright barrel-shaped cones, 7–12 cm|Grandi pigne erette a botticella, 7–12 cm|Atlas cedar has shorter stiffer needles|Il cedro dell'Atlante ha aghi più corti e rigidi
sequoiadendron giganteum|Giant sequoia|Sequoia gigante|30-55|P|0|Small pointed scales that hug the twig|Piccole squame appuntite, aderenti al rametto|Red, thick, soft and spongy|Rossa, spessa, morbida e spugnosa|Woody egg-shaped cones, 5–8 cm|Pigne legnose ovali, 5–8 cm|Coast redwood has flat needles in two rows|La sequoia sempreverde ha aghi piatti su due file
ginkgo biloba|Ginkgo|Ginkgo|15-35|P|1|Fan-shaped, bright yellow in autumn|A ventaglio, giallo vivo in autunno|Grey-brown, with corky furrows|Grigio-bruna, con solchi sugherosi|Yellow plum-like seeds that smell bad and irritate the skin|Semi gialli simili a prugne, maleodoranti e irritanti per la pelle|The fan-shaped leaf makes it easy to tell apart|La foglia a ventaglio lo rende inconfondibile
acer pseudoplatanus|Sycamore maple|Acero di monte|20-35|N|0|Five lobes with blunt teeth, greyish below|Cinque lobi con denti smussati, grigiastra sotto|Grey, comes off in plates when old|Grigia, da vecchia si stacca a placche|Paired winged seeds at about a right angle|Semi alati a coppie, ad angolo circa retto|Norway maple has finely pointed lobes and milky sap in the leaf stalk|L'acero riccio ha lobi con punte sottili e lattice bianco nel picciolo
acer platanoides|Norway maple|Acero riccio|20-30|N|0|Five lobes with fine points, milky sap in the stalk|Cinque lobi con punte sottili, lattice bianco nel picciolo|Grey, finely ridged, doesn't flake|Grigia, a solchi fini, non si stacca|Winged seeds spread almost in a straight line|Semi alati aperti quasi in linea retta|Sycamore maple has blunt teeth and no milky sap|L'acero di monte ha denti smussati e niente lattice
acer campestre|Field maple|Acero campestre|8-20|N|0|Small, 4–10 cm, with rounded lobes|Piccola, 4–10 cm, con lobi arrotondati|Light brown, twigs often corky|Bruno chiaro, rametti spesso sugherosi|Winged seeds in a straight line|Semi alati in linea retta|Its leaves are smaller than those of the other common maples|Ha foglie più piccole degli altri aceri comuni
acer opalus|Italian maple|Acero opalo|8-20|N|0|Short, broad, blunt lobes|Lobi corti, larghi e smussati|Grey-pink, flaking in squares|Grigio-rosata, a placche quadrate|Paired winged seeds, fairly close together|Semi alati a coppie, piuttosto ravvicinati|Sycamore maple has deeper lobes|L'acero di monte ha lobi più profondi
acer negundo|Box elder|Acero negundo|10-20|P|0|Made of 3–7 leaflets|Composta da 3–7 foglioline|Grey-brown, slightly furrowed|Grigio-bruna, poco solcata|Hanging clusters of narrow paired winged seeds|Grappoli pendenti di semi alati stretti, a coppie|Ash seeds have a single wing|I semi del frassino hanno una sola ala
acer palmatum|Japanese maple|Acero giapponese|4-10|P|0|Small, with 5–9 deep pointed lobes, often red|Piccola, con 5–9 lobi profondi e appuntiti, spesso rossa|Smooth, greenish to grey-brown|Liscia, da verdastra a grigio-bruna|Tiny paired winged seeds|Piccolissimi semi alati a coppie|Garden forms vary a lot in colour and shape|Le varietà da giardino cambiano molto per colore e forma
fagus sylvatica|European beech|Faggio|25-40|N|0|Oval, wavy edge, silky hairs when young|Ovale, bordo ondulato, peli setosi da giovane|Smooth and silver-grey, even when old|Liscia e grigio argento, anche da vecchio|Three-sided nuts in a bristly husk|Faggiole a tre lati in un guscio setoloso|Hornbeam has toothed leaves and a fluted trunk|Il carpino bianco ha foglie dentate e tronco scanalato
castanea sativa|Sweet chestnut|Castagno|20-35|A|0|Long, 10–25 cm, with sharp teeth|Lunga, 10–25 cm, con denti appuntiti|Brown, long furrows that often spiral|Bruna, lunghi solchi spesso a spirale|Edible chestnuts in a very spiny husk|Castagne commestibili in un riccio molto spinoso|Horse chestnut has hand-shaped leaves and poisonous seeds|L'ippocastano ha foglie a mano e semi velenosi
quercus robur|Pedunculate oak|Farnia|20-40|N|0|Rounded lobes, very short stalk, small ears at the base|Lobi arrotondati, picciolo cortissimo, orecchiette alla base|Grey-brown, deeply furrowed|Grigio-bruna, con solchi profondi|Acorns on long stalks|Ghiande su lunghi peduncoli|Sessile oak has stalked leaves and acorns without a stalk|La rovere ha foglie con picciolo e ghiande senza peduncolo
quercus petraea|Sessile oak|Rovere|20-35|N|0|Rounded lobes, clear leaf stalk of 1–2 cm|Lobi arrotondati, picciolo evidente di 1–2 cm|Grey-brown, furrowed lengthwise|Grigio-bruna, solcata nel senso della lunghezza|Acorns with almost no stalk|Ghiande quasi senza peduncolo|Pedunculate oak has acorns on long stalks|La farnia ha ghiande su lunghi peduncoli
quercus pubescens|Downy oak|Roverella|8-20|N|0|Rounded lobes, downy below, dry leaves often stay on in winter|Lobi arrotondati, peluria sotto, foglie secche spesso presenti in inverno|Dark grey, rough, deeply cracked|Grigio scuro, ruvida, molto fessurata|Acorns with almost no stalk, in a downy cup|Ghiande quasi senza peduncolo, con cupola pelosa|Sessile oak has hairless twigs|La rovere ha rametti senza peli
quercus rubra|Northern red oak|Quercia rossa|20-30|P|0|Large, lobes ending in a bristle, red in autumn|Grande, lobi che finiscono in una setola, rossa in autunno|Smooth and grey, slightly cracked when old|Liscia e grigia, poco fessurata da vecchia|Round acorns in a flat cup|Ghiande tonde in una cupola piatta|The native oaks have rounded lobes without bristles|Le querce autoctone hanno lobi arrotondati senza setole
carpinus betulus|Hornbeam|Carpino bianco|15-25|N|0|Oval, double-toothed, strong parallel veins|Ovale, doppiamente dentata, nervature parallele marcate|Smooth and grey, the trunk looks muscular|Liscia e grigia, il tronco sembra muscoloso|Hanging clusters, each seed on a three-lobed wing|Grappoli pendenti, ogni seme su un'ala a tre lobi|Beech has leaves without teeth|Il faggio ha foglie senza denti
ostrya carpinifolia|Hop hornbeam|Carpino nero|10-20|S|0|Oval, finely double-toothed, 5–10 cm|Ovale, finemente e doppiamente dentata, 5–10 cm|Grey-brown and rough, in small scales|Grigio-bruna e ruvida, a piccole scaglie|Pale hanging clusters that look like hops|Grappoli pendenti chiari, simili al luppolo|Hornbeam has smooth bark|Il carpino bianco ha la corteccia liscia
betula pendula|Silver birch|Betulla bianca|15-25|N|0|Triangular to diamond-shaped, double-toothed, 3–7 cm|Da triangolare a romboidale, doppiamente dentata, 3–7 cm|White and peeling, black cracks at the base|Bianca, si sfoglia, con fessure nere alla base|Small hanging catkins that fall apart|Piccoli amenti pendenti che si sfaldano|Downy birch has hairy twigs|La betulla pubescente ha rametti pelosi
alnus glutinosa|Black alder|Ontano nero|15-25|N|0|Round with a notched tip, sticky when young|Tonda con la punta incavata, appiccicosa da giovane|Dark brown, cracked|Bruno scuro, fessurata|Small woody cones that stay on all winter|Piccoli coni legnosi che restano tutto l'inverno|Grey alder has pointed leaves, grey below|L'ontano bianco ha foglie appuntite, grigie sotto
alnus incana|Grey alder|Ontano bianco|10-20|N|0|Oval and pointed, grey and downy below|Ovale e appuntita, grigia e pelosa sotto|Smooth, light grey|Liscia, grigio chiaro|Small woody cones with hardly any stalk|Piccoli coni legnosi quasi senza peduncolo|Black alder has round leaves with a notched tip|L'ontano nero ha foglie tonde con la punta incavata
corylus avellana|Hazel|Nocciolo|3-7|N|0|Round, soft and hairy, with a short point|Tonda, morbida e pelosa, con una piccola punta|Brown and shiny, with pale pores|Bruna e lucida, con pori chiari|Hazelnuts in a leafy green cup|Nocciole in un involucro verde sfrangiato|Usually a shrub with many stems|Di solito è un arbusto con molti fusti
fraxinus excelsior|European ash|Frassino maggiore|25-40|N|0|Made of 9–13 toothed leaflets|Composta da 9–13 foglioline dentate|Grey and smooth, later a net of ridges|Grigia e liscia, poi con creste a rete|Hanging bunches of seeds with a single wing|Mazzi pendenti di semi con una sola ala|Its black buds give it away in winter|In inverno si riconosce dalle gemme nere
fraxinus ornus|Manna ash|Orniello|6-15|S|0|Made of 5–9 leaflets on short stalks|Composta da 5–9 foglioline con un corto picciolo|Smooth and grey|Liscia e grigia|Bunches of narrow seeds with a single wing|Mazzi di semi stretti con una sola ala|White scented flowers in spring; its buds are grey-brown, not black|Fiori bianchi profumati in primavera; gemme grigio-brune, non nere
tilia cordata|Small-leaved lime|Tiglio selvatico|15-30|N|0|Heart-shaped, 4–7 cm, tufts of rusty hairs below|A cuore, 4–7 cm, ciuffi di peli color ruggine sotto|Grey, finely furrowed|Grigia, a solchi fini|Small round nuts, almost smooth, hanging from a pale wing|Piccole noci tonde quasi lisce, appese a un'ala chiara|Large-leaved lime has bigger leaves with whitish hairs|Il tiglio nostrano ha foglie più grandi con peli biancastri
tilia platyphyllos|Large-leaved lime|Tiglio nostrano|20-35|N|0|Heart-shaped, 7–15 cm, soft and hairy below|A cuore, 7–15 cm, morbida e pelosa sotto|Dark grey, finely furrowed|Grigio scuro, a solchi fini|Small round nuts with strong ribs, hanging from a pale wing|Piccole noci tonde con costole marcate, appese a un'ala chiara|Small-leaved lime has smaller leaves with rusty hairs|Il tiglio selvatico ha foglie più piccole con peli color ruggine
ulmus glabra|Wych elm|Olmo montano|20-35|N|0|Rough, uneven at the base, widest near the tip|Ruvida, asimmetrica alla base, più larga verso la punta|Grey-brown, furrowed lengthwise|Grigio-bruna, solcata nel senso della lunghezza|Flat round wing with the seed in the middle|Ala piatta e tonda con il seme al centro|Field elm has smaller leaves|L'olmo campestre ha foglie più piccole
populus nigra|Black poplar|Pioppo nero|20-30|N|0|Triangular to diamond-shaped, with a long tip|Da triangolare a romboidale, con punta lunga|Dark grey, deeply furrowed|Grigio scuro, con solchi profondi|Capsules with white cottony seeds|Capsule con semi cotonosi bianchi|The tall narrow Lombardy poplar is a form of it|Il pioppo cipressino, alto e stretto, è una sua forma
populus tremula|Aspen|Pioppo tremulo|10-25|N|0|Round, on a flat stalk, trembles in the lightest wind|Tonda, con picciolo piatto, trema al minimo vento|Smooth, greenish grey, with diamond marks|Liscia, grigio-verdastra, con segni a rombo|Hanging catkins with cottony seeds|Amenti pendenti con semi cotonosi|White poplar has leaves that are white below|Il pioppo bianco ha foglie bianche sotto
populus alba|White poplar|Pioppo bianco|15-30||0|Lobed or toothed, thick white felt below|Lobata o dentata, con feltro bianco sotto|Whitish with dark diamond marks|Biancastra con segni scuri a rombo|Hanging catkins with cottony seeds|Amenti pendenti con semi cotonosi|Aspen leaves are green on both sides|Le foglie del pioppo tremulo sono verdi su entrambi i lati
salix alba|White willow|Salice bianco|10-25|N|0|Narrow and pointed, silvery and silky below|Stretta e appuntita, argentata e setosa sotto|Grey, with a net of deep furrows|Grigia, con una rete di solchi profondi|Catkins with cottony seeds|Amenti con semi cotonosi|Garden weeping willows are usually hybrids of it|I salici piangenti dei giardini sono di solito suoi ibridi
salix caprea|Goat willow|Salicone|3-10|N|0|Broad and oval, wrinkled, grey felt below|Larga e ovale, rugosa, con feltro grigio sotto|Grey, with diamond-shaped cracks|Grigia, con fessure a rombo|Soft silver catkins in early spring, then cottony seeds|Amenti argentati a inizio primavera, poi semi cotonosi|Most other willows have narrower leaves|Quasi tutti gli altri salici hanno foglie più strette
platanus hispanica|London plane|Platano comune|20-35|P|0|3–5 lobes; the stalk covers the bud|3–5 lobi; il picciolo copre la gemma|Flakes off in cream, green and grey patches|Si stacca a chiazze crema, verdi e grigie|Bristly balls, usually two per stalk|Palline ispide, di solito due per peduncolo|Maple leaves grow in opposite pairs, plane leaves one by one|Le foglie degli aceri sono a coppie opposte, quelle dei platani singole
platanus occidentalis|American sycamore|Platano americano|25-40|P|0|Very broad, with shallow lobes|Molto larga, con lobi poco profondi|Flakes off, leaving the upper trunk white|Si sfoglia e lascia bianca la parte alta del tronco|Bristly balls, usually one per stalk|Palline ispide, di solito una per peduncolo|Rare in Europe, where the similar London plane is common|Raro in Europa, dove è comune il simile platano comune
platanus orientalis|Oriental plane|Platano orientale|20-30|P|0|5–7 deep narrow lobes|5–7 lobi stretti e profondi|Flakes off in brown and pale patches|Si stacca a chiazze brune e chiare|Bristly balls, 3–6 per stalk|Palline ispide, 3–6 per peduncolo|London plane has shallower lobes and fewer balls|Il platano comune ha lobi meno profondi e meno palline
liriodendron tulipifera|Tulip tree|Albero dei tulipani|25-40|P|0|Four lobes, the tip looks cut off|Quattro lobi, la punta sembra tagliata|Grey-brown, with regular ridges|Grigio-bruna, a creste regolari|Upright cones of winged seeds|Coni eretti di semi alati|Yellow-green flowers like tulips in early summer|A inizio estate ha fiori giallo-verdi simili a tulipani
liquidambar styraciflua|Sweetgum|Storace americano|15-30|P|0|Star with 5–7 points, scented when crushed|A stella con 5–7 punte, profumata se strofinata|Grey-brown and furrowed, twigs often with corky wings|Grigio-bruna e solcata, rametti spesso con ali sugherose|Hanging spiky woody balls|Palline legnose e spinose, pendenti|Maple leaves grow in opposite pairs, these one by one|Le foglie degli aceri sono a coppie opposte, queste singole
aesculus hippocastanum|Horse chestnut|Ippocastano|15-30|P|1|Hand-shaped, with 5–7 leaflets|A mano, con 5–7 foglioline|Grey-brown, flaking in plates|Grigio-bruna, a placche che si staccano|Shiny brown seeds in a green husk with few spines|Semi bruni lucidi in un guscio verde con poche spine|The seeds look like chestnuts but are poisonous|I semi sembrano castagne ma sono velenosi
juglans regia|Walnut|Noce|15-25|A|0|Made of 5–9 leaflets with smooth edges, scented|Composta da 5–9 foglioline con bordo liscio, profumata|Smooth and silver-grey, cracked when old|Liscia e grigio argento, fessurata da vecchia|Walnuts in a green husk|Noci in un mallo verde|Ash has toothed leaflets and winged seeds|Il frassino ha foglioline dentate e semi alati
robinia pseudoacacia|Black locust|Robinia|15-25|I|1|Made of 9–19 oval leaflets, thorns at the base|Composta da 9–19 foglioline ovali, spine alla base|Thick, with deep criss-cross furrows|Spessa, con solchi profondi incrociati|Flat brown pods|Baccelli piatti e bruni|Bark, leaves and seeds are poisonous|Corteccia, foglie e semi sono velenosi
ailanthus altissima|Tree of heaven|Ailanto|15-25|I|1|Very long, 40–90 cm, many leaflets, smells unpleasant|Molto lunga, 40–90 cm, molte foglioline, odore sgradevole|Smooth and grey, with pale streaks|Liscia e grigia, con striature chiare|Large bunches of twisted winged seeds|Grandi mazzi di semi con ali ritorte|The sap can irritate the skin|La linfa può irritare la pelle
prunus avium|Wild cherry|Ciliegio selvatico|15-25|N|0|Oval and toothed, two red glands on the stalk|Ovale e dentata, due ghiandole rosse sul picciolo|Red-brown and shiny, with horizontal bands|Bruno-rossa e lucida, con bande orizzontali|Small dark red cherries|Piccole ciliegie rosso scuro|Bird cherry has flowers and fruits in long clusters|Il pado ha fiori e frutti in lunghi grappoli
prunus padus|Bird cherry|Pado|6-15|N|1|Oval, finely toothed, matt green|Ovale, finemente dentata, verde opaco|Dark grey and smooth, smells bitter|Grigio scuro e liscia, odore amaro|Small black cherries in long clusters|Piccole ciliegie nere in lunghi grappoli|Wild cherry has fruits in small bunches|Il ciliegio selvatico ha frutti in piccoli mazzi
sorbus aucuparia|Rowan|Sorbo degli uccellatori|5-15|N|1|Made of 9–17 toothed leaflets|Composta da 9–17 foglioline dentate|Smooth, shiny grey|Liscia, grigio lucido|Clusters of orange-red berries, not to be eaten raw|Grappoli di bacche rosso-arancio, da non mangiare crude|Ash has winged seeds instead of berries|Il frassino ha semi alati invece di bacche
sorbus aria|Whitebeam|Sorbo montano|5-15|N|0|Oval, thick white felt below|Ovale, con feltro bianco sotto|Smooth and grey|Liscia e grigia|Clusters of red berries|Grappoli di bacche rosse|From afar the crown looks silvery in the wind|Da lontano la chioma sembra argentata quando c'è vento
ilex aquifolium|Holly|Agrifoglio|3-10|N|1|Evergreen, thick and shiny, with spines|Sempreverde, spessa e lucida, con spine|Smooth and grey|Liscia e grigia|Red berries in winter, poisonous|Bacche rosse in inverno, velenose|High up on old plants the leaves can have no spines|In alto, sulle piante vecchie, le foglie possono essere senza spine
celtis australis|Nettle tree|Bagolaro|15-25|S|0|Rough, with a long point and an uneven base|Ruvida, con punta lunga e base asimmetrica|Smooth and grey, like an elephant's leg|Liscia e grigia, come la zampa di un elefante|Small dark berries on long stalks|Piccole bacche scure su lunghi peduncoli|Elms have winged fruits instead of berries|Gli olmi hanno frutti alati invece di bacche
trachycarpus fortunei|Windmill palm|Palma di Fortune|4-12|I|0|Large fans on long stalks|Grandi ventagli su lunghi piccioli|Trunk wrapped in brown fibres|Tronco avvolto da fibre brune|Bunches of small blue-black fruits|Grappoli di piccoli frutti nero-bluastri|Known as the Ticino palm, but it comes from Asia|Detta palma ticinese, ma viene dall'Asia
paulownia tomentosa|Empress tree|Paulonia|10-20|P|0|Very large, heart-shaped and downy|Molto grande, a cuore e vellutata|Grey-brown, slightly cracked|Grigio-bruna, poco fessurata|Woody capsules full of tiny winged seeds|Capsule legnose piene di minuscoli semi alati|Catalpa has long thin pods|La catalpa ha baccelli lunghi e sottili
magnolia grandiflora|Southern magnolia|Magnolia sempreverde|8-20|P|0|Evergreen, large, thick and shiny, often rusty below|Sempreverde, grande, spessa e lucida, spesso color ruggine sotto|Smooth and grey|Liscia e grigia|Cone-like fruits with red seeds|Frutti simili a pigne con semi rossi|Most other garden magnolias are bare in winter|Quasi tutte le altre magnolie da giardino sono spoglie in inverno
laburnum anagyroides|Golden chain|Maggiociondolo|4-7|S|2|Made of three leaflets|Composta da tre foglioline|Smooth and greenish|Liscia e verdastra|Flat, silky pods|Baccelli piatti e setosi|Every part is very poisonous, above all the seeds|Ogni parte è molto velenosa, soprattutto i semi
cercis siliquastrum|Judas tree|Albero di Giuda|5-10|P|0|Round to heart-shaped, with a smooth edge|Da tonda a forma di cuore, con bordo liscio|Dark, cracked with age|Scura, fessurata con l'età|Flat reddish-brown pods|Baccelli piatti bruno-rossastri|Pink flowers grow straight from the branches and trunk|I fiori rosa nascono direttamente dai rami e dal tronco
""")


if __name__ == "__main__":
    main()
