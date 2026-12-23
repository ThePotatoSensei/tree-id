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

    keys = [best]
    if result["verdict"] != "sure":
        # In doubt, show what each service would have said, then the runner-up.
        keys += [k for k in (top(p), top(f)) if k]
        ranked = sorted(shares, key=shares.get, reverse=True)
        keys += ranked[1:2]
        keys = sorted(dict.fromkeys(keys), key=lambda k: -shares[k])[:3]
    for key in keys:
        a = next((r for r in plantnet if r["key"] == key), None)
        b = next((r for r in florid if r["key"] == key), None)
        result["trees"].append({
            "name": pretty((a or b)["name"]),
            "common": a["common"][:3] if a else [],
            "photos": a["photos"] if a else {},
            "plantnet": p.get(key), "florid": f.get(key),
            "share": round(shares[key], 3)})
    listing = lambda t, rows: [
        {"name": pretty(next(r for r in rows if r["key"] == k)["name"]), "score": round(v, 4)}
        for k, v in sorted(t.items(), key=lambda kv: -kv[1])[:5]]
    result["plantnet_top"], result["florid_top"] = listing(p, plantnet), listing(f, florid)
    return result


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
    with ThreadPoolExecutor(6) as pool:
        photos = {slot: pool.submit(slot_photos, slot, name, categories) for slot in SLOTS}
        page, names = pool.submit(about, name, lang), pool.submit(common_names, name, lang)
        photos = {slot: job.result() for slot, job in photos.items()}
        page, names = page.result(), names.result()
    link = page.get("content_urls", {}).get("mobile", {}).get("page", "")
    if page.get("originalimage") and page.get("thumbnail"):
        photos["tree"].append({"small": page["thumbnail"]["source"], "large": page["thumbnail"]["source"],
                               "credit": "Wikipedia", "page": link})
    return {"photos": photos, "about": page.get("extract", ""), "about_link": link,
            "about_lang": page.get("lang", ""), "common": names}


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
let saved = {};
try { saved = JSON.parse(localStorage.getItem("treeid")) || {}; } catch {}
const prefs = Object.assign({ lang: (navigator.language || "").toLowerCase().startsWith("it") ? "it" : "en", theme: "auto", grows: "planted", scores: true }, saved);
document.documentElement.lang = prefs.lang;
document.documentElement.dataset.theme = prefs.theme;
</script>
<style>
:root { color-scheme:light dark; --bg:#e9eee9; --card:#fbfdfb; --ink:#14201a; --soft:#526158; --line:#cbd6cd; --main:#17573f; --onmain:#fff; --doubt:#7a4a00; --doubtbg:#fbecc9; --bad:#9c2f1b; --empty:#dfe6df; --pick:#fbfdfb; }
:root[data-theme=light] { color-scheme:light; }
:root[data-theme=dark] { color-scheme:dark; --bg:#111814; --card:#1a231e; --ink:#e7eee9; --soft:#a0b0a6; --line:#33413a; --main:#86cfa9; --onmain:#0c2218; --doubt:#f3cd84; --doubtbg:#3a2d12; --bad:#f2917b; --empty:#25302a; --pick:#4a5f53; }
@media (prefers-color-scheme:dark) { :root[data-theme=auto] { --bg:#111814; --card:#1a231e; --ink:#e7eee9; --soft:#a0b0a6; --line:#33413a; --main:#86cfa9; --onmain:#0c2218; --doubt:#f3cd84; --doubtbg:#3a2d12; --bad:#f2917b; --empty:#25302a; --pick:#4a5f53; } }
* { box-sizing:border-box; }
body { margin:0; background:var(--bg); color:var(--ink); font:17px/1.5 system-ui,-apple-system,sans-serif; -webkit-text-size-adjust:100%; }
main { max-width:640px; margin:0 auto; padding:calc(20px + env(safe-area-inset-top)) 16px calc(40px + env(safe-area-inset-bottom)); }
h1,h2,h3,p { margin:0; }
h1 { font-size:28px; line-height:1.2; }
.soft { color:var(--soft); font-size:15px; }
.latin { font-family:ui-serif,"New York",Georgia,serif; font-style:italic; }
a { color:var(--main); }
[hidden] { display:none !important; }
:focus-visible { outline:3px solid var(--main); outline-offset:2px; }

button,.button { display:inline-flex; align-items:center; justify-content:center; min-height:50px; padding:10px 18px; border:1.5px solid var(--main); border-radius:12px; background:transparent; color:var(--main); font:600 17px/1.2 system-ui,-apple-system,sans-serif; cursor:pointer; text-align:center; }
.button:focus-within { outline:3px solid var(--main); outline-offset:2px; }
.solid { background:var(--main); color:var(--onmain); }
button:disabled { opacity:.45; cursor:default; }
.pick { display:grid; grid-template-columns:1fr 1fr; gap:10px; margin-top:18px; }
.pick input { position:absolute; width:1px; height:1px; opacity:0; }
.wide { width:100%; margin-top:16px; }

#thumbs { display:grid; grid-template-columns:repeat(5,1fr); gap:8px; margin-top:14px; }
#thumbs button { position:relative; min-height:0; padding:0; border:0; aspect-ratio:1; border-radius:10px; overflow:hidden; }
#thumbs img { width:100%; height:100%; object-fit:cover; display:block; }
#thumbs span { position:absolute; right:4px; top:4px; width:22px; height:22px; border-radius:50%; background:rgba(0,0,0,.65); color:#fff; font:600 15px/22px system-ui; }

fieldset { border:0; padding:0; margin:18px 0 0; }
legend { padding:0; font-weight:600; margin-bottom:8px; }
.choice { display:grid; grid-template-columns:1fr 1fr; gap:4px; padding:4px; background:var(--empty); border-radius:12px; }
.choice label { position:relative; display:flex; align-items:center; justify-content:center; min-height:44px; padding:4px 8px; border-radius:9px; font-size:16px; text-align:center; cursor:pointer; }
.choice input { position:absolute; opacity:0; }
.choice label:has(:checked) { background:var(--pick); font-weight:600; box-shadow:0 1px 3px rgba(0,0,0,.18); }
.choice label:focus-within { outline:3px solid var(--main); }
#place { margin-top:10px; }
#coords { display:grid; grid-template-columns:1fr 1fr; gap:10px; margin-top:8px; }
#coords label { font-size:15px; }
#coords input { width:100%; min-height:46px; padding:8px 12px; font:inherit; color:inherit; background:var(--card); border:1px solid var(--line); border-radius:10px; }

#status { margin-top:14px; min-height:24px; }
.bad { color:var(--bad); }
#result { margin-top:26px; scroll-margin-top:16px; }
.verdict { padding:14px 16px; border-radius:14px; background:var(--card); border:1px solid var(--line); }
.verdict.doubt { background:var(--doubtbg); border-color:transparent; color:var(--doubt); }
.verdict h2 { font-size:20px; line-height:1.3; }
.verdict p { margin-top:4px; font-size:16px; }

.tree { margin-top:16px; background:var(--card); border:1px solid var(--line); border-radius:16px; overflow:hidden; }
.head { padding:16px 16px 12px; }
.head h3 { font-size:25px; line-height:1.2; overflow-wrap:anywhere; }
.head .latin { font-size:20px; line-height:1.3; }
.scores { display:grid; grid-template-columns:auto 1fr auto; gap:4px 12px; align-items:center; margin-top:12px; font-size:15px; }
.bar { height:8px; border-radius:4px; background:var(--empty); overflow:hidden; }
.bar i { display:block; height:100%; background:var(--main); }
.none { grid-column:2 / 4; color:var(--soft); }
.photos { display:grid; grid-template-columns:1fr 1fr; gap:2px; }
.photos button { position:relative; min-height:0; padding:0; border:0; border-radius:0; aspect-ratio:4/3; background:var(--empty); overflow:hidden; }
.photos button:disabled { opacity:1; }
.photos img { width:100%; height:100%; object-fit:cover; display:block; }
.photos span { position:absolute; left:8px; bottom:8px; padding:2px 9px; border-radius:7px; background:rgba(8,16,12,.72); color:#fff; font-size:14px; font-weight:600; }
.photos em { position:absolute; inset:0 0 34px; display:grid; place-items:center; font-style:normal; font-weight:400; font-size:15px; color:var(--soft); }
.about { padding:14px 16px 18px; }
.about h4 { margin:0 0 4px; font-size:17px; }
.about p { font-size:16px; }
.about .soft { margin-top:6px; }
details { margin-top:18px; }
summary { min-height:44px; display:flex; align-items:center; cursor:pointer; font-weight:600; }
summary::before { content:"+"; width:22px; font-size:20px; color:var(--main); }
details[open] summary::before { content:"–"; }
.lists { display:grid; grid-template-columns:1fr 1fr; gap:16px; font-size:15px; }
.lists ol { margin:4px 0 0; padding-left:20px; }
footer { margin-top:28px; }

.top { display:flex; align-items:flex-start; justify-content:space-between; gap:12px; }
.icon { flex:none; width:46px; min-height:46px; padding:0; border-color:var(--line); }
.icon svg { width:24px; height:24px; }
#settings { background:var(--bg); color:var(--ink); overflow:auto; }
#settings .in { max-width:640px; margin:0 auto; padding:calc(20px + env(safe-area-inset-top)) 16px calc(40px + env(safe-area-inset-bottom)); }
#settings h2 { font-size:28px; line-height:1.2; }
#sclose { min-height:46px; }
.choice.three { grid-template-columns:1fr 1fr 1fr; }
.switch { display:flex; align-items:center; justify-content:space-between; gap:16px; min-height:50px; margin-top:18px; cursor:pointer; }
.switch b { display:block; font-weight:600; }
.switch input { appearance:none; -webkit-appearance:none; flex:none; width:52px; height:32px; margin:0; border-radius:16px; background:#8b998f; position:relative; cursor:pointer; }
.switch input::after { content:""; position:absolute; left:3px; top:3px; width:26px; height:26px; border-radius:50%; background:#fff; box-shadow:0 1px 3px rgba(0,0,0,.35); transition:transform .15s; }
.switch input:checked { background:var(--main); }
.switch input:checked::after { transform:translateX(20px); }
.facts { margin:26px 0 0; padding-top:16px; border-top:1px solid var(--line); display:grid; grid-template-columns:1fr auto; gap:8px 16px; font-size:16px; }
.facts dt { color:var(--soft); }
.facts dd { margin:0; text-align:right; }

dialog { width:100vw; height:100dvh; max-width:none; max-height:none; margin:0; padding:0; border:0; }
#viewer { background:#0a0f0c; color:#fff; }
#viewer[open] { display:grid; grid-template-rows:auto 1fr auto; }
#viewer button { border:0; color:#fff; }
dialog .barline { display:flex; justify-content:space-between; align-items:center; padding:calc(6px + env(safe-area-inset-top)) 8px 6px 16px; font-weight:600; }
dialog img { width:100%; height:100%; min-height:0; object-fit:contain; }
dialog .foot { display:grid; grid-template-columns:auto 1fr auto; align-items:center; gap:4px; padding:6px 4px calc(10px + env(safe-area-inset-bottom)); }
dialog .foot a { color:#fff; font-size:14px; text-align:center; overflow-wrap:anywhere; }
@media (prefers-reduced-motion:no-preference) { .tree,.verdict { animation:in .3s ease-out; } @keyframes in { from { opacity:0; transform:translateY(8px); } } }
</style>
</head>
<body>
<main>
<div class="top">
  <h1 data-t="title"></h1>
  <button class="icon" id="sopen" data-label="settings"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" aria-hidden="true"><path d="M4 7h9M19 7h1M4 17h1M11 17h9"/><circle cx="16" cy="7" r="3"/><circle cx="8" cy="17" r="3"/></svg></button>
</div>
<p class="soft" style="margin-top:6px"><strong data-t="intro1"></strong> <span data-t="intro2"></span></p>

<div class="pick">
  <label class="button"><span data-t="take"></span><input id="camera" type="file" accept="image/*" capture="environment"></label>
  <label class="button"><span data-t="choose"></span><input id="library" type="file" accept="image/*" multiple></label>
</div>
<div id="thumbs"></div>

<fieldset>
  <legend data-t="grows"></legend>
  <div class="choice">
    <label><input type="radio" name="grows" value="planted" checked><span data-t="planted"></span></label>
    <label><input type="radio" name="grows" value="wild"><span data-t="wild"></span></label>
  </div>
</fieldset>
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

<div id="result" hidden></div>

<footer class="soft"><span data-t="credit"></span> <a href="https://florid.ch/">FlorID</a> (WSL, InfoFlora), <a href="https://my.plantnet.org/">Pl@ntNet API</a>. <span data-t="warning"></span></footer>
</main>

<dialog id="settings" aria-labelledby="stitle"><div class="in">
  <div class="top"><h2 id="stitle" data-t="settings"></h2><button id="sclose" data-t="done"></button></div>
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
  <label class="switch"><span><b data-t="scores"></b><span class="soft" data-t="scores2"></span></span><input type="checkbox" id="pscores" role="switch"></label>
  <dl class="facts"><dt data-t="left"></dt><dd id="left"></dd><dt data-t="version"></dt><dd>__VERSION__</dd></dl>
  <p class="soft" style="margin-top:16px" data-t="device"></p>
</div></dialog>

<dialog id="viewer">
  <div class="barline"><span id="vtitle"></span><button id="vclose" data-t="close"></button></div>
  <img id="vimg" alt="">
  <div class="foot"><button id="vprev" data-label="prev">‹</button><a id="vcredit" target="_blank" rel="noopener"></a><button id="vnext" data-label="next">›</button></div>
</dialog>

<script>
const MAX_BASE64 = 1390124;        // largest photo the services accept
const SLOTS = ["tree", "bark", "leaf", "fruit"];
const TEXT = {
en: {
  title: "Which tree is this?", intro1: "Start with one leaf, close up, filling the picture.",
  intro2: "Then add a fruit, the trunk or the whole tree if you can, up to 5 photos. In winter, use a fallen leaf from under the tree.",
  take: "Take photo", choose: "Choose photos", grows: "How does it grow?", planted: "Planted or not sure", wild: "Wild, in Switzerland",
  locate: "Use my position", lat: "Latitude", lon: "Longitude", go: "Identify tree",
  credit: "Identified with the help of", warning: "Your photos are sent to both. Never eat anything based on this result.",
  settings: "Settings", done: "Done", language: "Language", look: "Appearance", auto: "Automatic", light: "Light", dark: "Dark",
  usual: "Usual choice for “How does it grow?”", scores: "Show scores", scores2: "The percentages from Pl@ntNet and FlorID",
  left: "Identifications left today", unknown: "Shown after a photo", version: "Version", device: "These choices apply to this device only.",
  close: "Close", prev: "Previous photo", next: "Next photo", remove: n => "Remove photo " + n,
  preparing: "Preparing photos…", asking: "Asking Pl@ntNet and FlorID…", five: "Only 5 photos fit, so the rest were left out.",
  small: "One photo is quite small, so the result may be poor. A larger one works better.",
  cantopen: "One photo can't be opened here. Save it as JPEG and try again.", cantshrink: "One photo could not be made small enough.",
  placeme: "Using your position.", placephoto: "Using the place saved in your photo.",
  placenone: "Where the tree grows helps FlorID. Your photos have no place saved.",
  placetype: "Where the tree grows helps FlorID. Your photos have no place saved, so type it here or leave it empty.",
  noposition: "Your position isn't available. You can go on without it.", badplace: "Check the latitude and longitude, or leave both empty.",
  offline: "No connection to the app. Check your internet, then try again.",
  tree: "Whole tree", bark: "Trunk", leaf: "Leaves", fruit: "Fruits", nopicture: "No picture found", loading: "Loading…",
  none: "No tree found", noneboth: "Neither service gave an answer.", nonetip: "Try a sharper photo with the leaf or trunk filling the picture.",
  weak: many => "I can't tell from " + (many ? "these photos" : "this photo"),
  weakleaf: "Try a sharper photo of one flat leaf in good light, or add a fruit or the trunk.",
  weakfar: "The leaves are too small to recognise. Take a close-up of one leaf, filling the picture.",
  surealone: "Good match, from one service", surealone2: "Only one service answered, so nothing confirms it.",
  surepn: "Good match", surepn2: "This rests on Pl@ntNet alone: FlorID doesn't know this species.", sure: "Both services agree",
  genus1: "Probably a ", genus2: ", exact species uncertain", genus3: "Both services point to this genus.",
  unsure: "Not sure yet", unsurealone: "Only one service answered, and it isn't confident.", unsureboth: "The services don't clearly agree.",
  tipcompare: "Compare the pictures below with your tree.", tipleaf: "A close-up of a leaf would help most. Add one and try again.",
  tipfruit: "If it has fruits or flowers, add a close-up and try again.", tipangle: "Compare the pictures below, or add a photo from another angle.",
  addphoto: "Add a close-up photo", guesses: "Show the best guesses anyway", each: "What each service said", noanswer: "No answer",
  notknown: "doesn't know this species", notsuggested: "didn't suggest it", under: "under 1%",
  also: "Also called ", about: "About this tree", nodescription: "No description found yet.", from: "From ", inenglish: " (in English)",
  aboutfailed: "The description couldn't be loaded.", photo: "Photo: ", of: " of ",
  errors: { certificate: "its certificate couldn't be checked", unreachable: "it couldn't be reached", unreadable: "it sent an unreadable answer",
    key: "it refused the key", limit: "too many requests, try again later", "no key": "there is no key in settings.json yet",
    "no plant": "it didn't recognise a plant in the photo", large: "The photos are too large together.",
    busy: "The app is busy. Try again in a minute.", request: "Something in the photos or answers couldn't be read." },
  httperror: n => "it answered with error " + n,
},
it: {
  title: "Che albero è?", intro1: "Inizia con una foglia da vicino, che riempia la foto.",
  intro2: "Poi aggiungi, se puoi, un frutto, il tronco o l'albero intero, fino a 5 foto. In inverno usa una foglia caduta sotto l'albero.",
  take: "Scatta foto", choose: "Scegli foto", grows: "Come cresce?", planted: "Piantato o non so", wild: "Selvatico, in Svizzera",
  locate: "Usa la mia posizione", lat: "Latitudine", lon: "Longitudine", go: "Riconosci l'albero",
  credit: "Riconoscimento con l'aiuto di", warning: "Le foto vengono inviate a entrambi. Non mangiare mai nulla in base a questo risultato.",
  settings: "Impostazioni", done: "Fatto", language: "Lingua", look: "Aspetto", auto: "Automatico", light: "Chiaro", dark: "Scuro",
  usual: "Scelta abituale per «Come cresce?»", scores: "Mostra i punteggi", scores2: "Le percentuali di Pl@ntNet e FlorID",
  left: "Riconoscimenti rimasti oggi", unknown: "Visibile dopo una foto", version: "Versione", device: "Queste scelte valgono solo per questo dispositivo.",
  close: "Chiudi", prev: "Foto precedente", next: "Foto successiva", remove: n => "Togli la foto " + n,
  preparing: "Preparo le foto…", asking: "Chiedo a Pl@ntNet e FlorID…", five: "Ci stanno solo 5 foto, le altre sono state escluse.",
  small: "Una foto è piuttosto piccola e il risultato può essere scarso. Meglio una più grande.",
  cantopen: "Una foto non si apre qui. Salvala in JPEG e riprova.", cantshrink: "Non è stato possibile ridurre abbastanza una foto.",
  placeme: "Uso la tua posizione.", placephoto: "Uso il luogo salvato nella foto.",
  placenone: "Sapere dove cresce l'albero aiuta FlorID. Le tue foto non contengono il luogo.",
  placetype: "Sapere dove cresce l'albero aiuta FlorID. Le tue foto non contengono il luogo: scrivilo qui o lascia vuoto.",
  noposition: "La posizione non è disponibile. Puoi continuare senza.", badplace: "Controlla latitudine e longitudine, oppure lasciale vuote.",
  offline: "Nessuna connessione con l'app. Controlla internet e riprova.",
  tree: "Albero intero", bark: "Tronco", leaf: "Foglie", fruit: "Frutti", nopicture: "Nessuna foto trovata", loading: "Carico…",
  none: "Nessun albero riconosciuto", noneboth: "Nessuno dei due servizi ha risposto.",
  nonetip: "Prova con una foto più nitida, in cui la foglia o il tronco riempia l'immagine.",
  weak: many => many ? "Da queste foto non riesco a capirlo" : "Da questa foto non riesco a capirlo",
  weakleaf: "Prova con una foto più nitida di una sola foglia ben distesa e con buona luce, oppure aggiungi un frutto o il tronco.",
  weakfar: "Le foglie sono troppo piccole per riconoscerle. Fotografa una foglia da vicino, che riempia l'immagine.",
  surealone: "Buona corrispondenza, da un solo servizio", surealone2: "Ha risposto un solo servizio, quindi manca una conferma.",
  surepn: "Buona corrispondenza", surepn2: "Si basa solo su Pl@ntNet: FlorID non conosce questa specie.", sure: "I due servizi sono d'accordo",
  genus1: "Probabilmente un ", genus2: ", specie esatta incerta", genus3: "Entrambi i servizi indicano questo genere.",
  unsure: "Non c'è ancora certezza", unsurealone: "Ha risposto un solo servizio, e senza molta sicurezza.", unsureboth: "I servizi non sono chiaramente d'accordo.",
  tipcompare: "Confronta le immagini qui sotto con il tuo albero.", tipleaf: "Aiuterebbe soprattutto una foglia da vicino. Aggiungila e riprova.",
  tipfruit: "Se ha frutti o fiori, aggiungi una foto da vicino e riprova.", tipangle: "Confronta le immagini qui sotto o aggiungi una foto da un altro angolo.",
  addphoto: "Aggiungi una foto da vicino", guesses: "Mostra comunque le ipotesi migliori", each: "Cosa ha detto ogni servizio", noanswer: "Nessuna risposta",
  notknown: "non conosce questa specie", notsuggested: "non l'ha proposta", under: "meno dell'1%",
  also: "Detto anche ", about: "Informazioni", nodescription: "Ancora nessuna descrizione.", from: "Da ", inenglish: " (in inglese)",
  aboutfailed: "Non è stato possibile caricare la descrizione.", photo: "Foto: ", of: " di ",
  errors: { certificate: "non è stato possibile verificare il suo certificato", unreachable: "non è raggiungibile", unreadable: "ha dato una risposta illeggibile",
    key: "ha rifiutato la chiave", limit: "troppe richieste, riprova più tardi", "no key": "manca la chiave in settings.json",
    "no plant": "non ha riconosciuto una pianta nella foto", large: "Le foto insieme sono troppo grandi.",
    busy: "L'app è occupata. Riprova tra un minuto.", request: "Qualcosa nelle foto o nelle risposte non si è potuto leggere." },
  httperror: n => "ha risposto con l'errore " + n,
} };
let T = TEXT[prefs.lang] || TEXT.en;
const explain = code => T.errors[code] || (/^http \d+$/.test(code) ? T.httperror(code.slice(5)) : T.errors.request);
const $ = id => document.getElementById(id);
let photos = [], position = null, busy = false, last = null, left = null;

const el = (tag, text, cls) => {
  const node = document.createElement(tag);
  if (text != null) node.textContent = text;
  if (cls) node.className = cls;
  return node;
};
const say = (text, bad) => { $("status").textContent = text; $("status").className = bad ? "bad" : "soft"; };
const percent = x => x >= .995 ? "99%" : x >= .01 ? Math.round(x * 100) + "%" : T.under;
const upper = s => s.charAt(0).toUpperCase() + s.slice(1);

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
  const canLocate = window.isSecureContext && navigator.geolocation;
  const known = position || photoPlace();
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

// ---- Result ----
$("go").onclick = async () => {
  let where;
  try { where = place(); } catch (err) { return say(err.message, true); }
  busy = true; refresh();
  $("result").hidden = true;
  say(T.asking);
  try {
    const reply = await fetch("/identify", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ images: photos.map(p => p.base64), lang: prefs.lang, ...where }) });
    if (reply.status === 401) return location.reload();        // the access code was changed
    const answer = await reply.json();
    if (!reply.ok) throw new Error(explain(answer.error));
    say("");
    last = answer; left = answer.left;
    show(answer, true);
  } catch (err) {
    say(err instanceof TypeError ? T.offline : err.message, true);
  }
  busy = false; refresh();
};

const nameOf = tree => tree.common.length ? upper(tree.common[0]) : tree.name;

function advice(r) {
  const has = o => r.organs.includes(o);
  if (photos.length >= 5) return T.tipcompare;
  if (!has("leaf")) return T.tipleaf;
  if (!has("fruit")) return T.tipfruit;
  return T.tipangle;
}

function verdict(r) {
  const box = el("div", null, "verdict" + (r.verdict === "sure" ? "" : " doubt"));
  const title = el("h2"), text = el("p");
  const alone = r.plantnet_error || r.florid_error, best = r.trees[0];
  if (r.verdict === "none") {
    title.textContent = T.none;
    text.textContent = r.plantnet_error && r.florid_error ? T.noneboth : T.nonetip;
  } else if (r.verdict === "weak") {
    const leaf = r.organs.includes("leaf");
    title.textContent = T.weak(photos.length > 1);
    text.textContent = leaf ? T.weakleaf : T.weakfar;
  } else if (r.verdict === "sure") {
    title.textContent = alone ? T.surealone : best.florid == null ? T.surepn : T.sure;
    text.textContent = alone ? T.surealone2 : best.florid == null ? T.surepn2 : "";
  } else if (r.verdict === "genus") {
    title.append(T.genus1, el("span", r.genus, "latin"), T.genus2);
    text.textContent = T.genus3 + " " + advice(r);
  } else {
    title.textContent = T.unsure;
    text.textContent = (alone ? T.unsurealone : T.unsureboth) + " " + advice(r);
  }
  box.append(title);
  if (text.textContent) box.append(text);
  for (const [service, error] of [["Pl@ntNet", r.plantnet_error], ["FlorID", r.florid_error]])
    if (error) box.append(el("p", service + ": " + explain(error) + "."));
  if (r.verdict !== "sure" && photos.length < 5) {
    const again = el("button", T.addphoto);
    again.type = "button"; again.className = "wide solid";
    again.onclick = () => $("camera").click();
    box.append(again);
  }
  return box;
}

function scoreRows(tree, r) {
  const grid = el("div", null, "scores");
  for (const [service, score, error] of [["Pl@ntNet", tree.plantnet, r.plantnet_error], ["FlorID", tree.florid, r.florid_error]]) {
    grid.append(el("span", service));
    if (score == null) { grid.append(el("span", error ? T.noanswer : service === "FlorID" ? T.notknown : T.notsuggested, "none")); continue; }
    const bar = el("span", null, "bar"), fill = el("i");
    fill.style.width = Math.max(1, score * 100) + "%";
    bar.append(fill);
    grid.append(bar, el("span", percent(score)));
  }
  return grid;
}

function card(tree, r) {
  const box = el("article", null, "tree"), head = el("div", null, "head");
  const title = el("h3", nameOf(tree)), latin = el("p", tree.name, "latin");
  if (!tree.common.length) title.className = "latin";
  latin.hidden = !tree.common.length;
  const others = el("p", tree.common.length > 1 ? T.also + tree.common.slice(1).join(", ") : "", "soft");
  head.append(title, latin, others);
  if (prefs.scores) head.append(scoreRows(tree, r));
  const grid = el("div", null, "photos"), info = el("div", null, "about");
  info.append(el("h4", T.about), el("p", T.loading, "soft"));
  box.append(head, grid, info);

  const fill = (extra, done) => grid.replaceChildren(...SLOTS.map(slot => {
    const label = T[slot];
    const own = tree.photos[slot] || [], more = (extra && extra[slot]) || [];
    const all = slot === "tree" ? own.concat(more) : more.concat(own);
    const b = el("button");
    b.type = "button";
    const empty = () => { b.disabled = true; b.replaceChildren(el("em", done ? T.nopicture : T.loading), el("span", label)); };
    if (!all.length) empty();
    else {
      const img = el("img");
      let at = 0;
      img.alt = label + T.of + nameOf(tree); img.loading = "lazy"; img.referrerPolicy = "no-referrer";
      img.onerror = () => { all.splice(at, 1); if (all.length) img.src = all[at].small; else empty(); };
      img.src = all[0].small;
      b.append(img, el("span", label));
      b.onclick = () => view(label + ": " + nameOf(tree), all);
    }
    return b;
  }));
  fill(null, false);

  fetch("/species?lang=" + prefs.lang + "&name=" + encodeURIComponent(tree.name)).then(x => x.ok ? x.json() : Promise.reject()).then(data => {
    if (!tree.common.length && data.common.length) {
      tree.common = data.common;
      title.textContent = nameOf(tree); title.className = ""; latin.hidden = false;
      others.textContent = tree.common.length > 1 ? T.also + tree.common.slice(1).join(", ") : "";
    }
    fill(data.photos, true);
    const parts = [el("h4", T.about), el("p", data.about || T.nodescription)];
    if (data.about_link) {
      const source = el("p", T.from, "soft"), link = el("a", "Wikipedia");
      link.href = data.about_link; link.target = "_blank"; link.rel = "noopener";
      source.append(link, (data.about_lang && data.about_lang !== prefs.lang ? T.inenglish : "") + ", CC BY-SA 4.0");
      parts.push(source);
    }
    info.replaceChildren(...parts);
  }).catch(() => { fill(null, true); info.replaceChildren(el("p", T.aboutfailed, "soft")); });
  return box;
}

function show(r, scroll) {
  const box = $("result");
  const cards = () => r.trees.map(t => card(t, r));
  if (r.verdict === "weak") {
    // Too little to go on: keep the guesses, but out of the way.
    const guesses = el("details");
    guesses.append(el("summary", T.guesses));
    guesses.addEventListener("toggle", () => { if (guesses.open && guesses.children.length === 1) guesses.append(...cards()); });
    box.replaceChildren(verdict(r), guesses);
  } else box.replaceChildren(verdict(r), ...cards());
  if (r.trees.length && prefs.scores) {
    const more = el("details"), lists = el("div", null, "lists");
    more.append(el("summary", T.each), lists);
    for (const [service, rows] of [["Pl@ntNet", r.plantnet_top], ["FlorID", r.florid_top]]) {
      const side = el("div"), list = el("ol");
      side.append(el("strong", service));
      rows.forEach(x => { const li = el("li"); li.append(el("span", x.name, "latin"), " " + percent(x.score)); list.append(li); });
      side.append(rows.length ? list : el("p", T.noanswer, "soft"));
      lists.append(side);
    }
    box.append(more);
  }
  box.hidden = false;
  if (scroll) box.scrollIntoView({ behavior: matchMedia("(prefers-reduced-motion:reduce)").matches ? "auto" : "smooth" });
}

// ---- Large photo ----
let gallery = [], index = 0;
function view(title, all) { gallery = all; index = 0; $("vtitle").textContent = title; turn(0); $("viewer").showModal(); }
function turn(step) {
  index = (index + step + gallery.length) % gallery.length;
  const p = gallery[index];
  $("vimg").onerror = () => { $("vimg").onerror = null; $("vimg").src = p.small; };
  $("vimg").src = p.large; $("vimg").alt = $("vtitle").textContent;
  $("vcredit").textContent = T.photo + p.credit;
  if (/^https:/.test(p.page)) $("vcredit").href = p.page; else $("vcredit").removeAttribute("href");
  $("vprev").style.visibility = $("vnext").style.visibility = gallery.length > 1 ? "" : "hidden";
}
$("vprev").onclick = () => turn(-1);
$("vnext").onclick = () => turn(1);
$("vclose").onclick = () => $("viewer").close();
$("viewer").onclose = () => $("vimg").removeAttribute("src");

// ---- Settings ----
function translate() {
  T = TEXT[prefs.lang] || TEXT.en;
  document.documentElement.lang = prefs.lang;
  document.querySelectorAll("[data-t]").forEach(n => n.textContent = T[n.dataset.t]);
  document.querySelectorAll("[data-label]").forEach(n => n.setAttribute("aria-label", T[n.dataset.label]));
  $("left").textContent = left == null ? T.unknown : left;
  refresh();
}
function keep(change) {
  Object.assign(prefs, change);
  try { localStorage.setItem("treeid", JSON.stringify(prefs)); } catch {}
}
const radios = (name, value, change) => document.getElementsByName(name).forEach(r => {
  r.checked = r.value === value;
  if (change) r.onchange = () => change(r.value);
});
radios("lang", prefs.lang, lang => {
  keep({ lang }); translate(); say("");
  // Names in the new language come with the pictures, without a new identification.
  if (last) { last.trees.forEach(t => t.common = []); show(last); }
});
radios("theme", prefs.theme, theme => { keep({ theme }); document.documentElement.dataset.theme = theme; });
radios("usual", prefs.grows, grows => { keep({ grows }); radios("grows", grows); refreshPlace(); });
$("pscores").checked = prefs.scores;
$("pscores").onchange = e => { keep({ scores: e.target.checked }); if (last) show(last); };
$("sopen").onclick = () => { $("left").textContent = left == null ? T.unknown : left; $("settings").showModal(); };
$("sclose").onclick = () => $("settings").close();
radios("grows", prefs.grows);
translate();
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


if __name__ == "__main__":
    main()
