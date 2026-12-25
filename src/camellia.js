// ---- Camellias ----
// About 800 varieties come with the app, all the others from the register that the server keeps.
const CAM = new Map();
let camLoad = null, flower = null, flowerFrom = "guide", camWords = "";      // flowerFrom: the page it was opened from
// Well-known varieties, all with pictures that were looked at: the quiz starts with these.
const FAMOUS = new Set("118 584 822 1697 1559 1459 1762 1781 1292 3310 3355 3469 3543 3749 4063 4192 4271 4565 4639 4636 5105 5324 5603 6496 6702 7425 7354 8146 8585 9105 9168 9272 10206 10554 10685 11713 12146 12178 12179 13867 13977 13981 13982 14442 15224 16191 16528 4284 17137 18057 18079 18488 18832 19078 19199 19588 19739 20342 20664 21490".split(" "));
// Pictures that clearly show one flower form, chosen by looking at each: the only ones for that question of the quiz.
const FORM_OF = new Map("1:130353564 145975975 145975981 145975988 181798914 41943994 57513334 60433233 45263171 146266415 71326940 2247874 146032664 146032699 131566869 53508927 68518854 58008775 58030937 3278853 131566928 3278828 181801033 25153328 61002443 61002440 41945469 41947200 91929924 10860160 53810564 895961|s:60986233 46831676 160102969 160102971 2247857 61216671 59814286 820081 61094216 62066234 62271902 61777366 91935273 61568845 61778688 46863390 61569148 73231382 1436486 45182908 61189850 19025275 25799311 60996805 2247890 58566329|a:41947112 1875076 41946269 41946216 41945857 41946747 41944581 41946368 816867 160102975 160102977 32128380 160102979|p:18506233 517522 91907664 41946135 62097462 62271774 62317283 57533488 1863089 91923371 6263464|r:53810577 156860761 19025288 104028237 91929905|f:21400214 45024771 48433834 51656576 41946961 41946953 56905105 160102978 189182137 3804460 45024648 710687 26891138 20835952 20806066 37003992 105882954 20826643 156807610 55921556 18506313".split("|").flatMap(x => x.slice(2).split(" ").map(id => [id, x[0]])));
const NO_FLOWER = new Set("22954066 58016724 100020515 100020512 58017113".split(" "));      // pictures of leaves, buds or the whole shrub
const camFilter = { color: "", form: "", more: "" };
function loadCamellias() {
  return camLoad ||= fetch("/camellias").then(r => r.ok ? r.json() : Promise.reject()).then(list => {
    for (const c of list) CAM.set(c.id, c);
  }).catch(() => { camLoad = null; });
}
// Right after a restart the server is still looking up where the register's photographs are.
// The list then fills up by itself, about ten a minute.
setInterval(async () => {
  if (!["camellias", "playlist", "quiz"].includes(shown) || document.hidden || ![...CAM.values()].some(c => c.soon)) return;
  try {
    const reply = await fetch("/camellias");
    if (!reply.ok) return;
    for (const c of await reply.json()) {
      const old = CAM.get(c.id);
      if (!old) continue;
      old.soon = c.soon;
      if (c.photos.length && !old.photos.length) old.photos = c.photos;
    }
    for (const b of document.querySelectorAll("#camgrid .find, #view-playlist .find")) if (b.camellia && b.camellia.photos.length && b.querySelector(".drawn")) b.querySelector("img").replaceWith(camPicture(b.camellia));
    if (shown === "quiz") drawQuiz();
  } catch {}
}, 60000);
// Looks up the photographs of one variety, and the large version of the one that is shown.
async function askPhotos(c, large) {
  try {
    const reply = await fetch("/flowers?id=" + encodeURIComponent(c.id) + (large == null ? "" : "&large=" + large));
    if (!reply.ok) return;
    const { photos, known } = await reply.json();
    if (known) c.soon = 0;
    photos.forEach((p, n) => { if (c.photos[n]) Object.assign(c.photos[n], p); else c.photos.push(p); });
  } catch {}
}

// Reads colour, form, size and season out of the register's English descriptions.
const COLORS = "black:d|dark red:d|deep red:d|blood red:d|blackish red:d|maroon:d|very dark red:d|dark crimson:d|rose red:r|rosy red:r|pinkish red:r|pink red:r|purplish red:v|purple red:v|reddish purple:v|rose pink:p|rosy pink:p|reddish pink:p|lavender pink:p|purplish pink:v|orchid pink:p|orchid:v|salmon:p|coral:p|peach:p|apricot:p|flesh:l|blush pink:l|blush:l|pale pink:l|light pink:l|soft pink:l|shell pink:l|delicate pink:l|pinkish white:l|white tinged pink:l|creamy white:w|cream white:w|pure white:w|ivory:w|yellowish white:y|yellow:y|primrose:y|cream:w|white:w|scarlet:r|crimson:r|carmine:r|cherry pink:p|cherry red:r|cherry:r|cerise:r|vermilion:r|turkey red:r|orange red:r|red:r|magenta:v|lavender:v|violet:v|mauve:v|lilac:v|purple:v|pink:p|rose:p|rosy:p".split("|").map(x => x.split(":"));
const COLOR_WORDS = new RegExp("\\b(" + COLORS.map(c => c[0].replace(/ /g, "[\\s-]+")).join("|") + ")\\b", "gi"), COLOR_OF = new Map(COLORS);
const FORMS = [["FORMAL|imbricat", "f"], ["ROSEFORM", "r"], ["incomplete[\\s-]+double|semi[\\s-]*double", "s"], ["paeony|peony|paeoni\\w*|informal double|elegans form", "p"], ["anemon\\w*", "a"], ["single", "1"], ["tubular|trumpet|wabisuke", "1"], ["double", "d"]];
function readFacts(text, name) {
  let t = " " + text.replace(/[\u2018\u2019\u00b4`]/g, "'").replace(/\s+/g, " ");
  t = t.replace(/^[^:]{0,220}?(?:p\.\s?\d+|\d{4}|pl\.\s?\d+)[^:]{0,80}:\s/i, " ");        // the source at the start
  t = t.replace(/(^|[^A-Za-z])'[A-Z][^']*(?:'s [^']*)?'/g, "$1 X ").replace(/colou?r (?:plate|photo)[^.]*\.?/gi, " ").replace(/R\.?H\.?S\.?[^.;,)]*[\d.]+[A-D]?/g, " ")
    .replace(/\b(?:seedling|cross|sport|mutation|mutant|hybrid|derived|raised)\s+(?:of|from|between)\s+[^,.;:]*/gi, " # ")
    .replace(/(?:\b[A-Z][\w'-]+\s+)+[A-Z][\w'-]+/g, " X ").replace(/rose[\s-]+(?:form|double|shaped)/gi, "ROSEFORM").replace(/form(?:al)?[\s-]+double/gi, "FORMAL");
  const parts = t.replace(/([.;])\s+/g, "$1\n").split("\n").filter(s => !/\b(synonym|orthographic|sports?:|there is also|see also|also a variegated|different reading|erroneous)/i.test(s));
  const body = parts.map(s => s.replace(/(?:\b(?!with\b|and\b|has\b|have\b)[\w-]+\s+){0,3}\b(?:stamens?|filaments?|anthers?|leaves|leaf|foliage|growth|buds?|style|pistil|stem|petaloids?|calyx|sepals?|veins?|veining|bark|bush|berr\w+)\b(?:\s+(?:is|are|with|of|have|has|and)\s+(?:[\w-]+[\s,]*){0,4})?/gi, " # ")).join(" ");
  const colors = [];
  for (const m of body.matchAll(COLOR_WORDS)) {
    let c = COLOR_OF.get(m[1].toLowerCase().replace(/[\s-]+/g, " "));
    const before = body.slice(Math.max(0, m.index - 24), m.index);
    if (c === "p" && /\b(pale|light|soft|delicate|faint\w*|blush)[\s,-]+(\w+[\s-]+)?$/i.test(before)) c = "l";
    if (c === "r" && /\b(dark|deep|black\w*)[\s,-]+(\w+[\s-]+)?$/i.test(before)) c = "d";
    if (colors[colors.length - 1] !== c) colors.push(c);
    if (colors.length > 3) break;
  }
  const pattern = /\b(strip|streak|fleck|speckl|dash|lined|pencil)/i.test(body) ? "s"
    : /\b(border|margin|edge|picotee|rim|fring)\w*\s+(?:\w+\s+){0,2}(?:in |of |with )?(?:white|pink|red|rose|deep|pale|dark|crimson)|(?:white|pink|red|rose)\s+(?:border|margin|edge|picotee|rim)/i.test(body) ? "e"
    : /\b(blotch|splash|marbl|spott|moir|mottl)|variegated (?:with |by )?(?:white|red|pink|rose)|(?:white|red|pink|rose) variegat/i.test(body) || /variegat/i.test(name) ? "b" : "";
  let form = "", at = 1e9;
  for (const [words, code] of FORMS) { const m = body.match(new RegExp("\\b(?:" + words + ")", "i")); if (m && m.index < at) { at = m.index; form = code; } }
  let size = "";
  const cm = t.match(/(\d+(?:[.,]\d+)?)(?:\s*(?:cm)?\s*(?:-|\u2013|to|~)\s*(\d+(?:[.,]\d+)?))?\s*cm\.?\s*(?:in\s+)?(?:diameter|across|dia\b|diam|wide|in width|x\s*\d+(?:[.,]\d+)?\s*cm\.?\s*(?:deep|in depth|high))/i);
  if (cm && !/leaf|leaves/i.test(t.slice(Math.max(0, cm.index - 45), cm.index))) {
    const v = x => parseFloat(x.replace(",", ".")), d = cm[2] ? (v(cm[1]) + v(cm[2])) / 2 : v(cm[1]);
    size = d < 6 ? "m" : d < 7.5 ? "s" : d < 10 ? "M" : d < 12.5 ? "L" : d < 25 ? "V" : "";
  }
  if (!size) {
    const m = body.match(/\b(very large|large|medium|small|miniature)\b(?:\s*(?:to|-)\s*(?:very )?\w+)?[\s,-]*(?:sized?|flower\w*|bloom\w*|FORMAL|ROSEFORM|semi|single|double|peony|anemone|(?:\w+[\s,]+){0,3}(?:pink|red|white|rose|crimson|scarlet|flower|bloom)\w*)/i);
    if (m) size = { "very large": "V", large: "L", medium: "M", small: "s", miniature: "m" }[m[1].toLowerCase()];
  }
  const season = parts.filter(s => /bloom|flower|season/i.test(s)).join(" ").match(/\b(very early|early|mid[\s-]*season|late|very late)\b(?:\s*(?:to|-|and)\s*(?:the\s+)?(very late|late|mid[\s-]*season|early))?/i);
  const when = x => !x ? "" : /early/i.test(x) ? "e" : /late/i.test(x) ? "l" : "m";
  const scent = /\b(fragran|scent|perfum)/i.test(body) && !/(?:no|not|without|lacks?|slight\w*|faint\w*)\s+(?:\w+\s+)?(?:fragran|scent|perfum)|unscented/i.test(body);
  return { color: colors[0], second: pattern && colors[1], pattern, form, size, season: season && [...new Set(when(season[1]) + when(season[2]))].join(""), scent: scent ? "y" : "" };
}
// A line of the register becomes a variety like those that come with the app.
const fromRegister = r => CAM.get(r.id) || { ...readFacts(r.text || "", r.name), ...r, from: (r.from || "").replace(/^C\. /, "").replace(/ C\. /g, " "), photos: r.photos || [], text: r.text || "", wide: 1 };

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

const colorText = c => !c.color ? "" : T.camcolors[c.color] + (c.pattern ? T.campatterns[c.pattern](c.second && T.camtints[c.second]) : "");
const speciesText = from => !from || from === "hybrid" ? T.camhybrid : /^[A-Z]/.test(from) ? T.camgroup(from) : from.endsWith(" hybrid") ? T.camhybridof("C. " + from.replace(" hybrid", ""))
  : from.includes("×") ? "C. " + from.replace(/× /g, "× C. ") : "Camellia " + (from === "williamsii" ? "× " : "") + from;
function camPicture(c, big) {
  const img = el("img");
  img.alt = "";
  if (!big) img.loading = "lazy";
  if (c.photos.length) load(img, c.photos[0], big ? "medium" : "small", () => { img.classList.remove("wait"); img.src = drawFlower(c); });
  else { img.src = drawFlower(c); img.className = "drawn"; }
  return img;
}
function camTile(c) {
  const b = button(null, "find", () => openThing(c, shown === "camellia" ? flowerFrom : shown === "playlist" ? shown : "guide")), img = camPicture(c);
  b.camellia = c;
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
const camMatches = words => { const w = camPlain(words); return [...CAM.values()].filter(c => camPlain(c.name).includes(w) || (c.also && camPlain(c.also).includes(w))); };
const camSort = list => list.sort((a, b) => a.name.localeCompare(b.name, "en"));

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
    const b = button(text, art ? "art" : null, () => { camFilter[key] = camFilter[key] === value ? "" : value; drawCamellias(); });
    if (art) b.prepend(art);
    b.setAttribute("aria-pressed", camFilter[key] === value);
    return b;
  }));
  const dot = c => { const i = el("i"); i.style.background = PAINT[c][0]; return i; }, icon = form => { const img = el("img"); img.alt = ""; img.src = drawFlower({ color: "p", form }); return img; };
  chips("camcolors", "color", [["", T.camall], ..."wlprdyv".split("").map(c => [c, T.camcolors[c], dot(c)])]);
  chips("camforms", "form", [["", T.camanyform], ..."1saprfd".split("").map(f => [f, T.camforms[f], icon(f)])]);
  chips("cammore", "more", [["", T.camany], ["park", T.campark], ["photo", T.camphoto], ["two", T.camtwo], ["scent", T.camscent]]);
  const words = camPlain(camWords), more = { "": () => true, park: c => c.park, photo: c => c.photos.length, two: c => c.pattern, scent: c => c.scent }[camFilter.more];
  const list = camSort((words ? camMatches(camWords) : [...CAM.values()]).filter(c => (!camFilter.color || c.color === camFilter.color) && (!camFilter.form || c.form === camFilter.form) && more(c)));
  const grid = el("div", null, "grid"), marks = new Map(), jump = $("camletters"), letter = c => (camPlain(c.name)[0] || "#").toUpperCase();
  jump.hidden = !!words || list.length < 60;
  grid.append(...list.flatMap(c => {
    const top = [];
    if (!jump.hidden && !marks.has(letter(c))) { const h = el("h2", letter(c), "letter"); marks.set(letter(c), h); top.push(h); }
    return [...top, camTile(c)];
  }));
  jump.replaceChildren(...[...marks].map(([a, h]) => button(a, null, () => h.scrollIntoView({ block: "start" }))));
  const narrowed = camFilter.color || camFilter.form || camFilter.more;
  box.replaceChildren(el("p", T.camcount(list.length), "soft"), grid);
  if (narrowed) box.append(button(T.camshowall, "wide", () => { Object.assign(camFilter, { color: "", form: "", more: "" }); drawCamellias(); }));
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
    const others = found.rows.map(fromRegister).filter(c => !list.includes(c)), more = el("div", null, "grid");
    if (!others.length) return;
    more.append(...others.map(camTile));
    rest.append(el("h2", T.camregister, "letter"), el("p", T.camregister2(found.all), "soft"), more);
    if (found.found > found.rows.length) rest.append(el("p", T.cammany(found.found), "soft"));
  } catch {}
}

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
    if (!photo) hero.append(el("span", seeking ? T.camseek : T.camdrawn, "tag"));
    hero.onclick = () => { view(c.name, c.photos); turn(at); };
    by.replaceChildren();
    if (photo && photo.register) {
      const link = el("a", T.photo + (photo.credit ? photo.credit + ", " : "") + "International Camellia Register");
      link.href = photo.page; link.target = "_blank"; link.rel = "noopener";
      by.append(link);
      if (!photo.medium && !photo.asked) { photo.asked = true; askPhotos(c, n).then(() => { if (flower === c && at === n && photo.medium) sharpen(photo); }); }
    }
    row.querySelectorAll("button").forEach((b, k) => b.setAttribute("aria-pressed", k === n));
  };
  // The large version replaces the small one once it has arrived.
  const sharpen = photo => {
    const big = new Image();
    big.referrerPolicy = "no-referrer";
    big.onload = () => { const img = hero.querySelector("img"); if (flower === c && c.photos[at] === photo && img) { img.turn = null; img.src = photo.medium; } if ($("viewer").open && gallery[index] === photo) load($("vimg"), photo, "large"); };
    big.src = photo.medium;
  };
  const paint = n => {
    row.replaceChildren(...(c.photos.length > 1 ? c.photos.map((photo, n) => { const b = button(null, null, () => show(n)), img = el("img"); img.alt = T.photo + (n + 1); load(img, photo, "small"); b.append(img); return b; }) : []));
    row.hidden = c.photos.length < 2;
    show(n);
  };
  if (c.wide || (!c.photos.length && c.soon)) {
    seeking = true;
    askPhotos(c).then(() => { seeking = false; c.wide = 0; if (flower === c) paint(at); });
  }
  paint(0);
  media.append(hero, row, by);
  const names = el("div", null, "names"), words = el("div"), simple = /^[a-z]+$/.test(c.from || "") && c.from !== "hybrid";
  words.append(el("h2", c.name), el("p", (simple ? speciesText(c.from) : "Camellia") + " \u2018" + c.name.replace(/ \(.*\)$/, "") + "\u2019" + (c.ja ? "  " + c.ja : ""), "latin"));
  if (c.also) words.append(el("p", T.also + c.also, "soft"));
  names.append(words);
  const facts = el("dl", null, "facts"), fact = (name, value) => { if (!value) return; const d = el("div"); d.append(el("dt", name), el("dd", value)); facts.append(d); };
  fact(T.camcolor, colorText(c)); fact(T.camsize, T.camsizes[c.size]);
  fact(T.camseason, c.season && upper(c.season.length > 1 ? T.camrange(T.camseasons[c.season[0]], T.camseasons[c.season[1]]) : T.camseasons[c.season])); fact(T.camscent2, c.scent && T.yes);
  fact(T.camspecies, speciesText(c.from)); fact(T.camsince, c.year); fact(T.camland, T.camlands[c.land] || c.land);
  fact(T.camsee, c.park && T.camsee2); fact(T.camstate, c.gone && c.gone !== "no" && T.camgone);
  body.append(names, facts);
  if (c.form) {
    const how = el("div", null, "how camform"), line = el("div"), about = el("div"), img = el("img");
    img.src = drawFlower({ ...c, pattern: "", second: "" }); img.alt = "";
    about.append(el("b", T.camforms[c.form]), el("p", T.camformtext[c.form]));
    line.append(img, about); how.append(line);
    body.append(el("h3", T.camform), how);
  }
  const text = el("section");
  body.append(text);
  await loadCamellias();
  const near = [...CAM.values()].filter(x => x.id !== c.id && c.color && c.form && x.color === c.color && x.form === c.form);
  near.sort((a, b) => (b.photos.length > 0) - (a.photos.length > 0) || (b.pattern === c.pattern) - (a.pattern === c.pattern) || (b.size === c.size) - (a.size === c.size));
  if (near.length) {
    const r = el("div", null, "row");
    r.append(...near.slice(0, 12).map(camTile));
    body.append(el("h3", T.camnear), r, button(T.camnearall(near.length + 1), "wide", () => { Object.assign(camFilter, { color: c.color, form: c.form, more: "" }); camWords = ""; places.camellias = 0; go("camellias"); }));
  }
  const credit = el("p", null, "soft"), link = el("a", "International Camellia Register");
  link.href = "https://camellia.iflora.cn/Cutivars/Detail?latin=" + encodeURIComponent(c.name); link.target = "_blank"; link.rel = "noopener";
  credit.append(T.camcredit, link, ", CC BY 4.0.");
  body.append(credit);
  card.append(media, body);
  const deckbox = el("div", null, "single");
  deckbox.append(card);
  if (flower !== c) return;
  box.replaceChildren(top, deckbox);
  // What was published about it, in English.
  const tell = words => { if (words) text.append(el("h3", T.camtext), el("p", words, "text")); };
  if (c.text != null) return tell(c.text);
  try { const reply = await fetch("/register?id=" + encodeURIComponent(c.id)); if (reply.ok) { const r = await reply.json(); if (r.ready) c.text = r.text || ""; tell(c.text); } } catch {}
}
$("camsearch").oninput = () => { camWords = $("camsearch").value; drawCamellias(); };
$("camsearch").onkeydown = e => { if (e.key === "Enter") e.target.blur(); };
$("camclear").onmousedown = e => e.preventDefault();
$("camclear").onclick = () => { camWords = ""; drawCamellias(); };
