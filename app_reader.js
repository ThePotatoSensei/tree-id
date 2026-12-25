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

function wholeRegister() {
  const o = { n: 0, bad: 0, color: 0, form: 0, size: 0, season: 0, none: 0, ms: 0 }, t = performance.now(); let slow = 0, slowest = '';
  for (const r of R.reg) { const a = performance.now(); let f; try { f = readFacts(r.en, r.name); } catch (e) { o.bad++; continue; } const d = performance.now() - a; if (d > slow) { slow = d; slowest = r.name + ' ' + r.en.length; } o.n++; for (const k of ['color', 'form', 'size', 'season']) if (f[k]) o[k]++; if (!f.color && !f.form) o.none++; }
  o.ms = Math.round(performance.now() - t);
  const L = { white: 'w', pale: 'l', pink: 'p', red: 'r', dark: 'd', yellow: 'y', purple: 'v' }; let same = 0, other = [];
  for (const i of R.final) { const a = read(R.reg[i]), b = readFacts(R.reg[i].en, R.reg[i].name); if ((L[a.col] || '') === (b.color || '') && (a.form === b.form || (a.form === 'd' && b.form === 's')) && a.pat === b.pattern && a.size === b.size) same++; else other.push(R.reg[i].name + ' ' + [L[a.col], a.form, a.pat, a.size] + ' > ' + [b.color, b.form, b.pattern, b.size]); }
  return JSON.stringify(o) + ' slowest ' + Math.round(slow) + ' ms ' + slowest + ' | same ' + same + ' of ' + R.final.length + ' ' + other.slice(0, 25).join('; ');
}
async function synonymsHead() { const t = await (await fetch('https://zenodo.org/api/records/4305197/files/' + encodeURIComponent('Synonyms (tsv for bak)-The_Dataset_of_Camellia_Cultivar_Names_in_the_World.tsv') + '/content')).text(); const l = t.split('\n'), h = l[0].split('\t').length; return JSON.stringify(l.slice(0, 3)) + ' ' + l.length + ' lines, odd ' + l.filter(x => x.split('\t').length !== h).length + ' | cultivars: odd ' + R.text.split('\n').filter(x => x.split('\t').length !== 18).length + ', first char ' + R.text.charCodeAt(0) + ', crlf ' + /\r\n/.test(R.text) + ', extinct values ' + [...new Set(R.reg.map(r => r.gone))] + ', species ' + Object.entries(R.reg.reduce((o, r) => (o[r.from] = (o[r.from] || 0) + 1, o), {})).sort((a, b) => b[1] - a[1]).slice(0, 25).map(x => x.join(' ')).join(', '); }
