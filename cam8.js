// Facts from the English descriptions, as codes. Nothing of the wording is kept.
var CL2 = [['black', 'dark'], ['dark red', 'dark'], ['deep red', 'dark'], ['blood red', 'dark'], ['blackish red', 'dark'], ['maroon', 'dark'], ['very dark red', 'dark'], ['dark crimson', 'dark'],
  ['rose red', 'red'], ['rosy red', 'red'], ['pinkish red', 'red'], ['pink red', 'red'], ['purplish red', 'purple'], ['purple red', 'purple'], ['reddish purple', 'purple'], ['rose pink', 'pink'], ['rosy pink', 'pink'], ['reddish pink', 'pink'], ['lavender pink', 'pink'],
  ['purplish pink', 'purple'], ['orchid pink', 'pink'], ['orchid', 'purple'], ['salmon', 'pink'], ['coral', 'pink'], ['peach', 'pink'], ['apricot', 'pink'], ['flesh', 'pale'], ['blush pink', 'pale'], ['blush', 'pale'], ['pale pink', 'pale'], ['light pink', 'pale'], ['soft pink', 'pale'], ['shell pink', 'pale'], ['delicate pink', 'pale'], ['pinkish white', 'pale'], ['white tinged pink', 'pale'],
  ['creamy white', 'white'], ['cream white', 'white'], ['pure white', 'white'], ['ivory', 'white'], ['yellowish white', 'yellow'], ['yellow', 'yellow'], ['primrose', 'yellow'], ['cream', 'white'], ['white', 'white'],
  ['scarlet', 'red'], ['crimson', 'red'], ['carmine', 'red'], ['cherry pink', 'pink'], ['cherry red', 'red'], ['cherry', 'red'], ['cerise', 'red'], ['vermilion', 'red'], ['turkey red', 'red'], ['orange red', 'red'], ['red', 'red'], ['magenta', 'purple'], ['lavender', 'purple'], ['violet', 'purple'], ['mauve', 'purple'], ['lilac', 'purple'], ['purple', 'purple'], ['pink', 'pink'], ['rose', 'pink'], ['rosy', 'pink']];
var CR2 = new RegExp('\\b(' + CL2.map(c => c[0].replace(/ /g, '[\\s-]+')).join('|') + ')\\b', 'gi'), CO2 = new Map(CL2);
read = function (r) {
  let t = ' ' + r.en.replace(/[‘’´`]/g, "'").replace(/\s+/g, ' ');
  const sport = t.match(/(?:\bsport|\bmutation|\bmutant)\s+(?:of|from)\s+(?:the\s+)?(?:C\.\s?\w+\s+)?(?:cultivar\s+)?'([^']+(?:'s [^']+)?)'/i);
  t = t.replace(/^[^:]{0,220}?(?:p\.\s?\d+|\d{4}|pl\.\s?\d+)[^:]{0,80}:\s/i, ' ');          // the source at the start
  t = t.replace(/(?<![A-Za-z])'[A-Z][^']*(?:'s [^']*)?'/g, ' X ').replace(/colou?r (?:plate|photo)[^.]*\.?/gi, ' ').replace(/R\.?H\.?S\.?[^.;,)]*[\d.]+[A-D]?/g, ' ').replace(/rose[\s-]+form|rose[\s-]+double|rose[\s-]+shaped/gi, 'ROSEFORM').replace(/\b(?:seedling|cross|sport|mutation|mutant|hybrid|derived|raised)\s+(?:of|from|between)\s+[^,.;:]*/gi, ' # ').replace(/(?:\b[A-Z][\w'-]+\s+){1,}[A-Z][\w'-]+/g, ' X ').replace(/form(?:al)?[\s-]+double/gi, 'FORMAL');
  const parts = t.split(/(?<=[.;])\s+/).filter(s => !/\b(synonym|orthographic|sports?:|there is also|see also|also a variegated|different reading|erroneous)/i.test(s));
  const body = parts.map(s => s.replace(/(?:\b[\w-]+\s+){0,3}\b(?:stamens?|filaments?|anthers?|leaves|leaf|foliage|growth|buds?|style|pistil|stem|petaloids?|calyx|sepals?|veins?|veining|bark|bush|berr\w+)\b(?:\s+(?:is|are|with|of|have|has|and)\s+(?:[\w-]+[\s,]*){0,4})?/gi, ' # ')).join(' ');
  const cols = []; for (const m of body.matchAll(CR2)) { let c = CO2.get(m[1].toLowerCase().replace(/[\s-]+/g, ' ')); const before = body.slice(Math.max(0, m.index - 24), m.index); if (c === 'pink' && /\b(pale|light|soft|delicate|faint\w*|blush)[\s,-]+(\w+[\s-]+)?$/i.test(before)) c = 'pale'; if (c === 'red' && /\b(dark|deep|black\w*)[\s,-]+(\w+[\s-]+)?$/i.test(before)) c = 'dark'; if (cols[cols.length - 1] !== c) cols.push(c); if (cols.length > 3) break; }
  const pat = /\b(strip|streak|fleck|speckl|dash|lined|pencil)/i.test(body) ? 's' : /\b(border|margin|edge|picotee|rim|fring)\w*\s+(?:\w+\s+){0,2}(?:in |of |with )?(?:white|pink|red|rose|deep|pale|dark|crimson)|(?:white|pink|red|rose)\s+(?:border|margin|edge|picotee|rim)/i.test(body) ? 'e' : /\b(blotch|splash|marbl|spott|moir|mottl)|variegated (?:with |by )?(?:white|red|pink|rose)|(?:white|red|pink|rose) variegat/i.test(body) || /variegat/i.test(r.name || '') ? 'b' : '';
  const F = [['FORMAL|imbricat', 'f'], ['ROSEFORM', 'r'], ['semi[\\s-]*double', 's'], ['p(?:a)?eony|paeony|paeoni\\w*|informal double|elegans form', 'p'], ['anemone\\w*|anemoni\\w*', 'a'], ['single', '1'], ['tubular|trumpet|wabisuke', '1'], ['double', 'd']];
  let form = '', at = 1e9; for (const [re, c] of F) { const m = body.match(new RegExp('\\b(?:' + re + ')', 'i')); if (m && m.index < at) { at = m.index; form = c; } }
  let size = ''; const cm = t.match(/(\d+(?:[.,]\d+)?)(?:\s*(?:cm)?\s*(?:-|–|to|~)\s*(\d+(?:[.,]\d+)?))?\s*cm\.?\s*(?:in\s+)?(?:diameter|across|dia\b|diam|wide|in width|x\s*\d+(?:[.,]\d+)?\s*cm\.?\s*(?:deep|in depth|high))/i);
  if (cm && !/leaf|leaves/i.test(t.slice(Math.max(0, cm.index - 45), cm.index))) { const v = x => parseFloat(x.replace(',', '.')), d = cm[2] ? (v(cm[1]) + v(cm[2])) / 2 : v(cm[1]); size = d < 6 ? 'm' : d < 7.5 ? 's' : d < 10 ? 'M' : d < 12.5 ? 'L' : d < 25 ? 'V' : ''; }
  if (!size) { const m = body.match(/\b(very large|large|medium|small|miniature)\b(?:\s*(?:to|-)\s*(?:very )?\w+)?[\s,-]*(?:sized?|flower\w*|bloom\w*|FORMAL|ROSEFORM|semi|single|double|peony|anemone|(?:\w+[\s,]+){0,3}(?:pink|red|white|rose|crimson|scarlet|flower|bloom)\w*)/i); if (m) size = { 'very large': 'V', large: 'L', medium: 'M', small: 's', miniature: 'm' }[m[1].toLowerCase()]; }
  const se = parts.filter(s => /bloom|flower|season/i.test(s)).join(' ').match(/\b(very early|early|mid[\s-]*season|late|very late)\b(?:\s*(?:to|-|and)\s*(?:the\s+)?(very late|late|mid[\s-]*season|early))?/i), S = x => !x ? '' : /early/i.test(x) ? 'e' : /late/i.test(x) ? 'l' : 'm';
  const scent = /\b(fragran|scent|perfum)/i.test(body) && !/(?:no|not|without|lacks?|slight\w*|faint\w*)\s+(?:\w+\s+)?(?:fragran|scent|perfum)|unscented/i.test(body) ? 'y' : '';
  return { col: cols[0] || '', two: cols[1] || '', pat, form, size, season: se ? [...new Set(S(se[1]) + S(se[2]))].join('') : '', scent, sport: sport ? sport[1] : '' };
};

// The Chinese descriptions use fixed terms, a second opinion.
readCn = function (r) {
  const t = r.cn || ''; if (!t) return {};
  const firstOf = list => { let at = 1e9, code = ''; for (const [re, c] of list) { const m = t.match(re); if (m && m.index < at) { at = m.index; code = c; } } return code; };
  const clean = t.replace(/[黄金白红粉]色?(?:的)?(?:雄蕊|花丝|花药|蕊)|(?:雄蕊|花丝|花药|瓣化|蕊)[^、，。；]*/g, '#');
  const col = (() => { let at = 1e9, code = ''; for (const [re, c] of [[/黑红|深红|暗红|墨红|黑色/, 'dark'], [/淡粉|浅粉|粉白|淡桃|浅桃|淡红|浅红|肉色|肉红/, 'pale'], [/粉红|桃红|粉色|玫瑰红|玫红|玫瑰色|桃色|珊瑚/, 'pink'], [/紫/, 'purple'], [/白/, 'white'], [/黄/, 'yellow'], [/红/, 'red']]) { const m = clean.match(re); if (m && m.index < at) { at = m.index; code = c; } } return code; })();
  return { col, form: firstOf([[/完全重瓣|完全型/, 'f'], [/玫瑰重瓣|玫瑰型|玫瑰花型/, 'r'], [/牡丹/, 'p'], [/托桂|银莲|秋牡丹/, 'a'], [/半重瓣/, 's'], [/单瓣/, '1'], [/(?<!半|完全|玫瑰)重瓣/, 'd']]) };
};
function addCn() { const rows = R.text.split(/\r?\n/).slice(1).map(l => l.split('\t')).filter(c => c.length > 12); rows.forEach((c, i) => { R.reg[i].cn = c[10]; }); return 'ok'; }
var NEAR8 = { f: 'frd', r: 'rfd', d: 'dfrp', p: 'pad', a: 'apd', s: 's1', 1: '1s', pink: 'pink pale red', pale: 'pale pink white', red: 'red dark pink', dark: 'dark red', white: 'white pale yellow', yellow: 'yellow white', purple: 'purple pink red' };
function agree(list) {
  const o = { n: 0, col: [0, 0, 0], form: [0, 0, 0] }; R.odd = [];
  for (const i of list) { const a = read(R.reg[i]), b = readCn(R.reg[i]); o.n++;
    for (const k of ['col', 'form']) { if (!a[k] || !b[k]) continue; const v = a[k] === b[k] ? 0 : NEAR8[a[k]].includes(b[k]) ? 1 : 2; o[k][v]++; if (v === 2) R.odd.push([i, k, a[k], b[k]]); } }
  return JSON.stringify(o) + ' [same, close, different]';
}

function bases() { if (!R.bases) { R.bases = new Map(); R.reg.forEach((r, j) => { const k = tight(r.name.replace(/ \(.*\)$/, '')); if (!R.bases.has(k)) R.bases.set(k, []); R.bases.get(k).push(j); }); } return R.bases; }
function twins(list) { return list.map(i => { const all = bases().get(tight(R.reg[i].name.replace(/ \(.*\)$/, ''))).filter(j => j !== i); return all.length ? '* ' + [i, ...all].map(j => { const r = R.reg[j], f = fact(j); return j + ' ' + r.name + ' ' + r.from + ' ' + r.year + ' ' + r.land + ' [' + [f.col, f.two, f.pat, f.form, f.size].join(' ') + ']'; }).join(' | ') : ''; }).filter(Boolean).join('\n'); }
