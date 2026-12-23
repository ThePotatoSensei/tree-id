// Collects candidate photos for the guide from Wikimedia Commons and shows them on sheets.
document.body.innerHTML = '<input id=box style="width:900px" aria-label="Command box"><pre id=out style="font:12px monospace;white-space:pre-wrap">ready</pre><canvas id=cv></canvas>';
const wait = ms => new Promise(r => setTimeout(r, ms)), out = document.getElementById('out'), cv = document.getElementById('cv');
const R = window.R = { C: {}, info: {}, errors: 0, done: 0, img: {} };
document.getElementById('box').onkeydown = async e => { if (e.key !== 'Enter') return; const t = e.target.value; out.textContent = 'working'; try { const v = await (0, eval)(t); out.textContent = typeof v === 'string' ? v : JSON.stringify(v); } catch (x) { out.textContent = 'ERROR ' + x; } };
async function api(host, params) {
  const body = new URLSearchParams({ format: 'json', formatversion: 2, action: 'query', ...params });
  for (let i = 0; i < 7; i++) {
    try { const r = await fetch('https://' + host + '/w/api.php?origin=*', { method: 'POST', body }); if (r.ok) { const j = await r.json(); if (!j.error) return j.query || {}; } } catch {}
    R.errors++; await wait(1500 * (i + 1));
  }
  return {};
}
const commons = p => api('commons.wikimedia.org', p);
const SLOT = {
  tree: [/\b(habitus|habit|trees|tree|specimens?|in parks|plants?)\b/i, ['tree', 'habitus'], /habit|\btree\b|baum\b|albero|arbre|solit|árbol|park|garden|arboretum/i, /leaf|leaves|bark|flower|blossom|bloom|fruit|cone\b|cones|bud|twig|bonsai|juvenile|trunk|detail|fung|root|\blog\b|fell|foliage|needle|catkin|seed|branch|acorn|nut\b|nuts|blatt|bl[üu]te|rinde|inflor|feuill|fleur|close|sapling|hoja|flor\b|fiore|foglia/i],
  bark: [/\b(bark|trunks?|stems?)\b/i, ['bark', 'trunk'], /bark|trunk|rinde|borke|stamm|tronc|cortecc|corteza|[ée]corce/i, /branch|twig|zweig|leaf|leaves|litter|\blog\b|logs|cut|section|lying|fallen|moss|lichen|ivy|hole|carv|resin|young|fung|beetle|nest|burl|insect|damage|canker|flower|fruit|bonsai/i],
  leaf: [/\b(leaves|leaf|foliage|needles|fronds)\b/i, ['leaves', 'foliage'], /leaf|leaves|foliage|blatt|bl[äa]tter|foglia|foglie|feuille|needle|hoja|frond|laub/i, /autumn|fall\b|herbst|gall|mildew|miner|skelet|litter|dry|dead|flower|\bbuds?\b|scar\b|rust|insect|disease|spot|snow|winter|bark|trunk|fossil|larva|caterpill|bonsai|bloom|fruit/i],
  fruit: [/\b(fruits?|cones?|acorns?|nuts?|samaras?|berries|strobili|pods?|seeds?|drupes?|infructescences?|legumes?)\b/i, ['fruit', 'cone', 'seed'], /fruit|cone|acorn|\bnut|samara|berr|frucht|fr[üu]chte|frutt|zapfen|seed|cherr|pod|frutos?\b|graine|same/i, /flower|\bmale|pollen|gall|insect|bird|dish|food|cake|market|cook|wine|\boil|fung|mushroom|juice|plate|shop|jam|powder/i],
};
const NEVER = /illustr|herbar|diagram|\bmap\b|distribut|stamp|drawing|plate \d|seedling|\bwood\b|timber|stump|microscop|pressed|k[oö]hler|flora von|sculpt|museum|coin|cross.section|1[789]\d\d\b|logo|sign\b|label|schild|plaque|furniture|botanical mag|curtis|specimen \(|naturalis|MNHN|HUH|zaden|DOT0|usda|poster/i;
const INFO = { prop: 'imageinfo', iiprop: 'url|size|mime|extmetadata', iiurlwidth: 120, iiextmetadatafilter: 'Assessments' };
const forms = k => { const [g, e] = k.split(' '), G = g[0].toUpperCase() + g.slice(1); return [G + ' ' + e, G + ' × ' + e, G + ' ×' + e]; };
async function collect(key, extra) {
  const names = [...(extra || []), ...forms(key)], found = await commons({ titles: names.map(n => 'Category:' + n).join('|'), prop: 'categoryinfo' });
  const cats = (found.pages || []).filter(p => p.categoryinfo && p.categoryinfo.size > 1).sort((a, b) => b.categoryinfo.size - a.categoryinfo.size), main = cats[0] && cats[0].title;
  let subs = [];
  if (main) subs = ((await commons({ list: 'categorymembers', cmtitle: main, cmtype: 'subcat', cmlimit: 300 })).categorymembers || []).map(c => c.title).filter(t => !/illustration|herbari|seedling|wood|diseas|autumn|in art|bonsai|insect|dishes|food|by country|stamps/i.test(t));
  const res = {}, base = main ? main.slice(9) : names[0], own = [...new Set(names.map(n => n.toLowerCase().replace(' × ', ' ').replace(' ×', ' ')))];
  const named = t => { t = t.toLowerCase().replace(/_/g, ' ').replace(/ ×\s?/, ' '); return own.some(n => t.includes(n) || t.includes(n.replace(' ', ''))); };
  const read = (q, bonus, slot, check) => (q.pages || []).map(p => {
    const i = (p.imageinfo || [{}])[0], t = p.title.slice(5);
    if (i.mime !== 'image/jpeg' || Math.min(i.width, i.height) < 600 || NEVER.test(t) || (check && !named(t))) return null;
    const plain = t.replace(new RegExp(base.replace(/[^a-z ]/gi, '.'), 'ig'), '');
    let s = bonus + (SLOT[slot][2].test(plain) ? 1.5 : 0) - (SLOT[slot][3].test(plain) ? 3 : 0) + ((((i.extmetadata || {}).Assessments || {}).value) ? 2 : 0) + (named(t) ? .6 : 0) + Math.min(.5, i.width * i.height / 2e7);
    if (slot === 'tree' && i.height > i.width) s += .3;
    return { id: p.pageid, t, u: (i.thumburl || '').split('?')[0], s };
  }).filter(Boolean);
  const mainFiles = main ? await commons({ generator: 'categorymembers', gcmtitle: main, gcmtype: 'file', gcmlimit: 200, ...INFO }) : {};
  for (const slot in SLOT) {
    const list = [], fit = subs.filter(t => SLOT[slot][0].test(t.slice(9).replace(base, ''))).sort((a, b) => a.length - b.length).slice(0, 2);
    for (const c of fit) list.push(...read(await commons({ generator: 'categorymembers', gcmtitle: c, gcmtype: 'file', gcmlimit: 80, ...INFO }), 2.5, slot));
    list.push(...read(mainFiles, slot === 'tree' ? .8 : 0, slot).filter(x => slot === 'tree' ? x.s > .5 : SLOT[slot][2].test(x.t.replace(new RegExp(base, 'ig'), ''))));
    if (list.filter(x => x.s > 1).length < 4) for (const w of SLOT[slot][1]) list.push(...read(await commons({ generator: 'search', gsrnamespace: 6, gsrlimit: 20, gsrsearch: '"' + base.replace('× ', '') + '" ' + w + ' filetype:bitmap', ...INFO }), slot === 'tree' ? .2 : -.2, slot, true).filter(x => x.s > .8));
    const seen = new Set(), stems = new Set(), first = [], rest = [];
    for (const x of list.sort((a, b) => b.s - a.s)) { if (seen.has(x.id)) continue; seen.add(x.id); const st = x.t.replace(/[\d_()\-., ]+(jpe?g)?$/i, '').slice(0, 40); (stems.has(st) ? rest : first).push(x); stems.add(st); }
    res[slot] = [...first, ...rest].slice(0, 16);
  }
  R.info[key] = main || ''; R.C[key] = res; R.done++;
}
async function all(keys, lanes = 5) { const left = keys.slice(); await Promise.all(Array.from({ length: lanes }, async () => { while (left.length) { const k = left.shift(); try { await collect(k, (window.ALSO || {})[k]); } catch (e) { R.errors++; (R.bad ||= []).push(k + ' ' + e); } } })); }
function picture(u) {
  return R.img[u] ||= (async () => { for (let i = 0; i < 6; i++) { const im = new Image(); im.src = u; const ok = await new Promise(r => { im.onload = () => r(true); im.onerror = () => r(false); }); if (ok) return im; await wait(1200 * (i + 1) + Math.random() * 800); } return null; })();
}
// A sheet: two trees per row, for each the first `n` candidates of the slots, from position `from`.
async function sheet(items, { per = 2, from = 0, slots = ['tree', 'bark', 'leaf', 'fruit'], cell = 112, tall = 84, cols = 2 } = {}) {
  const w = cell * per * slots.length + 8, h = tall + 13; cv.width = w * cols; cv.height = Math.ceil(items.length / cols) * h;
  const g = cv.getContext('2d'); g.fillStyle = '#fff'; g.fillRect(0, 0, cv.width, cv.height); g.font = 'bold 11px sans-serif';
  const jobs = [];
  items.forEach((k, n) => { const x0 = (n % cols) * w, y0 = Math.floor(n / cols) * h; g.fillStyle = '#000'; g.fillText(k, x0 + 2, y0 + 10);
    slots.forEach((s, si) => { for (let c = 0; c < per; c++) { const p = ((R.C[k] || {})[s] || [])[from + c], x = x0 + (si * per + c) * cell, y = y0 + 12; g.fillStyle = '#ddd'; g.fillRect(x, y, cell - 2, tall); if (p) jobs.push([p, x, y]); } }); });
  let miss = 0; const run = async () => { while (jobs.length) { const [p, x, y] = jobs.shift(), im = await picture(p.u); if (!im) { miss++; continue; } const q = Math.min((cell - 2) / im.width, tall / im.height); g.drawImage(im, x + (cell - 2 - im.width * q) / 2, y + (tall - im.height * q) / 2, im.width * q, im.height * q); } };
  await Promise.all([1, 2, 3, 4, 5, 6].map(run));
  return 'sheet ' + items.length + ' missing ' + miss;
}
out.textContent = 'ready';
