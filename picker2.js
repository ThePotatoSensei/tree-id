// Second version: one deep search per tree, then the details of the most promising files.
window.collect = async () => {};
R.D = {}; R.CAT = {}; R.n2 = 0; R.gap = 650;
async function findCats(keys) {
  const want = keys.map(k => [k, [...forms(k), ...((window.ALSO || {})[k] || [])]]), all = [...new Set(want.flatMap(w => w[1]))], size = {};
  for (let i = 0; i < all.length; i += 50) { const q = await commons({ titles: all.slice(i, i + 50).map(n => 'Category:' + n).join('|'), prop: 'categoryinfo' }); for (const p of q.pages || []) size[p.title.slice(9)] = p.categoryinfo ? p.categoryinfo.size : 0; }
  for (const [k, names] of want) { const best = names.map(n => [size[n] || 0, n]).sort((a, b) => b[0] - a[0])[0]; if (best[0] > 1) R.CAT[k] = best[1]; }
}
const IMG = { prop: 'imageinfo', iiprop: 'url|size|mime|extmetadata', iiurlwidth: 120, iiextmetadatafilter: 'Assessments' };
async function pick(key) {
  const [g, e] = key.split(' '), names = [...forms(key), ...((window.ALSO || {})[key] || [])], own = [...new Set(names.map(n => n.toLowerCase().replace(/ × ?/, ' ')))], base = R.CAT[key];
  const flat = t => t.toLowerCase().replace(/[_]/g, ' ').replace(/ ×\s?/, ' '), named = t => { t = flat(t); return own.some(n => t.includes(n) || t.includes(n.replace(' ', ''))); };
  const foreign = t => { const m = flat(t).match(new RegExp('\\b' + g + ' ([a-z]{4,})')); return m && !own.some(n => n === g + ' ' + m[1]) && !/^(tree|bark|leaf|leaves|fruit|cone|cones|flower|flowers|trunk|needles|sp|spec|species|foliage|blatt|seed|seeds)/.test(m[1]); };
  const strip = t => own.reduce((s, n) => s.replace(new RegExp(n.replace(' ', '[ _×-]*'), 'ig'), ''), t), found = new Map();
  const judge = (p, deep) => {
    const t = p.title.slice(5), cats = (p.categories || []).map(c => c.title.slice(9)), plain = strip(t), ctext = cats.map(strip).join(' | ');
    if (!/\.jpe?g$/i.test(t) || NEVER.test(t) || /illustration|herbari|drawings|bonsai|stamps|maps of|wood of|Curtis|food|dishes|markets?\b/i.test(ctext) || (!deep && !named(t)) || foreign(t)) return;
    const x = found.get(p.pageid) || { id: p.pageid, t, base: {} };
    for (const s in SLOT) {
      const inCat = cats.some(c => SLOT[s][0].test(strip(c)) && !(s === 'tree' && /leaves|fruit|flower|bark|street|trees (of|in)|by|botanical|gardens?/i.test(c)));
      let v = (inCat ? (s === 'tree' ? 1.5 : 2.5) : 0) + (SLOT[s][2].test(plain) ? 1.5 : 0) - (SLOT[s][3].test(plain) ? 3 : 0) + (named(t) ? .6 : 0) + (s === 'tree' ? .6 : 0);
      if (s === 'tree' && cats.some(c => SLOT.leaf[0].test(strip(c)) || SLOT.fruit[0].test(strip(c)) || SLOT.bark[0].test(strip(c)) || /flower/i.test(c))) v -= 2;
      if (s === 'leaf' && cats.some(c => /flower|fruit|autumn/i.test(strip(c)))) v -= 1;
      if (s === 'tree' || inCat || SLOT[s][2].test(plain)) x.base[s] = v;
    }
    found.set(p.pageid, x);
  };
  const top = (s, n) => [...found.values()].filter(x => x.base[s] !== undefined).sort((a, b) => b.base[s] - a.base[s]).slice(0, n);
  if (base) for (const p of (await commons({ generator: 'search', gsrnamespace: 6, gsrlimit: 250, gsrsearch: 'deepcat:"' + base + '" filetype:bitmap', prop: 'categories', cllimit: 500, clshow: '!hidden' })).pages || []) judge(p, true);
  if (['bark', 'leaf', 'fruit'].some(s => top(s, 3).filter(x => x.base[s] > 1).length < 2) || top('tree', 3).length < 3)
    for (const p of (await commons({ generator: 'search', gsrnamespace: 6, gsrlimit: 80, gsrsearch: '"' + (base || own[0]).replace('× ', '') + '" (bark OR trunk OR leaves OR leaf OR foliage OR fruit OR cone OR seed OR habitus OR tree)', prop: 'categories', cllimit: 500, clshow: '!hidden' })).pages || []) judge(p, false);
  const ids = [...new Set(['bark', 'fruit', 'leaf', 'tree'].flatMap(s => top(s, 13).map(x => x.id)))].slice(0, 50), res = {};
  if (ids.length) for (const p of (await commons({ pageids: ids.join('|'), ...IMG })).pages || []) {
    const i = (p.imageinfo || [{}])[0], x = found.get(p.pageid);
    if (!x || i.mime !== 'image/jpeg' || Math.min(i.width, i.height) < 600) continue;
    x.u = i.thumburl.split('?')[0]; x.more = (((i.extmetadata || {}).Assessments || {}).value ? 1.5 : 0) + Math.min(.5, i.width * i.height / 2e7); x.tall = i.height > i.width;
  }
  for (const s in SLOT) {
    const list = [...found.values()].filter(x => x.u && x.base[s] !== undefined).map(x => ({ id: x.id, t: x.t, u: x.u, s: x.base[s] + x.more + (s === 'tree' && x.tall ? .3 : 0) })).filter(x => x.s > .4).sort((a, b) => b.s - a.s), stems = new Set(), first = [], rest = [];
    for (const x of list) { const st = x.t.replace(/[\d_()\-., ]+(jpe?g)?$/i, '').slice(0, 40); (stems.has(st) ? rest : first).push(x); stems.add(st); }
    res[s] = [...first, ...rest].slice(0, 13);
  }
  R.C[key] = res; R.D[key] = found.size; R.n2++;
}
async function run2(keys, lanes = 3) { await findCats(keys); const left = keys.slice(); await Promise.all(Array.from({ length: lanes }, async () => { while (left.length) { const k = left.shift(); try { await pick(k); } catch (e) { (R.bad ||= []).push(k + ' ' + e); } } })); R.end = 1; }
