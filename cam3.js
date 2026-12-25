// Matches Commons files with register names, and reads colour, form and size out of the descriptions.
const NOISE = new Set('camellia camellias camelia camelias camelie kamelie kamelien camelia japonica sasanqua reticulata hiemalis vernalis williamsii saluenensis hybrid hybrids x × flower flowers bloom blossom cultivar cultivars cv jpg jpeg png tif tiff webp the in at of a and de du la le garden gardens park botanical botanic jardin parc bot'.split(' '));
const TOOSHORT = new Set('alba rosea rubra red pink white yellow single double variegated flower spring winter autumn garden japan park plant bud buds sunset sunrise snow china tokyo kyoto paris london detail macro nature closeup beauty star angel love rose maria emma katie anna jacks emperor madame premier tokio rainbow'.split(' '));
function lookup(words) { const k = tight(words); return (R.byName.get(k) && [R.byName.get(k)[0], 'name']) || (R.bySyn.get(k) && R.bySyn.get(k).size === 1 && [[...R.bySyn.get(k)][0], 'syn']) || null; }
function find(title) {
  const clean = title.replace(/\.(jpe?g|png|webp|tiff?)$/i, '');
  for (const m of clean.matchAll(/[‘'´`"“„«‚]\s?([^’'´`"”“«»]+(?:['’](?:s|n|e|i)?\s?[^’'´`"”“«»]*)?)\s?[’'´`"”“»]/g)) { const r = lookup(m[1]); if (r) return [...r, 'quoted']; }
  for (const m of clean.matchAll(/['‘’"“”´`]([^"“”]+?)['‘’"“”´`](?=[\s,.()_\-\d]|$)/g)) { const r = lookup(m[1]); if (r) return [...r, 'quoted']; }
  const w = plain(clean.replace(/_/g, ' ')).split(' ');
  for (let n = Math.min(6, w.length); n > 0; n--) for (let i = 0; i + n <= w.length; i++) {
    const part = w.slice(i, i + n), text = part.join(' ');
    if (part.every(x => NOISE.has(x) || /^\d+$/.test(x)) || NOISE.has(part[0]) && n > 1 && !/^(la|le|the|a|de|du)$/.test(part[0]) || text.replace(/ /g, '').length < 5 || (n === 1 && TOOSHORT.has(text))) continue;
    const r = lookup(text); if (r) return [...r, 'words'];
  }
  return null;
}
function match() {
  R.hits = new Map(); R.lost = []; let n = 0;
  for (const [cat, c] of Object.entries(R.cats)) {
    const fromCat = /cultivar|flower|by |in /i.test(cat) && !/'/.test(cat) ? null : find(cat);
    for (const [id, title] of c.files) {
      n++;
      const own = find(title), hit = fromCat || (own && (own[2] === 'quoted' || /camel|tsubaki|sasanqua|kamel/i.test(title + ' ' + cat)) ? own : null);
      if (!hit) { R.lost.push(title); continue; }
      if (!R.hits.has(hit[0])) R.hits.set(hit[0], new Map());
      R.hits.get(hit[0]).set(id, [title, fromCat ? 'cat' : hit[2], hit[1]]);
    }
  }
  return n + ' files, ' + R.hits.size + ' varieties with photos, ' + R.lost.length + ' unmatched';
}
function park() { R.park = new Set(); R.parkLost = []; for (const p of PARK) { const r = lookup(p); if (r) R.park.add(r[0]); else R.parkLost.push(p); } return R.park.size + ' in the register, both ' + [...R.park].filter(i => R.hits.has(i)).length + ' | not found: ' + R.parkLost.join('; '); }
