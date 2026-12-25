const plain = s => s.toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g, '').replace(/[’'`´"“”„.,;:()\[\]!?&/_\-–—]+/g, ' ').replace(/\s+/g, ' ').trim();
const tight = s => plain(s).replace(/ /g, '');
// ---- The register: accepted names and synonyms ----
async function load() {
  if (!R.text) await register();
  const rows = R.text.split(/\r?\n/).slice(1).map(l => l.split('\t')).filter(c => c.length > 12);
  R.reg = rows.map(c => ({ id: c[0], name: c[1].trim(), sci: c[2], from: c[3], ja: c[5], meaning: c[7], type: c[8], en: c[9], year: c[12], land: c[13], gone: c[17] }));
  const syn = await (await fetch('https://zenodo.org/api/records/4305197/files/' + encodeURIComponent('Synonyms (tsv for bak)-The_Dataset_of_Camellia_Cultivar_Names_in_the_World.tsv') + '/content')).text();
  R.byName = new Map(); R.bySyn = new Map();
  R.reg.forEach((r, i) => { const k = tight(r.name); if (!R.byName.has(k)) R.byName.set(k, []); R.byName.get(k).push(i); });
  const exact = new Map(R.reg.map((r, i) => [r.name, i]));
  for (const l of syn.split(/\r?\n/).slice(1)) { const c = l.split('\t'); if (c.length < 4) continue; const i = exact.get(c[3].trim()), k = tight(c[1]); if (i == null || !k || R.byName.has(k)) continue; if (!R.bySyn.has(k)) R.bySyn.set(k, new Set()); R.bySyn.get(k).add(i); }
  const twice = [...R.byName.values()].filter(v => v.length > 1).length;
  return R.reg.length + ' accepted, ' + R.byName.size + ' distinct, ' + twice + ' used twice, ' + R.bySyn.size + ' synonyms; lands: ' + Object.entries(R.reg.reduce((o, r) => (o[r.land] = (o[r.land] || 0) + 1, o), {})).sort((a, b) => b[1] - a[1]).map(x => x.join(' ')).join(', ');
}
// ---- Commons: all categories below "Camellia" ----
async function walk(start = 'Camellia', deep = 7) {
  R.cats = R.cats || {}; const queue = [[start, 0]]; R.walk = 'started';
  R.cats[start] = { depth: 0, files: [] };
  while (queue.length) {
    const batch = queue.splice(0, 3);
    await Promise.all(batch.map(async ([name, d]) => {
      let more = {};
      do {
        const j = await commons({ list: 'categorymembers', cmtitle: 'Category:' + name, cmtype: 'subcat|file', cmlimit: 500, cmprop: 'ids|title', ...more });
        for (const m of ((j.query || {}).categorymembers || [])) {
          if (m.ns === 14) { const n = m.title.slice(9); if (!R.cats[n] && d < deep && !/in art|paint|stamp|coat|logo|heraldry|museum|person|people|tea (?!plant)|\btea\b.*(cup|house|industry|product|culture|dr[iy])|sasanqua oil|illustration|ship|film|album|video/i.test(n)) { R.cats[n] = { depth: d + 1, up: name, files: [] }; queue.push([n, d + 1]); } }
          else if (/\.(jpe?g|png|webp|tiff?)$/i.test(m.title)) R.cats[name].files.push([m.pageid, m.title.slice(5)]);
        }
        more = j.continue;
      } while (more);
    }));
    R.walk = Object.keys(R.cats).length + ' categories, ' + queue.length + ' waiting, ' + Object.values(R.cats).reduce((n, c) => n + c.files.length, 0) + ' files, ' + R.errors + ' errors';
  }
  R.walk = 'DONE ' + R.walk;
}
