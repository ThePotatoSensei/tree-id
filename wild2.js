// More free photos: GBIF (Pl@ntNet, iNaturalist and others), Openverse (Flickr and others), Commons by full text.
const NEED2 = 'transnokoensis rosthorniana kwangsiensis grandibracteata crassicolumna gymnogyna leptophylla fangchengensis ptilophylla hekouensis gracilipes longissima amplexifolia pilosperma gilbertii parviflora xanthochroma stuartiana glabricostata longicalyx synaptica tsingpienensis cupiformis elongata lawii villicarpa assimiloides pubifurfuracea tenii szechuanensis paucipunctata gaudichaudii wardii szemaoensis pachyandra mileensis luteoflora anlungensis parvimuricata subintegra pingguoensis fascicularis flavida viridicalyx costei pubipetala pyxidiacea ilicifolia edithae fluviatilis hakodae micrantha tachangensis costata punctata candida cordifolia tuberculata rhytidocarpa vietnamensis yuhsienensis changii'.split(' ');
const OLD = { transnokoensis: ['lutchuensis lutchuensis'], cordifolia: ['cordifolia'], azalea: ['changii'] };
const CAND3 = window.CAND3 = {};
const okLic = l => /creativecommons.org\/(licenses\/by|publicdomain)|^(CC|by|cc0|pdm)/i.test(l || '');
async function gather3(n) {
  const list = [], seen = new Set(), add = c => { if (c.u && !seen.has(c.u)) { seen.add(c.u); list.push(c); } };
  const m = await js('https://api.gbif.org/v1/species/match?kingdom=Plantae&name=' + encodeURIComponent('Camellia ' + n)), key = m.usageKey;
  if (key && m.rank !== 'GENUS') for (const basis of ['HUMAN_OBSERVATION', 'LIVING_SPECIMEN', 'OBSERVATION', 'OCCURRENCE', 'MACHINE_OBSERVATION']) {
    const o = await js('https://api.gbif.org/v1/occurrence/search?mediaType=StillImage&limit=60&basisOfRecord=' + basis + '&taxonKey=' + key);
    for (const r of o.results || []) if (!m.synonym || new RegExp(n, 'i').test(r.scientificName + ' ' + (r.verbatimScientificName || ''))) for (const x of (r.media || []).slice(0, 3)) if (okLic(x.license || r.license)) add({ s: 'g', u: x.identifier, by: x.rightsHolder || x.creator || r.rightsHolder || r.recordedBy, lic: x.license || r.license, page: x.references || r.references || 'https://www.gbif.org/occurrence/' + r.key, set: r.datasetName || r.publisher || '' });
  }
  for (const q of OLD[n] || []) { const t = ((await js('https://api.inaturalist.org/v1/taxa?is_active=any&q=Camellia%20' + encodeURIComponent(q))).results || []).find(t => t.name === 'Camellia ' + q); if (t) { const o = await js('https://api.inaturalist.org/v1/observations?taxon_id=' + t.id + '&photo_license=' + LIC + '&order_by=votes&per_page=40'); for (const r of o.results || []) for (const p of (r.photos || []).slice(0, 2)) if (p.license_code) add({ s: 'i', u: p.url.replace('/square.', '/small.'), by: byOf(p), lic: p.license_code, page: 'https://www.inaturalist.org/photos/' + p.id, set: 'iNat ' + r.place_guess }); } }
  const v = await js('https://api.openverse.org/v1/images/?page_size=20&q=' + encodeURIComponent('"camellia ' + n + '"'), 2);
  for (const r of v.results || []) add({ s: 'o', u: r.thumbnail || r.url, by: r.creator, lic: r.license + ' ' + r.license_version, page: r.foreign_landing_url, set: r.source + ' ' + r.title, full: r.url });
  const c = await js('https://commons.wikimedia.org/w/api.php?origin=*&format=json&formatversion=2&action=query&prop=imageinfo&iiprop=url|mime|size&iiurlwidth=250&generator=search&gsrnamespace=6&gsrlimit=30&gsrsearch=' + encodeURIComponent('"Camellia ' + n + '"'));
  for (const p of (c.query || {}).pages || []) { const i = (p.imageinfo || [{}])[0]; if (/jpeg|png/.test(i.mime) && !(CAND[n] || []).some(x => x.id === p.pageid)) add({ s: 'c', id: p.pageid, u: i.thumburl, set: p.title.slice(5) }); }
  CAND3[n] = list;
}
async function gatherAll3() { W.end3 = 0; for (const n of NEED2) { try { await gather3(n); } catch (e) { W.log.push(n + ' ' + e); } await rest(400); } W.end3 = 1; }
const count3 = () => (W.end3 ? 'FINISHED ' : 'busy ') + Object.keys(CAND3).length + ' of ' + NEED2.length + ' log ' + W.log.length + ': ' + Object.entries(CAND3).filter(x => x[1].length).map(([n, l]) => n + ' ' + ['g', 'i', 'o', 'c'].map(s => l.filter(x => x.s === s).length).join('/')).join(', ');
async function rows3(names, per = 15, size = 120, from = 0) {
  const box = document.getElementById('sheet') || document.body.appendChild(Object.assign(document.createElement('div'), { id: 'sheet' })), urls = []; box.innerHTML = '';
  document.getElementById('out').style.cssText = 'height:16px;overflow:hidden;margin:0';
  for (const n of names) {
    const r = document.createElement('div'), l = document.createElement('canvas'), g = l.getContext('2d'); r.style.cssText = 'display:flex;height:' + (size + 3) + 'px'; l.width = 96; l.height = size; l.style.cssText = 'flex:none;width:96px;height:' + size + 'px'; g.font = 'bold 12px sans-serif'; g.fillText(n, 0, 12); g.fillText(String(CAND3[n].length), 0, 28); r.append(l);
    CAND3[n].slice(from, from + per).forEach(c => { const d = document.createElement('div'); d.style.cssText = 'flex:none;width:' + (size - 4) + 'px;height:' + (size - 4) + 'px;margin-right:2px;border:2px solid ' + { i: '#090', g: '#06c', o: '#c60', c: '#c0c' }[c.s] + ';background:center/cover url("' + c.u + '")'; r.append(d); urls.push(c.u); });
    box.append(r);
  }
  await Promise.race([Promise.all(urls.map(u => new Promise(r => { const i = new Image(); i.onload = i.onerror = r; i.src = u; }))), rest(20000)]); return 'SHOWN ' + names.join(' ');
}
