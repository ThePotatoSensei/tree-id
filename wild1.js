// Candidate photos of the wild camellias, with a free licence.
const NAMES = 'chrysanthoides micrantha impressinervis petelotii euphlebia fascicularis huana flavida indochinensis pingguoensis tachangensis grandibracteata kwangsiensis taliensis crassicolumna gymnogyna costata leptophylla fangchengensis ptilophylla sinensis longipedicellata hekouensis gracilipes longissima amplexifolia pilosperma gilbertii parviflora xanthochroma stuartiana forrestii crassipes cuspidata viridicalyx glabricostata longicalyx synaptica costei tsaii lutchuensis rosthorniana euryoides trichoclada fraterna transarisanensis tsingpienensis cupiformis elongata punctata lawii villicarpa assimiloides candida caudata salicifolia melliana cordifolia pubifurfuracea yunnanensis tenii szechuanensis paucipunctata gaudichaudii granthamiana crapnelliana furfuracea wardii szemaoensis pachyandra mileensis pubipetala luteoflora tuberculata pyxidiacea anlungensis ilicifolia rhytidocarpa parvimuricata hongkongensis azalea subintegra chekiangoleosa japonica semiserrata edithae saluenensis pitardii reticulata polyodonta mairei grijsii fluviatilis drupifera oleifera kissii brevistyla transnokoensis minutiflora yuhsienensis nitidissima maliflora handelii vietnamensis irrawadiensis formosensis assamica sasanqua hiemalis vernalis uraku rusticana rosiflora amplexicaulis hengchunensis puniceiflora tenuiflora miyagii confusa assimilis flava tonkinensis hakodae krempfii piquetiana dormoyana inusitata cattienensis bugiamapensis yokdonensis oligophlebia rosmannii dalatensis dilinhensis longii luteocerata crassiphylla aurea hirsuta phanii tamdaoensis cucphuongensis ninhii murauchii megasepala corallina intermedia chinmeiae nokoensis chuongtsoensis hiemalis'.split(' ').filter((n, i, a) => a.indexOf(n) === i);
const LIC = 'cc0,cc-by,cc-by-nc,cc-by-sa,cc-by-nc-sa,cc-by-nd,cc-by-nc-nd', CAND = window.CAND = {};
const rest = ms => new Promise(r => setTimeout(r, ms));
const byOf = p => (p.attribution || '').replace(/^\(c\) /, '').replace(/, (?:some|no|all) rights reserved.*$/, '').replace(/ \(CC.*$/, '');
async function gather(n) {
  const list = [], add = p => { if (p && p.license_code && p.url && !list.some(x => x.id === p.id && x.s === 'i')) { const m = p.url.match(/photos\/(\d+)\/\w+\.(\w+)/); if (m) list.push({ s: 'i', id: p.id, ext: m[2], lic: p.license_code, by: byOf(p), u: 'https://inaturalist-open-data.s3.amazonaws.com/photos/' + m[1] + '/small.' + m[2] }); } };
  const t = ((await js('https://api.inaturalist.org/v1/taxa?q=Camellia%20' + n + '&is_active=true')).results || []).find(t => t.name === 'Camellia ' + n || t.name === 'Camellia × ' + n || t.name.endsWith(' ' + n)); await rest(500);
  if (t) {
    const full = ((await js('https://api.inaturalist.org/v1/taxa/' + t.id)).results || [])[0]; await rest(500);
    for (const x of (full && full.taxon_photos) || []) add(x.photo);
    for (const extra of ['&term_id=12&term_value_id=13', '']) if (list.length < 14) { const o = await js('https://api.inaturalist.org/v1/observations?taxon_id=' + t.id + '&photo_license=' + LIC + '&order_by=votes&per_page=20' + extra); await rest(500); for (const r of o.results || []) add((r.photos || [])[0]); }
  }
  const api = 'https://commons.wikimedia.org/w/api.php?origin=*&format=json&formatversion=2&action=query&prop=imageinfo&iiprop=url|mime|size&iiurlwidth=250&', c = [];
  for (const q of ['generator=categorymembers&gcmtype=file&gcmlimit=40&gcmtitle=Category:Camellia%20' + n, 'generator=search&gsrnamespace=6&gsrlimit=25&gsrsearch=' + encodeURIComponent('intitle:"Camellia ' + n + '"')])
    for (const p of ((await js(api + q)).query || {}).pages || []) { const i = (p.imageinfo || [{}])[0]; if (/jpeg|png/.test(i.mime) && Math.min(i.width, i.height) > 400 && !/illustr|herbar|plate|curtis|\bmap\b|specimen/i.test(p.title) && !c.some(x => x.id === p.pageid)) c.push({ s: 'c', id: p.pageid, t: p.title.slice(5), u: i.thumburl }); }
  CAND[n] = [...c.slice(0, 14), ...list.slice(0, 16)];
}
async function gatherAll() { W.end = 0; for (const n of NAMES) { if (!CAND[n]) try { await gather(n); } catch (e) { W.log.push(n + e); } } W.end = 1; }
const state = () => (W.end ? 'FINISHED ' : 'busy ') + Object.keys(CAND).length + ' of ' + NAMES.length + ' log ' + W.log.length;
const counts = () => NAMES.map(n => n + ':' + (CAND[n] || []).length).join(' ');
// One row per species: the number under each photo is its place in the list.
async function rows(from, to, per = 15, size = 120) {
  const box = document.getElementById('sheet') || document.body.appendChild(Object.assign(document.createElement('div'), { id: 'sheet' }));
  document.getElementById('out').style.cssText = 'height:16px;overflow:hidden;margin:0'; const list = NAMES.filter(n => (CAND[n] || []).length).slice(from, to);
  box.innerHTML = list.map(n => '<div style="display:flex;height:' + (size + 3) + 'px;font:bold 12px sans-serif"><div style="width:96px;overflow:hidden">' + n + '<br>' + CAND[n].length + '</div>' + CAND[n].slice(0, per).map((c, i) => '<div style="position:relative;margin-right:2px"><img referrerpolicy="no-referrer" src="' + c.u + '" style="width:' + size + 'px;height:' + size + 'px;object-fit:cover"><b style="position:absolute;left:0;top:0;background:#fff;padding:0 3px">' + i + c.s + '</b></div>').join('') + '</div>').join('');
  await Promise.race([Promise.all([...box.querySelectorAll('img')].map(i => i.complete ? 0 : new Promise(r => { i.onload = i.onerror = r; }))), rest(25000)]);
  return 'SHOWN ' + list.join(' ');
}
