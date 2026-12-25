// Wild camellias: names, places and descriptions from GBIF, pictures from iNaturalist and Commons.
const W = window.W = { sp: {}, log: [] };
const js = async (u, n = 5) => { for (let i = 0; i < n; i++) { try { const r = await fetch(u); if (r.ok) return await r.json(); if (r.status === 404) return {}; } catch {} await new Promise(f => setTimeout(f, 1200 * (i + 1))); } W.log.push(u); return {}; };
const G = 'https://api.gbif.org/v1/species';
async function names() {
  const m = await js(G + '/match?name=Camellia&rank=GENUS&kingdom=Plantae'), all = [];
  for (let o = 0; ; o += 300) { const j = await js(G + '/search?datasetKey=d7dddbf4-2cf0-4f39-9b2a-bb099caae36c&highertaxonKey=' + m.usageKey + '&rank=SPECIES&limit=300&offset=' + o); all.push(...(j.results || [])); if (!j.results || j.endOfRecords) break; }
  W.all = all; const st = {}; for (const t of all) st[t.taxonomicStatus] = (st[t.taxonomicStatus] || 0) + 1;
  return m.usageKey + ' ' + all.length + ' ' + JSON.stringify(st) + '\n' + all.filter(t => t.taxonomicStatus === 'ACCEPTED').map(t => t.canonicalName.replace('Camellia ', '')).sort().join(' ');
}
async function about(n) {
  const m = await js(G + '/match?strict=true&kingdom=Plantae&name=Camellia%20' + n), k = m.usageKey; if (!k) return n + ': nothing';
  const d = await js(G + '/' + k + '/descriptions?limit=50'), x = await js(G + '/' + k + '/distributions?limit=50');
  return n + ': ' + m.status + ' ' + m.scientificName + (m.acceptedUsageKey ? ' -> ' + m.species : '') + '\n  D ' + (d.results || []).map(r => (r.type || '') + '/' + (r.source || '').slice(0, 40) + '/' + r.description.replace(/<[^>]+>/g, '').slice(0, 400)).join('\n  D ') + '\n  X ' + (x.results || []).map(r => (r.locality || r.locationId || r.country) + (r.establishmentMeans ? '(' + r.establishmentMeans + ')' : '')).join(', ').slice(0, 300);
}
async function inat(n) { const j = await js('https://api.inaturalist.org/v1/taxa?q=Camellia%20' + n + '&is_active=any'); return n + ': ' + (j.results || []).slice(0, 5).map(t => t.name + ' ' + t.rank + ' ' + (t.is_active ? 'active' : 'old') + ' ' + t.observations_count + ' syn ' + (t.current_synonymous_taxon_ids || '')).join(' | '); }
async function comm(q) { const j = await js('https://commons.wikimedia.org/w/api.php?origin=*&format=json&formatversion=2&action=query&list=search&srnamespace=6&srlimit=30&srsearch=' + encodeURIComponent(q)); return q + ': ' + ((j.query || {}).search || []).map(r => r.title.slice(5)).join(' | '); }
const cors = async u => { try { const r = await fetch(u); return u + ' ' + r.status + ' ' + (await r.text()).length; } catch (e) { return u + ' no'; } };
