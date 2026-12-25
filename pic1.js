async function photosOf() {
  const t = await (await fetch('https://zenodo.org/api/records/4305197/files/' + encodeURIComponent('Cultivars (tsv for bak)-The_Dataset_of_Camellia_Cultivar_Names_in_the_World.tsv') + '/content')).text();
  R.def = new Map(); const hosts = {}; let all = 0;
  for (const l of t.split('\n').slice(1)) { const c = l.split('\t'); if (c.length !== 18) continue; if (c[14]) { all++; hosts[c[14].replace(/\/Upload.*/, '')] = (hosts[c[14].replace(/\/Upload.*/, '')] || 0) + 1; } R.def.set(c[0], [c[14], c[15], c[1]]); }
  const got = NEED.filter(n => (R.def.get(n[0]) || [])[0]);
  R.got = got;
  return all + ' in the dataset have a photo; of ours ' + got.length + ' of ' + NEED.length + '; hosts ' + JSON.stringify(hosts) + '; ' + got.slice(0, 4).map(n => R.def.get(n[0]).join(' ')).join(' | ');
}
const tryImage = (url, ms = 15000) => new Promise(done => { const i = new Image(), t = performance.now(); i.referrerPolicy = 'no-referrer'; const end = x => done(x + ' ' + Math.round(performance.now() - t) + 'ms'); i.onload = () => end('ok ' + i.naturalWidth + 'x' + i.naturalHeight); i.onerror = () => end('failed'); setTimeout(() => end('slow'), ms); i.src = url; });
async function probe() {
  const u = R.def.get(R.got[0][0])[0], path = u.replace(/^.*\/Upload/, '/Upload'), res = [];
  for (const host of ['https://file3.iflora.cn', 'https://file.iflora.cn', 'https://camellia.iflora.cn', 'https://dna.iflora.cn:10001']) for (const size of ['T', 'S', 'M', 'L', 'O']) { if (host !== 'https://file3.iflora.cn' && size !== 'T' && size !== 'S') continue; const x = host + path.replace(/\/[A-Z]\/(?=[^/]+$)/, '/' + size + '/'); res.push(x.slice(0, 80) + ' ' + await tryImage(x)); }
  let cors; try { const r = await fetch('https://camellia.iflora.cn/Cutivars/Detail?latin=Otome'); cors = 'page readable ' + r.status; } catch (e) { cors = 'page not readable from another site'; }
  return res.join('\n') + '\n' + cors;
}
