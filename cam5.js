const walkApi = commons; commons = p => p.cmtitle ? {} : walkApi(p);       // ends the walk
async function hunt(list) {
  R.hunted = R.hunted || new Set(); let n = 0, got = 0;
  for (const i of list) {
    if (R.hunted.has(i)) continue;
    const name = R.reg[i].name.replace(/ \(.*\)$/, ''), key = tight(name);
    const j = await commons({ list: 'search', srnamespace: 6, srlimit: 20, srprop: 'snippet', srsearch: 'camellia "' + name.replace(/"/g, '') + '"' });
    R.hunted.add(i); n++;
    for (const f of ((j.query || {}).search || [])) {
      const text = f.title.slice(5) + ' ' + f.snippet.replace(/<[^>]+>/g, '');
      if (!/\.(jpe?g|png|webp)$/i.test(f.title) || !tight(text).includes(key)) continue;
      if (!R.hits.has(i)) { R.hits.set(i, new Map()); got++; }
      if (!R.hits.get(i).has(f.pageid)) R.hits.get(i).set(f.pageid, [f.title.slice(5), 'search', 'name']);
    }
    R.hunt = n + ' of ' + list.length + ' looked for, ' + got + ' more with photos, errors ' + R.errors;
  }
  R.hunt = 'DONE ' + R.hunt;
}
// ---- Sheets of thumbnails ----
async function infos() {
  R.info = R.info || {}; const ids = [...new Set([...R.hits.values()].flatMap(m => [...m.keys()]))].filter(id => !R.info[id]);
  for (let k = 0; k < ids.length; k += 50) {
    const j = await commons({ pageids: ids.slice(k, k + 50).join('|'), prop: 'imageinfo', iiprop: 'url|size|extmetadata', iiurlwidth: 250, iiextmetadatafilter: 'LicenseShortName|ImageDescription' });
    for (const p of ((j.query || {}).pages || [])) { const x = (p.imageinfo || [])[0]; if (x) R.info[p.pageid] = { t: x.thumburl, w: x.width, h: x.height, l: ((x.extmetadata || {}).LicenseShortName || {}).value || '', d: (((x.extmetadata || {}).ImageDescription || {}).value || '').replace(/<[^>]+>/g, ' ') }; }
    R.infos = Object.keys(R.info).length + ' of ' + (Object.keys(R.info).length + ids.length - k - 50);
  }
  R.infos = 'DONE ' + Object.keys(R.info).length;
}
const FREE = /^(cc0|cc by|cc-by|public domain|pd|attribution|no restrictions|cc sa)/i;
// Best photos first: matched by category or quoted name, big enough, not a leaf, label or whole plant.
function ranked(i) {
  return [...R.hits.get(i)].filter(([id]) => R.info[id] && FREE.test(R.info[id].l) && Math.min(R.info[id].w, R.info[id].h) >= 500).map(([id, [title, how]]) => {
    const s = (how === 'cat' ? 2 : how === 'quoted' ? 3 : how === 'words' ? 1 : 0) - (/label|sign|schild|habit|\bplant\b|tree|leaf|leaves|bud|fruit|bark|poster|botanical register|illustration|plate|btv1|horticole|abbildung|iconograph/i.test(title) ? 4 : 0) + (/flower|bl[üu]te|fiore|fleur|bloom/i.test(title) ? .5 : 0);
    return [s, id, title, how];
  }).sort((a, b) => b[0] - a[0]);
}
async function sheet(list, from, n = 60, each = 3) {
  const per = 4, W = 1880, cw = W / per / each, rowsN = Math.ceil(n / per), ch = 128; cv.width = W; cv.height = rowsN * (ch + 18); const g = cv.getContext('2d'); g.fillStyle = '#fff'; g.fillRect(0, 0, W, cv.height); g.font = '12px sans-serif';
  out.textContent = ''; const part = list.slice(from, from + n), jobs = [];
  part.forEach((i, k) => {
    const x0 = (k % per) * W / per, y0 = Math.floor(k / per) * (ch + 18), f = facts(R.reg[i]), photos = ranked(i).slice(0, each);
    g.fillStyle = '#000'; g.fillText((from + k) + ' ' + R.reg[i].name.slice(0, 30) + ' [' + [f.col, f.two].filter(Boolean).join('+') + ' ' + f.pat + ' ' + f.form + ' ' + f.size + ']', x0 + 2, y0 + 12);
    photos.forEach(([, id], q) => jobs.push(async () => { for (let t = 0; t < 4; t++) { try { const b = await createImageBitmap(await (await fetch(R.info[id].t)).blob()); const s = Math.min((cw - 3) / b.width, ch / b.height); g.drawImage(b, x0 + q * cw, y0 + 16, b.width * s, b.height * s); return; } catch { await wait(1500 * (t + 1)); } } R.errors++; }));
  });
  await Promise.all([0, 1, 2, 3].map(async () => { while (jobs.length) { await jobs.shift()(); await wait(60); } }));
  return 'sheet ' + from + ' ready ' + part.length;
}
