Object.assign(OVER, {
  'Adolphe Audusson': { form: 's' }, 'C. M. Hovey': { form: 'f' }, 'Granthamiana': { col: 'white', form: '1', size: 'V' }, 'Tafuku-benten': { col: 'red', two: 'white', pat: 'e' },
  'Mercury Supreme': { col: 'red', two: 'white', pat: 'b', form: 's' }, 'Egao Corkscrew': { col: 'pink' }, 'Merrillees': { col: 'white', form: 'p' }, 'Jenefer Carlyon': { col: 'pink' }, 'Imbricata Rubra': { col: 'red' },
  'Beverley Caffin Rosea': { form: 's' }, 'Auguste Delfosse': { form: 'f' }, 'Ezo-nishiki': { form: '1' }, 'Tieguanyin': { col: 'white', two: '', pat: '', form: '1' }, 'Xueling Baozhu': { col: 'white', form: 's' },
  'Benibana-cha': { col: 'pink', two: '', form: '1' }, 'Peach Blossom': { form: 's' }, 'Tricolor Imbricata Plena': { col: 'pink', two: 'white', pat: 's', form: 'f' }, 'Elegans': { col: 'pink' }, 'Mathotiana': { col: 'red', form: 'f' },
  'Adelina Patti': { two: 'white', pat: 'e' }, 'Hagoromo': { land: 'Japan' }, 'Anemoniflora': { land: 'China' }, 'Alba Plena': { land: 'China' }, 'Akebono': { land: 'Japan' },
});
const moveTo = (from, to) => { const a = by(from), b = R.reg.findIndex(r => r.name === to); if (R.pick.has(a) && b >= 0) { R.pick.set(b, R.pick.get(a)); R.pick.delete(a); } return b; };
function settle() {
  const m = [['Coronation', 'Coronation (US)'], ['Shishigashira', 'Shishigashira (hiemalis)'], ['Survivor', 'Survivor (Parks)'], ['Swan Lake', 'Swan Lake (Monrovia)'], ['Yamato-nishiki', 'Yamato-nishiki (Higo)']].map(x => moveTo(...x));
  for (const n of ['Cohen Stuart', 'Kyō-nishiki']) R.pick.delete(by(n));
  R.final = [...new Set([...R.pick.keys(), ...R.park])].sort((a, b) => plain(R.reg[a].name) < plain(R.reg[b].name) ? -1 : 1);
  R.shown = R.final.filter(i => R.pick.has(i));
  const w = lookup('Tricolor White');
  return m + ' final ' + R.final.length + ' with photos ' + R.shown.length + ' photos ' + [...R.pick.values()].flat().length + ' | Tricolor White: ' + (w ? R.reg[w[0]].name + ' ' + JSON.stringify(fact(w[0])) + R.reg[w[0]].en.slice(0, 200) : 'none') + ' | not jpeg: ' + [...R.pick].flatMap(([i, ids]) => ids.filter(id => !/\.jpe?g/i.test(R.info[id].t)).map(() => R.reg[i].name));
}
async function check(from, n = 60) {
  const per = 12, W = 1880, cw = W / per, ch = 140, part = R.shown.slice(from, from + n), g = (cv.width = W, cv.height = Math.ceil(part.length / per) * (ch + 30), cv.getContext('2d')); g.fillStyle = '#fff'; g.fillRect(0, 0, W, cv.height); g.font = '12px sans-serif'; g.fillStyle = '#000';
  const jobs = part.map((i, k) => async () => { const x = (k % per) * cw, y = Math.floor(k / per) * (ch + 30), f = fact(i); g.fillText(R.reg[i].name.slice(0, 24), x + 2, y + 11); g.fillText([f.col, f.pat ? f.two + ' ' + f.pat : '', f.form, f.size].join(' '), x + 2, y + 24); for (let t = 0; t < 4; t++) { try { const b = await createImageBitmap(await (await fetch(R.info[R.pick.get(i)[0]].t)).blob()), s = Math.min((cw - 4) / b.width, ch / b.height); g.drawImage(b, x, y + 28, b.width * s, b.height * s); return; } catch { await wait(1500 * (t + 1)); } } });
  await Promise.all([0, 1, 2, 3].map(async () => { while (jobs.length) { await jobs.shift()(); await wait(60); } }));
  return 'check ' + from + ' ready';
}
