window.P2 = "384:1;387:1;390:1;392:1;393:1;396:1,2;398:1;399:1;401:1,3,2;403:1"; window.P3 = "1:1;8:2;11:1;12:1;16:1;18:1;22:2";
async function more(i, from = 0, n = 24) {
  const W = 1880, cw = W / 8, ch = 200, list = ranked(i).slice(from, from + n), g = (cv.width = W, cv.height = Math.ceil(list.length / 8) * (ch + 16), cv.getContext('2d')); g.fillStyle = '#fff'; g.fillRect(0, 0, W, cv.height); g.font = '12px sans-serif'; g.fillStyle = '#000';
  await Promise.all(list.map(async ([, id], q) => { await wait(q * 80); const x = (q % 8) * cw, y = Math.floor(q / 8) * (ch + 16); g.fillText(from + q + 1, x + 2, y + 12); try { const b = await createImageBitmap(await (await fetch(R.info[id].t)).blob()), s = Math.min((cw - 4) / b.width, ch / b.height); g.drawImage(b, x, y + 15, b.width * s, b.height * s); } catch {} }));
  return 'more ready ' + ranked(i).length;
}
const by = name => R.byName.get(tight(name))[0];
window.OVER = window.OVER || {};
function fact(i) {
  const r = R.reg[i], a = read(r), b = readCn({ cn: (r.cn || '').replace(/《[^》]*》/g, '').replace(/红山茶|云南山茶|山茶/g, '') });
  if (/incomplete[\s-]+double/i.test(r.en) && (!a.form || a.form === 'd')) a.form = 's';
  if (!a.form || a.form === 'd') a.form = b.form || a.form;
  if (!a.col) a.col = b.col || '';
  if (/alba|white|bianc|shiro|snow|blanc/i.test(r.name) && b.col === 'white' && a.col !== 'white') { a.two = a.col; a.col = 'white'; }
  if (!a.pat || a.two === a.col) a.two = '';
  return Object.assign(a, OVER[r.name] || {});
}
function gaps() { return [...R.pick.keys()].filter(i => { const f = fact(i); return !f.col || !f.form; }).map(i => { const f = fact(i); return R.reg[i].name + ' [' + f.col + ' ' + f.form + '] ' + R.reg[i].en.slice(0, 260); }).join('\n'); }
function texts(names) { return names.map(n => { const r = R.reg[by(n)]; return r.name + ' ' + JSON.stringify(fact(by(n))) + ' <= ' + r.en.slice(0, 700); }).join('\n\n'); }
