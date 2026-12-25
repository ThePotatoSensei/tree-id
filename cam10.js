Object.assign(OVER, { 'Chandleri': { col: 'red', two: 'white', pat: 'b' }, 'Tarōkaja': { col: 'pink' }, 'Softly': { col: 'pale' }, "Wark's White Single": { form: '1' }, 'Weroona': { col: 'white', two: 'pink', pat: 'e', form: '1' },
  'Faith': { form: 'p' }, 'Kagirohi': { form: 'p' }, 'November Pink': { col: 'pink' }, 'Anticipation': { col: 'pink' } });
const LETTER = { white: 'w', pale: 'l', pink: 'p', red: 'r', dark: 'd', yellow: 'y', purple: 'v' };
function finish() {
  const lw = by('Leucantha'), tw = by('Tricolor White'); R.also = new Map();
  if (R.pick.has(lw)) { R.pick.set(tw, R.pick.get(lw)); R.pick.delete(lw); R.park.delete(lw); R.park.add(tw); R.also.set(tw, 'Leucantha'); }
  for (const n of ['Happy Higo', 'Yamato-nishiki (Higo)']) R.pick.delete(R.reg.findIndex(r => r.name === n));
  const ak = by('Akashigata'); if (R.pick.has(ak)) R.pick.set(ak, R.pick.get(ak).slice().reverse());
  for (const p of PARK) { const r = lookup(p); if (r && r[1] === 'syn') R.also.set(r[0], (R.also.has(r[0]) ? R.also.get(r[0]) + ', ' : '') + p); }
  R.final = [...new Set([...R.pick.keys(), ...R.park])].sort((a, b) => plain(R.reg[a].name) < plain(R.reg[b].name) ? -1 : 1);
  R.rows = R.final.map(i => { const r = R.reg[i], f = fact(i), c = s => String(s || '').replace(/[|~"\s]+/g, ' ').trim(); return [r.id, c(r.name), c(R.also.get(i)), c(r.from).replace(/^C\. /, '').replace(/ C\. /g, ' '), c(r.ja), c(r.year), c(f.land || r.land), LETTER[f.col] || '', f.pat ? LETTER[f.two] || '' : '', f.pat, f.form, f.size, f.season, f.scent, R.park.has(i) ? 'y' : '', (R.pick.get(i) || []).join(',')].join('|'); });
  return R.rows.length + ' rows, ' + R.rows.join('~').length + ' chars, ' + R.pick.size + ' with photos';
}
async function sum(text) { return [...new Uint8Array(await crypto.subtle.digest('SHA-256', new TextEncoder().encode(text)))].slice(0, 6).map(x => x.toString(16).padStart(2, '0')).join(''); }
async function part(a, b) { const t = R.rows.slice(a, b).join('~'); return 'BEGIN' + await sum(t) + '=' + t + '=END'; }
