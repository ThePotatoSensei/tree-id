// Loads the open register in this page, to try the app's readers on it.
async function loadReg() {
  const url = 'https://zenodo.org/api/records/4305197/files/' + encodeURIComponent('Cultivars (tsv for bak)-The_Dataset_of_Camellia_Cultivar_Names_in_the_World.tsv') + '/content';
  const L = (await (await fetch(url)).text()).replace(/^\ufeff/, '').split(/\r?\n/).map(l => l.split('\t')), h = L[0], at = n => h.indexOf(n);
  window.REG = L.slice(1).filter(l => l.length === h.length).map(l => ({ id: l[at('CultivarId')], name: l[at('CultivarEpithet')], from: l[at('SpeciesOrCombination')], ja: l[at('JapaneseName')], hira: l[at('Hiragana')], mean: l[at('Meaning')], type: l[at('CultivarType')], text: l[at('DescriptionEn')], year: l[at('YearPublished')], land: l[at('Country')], pic: l[at('DefaultPhoto')] }));
  const ours = new Set([...NEED.map(n => String(n[0])), ...HAVE.map(String)]); window.NEW = REG.filter(r => r.pic && !ours.has(r.id));
  const count = f => Object.entries(NEW.reduce((m, r) => { const k = f(r); m[k] = (m[k] || 0) + 1; return m; }, {})).sort((a, b) => b[1] - a[1]).slice(0, 14).map(x => x.join(' ')).join(', ');
  return REG.length + ' rows, ' + REG.filter(r => r.pic).length + ' with a photo, new ones ' + NEW.length + '\nland: ' + count(r => r.land) + '\nfrom: ' + count(r => r.from) + '\ntype: ' + count(r => r.type) + '\nmeaning filled: ' + NEW.filter(r => r.mean).length + ' e.g. ' + NEW.filter(r => r.mean).slice(0, 12).map(r => r.name + '=' + r.mean).join('; ') + '\ntext length ' + NEW.reduce((s, r) => s + r.text.length, 0) + ', empty ' + NEW.filter(r => r.text.length < 40).length;
}
const some = (list, n, seed) => { let s = seed; const rnd = () => (s = (s * 16807) % 2147483647) / 2147483647, out = []; while (out.length < n) out.push(list[Math.floor(rnd() * list.length)]); return out; };
const texts = (n, seed) => some(NEW, n, seed).map(r => r.id + ' ' + r.name + ' [' + r.from + '] ' + r.text.slice(0, 700)).join('\n');
function tryFacts(list) {
  const t0 = performance.now(), n = {}, all = list.map(r => { const f = camFacts(r.text); for (const k in f) if (Array.isArray(f[k]) ? f[k].length : f[k]) n[k] = (n[k] || 0) + 1; return [r, f]; });
  window.TRIED = all; return list.length + ' in ' + Math.round(performance.now() - t0) + ' ms: ' + JSON.stringify(n);
}
const look = (key, n, seed) => some(TRIED.filter(([, f]) => Array.isArray(f[key]) ? f[key].length : f[key]), n, seed).map(([r, f]) => r.name + ': ' + (Array.isArray(f[key]) ? f[key].join(' + ') : f[key])).join('\n');
const odd = (key, test, n = 30) => { const l = TRIED.filter(([, f]) => f[key] && test(String(f[key]))); return l.length + '\n' + l.slice(0, n).map(([r, f]) => r.name + ': ' + f[key]).join('\n'); };
