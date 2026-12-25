// Collects camellia varieties from the open register dataset and looks for free photos of them.
document.body.innerHTML = '<input id=box style="width:900px" aria-label="Command box"><pre id=out style="font:12px monospace;white-space:pre-wrap">ready</pre><canvas id=cv></canvas>';
const wait = ms => new Promise(r => setTimeout(r, ms)), out = document.getElementById('out'), cv = document.getElementById('cv');
const R = window.R = { errors: 0, rows: [], cats: {}, files: {} };
document.getElementById('box').onkeydown = async e => { if (e.key !== 'Enter') return; const t = e.target.value; out.textContent = 'working'; try { const v = await (0, eval)(t); out.textContent = typeof v === 'string' ? v : JSON.stringify(v); } catch (x) { out.textContent = 'ERROR ' + x; } };
let gate = Promise.resolve();
const turn = () => gate = gate.then(() => wait(500));
async function commons(params) {
  const body = new URLSearchParams({ format: 'json', formatversion: 2, action: 'query', ...params });
  for (let i = 0; i < 6; i++) {
    await turn();
    try { const r = await fetch('https://commons.wikimedia.org/w/api.php?origin=*', { method: 'POST', body }); if (r.ok) { const j = await r.json(); if (!j.error) return j; } else if (r.status === 429) await wait(20000); } catch {}
    R.errors++; await wait(2000 * (i + 1));
  }
  return {};
}
async function register() {
  const url = 'https://zenodo.org/api/records/4305197/files/' + encodeURIComponent('Cultivars (tsv for bak)-The_Dataset_of_Camellia_Cultivar_Names_in_the_World.tsv') + '/content';
  const text = await (await fetch(url)).text(), lines = text.split(/\r?\n/), head = lines[0].split('\t');
  R.text = text; R.head = head; R.lines = lines.length;
  return head.join(' | ') + ' :: ' + lines.length + ' lines, ' + text.length + ' chars\n' + lines.slice(1, 5).join('\n').slice(0, 5000);
}
async function members(title, type) {
  const all = []; let more = {};
  do { const j = await commons({ list: 'categorymembers', cmtitle: 'Category:' + title, cmtype: type, cmlimit: 500, ...more }); all.push(...((j.query || {}).categorymembers || [])); more = j.continue; } while (more);
  return all;
}
