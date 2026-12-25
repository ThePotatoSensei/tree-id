function sheet(list, w = 230) {
  document.getElementById('sheet')?.remove();
  const s = document.createElement('div'); s.id = 'sheet'; s.style.cssText = 'display:flex;flex-wrap:wrap;gap:4px;font:12px sans-serif';
  for (const [words, url] of list) { const d = document.createElement('div'), i = document.createElement('img'); d.style.width = w + 'px'; i.referrerPolicy = 'no-referrer'; i.style.cssText = 'width:' + w + 'px;height:' + w + 'px;object-fit:contain;background:#eee'; i.src = url; d.append(i, words); s.append(d); }
  document.body.append(s); return 'shown ' + list.length;
}
const f = (n, d, g, x = 'jpg') => `https://file${n}.iflora.cn/Upload/${d}/T/${g}.${x}`;
const SAMPLE = [
  ['Haru-no-utena, book (default)', f(2, '2019/4/11', '6a049780-d659-43b0-885f-46c8b18057ac')], ['Haru-no-utena, sarah', f(3, '2026/2/22', '788262af-fa6a-4e75-acb8-d4aa358b39e8', 'jpeg')], ['Haru-no-utena, sarah 4', f(2, '2026/2/22', '4abe618b-b926-4136-b9e4-f4dbf989b0ed', 'jpeg')], ['Haru-no-utena, no name', f(3, '2025/7/26', '79be5a2f-b073-4bc0-bb1c-820efa882371')],
  ['Koto-no-kaori, Yves Chapel', f(3, '2021/1/14', 'ccc7923b-c339-4a7b-8844-f353304c4f7d', 'JPG')], ['Koto-no-kaori, Takano', f(2, '2021/4/8', '9b2a5b23-695d-4e9d-a27c-49d034bd001f', 'JPG')], ['Confucius, book (default)', f(3, '2019/4/10', '21d093f9-488c-46a5-959f-16be74befa7d')], ['Confucius, Yves Chapel', f(2, '2024/2/5', 'c4a774db-bc7f-4817-ba78-7c5c9cab932b', 'JPG')],
  ['Confucius, Robyn Tillman', f(3, '2023/8/15', '34c709da-57d4-4195-acae-fda9ac6b237a', 'JPG')], ['San Dimas, Yves Chapel', f(4, '2021/1/21', '6bdc4d84-500a-4fd0-9c3a-51ce55ee9f70')], ['San Dimas, Tillman', f(4, '2023/8/15', '892df588-c525-4396-87a1-d333821bc900', 'JPG')], ['Elphinstoniana, Berlese 1841', f(1, '2021/1/20', '6d26d3e9-22d9-4fe5-b7ab-a3bee3101468')],
  ['Buddy, book', f(2, '2019/4/10', '60804e5c-f942-4055-8719-22d83d578b7c')], ['Buddy, book 2', f(2, '2019/4/10', '2c1fc48d-3738-4feb-948e-fb35aa04c51e')], ['Ninfa del Tebro, Motta', f(2, '2021/1/20', '7ebeb0df-29b4-490a-8621-018c1de5dbcb')], ['Ace of Hearts, ACS', f(4, '2023/2/26', 'e063df39-75fa-410e-80f2-5a39632324b6')], ['Ace of Hearts, Stephens', f(3, '2022/6/13', 'bb68630c-e3d6-449e-b442-ad022b6eb321')]];
async function names() { window.R = {}; await photosOf(); const bad = [...NEED, ...(window.HAVE || [])].filter(n => (R.def.get(String(n[0])) || [])[2] !== n[1]).map(n => n[0] + ' ' + n[1] + ' <> ' + (R.def.get(String(n[0])) || [])[2]); return bad.length + ' differ of ' + (NEED.length + (window.HAVE || []).length) + ': ' + bad.join(' | '); }
