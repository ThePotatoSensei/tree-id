// ---- Favourites and playlists: kept on this device only ----
// They hold trees of the guide { k: "t", id }, camellias { k: "c", id } and your own finds { k: "f", id }.
// A camellia that doesn't come with the app keeps its facts in the item, as c.
const HEART = `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linejoin="round" aria-hidden="true"><path d="M12 20.300C6.500 16.600 3.500 13.300 3.500 9.500A4.500 4.500 0 0 1 12 7.300a4.500 4.500 0 0 1 8.500 2.200c0 3.800-3 7.100-8.500 10.800z"/></svg>`;
const ADDTO = `<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.900" stroke-linecap="round" aria-hidden="true"><path d="M3.500 6.500h15M3.500 12h9M3.500 17.500h6.500M17 12.500v8M13 16.500h8"/></svg>`;
let mylists = [], openList = "fav", editing = false;
let gather = null;          // the playlist that is being filled in the guide
function readLists() {
  let all = null;
  try { all = JSON.parse(localStorage.getItem("treeid-lists")); } catch {}
  mylists = Array.isArray(all) ? all.filter(l => l && l.id && Array.isArray(l.items)) : [];
  if (!mylists.some(l => l.id === "fav")) mylists.unshift({ id: "fav", items: [] });
}
readLists();
addEventListener("storage", e => { if (e.key === "treeid-lists") readLists(); });       // changed in another window
function saveLists() {
  let kept = true;
  try { localStorage.setItem("treeid-lists", JSON.stringify(mylists)); } catch { kept = false; }
  if (navigator.storage && navigator.storage.persist) navigator.storage.persist().catch(() => {});
  if (!kept) setTimeout(() => toast(T.nolists));          // after any other message
}
const listOf = id => mylists.find(l => l.id === id);
const titleOf = l => l.id === "fav" ? T.favourites : l.name;
const holds = (l, item) => l.items.some(x => x.k === item.k && x.id === item.id);
function flip(l, item) {
  const had = holds(l, item);
  if (had) l.items = l.items.filter(x => x.k !== item.k || x.id !== item.id); else l.items.push(item);
  saveLists();
  return !had;
}
function newList(name) {
  const l = { id: Date.now().toString(36) + Math.random().toString(36).slice(2, 5), name, items: [] };
  mylists.push(l);
  saveLists();
  return l;
}
// A find that was deleted leaves all playlists.
function dropFinds(gone) {
  for (const l of mylists) l.items = l.items.filter(x => x.k !== "f" || !gone(x.id));
  saveLists();
}
const isFind = x => !!x.result, isCam = x => !x.key && !x.result;
const LASTING = ["id", "name", "also", "from", "ja", "year", "land", "color", "second", "pattern", "form", "size", "season", "scent", "gone"];
function itemOf(x) {
  if (isFind(x)) return { k: "f", id: x.id };
  if (x.key) return { k: "t", id: x.key };
  if (CAM.has(x.id)) return { k: "c", id: x.id };
  const c = {}, p = x.photos[0];
  for (const field of LASTING) if (x[field]) c[field] = x[field];
  if (p) c.photos = [{ small: p.small, far: p.far, early: p.early, register: p.register, credit: p.credit, page: p.page, scan: p.scan }];
  return { k: "c", id: x.id, c };
}
// The trees, camellias and finds of a playlist.
const visitors = new Map();
function visitor(item) {
  if (!item.c) return null;
  if (!visitors.has(item.id)) visitors.set(item.id, { ...item.c, photos: (item.c.photos || []).map(p => ({ ...p })), wide: 1 });
  return visitors.get(item.id);
}
const contents = (l, finds) => l.items.map(item => item.k === "t" ? G.get(item.id) : item.k === "f" ? finds.find(f => f.id === item.id) : CAM.get(item.id) || visitor(item)).filter(Boolean);
async function gatherAll(some) {
  await loadGuide(); await updated;
  if (some.some(l => l.items.some(x => x.k === "c"))) await loadCamellias();
  try { return await store.list(); } catch { return []; }
}
const nameThing = x => isFind(x) ? nameOf(chosenTree(x)) : x.key ? x.names[prefs.lang] : x.name;
function openThing(x, from) {
  if (x.key) { opened = x.key; cameFrom = from; go("tree"); }
  else { flower = x; flowerFrom = from; go("camellia"); }
}

// The heart, and the button for the playlists, on every page of a tree or camellia.
function listButtons(x) {
  const box = el("div", null, "tools"), heart = button(null, "icon", () => { toast(flip(listOf("fav"), itemOf(x)) ? T.isfav : T.nofav); paint(); });
  const more = button(null, "icon", () => sheet(x, paint));
  const paint = () => {
    heart.setAttribute("aria-pressed", holds(listOf("fav"), itemOf(x)));
    more.setAttribute("aria-pressed", mylists.some(l => l.id !== "fav" && holds(l, itemOf(x))));
  };
  heart.innerHTML = HEART; more.innerHTML = ADDTO;
  heart.setAttribute("aria-label", T.favourites); more.setAttribute("aria-label", T.addtolist);
  paint();
  box.append(heart, more);
  return box;
}
// Choose the playlists for something, or make a new one. Without a thing it only makes a new one.
function sheet(x, changed) {
  const box = $("sheet"), inner = el("div");
  const draw = () => {
    const form = el("form", null, "typing"), input = el("input"), make = el("button", T.create, "solid");
    input.type = "text"; input.maxLength = 60; input.placeholder = T.listname; input.setAttribute("aria-label", T.listname); input.autocomplete = "off";
    make.type = "submit";
    form.append(input, make);
    form.onsubmit = e => {
      e.preventDefault();
      const name = input.value.trim();
      if (!name) return input.focus();
      const l = newList(name);
      if (!x) { box.close(); openList = l.id; return go("playlist"); }
      flip(l, itemOf(x));
      draw(); changed();
    };
    const rows = el("div", null, "picks");
    if (x) rows.append(...mylists.map(l => {
      const b = button(null, null, () => { flip(l, itemOf(x)); draw(); changed(); }), words = el("span", titleOf(l)), on = holds(l, itemOf(x));
      words.append(el("small", T.items(l.items.length)));
      b.append(words, el("i", on ? "✓" : ""));
      b.setAttribute("aria-pressed", on);
      return b;
    }));
    inner.replaceChildren(el("h2", x ? T.addtolist : T.newlist), ...(x ? [el("p", nameThing(x), "soft"), rows, el("h3", T.newlist)] : []), form, button(x ? T.done : T.cancel, "wide quiet", () => box.close()));
    if (!x) setTimeout(() => input.focus(), 60);
  };
  draw();
  box.replaceChildren(inner);
  if (!box.open) box.showModal();
}
$("sheet").onclick = e => { if (e.target === $("sheet")) $("sheet").close(); };

// ---- The playlists in the library, and one of them ----
function thingPicture(x) {
  if (isFind(x)) { const img = el("img"); img.src = x.thumb; img.alt = ""; return img; }
  return x.key ? treePicture(x) : camPicture(x, false, true);
}
function cover(l, things) {
  const box = el("div", null, "cover");
  if (!things.length) { box.classList.add("blank"); box.innerHTML = l.id === "fav" ? HEART : ADDTO; return box; }
  if (things.length > 3) box.classList.add("four");
  box.append(...things.slice(0, things.length > 3 ? 4 : 1).map(thingPicture));
  return box;
}
async function drawShelf() {
  const finds = await gatherAll(mylists), row = el("div", null, "row");
  row.append(...mylists.map(l => {
    const things = contents(l, finds), b = button(null, "find", () => { openList = l.id; places.playlist = 0; go("playlist"); });
    b.append(cover(l, things), el("span", titleOf(l), "n"), el("span", T.items(things.length), "d"));
    return b;
  }));
  const add = button(null, "find new", () => sheet(null)), plus = el("div", "+", "cover blank");
  add.append(plus, el("span", T.newlist, "n"));
  row.append(add);
  $("shelf").replaceChildren(el("h2", T.playlists), row);
}
async function drawPlaylist() {
  const l = listOf(openList), box = $("view-playlist"), top = el("div", null, "top"), own = l.id !== "fav";
  const finds = await gatherAll([l]);
  if (openList !== l.id || !listOf(l.id)) return;
  const things = contents(l, finds), trees = things.filter(x => !isCam(x)).length, quiz = playable(things);
  top.append(button("‹ " + T.library, "quiet", () => go("library")));
  if (things.length || own) {
    const b = button(editing ? T.done : T.edit, "quiet", () => { editing = !editing; drawPlaylist(); });
    b.setAttribute("aria-pressed", editing);
    top.append(b);
  }
  const title = el("h1", titleOf(l)), parts = [top, title];
  title.tabIndex = -1;
  if (editing && own) {
    const name = el("input", null, "rename");
    name.type = "text"; name.maxLength = 60; name.value = l.name; name.setAttribute("aria-label", T.listname); name.autocomplete = "off";
    name.onchange = () => { l.name = name.value.trim() || l.name; name.value = l.name; title.textContent = l.name; saveLists(); };
    name.onkeydown = e => { if (e.key === "Enter") name.blur(); };
    parts.push(name);
  }
  parts.push(el("p", things.length ? editing ? T.tapremove : [trees && T.trees(trees), things.length - trees && T.camellias(things.length - trees)].filter(Boolean).join(", ") : T.listempty, "soft"));
  if (!editing) {
    const acts = el("div", null, "acts");
    acts.append(button("+ " + T.sometrees, null, () => fill(l, "guide")), button("+ " + T.cam, null, () => fill(l, "camellias")));
    parts.push(acts);
    if (quiz.length > 1) parts.push(button(T.quizlist, "solid wide", () => begin(quiz, quiz)));
  }
  const grid = el("div", null, "grid");
  grid.append(...things.map(x => {
    const b = isFind(x) ? findButton(x, true, "playlist") : x.key ? treeTile(x, () => openThing(x, "playlist")) : camTile(x, true);
    if (editing) {
      b.onclick = () => { flip(l, itemOf(x)); drawPlaylist(); };
      b.querySelector(".ok")?.remove();
      b.append(el("span", "×", "ok off"));
      b.setAttribute("aria-label", T.takeout(nameThing(x)));
    }
    return b;
  }));
  parts.push(grid);
  if (editing && own) parts.push(button(T.dellist, "wide danger", () => {
    if (!confirm(T.dellistsure(l.name))) return;
    mylists = mylists.filter(other => other !== l);
    saveLists(); go("library");
  }));
  box.replaceChildren(...parts);
  // Photographs of varieties that were added before the server had looked for them.
  for (const c of things.filter(x => isCam(x) && x.wide && !x.photos.length)) {
    await askPhotos(c);
    if (shown !== "playlist" || openList !== l.id) return;
    if (!c.photos.length) continue;
    const at = l.items.findIndex(x => x.k === "c" && x.id === c.id), b = [...grid.children].find(b => b.camellia === c);
    if (at >= 0) { l.items[at] = itemOf(c); saveLists(); }
    if (b) b.querySelector("img").replaceWith(camPicture(c));
  }
}

// Fills a playlist: in the guide and among the camellias, every tap adds or removes one.
function fill(l, where) {
  gather = l.id; whole(); camWords = ""; Object.assign(camFilter, { color: "", form: "", more: "" }); places.camellias = 0;
  go(where);
}
function tick(b, on) {
  b.querySelector(".ok")?.remove();
  if (on) b.append(el("span", "✓", "ok"));
  b.setAttribute("aria-pressed", on);
}
// Makes a tile add to the playlist instead of opening its page.
function collect(b, x) {
  const l = listOf(gather);
  tick(b, holds(l, itemOf(x)));
  b.onclick = () => { tick(b, flip(l, itemOf(x))); drawGather(); };
}
function drawGather() {
  const l = gather && listOf(gather), bar = $("gather");
  bar.hidden = !l;
  document.body.classList.toggle("gathering", !!l);
  if (!l) return;
  const words = el("span", titleOf(l));
  words.append(el("small", T.items(l.items.length)));
  bar.replaceChildren(words, button(T.done, "solid", () => { openList = l.id; go("playlist"); }));
}
