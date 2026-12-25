// shows the register's photo lists one under the other, one every few seconds as its robots.txt asks
window.COLS = {};
function show(from, n, high) {
  document.body.style.margin = '0'; document.body.style.width = '1900px';
  let holder = document.getElementById('lists'); if (holder) holder.remove();
  holder = document.createElement('div'); holder.id = 'lists'; holder.style.cssText = 'width:1900px;background:#fff';
  document.body.prepend(holder);
  const todo = (window.TODO || NEED).slice(from, from + n), H = high || 300; let i = 0; COLS = { done: 0, all: todo.length };
  const next = () => {
    if (i >= todo.length) return;
    const row = document.createElement('div'); row.style.cssText = 'height:' + H + 'px;overflow:hidden;border-top:2px solid #f00;position:relative;box-sizing:border-box';
    const f = document.createElement('iframe'); f.style.cssText = 'border:0;width:1900px;height:' + (H - 2) + 'px;display:block'; f.scrolling = 'no';
    f.referrerPolicy = 'no-referrer'; f.onload = () => { COLS.done++; document.title = COLS.done + '/' + COLS.all; };
    f.src = 'https://camellia.iflora.cn/Cutivars/SearchPhotosList?latin=' + encodeURIComponent(todo[i][1]) + '&page=1';
    row.append(f); holder.append(row); i++; setTimeout(next, 5200);
  };
  next(); return 'started ' + todo.length;
}
