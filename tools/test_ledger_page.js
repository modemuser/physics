// A stand-in page for the ledger page's one script (tools/test_ledger_page.py runs it: node -e <this> <the script>):
// one tile and one row, the chips and the box. The script must open the entry the address names, filter by kind
// and by text, hide a group left empty, and lift the filter when a link lands on a hidden entry.
const js = process.argv[1];
function el(tag, cls, attrs, text, kids) {
  const e = { tagName: tag, cls: cls, attrs: attrs || {}, textContent: text || '', hidden: false, open: false,
    kids: kids || {}, on: {}, value: '', scrolled: 0,
    classList: { contains: c => e.cls.indexOf(c) >= 0, add: c => e.cls.push(c) },
    getAttribute: k => (k in e.attrs ? e.attrs[k] : null), setAttribute: (k, v) => { e.attrs[k] = v; },
    addEventListener: (k, f) => { e.on[k] = f; },
    querySelector: s => (e.kids[s] || [null])[0], querySelectorAll: s => e.kids[s] || [],
    scrollIntoView: () => { e.scrolled += 1; } };
  return e;
}
const more = el('DETAILS', ['led-more']);
const tile = el('ARTICLE', ['led-tile', 'led-set'], { 'data-kind': 'put in' }, 'tick_element nine reflections', { details: [more] });
const row = el('DETAILS', ['led-row', 'led-set'], { 'data-kind': 'given' }, 'eps the unit');
const g1 = el('SECTION', ['led-group'], {}, '', { '.led-set': [tile] });
const g2 = el('SECTION', ['led-group'], {}, '', { '.led-set': [row] });
const chips = ['', 'put in', 'given'].map(k => el('BUTTON', ['led-chip'], { 'data-kind': k }));
const box = el('INPUT', ['led-search']); box.hidden = true;
const none = el('P', ['led-none']); none.hidden = true;
const bar = el('SECTION', [], {}, '', { '.led-chip': chips, '.led-search': [box], '.led-none': [none] });
const root = el('HTML', []);
const ids = { 'led-filter': bar, tick_element: tile, eps: row };
global.document = { documentElement: root, getElementById: i => ids[i] || null,
  querySelectorAll: s => ({ '.led-set': [tile, row], '.led-group': [g1, g2] }[s] || []) };
global.location = { hash: '#eps' };
const win = { on: {}, addEventListener: (k, f) => { win.on[k] = f; } };
global.window = win;
function must(ok, what) { if (!ok) { console.log('FAIL ' + what); process.exit(1); } }
new Function(js.replace(/^<script>|<\/script>$/g, ''))();
must(root.cls.indexOf('led-js') >= 0 && box.hidden === false, 'the script announces itself and shows the box');
must(row.open === true && row.scrolled === 1 && more.open === false, 'the row the address names is opened');
chips[1].on.click();
must(tile.hidden === false && row.hidden === true && g2.hidden === true && g1.hidden === false, 'a chip filters by kind');
must(chips[1].attrs['aria-pressed'] === 'true' && chips[0].attrs['aria-pressed'] === 'false', 'the chip is pressed');
box.value = 'no such words'; box.on.input();
must(tile.hidden && row.hidden && none.hidden === false, 'a text nothing matches leaves the note that nothing matches');
box.value = 'NINE'; box.on.input();
must(tile.hidden === false && none.hidden === true, 'the box filters by text, in any case');
global.location.hash = '#eps'; win.on.hashchange();
must(row.hidden === false && g2.hidden === false && box.value === '' && chips[0].attrs['aria-pressed'] === 'true',
  'a link to a hidden entry lifts the filter');
global.location.hash = '#tick_element'; win.on.hashchange();
must(more.open === true && tile.scrolled === 1, 'a tile the address names opens its full entry');
global.location.hash = '#code'; win.on.hashchange();
console.log('ok');
