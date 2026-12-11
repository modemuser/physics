"""The map through time: reads the registry at every commit that changed it and writes site/map-history.html (local).
Nothing extra is saved: git is the store.  Run by `scripts/registry.py map`; uncommitted changes show as a last step."""
import subprocess, json, os, sys
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
import glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import registry
# Two pages since 28 Nov 2026: map-history.html plays the new map (the clean crystal), map-history-old.html the old map.
WHICH = sys.argv[1] if len(sys.argv) > 1 and sys.argv[1] in ('new', 'old') else 'new'
FILES = [r for _, r, _ in registry.ropes_of(WHICH)]
git = lambda *a: subprocess.run(['git', '-C', root, *a], capture_output=True, text=True).stdout if os.path.isdir(os.path.join(root, '.git')) else ''
def code(r, fill=None):
    s = r.get('status', '?')
    if s == 'open' and r.get('weight') == 'debt': s = 'debt'
    k = ''
    if s == 'proven' and r.get('open_class'):
        c = r['open_class']; k = 'todo' if c in ('limit', 'lead') else '' if r.get('open_covered') else ('todo' if r.get('open_weight') == 'light' else 'must') if c == 'by-hand' else 'unc' if c == 'assumption' else ''
    return s + ('~case' if r.get('case') else '') + ('~named' if r.get('name') and not r.get('part_of') else '') + ('~fl%d' % fill if fill is not None else '') + ('~th' if r.get('target_hit') else '') + ('+' + k if k else '')   # ~case: a worked case, drawn as a triangle; ~named: a named result, drawn with a green ring

def codes(rs):
    """Every record's code; on the new map a named box also carries its fill (registry.fill_level), so the history shows boxes filling."""
    out = {}
    try: pts = registry.parts_of(rs) if WHICH == 'new' else {}
    except Exception: pts = {}
    for r in rs:
        f = None
        if WHICH == 'new' and r.get('name') and not r.get('part_of'):
            try: f = registry.fill_level(r, pts.get(r['id'], []))
            except Exception: f = None
        out[r['id']] = code(r, f)
    return out
def dia_codes(text):
    """The established results of registry/established.json (registry/diamonds.json before 10 Dec 2026) at one commit: id -> 'dm~state'."""
    try: ds = json.loads(text)
    except Exception: return {}
    return {d['id']: 'dm~' + d.get('state', 'hollow') for d in ds if isinstance(d, dict) and d.get('id')}
dia_first = []
frames, first, last, prev = [], [], {}, {}
for line in git('log', '--reverse', '--format=%H|%cI|%s', '--', *(['registry/results/%s.jsonl' % f for f in FILES] + (['registry/established.json', 'registry/diamonds.json'] if WHICH == 'new' else []))).splitlines():
    h, when, subj = line.split('|', 2); now = {}; rs = []
    for p in FILES:
        for l in git('show', f'{h}:registry/results/{p}.jsonl').splitlines():
            try: r = json.loads(l)
            except Exception: continue
            rs.append(r)
            if r['id'] not in last: first.append(r['id'])
            last[r['id']] = {'id': r['id'], 'rope': p, 'rung': r.get('rung', '')}
    now = codes(rs)
    if WHICH == 'new':
        dc = dia_codes(git('show', f'{h}:registry/established.json') or git('show', f'{h}:registry/diamonds.json'))
        for i in dc:
            if i not in dia_first: dia_first.append(i)
        now.update(dc)
    ch = {i: c for i, c in now.items() if prev.get(i) != c}; gone = [i for i in prev if i not in now]
    if ch or gone: frames.append({'when': when[:16].replace('T', ' '), 'say': subj[:160], 'set': ch, 'gone': gone})
    prev = now
# the working tree as a last step, so the page is current before the commit too
import datetime
now = {}; rs = []
for p in FILES:
    if not os.path.exists(f'{root}/registry/results/{p}.jsonl'): continue
    for l in open(f'{root}/registry/results/{p}.jsonl'):
        try: r = json.loads(l)
        except Exception: continue
        rs.append(r)
        if r['id'] not in last: first.append(r['id'])
        last[r['id']] = {'id': r['id'], 'rope': p, 'rung': r.get('rung', '')}
now = codes(rs)
if WHICH == 'new' and os.path.exists(root + '/registry/established.json'):
    dc = dia_codes(open(root + '/registry/established.json').read())
    for i in dc:
        if i not in dia_first: dia_first.append(i)
    now.update(dc)
ch = {i: c for i, c in now.items() if prev.get(i) != c}; gone = [i for i in prev if i not in now]
if ch or gone: frames.append({'when': datetime.datetime.now().strftime('%Y-%m-%d %H:%M'), 'say': 'now (not yet committed)', 'set': ch, 'gone': gone})
cols, placed_recs, _ = registry.placed(list(last.values()), which=WHICH)  # every id that ever was, hung by today's layout
col = {r['id']: r['_col'] for r in placed_recs}
data = {'ropes': [{'rope': c['key'], 'short': c['short'], 'row': c['row'], 'ids': [i for i in first if col[i] == c['key']]} for c in cols], 'frames': frames, 'diamonds': dia_first}
tpl = open(root + '/scripts/map_history_template.html').read()
OUT = 'map-history.html' if WHICH == 'new' else 'map-history-old.html'
TITLE = 'Physics: the new map through time' if WHICH == 'new' else 'Physics: the top-down tree through time'
OTHER = ('map-history-old.html', 'the top-down tree through time') if WHICH == 'new' else ('map-history.html', 'the new map through time')
tpl = tpl.replace('the framework: the map through time</title>', TITLE + '</title>').replace('<h1>the framework: the map through time</h1>', '<h1>' + TITLE + '</h1><p><a href="' + OTHER[0] + '">' + OTHER[1] + '</a> · <a href="' + ('map.html' if WHICH == 'new' else 'map-old.html') + '">the map</a></p>')
os.makedirs(registry.SITE, exist_ok=True); open(registry.SITE + '/' + OUT, 'w').write(tpl.replace('/*DATA*/', json.dumps(data, ensure_ascii=False).replace('</', '<\\/')))
print(f'{OUT} written: {len(frames)} steps')
