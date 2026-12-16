"""The one map: one page, site/progress.html (generated; never edit by hand).
    python3 scripts/one_map.py
The old map and the new map as one picture, through time: every record of registry/results/*.jsonl, and the established results (drawn as diamonds),
at every commit that touched the registry's records or its structure, plus the working tree as a last step.
The history before this repository (8 Nov to 10 Dec 2026) is frozen in registry/one-map-history.json: the frames of
every registry commit of the earlier working repository, written once by the migration (scrubbed; commit hashes
dropped, some subjects dropped). When that file exists the page starts from it, adds this repository's own registry
commits after it (when there is a .git), then the working tree. Without it, the history is read from git alone.
At each step a record sits in the structure that existed then (the eras):
  1. before the map (8 to 24 Nov): records appear on their own date, grouped by their registry file at the first registry commit;
  2. the first map (25 Nov on): by rope and rung until registry/layout.json exists, then by that commit's layout (places, ropes);
  3. old and new (from the commit that wrote registry/layout-old.json): the new map (crystal) on layout.json, the old map on layout-old.json;
  4. the spine (from the first registry/headlines.json): chapters and sections; a new-map record files in by its own `section`
     field, by rung = a section's short title, or (in the earlier history) by registry/sections/crystal.json; old-map records
     stay in the archived old layout under their own line (their `section` is an index only, never a move).
State codes are those of scripts/spine_map.py (code(), codes()); the layout rule is registry.placed()'s, applied to each commit's layout.
Four zoom levels, a slider over days, a sidebar on click; progress.html#CRY-531 opens a record."""
import subprocess, json, os, sys, datetime, collections, gzip, base64, time, re, html
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(root, 'scripts'))
import registry as R, spine_index as S, spine_map as SM
T0 = time.time()
WATCH = ['registry/results', 'registry/established.json', 'registry/diamonds.json', 'registry/layout.json', 'registry/layout-old.json', 'registry/headlines.json', 'registry/sections']
FROZEN = os.path.join(root, 'registry/one-map-history.json')
START = datetime.date(2026, 11, 8)
ROPE_TITLE = {rope: say for _, rope, say in R.ALL_ROPES}
OLD_ROPES = {rope for _, rope, _ in R.ROPES}

# ---- git: the commits and their blobs, through one cat-file process ----
HAS_GIT = os.path.isdir(os.path.join(root, '.git'))
def git(*a): return subprocess.run(['git', '-C', root, *a], capture_output=True, text=True).stdout if HAS_GIT else ''
class Blobs:
    def __init__(self):
        self.p = subprocess.Popen(['git', '-C', root, 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.cache = {}
    def text(self, sha):
        self.p.stdin.write((sha + '\n').encode()); self.p.stdin.flush()
        head = self.p.stdout.readline().split()
        if len(head) < 3 or head[1] == b'missing': return ''
        n = int(head[2]); data = self.p.stdout.read(n); self.p.stdout.read(1)
        return data.decode('utf-8', errors='replace')
    def parsed(self, sha, path):
        if sha not in self.cache:
            t = self.text(sha)
            if path.endswith('.jsonl'): self.cache[sha] = SM.read(t.splitlines())
            else:
                try: self.cache[sha] = json.loads(t)
                except Exception: self.cache[sha] = None
        return self.cache[sha]
_CF = None
def public_subject(subj):
    """a commit subject as the public page may show it: withheld when it holds a word the forbidden check refuses"""
    global _CF
    if _CF is None:
        import importlib.util, os
        spec = importlib.util.spec_from_file_location('cf', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools', 'check_forbidden.py'))
        _CF = importlib.util.module_from_spec(spec); spec.loader.exec_module(_CF)
    return '(subject withheld)' if _CF.FORB_CI_RE.search(subj) or _CF.FORB_CS_RE.search(subj) else subj
def commits():
    out = []; cur = None
    for line in git('log', '--reverse', '--format=%x01%H|%cI|%s', '--raw', '--no-abbrev', '--no-renames', '--', *WATCH).splitlines():
        if line.startswith('\x01'):
            h, when, subj = line[1:].split('|', 2); cur = {'h': h, 'when': when, 'subj': public_subject(subj), 'ch': []}; out.append(cur)
        elif line.startswith(':') and cur is not None:
            meta, path = line.split('\t', 1); f = meta.split()
            cur['ch'].append((path, f[3], f[4][0]))
    return out

# ---- the layout rule of registry.placed(), applied to one commit's layout ----
def columns(lay):
    return [dict(lay['spine'], row=0)] + [dict(c, row=i + 1) for i, row in enumerate(lay.get('rows', [])) for c in row]
def resolver(lay):
    cols = columns(lay); keys = [c['key'] for c in cols]; claim = {}
    for c in cols:
        for f, g in c.get('rungs', []): claim.setdefault((f, g), c['key'])
    whole = {c['file']: c['key'] for c in cols if c.get('file')}
    def col(r):
        k = lay.get('moves', {}).get(r['id']) or claim.get((r.get('rope'), r.get('rung'))) or whole.get(r.get('rope'))
        if k not in keys: k = lay.get('rest', {}).get(r.get('rope'), keys[-1])
        return k if k in keys else keys[-1]
    return cols, col
def layout_bands(lay, pre, mapname, part):
    """Bands of a layout: its places (or its rows, for the first layout, which had none), tiles its ropes."""
    cols = columns(lay); bands = []
    if lay.get('places'):
        for p in lay['places']:
            bands.append({'k': f'{pre}p:{p["key"]}', 'name': p.get('name') or p.get('short') or p['key'], 'kind': mapname, 'part': part,
                          'tiles': [(f'{pre}:{c["key"]}', c.get('short') or c['key'], c.get('name') or '') for c in cols if c.get('place') == p['key']]})
        loose = [c for c in cols if c.get('place') not in {p['key'] for p in lay['places']}]
        if loose: bands.append({'k': f'{pre}p:-', 'name': 'Other ropes', 'kind': mapname, 'part': part, 'tiles': [(f'{pre}:{c["key"]}', c.get('short') or c['key'], c.get('name') or '') for c in loose]})
    else:
        for row in sorted(set(c['row'] for c in cols)):
            rc = [c for c in cols if c['row'] == row]
            bands.append({'k': f'{pre}r:{row}', 'name': 'The spine' if row == 0 else f'Row {row}', 'kind': mapname, 'part': part,
                          'tiles': [(f'{pre}:{c["key"]}', c.get('short') or c['key'], c.get('name') or '') for c in rc]})
    return bands

# ---- one step: where every record sits, and the structure drawn ----
def place_step(files, recs, dias, last_keys):
    """files: path -> parsed object (layouts, headlines, sections); recs: records; dias: established results (registry/established.json, called registry/diamonds.json before 10 Dec 2026).  Returns (era, bands, {id: tile key})."""
    lay, lold, hl = files.get('registry/layout.json'), files.get('registry/layout-old.json'), files.get('registry/headlines.json')
    oj, cj = files.get('registry/sections/old-map.json'), files.get('registry/sections/crystal.json')
    where = {}; bands = []; occupied = collections.defaultdict(list)
    era = 4 if hl else 3 if lold else 2
    new = [r for r in recs if r.get('_file') not in OLD_ROPES]; old = [r for r in recs if r.get('_file') in OLD_ROPES]
    if era == 2: old, new = recs, []
    # the old map (everything before the new map)
    def old_by_layout(rs, L, part):
        if L:
            cols, col = resolver(L)
            for r in rs: where[r['id']] = 'o:' + col(r)
            return layout_bands(L, 'o', 'old', part)
        # before registry/layout.json: by rope and rung, as MAP.md drew it then
        bs = {}
        for r in rs:
            f = r.get('_file'); k = f'r:{f}:{r.get("rung", "")}'; where[r['id']] = k
            b = bs.setdefault(f, {'k': 'rb:' + f, 'name': ROPE_TITLE.get(f, f), 'kind': 'old', 'part': part, 'tiles': []})
            if k not in [t[0] for t in b['tiles']]: b['tiles'].append((k, r.get('rung', ''), r.get('rung', '')))
        return list(bs.values())
    # established results by tier, when no section lists them
    def dia_band(ids, name):
        dmap = {d['id']: d for d in dias}; tiles = []
        for t in sorted({str(dmap[i].get('tier', '')) for i in ids}):
            k = 'dt:' + t
            for i in ids:
                if str(dmap[i].get('tier', '')) == t: where[i] = k
            say = R.ESTABLISHED_TIERS.get(int(t)) if t.isdigit() else 'no tier'
            tiles.append((k, f'tier {t}: {say}' if t else 'no tier', f'Observations, tier {t}: {say}'))
        return {'k': 'dia', 'name': name, 'kind': 'dia', 'part': 'Observations', 'tiles': tiles}
    if era == 2:
        bands += old_by_layout(old, lay, 'Early layout')
        return era, bands, where
    if era == 3:
        cols, col = resolver(lay)
        for r in new: where[r['id']] = 'n:' + col(r)
        bands += layout_bands(lay, 'n', 'new', 'Current records')
        if dias: bands.append(dia_band([d['id'] for d in dias], 'Observations: published results to reach'))
        bands += old_by_layout(old, lold, 'Earlier records (archived)')
        return era, bands, where
    # era 4: the spine
    keyed = [h for h in hl if isinstance(h, dict)]
    def hkey(h): return h.get('key') or last_keys.get(h.get('id')) or h.get('id')
    short = {h['short']: hkey(h) for h in keyed if h.get('short')}
    cited = {}
    for h in keyed:
        for c in list(h.get('records', [])) + [c for p in h.get('parts', []) or [] for c in p.get('records', [])]: cited.setdefault(c, hkey(h))
    dsec = {}
    for h in keyed:
        for d in h.get('established', h.get('diamonds', [])) or []: dsec.setdefault(d, hkey(h))   # the key was 'diamonds' before 10 Dec 2026
    keys = {hkey(h) for h in keyed}
    cols, col = resolver(lay) if lay else (None, None)
    colname = {c['key']: (c.get('short') or c['key'], c.get('name') or '') for c in cols} if cols else {}
    unsec, beside = [], collections.defaultdict(list)
    for r in new:
        i, rung = r['id'], r.get('rung', '')
        k = None
        own = r.get('section')   # the public registry files every record by its own field
        filed = cj is not None or own is not None
        if rung in short: k = short[rung]
        elif own and own != 'none' and own in keys: k = own
        elif cj and i in cj and cj[i].get('section') in keys: k = cj[i]['section']
        elif not filed and i in cited: k = cited[i]
        if k: where[i] = 'sec:' + k; continue
        if filed and (rung in S.STOREYS or rung in S.LEDGER or rung.startswith('names: ')):
            w = 'storeys' if rung in S.STOREYS else 'ledger' if rung in S.LEDGER else 'names'
            where[i] = 'bs:' + rung; beside[w].append(rung); continue
        if filed and rung.startswith(S.PREFIX): where[i] = 'cl:' + rung[len(S.PREFIX):]
        elif cj is not None and i in cj: where[i] = 'cl:' + (cj[i].get('cluster') or 'no cluster named')
        elif own == 'none': where[i] = 'cl:' + (r.get('cluster') or 'no cluster named')
        else: where[i] = 'nc:' + (col(r) if col else '-')
        unsec.append(where[i])
    for d in dias:
        if d['id'] in dsec and dsec[d['id']] in keys: where[d['id']] = 'sec:' + dsec[d['id']]
    # the bands: chapters, then what has no section
    g = None; n = 0; si = 0
    for h in keyed:
        if h.get('group') != g:
            g = h.get('group'); n += 1; si = 0
            bands.append({'k': f'ch:{g}', 'name': g or 'Headlines', 'num': str(n), 'kind': 'spine', 'part': h.get('part', '') or 'The spine', 'tiles': []})
        si += 1
        bands[-1]['tiles'].append(('sec:' + hkey(h), h.get('short') or h.get('title', ''), h.get('title', ''), f'{n}.{si}'))
    seen = set()
    for b in bands:   # a chapter whose name comes twice keeps one key per appearance
        while b['k'] in seen: b['k'] += "'"
        seen.add(b['k'])
    rest = [d['id'] for d in dias if d['id'] not in where]
    if rest: bands.append(dia_band(rest, 'Observations in no section'))
    if unsec:
        tiles = []
        for k in dict.fromkeys(unsec):
            if k.startswith('cl:'): tiles.append((k, k[3:], 'No section yet: ' + k[3:]))
            else: c = colname.get(k[3:], (k[3:], '')); tiles.append((k, c[0], 'Not yet in a section; on the layout under ' + c[0] + (': ' + c[1] if c[1] else '')))
        bands.append({'k': 'ns', 'name': 'Not yet in a section', 'kind': 'cluster', 'part': 'Not yet in a section', 'tiles': tiles})
    for w, name, order in (('storeys', "Beside the spine: the storeys' ladder", S.STOREYS), ('ledger', 'Beside the spine: the ledger of put-ins and the pictures', S.LEDGER), ('names', 'Beside the spine: the named laws, hung by subject', sorted(set(beside['names'])))):
        rs = [x for x in order if x in set(beside[w])]
        if rs: bands.append({'k': 'bs-' + w, 'name': name, 'kind': 'beside', 'part': 'Not yet in a section', 'tiles': [('bs:' + x, x[7:] if x.startswith('names: ') else x, x) for x in rs]})
    # the old map stays archived under its own line, in its own layout: registry/sections/old-map.json is an index, never a move
    bands += old_by_layout(old, lold, 'Earlier records (archived)')
    return era, bands, where

OBS_PUB_KEY = {'hollow': 'open', 'filled': 'reached'}

def _pub_obs(st):
    return OBS_PUB_KEY.get(st, st)

def codes_of(recs, dias):
    new = [r for r in recs if r.get('_file') not in OLD_ROPES]
    out = {r['id']: SM.code(r) for r in recs if r.get('_file') in OLD_ROPES}
    out.update(SM.codes(new))
    out.update({d['id']: 'dm~' + _pub_obs(d.get('state', 'hollow')) for d in dias if isinstance(d, dict) and d.get('id')})
    return out

def build(after=None):
    """Steps of the registry's history in this repository's git (only commits after `after`, an ISO time), then the working tree."""
    B = Blobs() if HAS_GIT else None; tree = {}; steps = []
    CS = commits() if HAS_GIT else []
    def snapshot(getter):
        recs = []
        for p in sorted(getter):
            if p.startswith('registry/results/') and p.endswith('.jsonl'):
                f = os.path.basename(p)[:-6]
                for r in getter[p]('jsonl') or []:
                    r = dict(r); r['_file'] = f; recs.append(r)
        files = {p: getter[p]('json') for p in getter if p.endswith('.json')}
        dias = files.get('registry/established.json') or files.get('registry/diamonds.json') or []   # renamed 10 Dec 2026
        dias = [d for d in dias if isinstance(d, dict) and d.get('id')]
        return recs, files, dias
    # headline keys for the versions before headlines had keys: the key a later version gives the same id
    last_keys = {}
    for c in CS:
        for path, sha, st in c['ch']:
            if path == 'registry/headlines.json' and st != 'D' and B is not None:
                h = B.parsed(sha, path)
                if isinstance(h, list):
                    for x in h:
                        if isinstance(x, dict) and x.get('key') and x.get('id') not in last_keys: last_keys[x['id']] = x['key']
    for c in CS:
        for path, sha, st in c['ch']:
            if st == 'D': tree.pop(path, None)
            else: tree[path] = sha
        if after and datetime.datetime.fromisoformat(c['when']) <= datetime.datetime.fromisoformat(after): continue
        get = {p: (lambda kind, p=p, s=s: B.parsed(s, p)) for p, s in tree.items()}
        recs, files, dias = snapshot(get)
        steps.append({'when': c['when'][:16].replace('T', ' '), 'say': c['subj'], 'h': c['h'][:8], 'recs': recs, 'files': files, 'dias': dias})
    # the working tree
    get = {}
    for w in WATCH:
        full = os.path.join(root, w)
        paths = [os.path.join(w, x) for x in sorted(os.listdir(full))] if os.path.isdir(full) else [w] if os.path.exists(full) else []
        for p in paths:
            if p.endswith('.json') or p.endswith('.jsonl'):
                def ld(kind, p=p):
                    t = open(os.path.join(root, p), encoding='utf-8').read()
                    if p.endswith('.jsonl'): return SM.read(t.splitlines())
                    try: return json.loads(t)
                    except Exception: return None
                get[p] = ld
    recs, files, dias = snapshot(get)
    steps.append({'when': datetime.datetime.now().strftime('%Y-%m-%d %H:%M'), 'say': 'now (the working tree)', 'h': '', 'recs': recs, 'files': files, 'dias': dias})
    if B is not None: B.p.stdin.close()
    return steps, last_keys

def main():
    fz = json.load(open(FROZEN, encoding='utf-8')) if os.path.exists(FROZEN) else None
    steps, last_keys = build(after=fz['until'] if fz else None)
    t_git = time.time() - T0
    # ---- tables ----
    ids, idx = [], {}
    def iid(i):
        if i not in idx: idx[i] = len(ids); ids.append(i)
        return idx[i]
    strs, sidx = [], {}
    def sid(s):
        s = s or ''
        if s not in sidx: sidx[s] = len(strs); strs.append(s)
        return sidx[s]
    codes_t, cidx = [], {}
    def cid(c):
        if c not in cidx: cidx[c] = len(codes_t); codes_t.append(c)
        return cidx[c]
    tks, tidx = [], {}
    def tid(k):
        if k not in tidx: tidx[k] = len(tks); tks.append(k)
        return tidx[k]
    last_rec, last_map, last_dia = {}, {}, {}
    frames, structs, sk = [], [], {}
    prev_code, prev_tile = {}, {}
    def day_of(when): return (datetime.date.fromisoformat(when[:10]) - START).days
    def emit(when, say, h, era, bands, where, codes):
        key = json.dumps(bands, sort_keys=True, ensure_ascii=False)
        if key not in sk:
            sk[key] = len(structs)
            structs.append([[sid(b['k']), sid(b['name']), sid(b.get('num', '')), sid(b['kind']), sid(b.get('part', '')),
                             [[tid(t[0]), sid(t[1]), sid(t[2]), sid(t[3] if len(t) > 3 else '')] for t in b['tiles']]] for b in bands])
        st = sk[key]
        c_set, p_set, gone = [], [], []
        for i in sorted(codes, key=lambda x: (x not in idx, idx.get(x, 0))):
            n = iid(i)
            if prev_code.get(i) != codes[i]: c_set += [n, cid(codes[i])]
            t = where.get(i)
            if t is None: t = '?'
            if prev_tile.get(i) != t: p_set += [n, tid(t)]
        for i in prev_code:
            if i not in codes: gone.append(idx[i])
        prev_code.clear(); prev_code.update(codes); prev_tile.clear(); prev_tile.update({i: where.get(i, '?') for i in codes})
        frames.append({'d': day_of(when), 'w': when, 's': say[:200], 'h': h, 'e': era, 'st': st, 'c': c_set, 'p': p_set, 'g': gone})
    if fz:
        # the frozen history: its tables as they are, then the state at its last frame (replayed)
        ids[:] = fz['ids']; idx.update({x: n for n, x in enumerate(ids)})
        strs[:] = fz['strs']
        for n, x in enumerate(strs): sidx.setdefault(x, n)
        codes_t[:] = [('dm~' + _pub_obs(c[3:])) if c.startswith('dm~') else c for c in fz['codes']]
        cidx.update({x: n for n, x in enumerate(codes_t)})
        tks[:] = fz['tks']
        for n, x in enumerate(tks): tidx.setdefault(x, n)
        structs[:] = fz['structs']
        for f in fz['frames']:
            frames.append(f)
            for k in range(0, len(f['c']), 2): prev_code[ids[f['c'][k]]] = codes_t[f['c'][k + 1]]
            for k in range(0, len(f['p']), 2): prev_tile[ids[f['p'][k]]] = tks[f['p'][k + 1]]
            for g in f['g']: prev_code.pop(ids[g], None); prev_tile.pop(ids[g], None)
    # era 1: before the map, from the first registry commit's records, each on its own date
    first = steps[0]; fc = codes_of(first['recs'], first['dias'])
    ropes = list(dict.fromkeys(r['_file'] for r in first['recs']))
    pre_bands = [{'k': 'pre', 'name': 'Early records: the records as they were later filed, by registry file', 'kind': 'pre', 'part': 'Early records',
                  'tiles': [('pre:' + f, ROPE_TITLE.get(f, f), f'registry/results/{f}.jsonl at the first registry commit (25 Nov)') for f in ropes]}]
    d = START; fday = datetime.date.fromisoformat(first['when'][:10])
    while d < fday and not fz:
        ds = d.isoformat()
        cs = {r['id']: fc[r['id']] for r in first['recs'] if (r.get('date') or '9999')[:10] <= ds}
        emit(ds + ' 23:59', f'Early records: {sum(1 for r in first["recs"] if (r.get("date") or "")[:10] == ds)} records dated this day', '', 1, pre_bands, {r['id']: 'pre:' + r['_file'] for r in first['recs']}, cs)
        d += datetime.timedelta(days=1)
    for s in steps:
        for r in s['recs']: last_rec[r['id']] = r; last_map[r['id']] = 'old' if r['_file'] in OLD_ROPES else 'new'
        for dd in s['dias']: last_dia[dd['id']] = dd
        era, bands, where = place_step(s['files'], s['recs'], s['dias'], last_keys)
        emit(s['when'], s['say'], s['h'], era, bands, where, codes_of(s['recs'], s['dias']))
    # ---- the records' text: the last version seen ----
    issue_numbers = {}
    ip = os.path.join(root, 'registry/issue-numbers.json')
    if os.path.exists(ip):
        try: issue_numbers = json.load(open(ip))
        except Exception: issue_numbers = {}
    RS = []
    for i in ids:
        if i not in last_dia and i not in last_rec:
            o = dict((fz or {}).get('gone', {}).get(i) or {'t': '', 'gone': 1}); o.setdefault('f', ''); o.setdefault('s', ''); o.setdefault('k', ''); o.setdefault('d', ''); o.setdefault('rung', '')
        elif i in last_dia:
            dd = last_dia[i]; o = {'dm': 1, 't': dd.get('name', ''), 'tier': dd.get('tier', ''), 'src': dd.get('source', ''), 'st': (dd.get('statement') or '')[:700], 'state': _pub_obs(dd.get('state', 'hollow')), 'note': (dd.get('note') or '')[:500], 'see': dd.get('records', []), 'r': dd.get('runs', [])}
        else:
            r = last_rec[i]; o = {'t': r.get('title', ''), 's': r.get('status', ''), 'k': r.get('kind', ''), 'rung': r.get('rung', ''), 'f': r['_file'], 'd': r.get('date', ''), 'st': (r.get('statement') or '')[:700]}
            if last_map[i] == 'old': o['old'] = 1
            for k, src in (('o', 'open'), ('oc', 'open_class'), ('l', 'lean'), ('r', 'runs'), ('see', 'see'), ('n', 'name'), ('p', 'part_of'), ('w', 'weight')):
                if r.get(src): o[k] = r[src]
            if r.get('target_hit'): o['th'] = 1
        if i in issue_numbers: o['iss'] = issue_numbers[i]
        RS.append(o)
    hl_meta = {}
    for k, h in ((fz or {}).get('hl') or {}).items():
        hl_meta[k] = {'id': h.get('id', ''), 'title': h.get('title', ''), 'long': '', 'says': '', 'standing': '', 'open': '', 'group': h.get('group', '')}
    for s in steps:
        for h in s['files'].get('registry/headlines.json') or []:
            if isinstance(h, dict):
                k = h.get('key') or last_keys.get(h.get('id')) or h.get('id')
                hl_meta[k] = {'id': h.get('id', ''), 'title': h.get('title', ''), 'long': h.get('long_title', ''), 'says': (h.get('says') or '')[:900], 'standing': (h.get('standing') or '')[:600], 'open': (h.get('open') or '')[:400], 'group': h.get('group', '')}
    sys.path.insert(0, os.path.join(root, 'tools'))
    import site_words as SW
    obs_states = {_pub_obs(k): SW.sw(f'st.obs_{k}') for k, _, _ in R.ESTABLISHED_STATES}
    fill_say = [SW.sw(f'om.fill{i}') for i in range(4)]
    om_words = SW.export_words(prefix='om.')
    data = {'when': datetime.date.today().isoformat(), 'start': START.isoformat(), 'ndays': (datetime.date.today() - START).days + 1,
            'ids': ids, 'R': RS, 'codes': codes_t, 'tk': tks, 'S': strs, 'structs': structs, 'F': frames, 'HL': hl_meta,
            'diaStates': obs_states, 'diaTiers': {str(k): v for k, v in R.ESTABLISHED_TIERS.items()}, 'fillSay': fill_say,
            'words': om_words,
            'issueBase': 'https://github.com/modemuser/physics/issues'}
    raw = json.dumps(data, ensure_ascii=False, separators=(',', ':')).encode('utf-8')
    b64 = base64.b64encode(gzip.compress(raw, 9)).decode('ascii')
    tpl = open(os.path.join(root, 'scripts/one_map_template.html'), encoding='utf-8').read()
    # the glyphs of scripts/spine_map_template.html: its own rules, copied in, so the pages draw a record alike
    sm = open(os.path.join(root, 'scripts/spine_map_template.html'), encoding='utf-8').read().splitlines()
    a = next(n for n, l in enumerate(sm) if l.startswith('.m {')); b = next(n for n, l in enumerate(sm) if l.startswith('.m.k-must::after'))
    tpl = tpl.replace('/*GLYPHCSS*/', '\n'.join(sm[a:b + 1]))
    out = os.path.join(R.SITE, 'progress.html'); os.makedirs(R.SITE, exist_ok=True)
    # the site's one menu on top (tools/site_common.py); the record panel opens below it
    sys.path.insert(0, os.path.join(root, 'tools')); import site_common
    tpl = tpl.replace('<h1>Progress</h1>', '<h1>Progress</h1>\n  ' + site_common.section_line('method', 'progress', prefix=''), 1)
    tpl = tpl.replace('/*TITLE*/', html.escape(site_common.SITE_TITLE), 1)
    page = site_common.insert_site_nav(tpl, active='method', prefix='', extra_css='aside{top:var(--sn-h)}.row1 .subnav{margin:0;font-size:12px;white-space:nowrap}')
    open(out, 'w', encoding='utf-8').write(page.replace('/*DATA*/', b64))
    # ---- checks ----
    state, tile = {}, {}
    for f in frames:
        for k in range(0, len(f['c']), 2): state[f['c'][k]] = f['c'][k + 1]
        for k in range(0, len(f['p']), 2): tile[f['p'][k]] = f['p'][k + 1]
        for g in f['g']: state.pop(g, None); tile.pop(g, None)
    last = frames[-1]; st = structs[last['st']]
    tiles_now = {t[0] for b in st for t in b[5]}
    nrec = sum(1 for n in state if 'dm' not in RS[n]); ndia = sum(1 for n in state if 'dm' in RS[n])
    wt = steps[-1]['recs']; wt_ids = {r['id'] for r in wt}
    unplaced = [ids[n] for n in state if tile.get(n) not in tiles_now]
    era_first = {}
    for f in frames: era_first.setdefault(f['e'], f['w'])
    print(f"progress.html written: {len(frames)} frames ({sum(1 for f in frames if f['e'] == 1)} days before the map), {len(structs)} structures, {len(tks)} tile keys; "
          f"{len(ids)} ids ever drawn; {os.path.getsize(out) / 1e6:.2f} MB ({len(raw) / 1e6:.1f} MB of data before gzip); git {t_git:.0f} s, all {time.time() - T0:.0f} s")
    print(f"check: records at the last frame {nrec}, in the working tree {len(wt)} ({len(wt_ids)} ids): {'OK' if nrec == len(wt_ids) else 'MISMATCH'}; established results {ndia} of {len(steps[-1]['dias'])}")
    print(f"check: drawn in no tile of the last structure: {len(unplaced)}" + (f" ({', '.join(unplaced[:10])})" if unplaced else ' OK'))
    print(f"check: first frame {frames[0]['w'][:10]}; eras begin " + '; '.join(f'{e}: {w}' for e, w in sorted(era_first.items())))
    return 0 if nrec == len(wt_ids) and not unplaced else 1
if __name__ == '__main__':
    sys.exit(main())
