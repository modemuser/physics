"""The map by the spine: one local page, site/spine-map.html (generated; never edit by hand).
    .venv/bin/python scripts/spine_map.py
Every record of the new map as a small glyph, filed under the spine's chapters and sections (scripts/spine_index.py build()),
the established results with them (drawn as diamonds), a slider through the registry's commits (the frames are computed as in scripts/map_history.py: git is
the store, the working tree is a last step), a sidebar on click, a search box, and rings round what is new.
Run by `scripts/registry.py map`.  The old map is not on this page."""
import subprocess, json, os, sys, datetime, collections
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(root, 'scripts'))
import registry as R, spine_index as S
FILES = [r for _, r, _ in R.ropes_of('new')]
git = lambda *a: subprocess.run(['git', '-C', root, *a], capture_output=True, text=True).stdout if os.path.isdir(os.path.join(root, '.git')) else ''

# ---- the frames: the same codes and the same steps as scripts/map_history.py (new map) ----
def code(r, fill=None):
    s = r.get('status', '?')
    if s == 'open' and r.get('weight') == 'debt': s = 'debt'
    k = ''
    if s == 'proven' and r.get('open_class'):
        c = r['open_class']; k = 'todo' if c in ('limit', 'lead') else '' if r.get('open_covered') else ('todo' if r.get('open_weight') == 'light' else 'must') if c == 'by-hand' else 'unc' if c == 'assumption' else ''
    return s + ('~case' if r.get('case') else '') + ('~named' if r.get('name') and not r.get('part_of') else '') + ('~fl%d' % fill if fill is not None else '') + ('~th' if r.get('target_hit') else '') + ('~focus' if r.get('focus') else '') + ('+' + k if k else '')
def codes(rs):
    out = {}
    try: pts = R.parts_of(rs)
    except Exception: pts = {}
    for r in rs:
        f = None
        if r.get('name') and not r.get('part_of'):
            try: f = R.fill_level(r, pts.get(r['id'], []))
            except Exception: f = None
        out[r['id']] = code(r, f)
    return out
def dia_codes(text):
    try: ds = json.loads(text)
    except Exception: return {}
    return {d['id']: 'dm~' + d.get('state', 'hollow') for d in ds if isinstance(d, dict) and d.get('id')}
def read(lines):
    rs = []
    for l in lines:
        try: r = json.loads(l)
        except Exception: continue
        if isinstance(r, dict) and r.get('id'): rs.append(r)
    return rs
def frames():
    out, first, seen, prev = [], [], set(), {}
    def step(rs, dia_text, when, say):
        nonlocal prev
        for r in rs:
            if r['id'] not in seen: seen.add(r['id']); first.append(r['id'])
        now = codes(rs); now.update(dia_codes(dia_text))
        ch = {i: c for i, c in now.items() if prev.get(i) != c}; gone = [i for i in prev if i not in now]
        if ch or gone: out.append({'when': when, 'say': say, 'set': ch, 'gone': gone})
        prev = now
    paths = ['registry/results/%s.jsonl' % f for f in FILES] + ['registry/established.json', 'registry/diamonds.json']   # renamed 10 Dec 2026
    for line in git('log', '--reverse', '--format=%H|%cI|%s', '--', *paths).splitlines():
        h, when, subj = line.split('|', 2)
        rs = [r for p in FILES for r in read(git('show', f'{h}:registry/results/{p}.jsonl').splitlines())]
        step(rs, git('show', f'{h}:registry/established.json') or git('show', f'{h}:registry/diamonds.json'), when[:16].replace('T', ' '), subj[:160])
    rs = [r for p in FILES if os.path.exists(f'{root}/registry/results/{p}.jsonl') for r in read(open(f'{root}/registry/results/{p}.jsonl'))]
    dp = root + '/registry/established.json'
    step(rs, open(dp).read() if os.path.exists(dp) else '', datetime.datetime.now().strftime('%Y-%m-%d %H:%M'), 'now (not yet committed)')
    return out, first

# ---- the layout: the spine's chapters and sections, then what has no section, then what is kept beside the spine ----
def group_of(r, info):
    """The group a record's row is listed under in an opened section, as SPINE-INDEX.md groups them (spine_index.GROUPS); 5 = failed, withdrawn, superseded or corrected."""
    cb, sup = S.replaced(r, info)
    if cb or sup or r['status'] in ('failed', 'withdrawn'): return 5
    for n, (_, f) in enumerate(S.GROUPS):
        if f(r, None): return n
    return 4
def beside(r):
    return 'storeys' if r['rung'] in S.STOREYS else 'ledger' if r['rung'] in S.LEDGER else 'names' if r['rung'].startswith('names: ') else None
def build():
    info = S.build(); hl = info['hl']; new = info['new']
    F, first = frames()
    order = {i: n for n, i in enumerate(first)}
    by_first = lambda ids: sorted(ids, key=lambda i: order.get(i, 10 ** 9))
    dia = R.established(); dia_id = {d['id']: d for d in dia}
    sec_ids = collections.defaultdict(list)
    for r in new:
        if r['id'] in info['sec']: sec_ids[info['sec'][r['id']][0]].append(r['id'])
    bands, used_dia, home = [], set(), {}
    g, ci, si = None, 0, 0
    for h in hl:
        if h['group'] != g: g = h['group']; ci += 1; si = 0; bands.append({'name': g, 'num': str(ci), 'kind': 'spine', 'tiles': [], 'part': h.get('part', '')})
        si += 1
        ds = [d for d in dict.fromkeys(h.get('established', [])) if d in dia_id and d not in used_dia]; used_dia |= set(ds)
        cites = list(dict.fromkeys(list(h.get('records', [])) + [c for p in h.get('parts', []) for c in p['records']]))
        bands[-1]['tiles'].append({'k': h['key'], 'num': f'{ci}.{si}', 'short': h['short'], 'title': h['title'], 'long': h.get('long_title', ''), 'hl': h['id'], 'says': h['says'], 'standing': h['standing'], 'open': h['open'],
                                   'cites': cites, 'ids': by_first(sec_ids[h['key']]), 'dia': ds, 'spine': 1})
    # the established results no section lists, by tier
    rest = [d['id'] for d in dia if d['id'] not in used_dia]
    if rest:
        b = {'name': 'Established results in no section', 'kind': 'dia', 'tiles': []}
        for t, say in sorted(R.ESTABLISHED_TIERS.items()):
            ids = [i for i in rest if dia_id[i].get('tier') == t]
            if ids: b['tiles'].append({'k': f'dia-tier-{t}', 'short': say, 'title': f'Established results listed by no section: tier {t}, {say}', 'ids': [], 'dia': ids})
        ids = [i for i in rest if dia_id[i].get('tier') not in R.ESTABLISHED_TIERS]
        if ids: b['tiles'].append({'k': 'dia-tier-none', 'short': 'no tier', 'title': 'Established results listed by no section, with no tier', 'ids': [], 'dia': ids})
        bands.append(b)
    # no section yet: a record whose rung belongs to the storeys' ladder, the ledger or a names: rung hangs there; the others by cluster
    nid = info['nid']; cl = collections.defaultdict(list); bs = {'storeys': collections.defaultdict(list), 'ledger': collections.defaultdict(list), 'names': collections.defaultdict(list)}
    for i, c in info['cluster'].items():
        w = beside(nid[i])
        if w: bs[w][nid[i]['rung']].append(i)
        else: cl[c].append(i)
    for i in info['unfiled']: cl['unfiled'].append(i)
    if cl: bands.append({'name': 'Not in a section yet', 'kind': 'cluster', 'tiles': [{'k': f'cluster-{n}', 'short': c, 'title': 'No section yet: ' + c, 'ids': by_first(ids), 'dia': []} for n, (c, ids) in enumerate(cl.items())]})
    cnt = collections.Counter(r['rung'] for r in new)
    for w, name, rungs in (('storeys', "Beside the spine: the storeys' ladder", S.STOREYS), ('ledger', 'Beside the spine: the ledger of put-ins and the pictures', S.LEDGER), ('names', 'Beside the spine: the named laws, hung by subject', sorted(bs['names']))):
        tiles = [{'k': f'{w}-{n}', 'short': x[7:] if x.startswith('names: ') else x, 'title': f'Rung "{x}": {cnt[x]} records on the new map, {cnt[x] - len(bs[w][x])} of them filed under a section of the spine and drawn there; the {len(bs[w][x])} here have no section yet',
                  'ids': by_first(bs[w][x]), 'dia': []} for n, x in enumerate(rungs) if bs[w].get(x)]
        if tiles: bands.append({'name': name, 'kind': 'beside', 'tiles': tiles})
    for b in bands:
        for t in b['tiles']:
            for i in t['ids'] + t['dia']: home[i] = home.get(i, 0) + 1
    # the records: only what the sidebar needs
    recs = {}
    for r in new:
        cb, sup = S.replaced(r, info)
        d = {'d': r.get('date', ''), 's': r['status'], 't': r['title'], 'st': r.get('statement', ''), 'g': group_of(r, info), 'rung': r['rung']}
        for k, src in (('o', 'open'), ('oc', 'open_class'), ('l', 'lean'), ('r', 'runs'), ('see', 'see'), ('n', 'name'), ('p', 'part_of'), ('th', 'target_hit'), ('w', 'weight'), ('kind', 'kind'), ('whole', 'whole')):
            if r.get(src) and not (src == 'kind' and r[src] == 'result') and not (src == 'weight' and r[src] != 'debt'): d[k] = r[src]
        also = info['sec'].get(r['id'], (None, []))[1]
        if also: d['also'] = also
        if cb: d['cb'] = cb
        if sup: d['sup'] = sup
        recs[r['id']] = d
    dm = {d['id']: {k: d[k] for k in ('name', 'tier', 'source', 'statement', 'state', 'note', 'records', 'runs') if d.get(k)} for d in dia}
    data = {'when': datetime.date.today().strftime('%-d %b %Y'), 'bands': bands, 'R': recs, 'Dm': dm, 'F': F,
            'groups': [n for n, _ in S.GROUPS] + ['Failed, withdrawn, superseded or corrected'],
            'diaStates': {k: say for k, say, _ in R.ESTABLISHED_STATES}, 'diaTiers': R.ESTABLISHED_TIERS, 'fillSay': R.FILL_SAY}
    return data, home, new, dia
if __name__ == '__main__':
    data, home, new, dia = build()
    tpl = open(root + '/scripts/spine_map_template.html').read()
    out = R.SITE + '/spine-map.html'; os.makedirs(R.SITE, exist_ok=True)
    open(out, 'w').write(tpl.replace('/*DATA*/', json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')))
    once = sum(1 for r in new if home.get(r['id']) == 1); donce = sum(1 for d in dia if home.get(d['id']) == 1)
    bad = [r['id'] for r in new if home.get(r['id']) != 1] + [d['id'] for d in dia if home.get(d['id']) != 1]
    print(f"spine-map.html written: {len(new)} records, {once} drawn exactly once; {len(dia)} established results, {donce} drawn exactly once; "
          f"{sum(len(b['tiles']) for b in data['bands'])} tiles in {len(data['bands'])} bands; {len(data['F'])} steps; {os.path.getsize(out) / 1e6:.2f} MB" + (f"; NOT once: {', '.join(bad[:20])}" if bad else ''))
