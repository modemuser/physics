"""SPINE-INDEX.md: the one index of the new map by subject, the spine's chapters and sections (our decision, 4 Dec 2026).
    .venv/bin/python scripts/spine_index.py            # writes docs/SPINE-INDEX.md (local, generated: never edit by hand)
    .venv/bin/python scripts/spine_index.py --check    # exit 1 if a crystal record is unfiled, or a data file names a missing id or key
From registry/headlines.json (the sections, in order; their `short` is the rung of the records filed under them),
registry/results/*.jsonl, and registry/sections/: crystal.json (records not under a section-named rung: section key or null,
also, role), links.json (corrected_by, reproduces, superseded, stands, for the records re-rung from 'the reach of a tick'),
old-map.json (the old map, an index only), clusters.json.  A new crystal record is filed by giving it the `short` title of its
section as its rung, or a 'no section yet: ...' rung, or a line in registry/sections/crystal.json."""
import json, os, sys, collections
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(root, 'scripts'))
import registry as R
PREFIX = 'no section yet: '
STOREYS = ['What is presupposed', 'the chain of storeys', 'time: the straight and the coil', 'E1: the χ', 'E2: the latch', 'E3: the triangle', 'E4: the hub', 'E5: the four', 'E6: the sixteen',
           'E7 and E8: the families', 'the roof', 'the frame of eight', 'the two fours', 'the room no force touches', 'frames day after day']
LEDGER = ['what is put in', "Pictures"]
def J(p): return json.load(open(os.path.join(root, p)))
def J_opt(p, default):
    fp = os.path.join(root, p)
    return json.load(open(fp)) if os.path.isfile(fp) else default
def mark(r): return R.MARK_DEBT if r['status'] == 'open' and r.get('weight') == 'debt' else R.MARK[r['status']]
def build():
    hl = J('registry/headlines.json'); keys = [h['key'] for h in hl]; short = {h['short']: h['key'] for h in hl}
    new = R.load('new'); old = R.load('old'); problems = []
    cj = J_opt('registry/sections/crystal.json', {}); lk = J_opt('registry/sections/links.json', {}); oj = J_opt('registry/sections/old-map.json', {}); cc = J_opt('registry/sections/clusters.json', {})
    nid = {r['id']: r for r in new}; oid = {r['id']: r for r in old}
    for i, v in cj.items():
        if i not in nid: problems.append(f'crystal.json: no record {i}')
        for k in [v['section']] + v['also']:
            if k is not None and k not in keys: problems.append(f'crystal.json: {i}: no section {k}')
    for i in lk:
        if i not in nid: problems.append(f'links.json: no record {i}')
    for i, v in oj.items():
        if i not in oid: problems.append(f'old-map.json: no record {i}')
        for k in [v['section']] + v['also']:
            if k is not None and k not in keys: problems.append(f'old-map.json: {i}: no section {k}')
    sec = {}; cluster = {}; unfiled = []
    for r in new:
        i = r['id']
        if 'section' in r:
            sk = r['section']
            if sk and sk != 'none':
                if sk not in keys: problems.append(f"{i}: no section {sk}")
                sec[i] = (sk, list(r.get('also_in_sections') or []))
            else:
                cluster[i] = r.get('cluster') or (r['rung'][len(PREFIX):] if r['rung'].startswith(PREFIX) else 'no cluster named')
        elif r['rung'] in short: sec[i] = (short[r['rung']], [])
        elif r['rung'].startswith(PREFIX):
            if cc and r['rung'] not in cc.get('crystal_heap', []): problems.append(f"{i}: rung {r['rung']} is not a cluster of registry/sections/clusters.json")
            cluster[i] = r['rung'][len(PREFIX):]
        elif i in cj:
            v = cj[i]
            if v['section']: sec[i] = (v['section'], v['also'])
            else: cluster[i] = v.get('cluster') or 'no cluster named'
        else: unfiled.append(i)
    for i in unfiled: problems.append(f"{i}: unfiled (rung {nid[i]['rung']!r}): give it a section's short title as its rung, or a section field")
    return dict(hl=hl, keys=keys, new=new, old=old, nid=nid, oid=oid, cj=cj, lk=lk, oj=oj, cc=cc, sec=sec, cluster=cluster, unfiled=unfiled, problems=problems)
GROUPS = [('Lean', lambda r, rep: r['status'] == 'proven' and r.get('lean')),
          ('Computed', lambda r, rep: r['status'] == 'computed'),
          ('By hand and readings', lambda r, rep: r['status'] in ('by-hand', 'proven')),
          ('Put in or adopted', lambda r, rep: r['status'] in ('put-in', 'adopted')),
          ('Open questions and leads', lambda r, rep: True)]
def replaced(r, info):
    """(corrected_by list, superseded) for a record, from record fields directly or fallback tables."""
    v = info['lk'].get(r['id']) or info['cj'].get(r['id']) or {}
    cb = r.get('corrected_by') or v.get('corrected_by') or []
    sup = r['superseded'] if 'superseded' in r else (v.get('superseded') or False)
    return cb, sup
def line(r, info, cited, sec_key=None):
    cb, sup = replaced(r, info); t = r['title'].replace('\n', ' ')[:140]
    s = f"- {mark(r)} `{r['id']}` {r.get('date', '')} {t}"
    if sec_key is not None and r['id'] not in cited: s += ' (not cited by the section)'
    if cb: s += ' [corrected by ' + ', '.join(cb) + ']'
    if sup: s += ' [superseded' + (' by ' + sup if isinstance(sup, str) else '') + ']'
    also = info['sec'].get(r['id'], (None, []))[1]
    if also: s += ' [also: ' + ', '.join(also) + ']'
    return s
def write(info):
    hl = info['hl']; L = ['<!-- Generated by `.venv/bin/python scripts/spine_index.py` from registry/headlines.json, registry/results/*.jsonl and registry/sections/. Do not edit by hand. Local file. -->',
                          '', '# The spine index', '',
                          'The new map by subject: the spine\'s chapters and sections (`registry/headlines.json`), the claims each cites, and the records filed under it (rung = the section\'s short title, or a line in `registry/sections/crystal.json`). Old-map records are indexed only, from `registry/sections/old-map.json`.', '',
                          f"{len(info['new'])} records on the new map; {len(info['sec'])} filed under a section, {len(info['cluster'])} under no section yet; {len(info['unfiled'])} unfiled. Marks as in MAP.md.", '']
    by = collections.defaultdict(list)
    for r in info['new']:
        if r['id'] in info['sec']: by[info['sec'][r['id']][0]].append(r)
    oldby = collections.defaultdict(list)
    all_cited = {c for h in hl for c in h.get('records', []) + h.get('putins', [])} | {c for h in hl for p in h.get('parts', []) for c in p.get('records', [])}
    if info['oj']:
        for i, v in info['oj'].items():
            if v['section']: oldby[v['section']].append(i)
    else:
        for r in info['old']:
            sk = r.get('section')
            if sk and sk != 'none': oldby[sk].append(r['id'])
    g = None; pt = None
    for h in hl:
        if h.get('part') and h['part'] != pt: pt = h['part']; L += [f'# Part: {pt}', '']
        if h['group'] != g: g = h['group']; L += [f'## {g}', '']
        cited = set(h.get('records', [])) | {c for p in h.get('parts', []) for c in p['records']}
        L += [f"### {h['title']} (`{h['key']}`, {h['id']}; rung: {h['short']})", '', 'Claims cite: ' + (', '.join(f'`{c}`' for c in h.get('records', [])) or 'none') + '.', '']
        recs = by[h['key']]; used = set()
        for name, f in GROUPS:
            rs = [r for r in recs if r['id'] not in used and not replaced(r, info)[0] and not replaced(r, info)[1] and r['status'] not in ('failed', 'withdrawn') and f(r, None)]
            used |= {r['id'] for r in rs}
            if rs: L += [f'**{name}** ({len(rs)})', ''] + [line(r, info, cited, h['key']) for r in rs] + ['']
        rs = [r for r in recs if r['id'] not in used]
        if rs: L += [f'**Failed, withdrawn, superseded or corrected** ({len(rs)})', ''] + [line(r, info, cited, h['key']) for r in rs] + ['']
        if not recs: L += ['No new-map record is filed here; the section rests on the records it cites.', '']
        ids = oldby[h['key']]; oc = [i for i in ids if (info['oj'][i]['cited_by_spine'] if info['oj'] else i in all_cited)]
        L += [f"Old map: {len(ids)} records" + (f"; cited by the spine: {', '.join(f'`{i}`' for i in oc)}" if oc else '; none cited by the spine') + '.', '']
    L += ['## No section yet', '', 'Subjects the spine has no section for. New map:', '']
    cl = collections.defaultdict(list)
    for i, c in info['cluster'].items(): cl[c].append(i)
    for c, ids in cl.items(): L += [f'**{c}** ({len(ids)})', ''] + [line(info['nid'][i], info, set()) for i in ids] + ['']
    L += ['Old map (an index only; none of these is changed):', '']
    oc = collections.defaultdict(list)
    if info['oj']:
        for i, v in info['oj'].items():
            if not v['section']: oc[v.get('cluster') or 'no cluster named'].append(i)
    else:
        for r in info['old']:
            if not r.get('section') or r.get('section') == 'none': oc[r.get('cluster') or 'no cluster named'].append(r['id'])
    for c, ids in oc.items(): L.append(f"- {c}: {len(ids)} records ({', '.join(ids[:8])}{', ...' if len(ids) > 8 else ''})")
    L += ['', '## Kept beside the spine', '', 'The storeys\' ladder and the ledger of put-ins keep their rungs (they are the map\'s own structure, not the spine\'s). Records and rungs on the new map:', '']
    cnt = collections.Counter(r['rung'] for r in info['new'])
    L += ["**The storeys' ladder**", ''] + [f'- {x}: {cnt[x]}' for x in STOREYS if cnt[x]] + ['', '**The ledger of put-ins and the pictures**', ''] + [f'- {x}: {cnt[x]}' for x in LEDGER if cnt[x]]
    nm = sorted(x for x in cnt if x.startswith('names: '))
    L += ['', '**The named laws, hung by subject** (the `names:` rungs)', ''] + [f'- {x}: {cnt[x]}' for x in nm] + ['']
    if info['unfiled']: L += ['## Unfiled', ''] + [line(info['nid'][i], info, set()) for i in info['unfiled']] + ['']
    return '\n'.join(L)
if __name__ == '__main__':
    info = build()
    if '--check' in sys.argv:
        for p in info['problems']: print(p)
        print(len(info['problems']), 'problems'); sys.exit(1 if info['problems'] else 0)
    os.makedirs(R.DOCS, exist_ok=True); open(os.path.join(R.DOCS, 'SPINE-INDEX.md'), 'w').write(write(info) + '\n')
    print('docs/SPINE-INDEX.md written:', len(info['new']), 'records;', len(info['unfiled']), 'unfiled;', len(info['problems']), 'problems')
