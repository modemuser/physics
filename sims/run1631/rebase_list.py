"""Which proven records (old map, not crystal/rebase) have a Lean file whose header tags include RULE / COUNTS.
Counts everything, and the subset carrying a `name` field. Output: rebase_list.json (read only on the repo)."""
import re, glob, json, os
R = '<local-path>'
tags = {}
for f in glob.glob(R + '/Physics/**/*.lean', recursive=True):
    if '/Storeys/' in f or '/Bridge/' in f:
        continue
    s = open(f).read(2500)
    m = re.search(r'\*\*Rests on:\*\*\s*([^(\n]*)', s)
    if m:
        key = f[len(R) + 8:-5]
        tags[key] = set(t.strip(' .') for t in re.split(r'[,\s]+', m.group(1)) if t.strip(' .'))
recs = []
for f in glob.glob(R + '/registry/results/*.jsonl'):
    b = os.path.basename(f)
    if b in ('crystal.jsonl', 'rebase.jsonl'):
        continue
    for l in open(f):
        d = json.loads(l); d['_f'] = b; recs.append(d)
out = {}
for t in ('RULE', 'COUNTS'):
    out[t] = []
for d in recs:
    if d.get('status') != 'proven':
        continue
    leans = d.get('lean') or []
    if isinstance(leans, str):
        leans = [leans]
    files = {x.rsplit('.', 1)[0] for x in leans}
    T = set()
    for fl in files:
        T |= tags.get(fl, set())
    for t in ('RULE', 'COUNTS'):
        if t in T:
            out[t].append({'id': d['id'], 'name': d.get('name'), 'title': d['title'][:90]})
res = {t: {'all': len(v), 'named': [x for x in v if x['name']], 'n_named': sum(1 for x in v if x['name'])} for t, v in out.items()}
res['both_named'] = sorted({x['id'] for x in out['RULE'] if x['name']} | {x['id'] for x in out['COUNTS'] if x['name']})
res['n_tag_files'] = len(tags)
json.dump(res, open(R + '/sims/run1631/rebase_list.json', 'w'), indent=1)
for t in ('RULE', 'COUNTS'):
    print(t, 'all proven', res[t]['all'], 'named', res[t]['n_named'])
    for x in res[t]['named']:
        print('  ', x['id'], x['name'], '|', x['title'])
print('union named', len(res['both_named']), 'tag files', len(tags))

# tags of each named record (all tags of its Lean files)
rows = []
for t in ('RULE', 'COUNTS'):
    pass
byid = {d['id']: d for d in recs}
for i in res['both_named']:
    d = byid[i]
    leans = d.get('lean') or []
    if isinstance(leans, str): leans = [leans]
    T = set()
    for x in leans: T |= tags.get(x.rsplit('.', 1)[0], set())
    rows.append((i, d.get('name'), sorted(T)))
    print(i, d.get('name'), sorted(T))
res['tags'] = rows
json.dump(res, open(R + '/sims/run1631/rebase_list.json', 'w'), indent=1)
