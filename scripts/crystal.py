#!/usr/bin/env python3
"""Build site/proofs.html (and site/proofs-old.html with the argument old): the 5-library Lean proofs graph. Run: .venv/bin/python scripts/crystal.py"""
import html, ast, collections, datetime, glob, json, math, os, re, sys

WHICH = sys.argv[1] if len(sys.argv) > 1 and sys.argv[1] in ('new', 'old') else 'new'
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)

LIBS = ('Physics', 'Laws', 'Reached', 'Mixed', 'TopDown', 'Contrib')

# premise tags: parse (not execute) FILE and FOLDER from scripts/premises.py
FILE, FOLDER, NAMES = {}, {}, {}
try:
    for n in ast.parse(open('scripts/premises.py').read()).body:
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and getattr(n.targets[0], 'id', '') in ('FILE', 'FOLDER', 'NAMES'):
            {'FILE': FILE, 'FOLDER': FOLDER, 'NAMES': NAMES}[n.targets[0].id].update(ast.literal_eval(n.value))
except Exception as e:
    print('premises parse problem:', e)

KIND = {}
for t in 'COUNTS UNDO MARK WRITES'.split(): KIND[t] = 'presupposed'
for t in 'TABLES RECORD LIGHT MEETINGS TICKS WAYS GRID HEATMARK MEET ONECOUNT FIELDGRID BOUNCE FOURLINKS SCALE'.split(): KIND[t] = 'adopted'
for t in 'NET LINKS SCATTER RULE BOOST STEP TURN TWOANGLES FLOW STEADY RACE CHI SIX SHOWS'.split(): KIND[t] = 'put in'
KIND['MATH'] = 'borrowed'
for t in 'LATTICE AXES PARITY'.split(): KIND[t] = 'net'
for t in 'TOWER OLD'.split(): KIND[t] = 'tower'
PLABEL = {'COUNTS': 'P1', 'UNDO': 'P3', 'MARK': 'P4', 'WRITES': 'P4'}
NOTE = {'LINKS': ' (P2: owed, no longer presupposed; counted as put in)'}


def tags_for(key, text):
    m = re.search(r'\*\*Rests on:\*\*\s*([A-Z, ]+)\.', text)
    if m:
        return [t for t in re.split(r'[ ,]+', m.group(1)) if t]
    if key in FILE:
        return FILE[key].split()
    d = os.path.dirname(key)
    while d:
        if d in FOLDER:
            return FOLDER[d].split()
        d = os.path.dirname(d)
    return []


LEAN = 'src/lean'   # the Lean source folder (lakefile.toml: srcDir); a file's key is its path below it (Physics/E8/Basic)


def collect_files():
    if WHICH == 'old':
        return sorted(glob.glob(f'{LEAN}/TopDown/**/*.lean', recursive=True))
    out = []
    for lib in LIBS:
        if os.path.isdir(os.path.join(LEAN, lib)):
            out.extend(sorted(glob.glob(f'{LEAN}/{lib}/**/*.lean', recursive=True)))
    return out


files = collect_files()
keys = {os.path.relpath(f, LEAN)[:-5] for f in files}
nodes, idx = [], {}
for f in files:
    k = os.path.relpath(f, LEAN)[:-5]
    text = open(f, encoding='utf-8', errors='replace').read()
    lines = text.split('\n')
    imps = []
    for l in lines:
        m = re.match(r'import\s+((?:Physics|Laws|Reached|Mixed|TopDown|Contrib)\.[\w.]+)', l)
        if m:
            t = m.group(1).replace('.', '/')
            if t in keys and t != k:
                imps.append(t)
    thms = []
    for l in lines:
        m = re.match(r'(?:private\s+|protected\s+)?(theorem|lemma)\s+([^\s:({\[]+)', l)
        if m:
            thms.append(m.group(2))
    parts = k.split('/')
    lib = parts[0]
    folder = f'{lib}/{parts[1]}' if lib == 'Physics' and len(parts) >= 2 else lib
    idx[k] = len(nodes)
    nodes.append(dict(
        key=k, lib=lib, folder=folder, name=parts[-1],
        imps=sorted(set(imps)), nthm=len(thms), thms=thms,
        lines=len(lines), recs=[], tags=tags_for(k, text),
    ))

for rf in sorted(glob.glob('registry/results/*.jsonl')):
    for l in open(rf, encoding='utf-8'):
        l = l.strip()
        if not l:
            continue
        try:
            r = json.loads(l)
        except Exception:
            continue
        seen = set()
        for ref in r.get('lean') or []:
            k = ref.partition('.')[0]
            if k in idx and k not in seen:
                seen.add(k)
                nodes[idx[k]]['recs'].append(dict(
                    id=r.get('id', ''), title=r.get('title', ''),
                    status=r.get('status', ''), named=bool(r.get('name')),
                ))

N = len(nodes)
imps = [[idx[t] for t in n['imps']] for n in nodes]
users = [[] for _ in nodes]
for i, l in enumerate(imps):
    for j in l:
        users[j].append(i)

sys_depth = {}
sys.setrecursionlimit(10000)


def depth(i, stack=()):
    if i in sys_depth:
        return sys_depth[i]
    if i in stack:
        return 0
    same_lib = [j for j in imps[i] if nodes[j]['lib'] == nodes[i]['lib']]
    pool = same_lib if same_lib else imps[i]
    d = 0 if not pool else 1 + max(depth(j, stack + (i,)) for j in pool)
    sys_depth[i] = d
    return d


D = [depth(i) for i in range(N)]
basic_idx = idx.get('Physics/E8/Basic', -1)
if basic_idx >= 0:
    D[basic_idx] = 0
    for i, n in enumerate(nodes):
        if n['lib'] == 'Physics' and i != basic_idx and D[i] == 0:
            D[i] = 1


def closure(start, adj):
    seen, st = set(), [start]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    return seen


rested = [len(closure(i, users)) for i in range(N)]

# Spanning tree: each file hangs from its deepest same-library import; Physics roots hang on Physics/E8/Basic
tree = []
for i in range(N):
    lib = nodes[i]['lib']
    same_lib = [j for j in imps[i] if nodes[j]['lib'] == lib]
    if same_lib:
        tree.append(max(same_lib, key=lambda j: (D[j], rested[j])))
    elif lib == 'Physics' and basic_idx >= 0 and i != basic_idx:
        tree.append(basic_idx)
    else:
        tree.append(-1)

top = max(range(N), key=lambda i: D[i]) if N else 0
chain = [top] if N else []
while chain and imps[chain[-1]]:
    chain.append(max(imps[chain[-1]], key=lambda j: D[j]))

# Layout: one column in space. The bottom-up crystal (Physics) grows up from the floor, the top-down
# crystal (TopDown, with the Laws root) hangs down from the ceiling, and in the gap between them sit the files that
# meet: Reached (the named laws reached from Physics alone) and Mixed (bottom-up objects stated against top-down
# targets), each pulled sideways toward what it imports. Heights are set in the page (setY); here only the floor plan.
CENTRES = {
    'Physics': (0.0, 0.0),
    'TopDown': (0.0, 0.0),
    'Laws': (0.0, 0.0),
    'Reached': (60.0, 0.0),
    'Mixed': (-60.0, 0.0),
    'Contrib': (0.0, 120.0),
}

folders = sorted({n['folder'] for n in nodes}, key=lambda f: (0 if f.startswith('Physics/') else 1, -sum(1 for n in nodes if n['folder'] == f), f))
fi = {f: i for i, f in enumerate(folders)}
kids = [[] for _ in range(N)]
for i in range(N):
    if tree[i] >= 0:
        kids[tree[i]].append(i)
wt = [1.0] * N
for i in sorted(range(N), key=lambda i: -D[i]):
    if kids[i]:
        wt[i] = sum(wt[c] for c in kids[i])

pos = [None] * N
for lib in LIBS:
    lib_nodes = [i for i in range(N) if nodes[i]['lib'] == lib]
    if not lib_nodes:
        continue
    cx, cz = CENTRES[lib]
    RSTEP = 5.5 if lib == 'Physics' else 3.8
    SP = 7.5 if lib == 'Physics' else 5.2
    cnt = collections.Counter(D[i] for i in lib_nodes)
    maxd = max(D[i] for i in lib_nodes)
    RAD = {}
    for d in range(maxd + 1):
        base_r = 16.0 if lib == 'Physics' else 9.0
        RAD[d] = max(SP * cnt.get(d, 0) / (2 * math.pi), (RAD[d - 1] + RSTEP) if d else base_r)

    def place(i, a0, a1):
        a = (a0 + a1) / 2
        rad = 0.0 if (i == basic_idx) else RAD[D[i]]
        pos[i] = [round(cx + rad * math.cos(a), 2), 0.0, round(cz + rad * math.sin(a), 2)]
        ks = sorted(kids[i], key=lambda c: (fi[nodes[c]['folder']], -wt[c], nodes[c]['key']))
        tot = sum(wt[c] for c in ks) or 1.0
        x = a0
        for c in ks:
            w = (a1 - a0) * wt[c] / tot
            place(c, x, x + w)
            x += w

    roots = sorted([i for i in lib_nodes if tree[i] < 0], key=lambda i: (fi[nodes[i]['folder']], -wt[i], nodes[i]['key']))
    tw = sum(wt[i] for i in roots) or 1.0
    x = 0.0
    for i in roots:
        w = 2 * math.pi * wt[i] / tw
        place(i, x, x + w)
        x += w

for i in range(N):
    if pos[i] is None:
        pos[i] = [0.0, 0.0, 0.0]

for i, n in enumerate(nodes):
    n['id'] = i
    n['p'] = pos[i]
    n['depth'] = D[i]
    n['tree'] = tree[i]
    n['rested'] = rested[i]
    n['imps'] = imps[i]
    n['users'] = users[i]
    n['fi'] = fi[n['folder']]
    n['named'] = any(r['named'] for r in n['recs'])

edges = sum(len(l) for l in imps)
today = datetime.date.today().isoformat()
used = sorted({t for n in nodes for t in n['tags']})
nfiles = {t: sum(1 for n in nodes if t in n['tags']) for t in used}
order = ['presupposed', 'adopted', 'put in', 'borrowed', 'net', 'tower']
prem = [dict(name=t, kind=KIND.get(t, 'put in'), label=PLABEL.get(t, ''), text=NAMES.get(t, '') + NOTE.get(t, ''))
        for t in sorted(used, key=lambda t: (order.index(KIND.get(t, 'put in')), -nfiles[t], t))]
libdepth = {lib: max([D[i] for i in range(N) if nodes[i]['lib'] == lib] or [0]) for lib in LIBS}
data = dict(nodes=nodes, folders=folders, date=today, chain=chain, maxdepth=max(D) if D else 0, libdepth=libdepth, prem=prem)

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools')); import site_common
from site_words import sw
tpl = open('scripts/crystal_template.html', encoding='utf-8').read()
OUT = os.path.join('site', 'proofs.html' if WHICH == 'new' else 'proofs-old.html')   # the pages, as GitHub Pages serves them
os.makedirs('site', exist_ok=True)
HEADING = sw('proofs.heading') if WHICH == 'new' else sw('nav.proofs_old')
TITLE = f'{HEADING} — {site_common.SITE_TITLE}'
if WHICH == 'new':
    tpl = (
        tpl.replace('<title>The Lean trees</title>', '<title>' + html.escape(TITLE) + '</title>')
           .replace('<h1>The Lean trees</h1>', '<h1>' + html.escape(HEADING) + '</h1>')
    )
    subbar = site_common.section_line('method', 'proofs', prefix='')
    CRYSTAL_BELOW_MENU = (
        '#topbar{top:calc(var(--sn-h) + var(--sn2-h))} #showbar{top:calc(var(--sn-h) + var(--sn2-h) + 8px)}'
        ' .fp{top:calc(var(--sn-h) + var(--sn2-h) + var(--bar) + 6px);max-height:calc(100dvh - var(--sn-h) - var(--sn2-h) - var(--bar) - 20px)}'
        ' aside{top:calc(var(--sn-h) + var(--sn2-h) + var(--bar) + 6px)} body.clean aside{top:calc(var(--sn-h) + var(--sn2-h) + 10px)}'
        ' #hist{top:calc(var(--sn-h) + var(--sn2-h) + var(--bar))} body.clean #hist{top:calc(var(--sn-h) + var(--sn2-h))}'
        ' @media (max-width:760px){aside, body.clean aside{top:auto}}'
    )
else:
    crumb = site_common.breadcrumb([('Method', 'method.html'), (sw('nav.proofs'), 'proofs.html')], HEADING)
    tpl = (
        tpl.replace('<title>The Lean trees</title>', '<title>' + html.escape(TITLE) + '</title>')
           .replace('<h1>The Lean trees</h1>', '<h1>' + html.escape(HEADING) + '</h1>\n' + crumb)
           .replace('<p>The proofs are drawn as two trees.', '<p class="lead">' + html.escape(sw('lead.proofs_old')) + '</p>\n<p>The proofs are drawn as two trees.', 1)
    )
    subbar = ''
    CRYSTAL_BELOW_MENU = (
        '#topbar{top:var(--sn-h)} #showbar{top:calc(var(--sn-h) + 8px)}'
        ' #topbar .breadcrumb{margin:0;font-size:12px;flex:none;white-space:nowrap}'
        ' .fp{top:calc(var(--sn-h) + var(--bar) + 6px);max-height:calc(100dvh - var(--sn-h) - var(--bar) - 20px)}'
        ' aside{top:calc(var(--sn-h) + var(--bar) + 6px)} body.clean aside{top:calc(var(--sn-h) + 10px)}'
        ' #hist{top:calc(var(--sn-h) + var(--bar))} body.clean #hist{top:var(--sn-h)}'
        ' @media (max-width:760px){aside, body.clean aside{top:auto}}'
    )
# The crystal's history (since 10 Dec 2026): registry/crystal-history.json, frozen from the private archive's git by
# tools/migrate/freeze_crystal_history.py: the files and imports of each day, the bottom-up and the top-down
# crystallisation growing towards each other, and the recrystallisation into the public libraries as one marked step.
# Inlined (about 0.15 MB) so the page also works when opened from disk; only on proofs.html.
HIST_P = 'registry/crystal-history.json'
hist = 'null'
if WHICH == 'new' and os.path.isfile(HIST_P):
    hist = open(HIST_P, encoding='utf-8').read().strip().replace('</', '<\\/')
page = tpl.replace('/*HIST*/', hist)
page = site_common.insert_site_nav(page, active='method', prefix='', fixed=True, extra_css=CRYSTAL_BELOW_MENU, subbar=subbar)
open(OUT, 'w', encoding='utf-8').write(
    page.replace('/*DATA*/', json.dumps(data, ensure_ascii=False).replace('</', '<\\/'))
)
top3 = sorted(range(N), key=lambda i: -rested[i])[:3]
print('files', N, 'edges', edges, 'theorems', sum(n['nthm'] for n in nodes), 'named files', sum(n['named'] for n in nodes))
print('wrote', os.path.join(root, OUT))
