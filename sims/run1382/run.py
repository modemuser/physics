"""run1382: a rule of rendering? Systematic search of scaffolding predicates against the standard model's list.
Run from the repo root: .venv/bin/python sims/run1382/run.py   (writes sims/run1382/results.json)
Exact: all counts are whole numbers; pairings are integers (E8 Cartan form). Matrix products use float32 on small
whole numbers (exact below 2^24). NAMINGS used (assumed as the atlas gives them): colour = nodes 1,3; weak = node 2;
hypercharge reading A; the four copies LAB and their mirrors; the two fives' labels of tower/standard_model.py.
The TARGETS use the namings; the PREDICATES do not (scaffolding distinctions only).
"""
import json, sys, itertools
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '.')
from tower import e8, standard_model as sm

R = e8.ROOTS
N = len(R)
IDX = e8.INDEX
P = e8.pair
M = sm.build()
rows = M['rows']
J = json.load(open('notes/storeys/the-240-sorted.json'))
JR = {tuple(r['root']): r for r in J['roots']}
Jrows = [JR[v] for v in R]
CM = np.array(e8.CARTAN)
RA = np.array(R, dtype=np.int64)
PAIR = RA @ CM @ RA.T            # PAIR[i][j] = pairing of root i with root j
NEG = [IDX[e8.neg(v)] for v in R]
LAB4 = sm.LAB

# ------------------------------------------------------------------ classes (disjoint, 13)
copy_place = {t: M['place_of_copy'][t] for t in LAB4}
CL = []
for i, r in enumerate(rows):
    g = r['g']
    if g == 'matter':
        cp = tuple(r['cp'])
        base = cp if cp in LAB4 else tuple(-x for x in cp)
        side = 'm' if cp not in LAB4 else 's'
        third = base != LAB4[3]
        if third:
            CL.append(('m3%s_nuc' if r['mem'] == 'nu^c' else 'm3%s') % side)
        else:
            CL.append('c4' + side)
    elif g == 'carriers':
        CL.append('colour6' if r['kind'] == 'carrier' and r['w2'] == 0 else 'weak2')
    else:
        CL.append({'leptoquark': 'lq', 'slab5': 's5', 'weakpair': 'wp', 'coltrip': 'ct', 'nocharge': 'nc'}[g])
CLASSES = ['m3s', 'm3s_nuc', 'm3m', 'm3m_nuc', 'c4s', 'c4m', 'colour6', 'weak2', 'lq', 's5', 'wp', 'ct', 'nc']
csize = Counter(CL)
assert [csize[c] for c in CLASSES] == [45, 3, 45, 3, 16, 16, 6, 2, 12, 20, 24, 36, 12], csize
assert sum(csize.values()) == 240
CIDX = {c: [i for i in range(N) if CL[i] == c] for c in CLASSES}
CLV = np.array([CLASSES.index(c) for c in CL])


def short(i):
    r = rows[i]
    if r['g'] == 'matter':
        cp = tuple(r['cp'])
        side = 'sixteen' if cp in LAB4 else 'mirror'
        base = cp if cp in LAB4 else tuple(-x for x in cp)
        return '%s%s of copy %d' % (r['mem'], '' if side == 'sixteen' else ' (mirror)', LAB4.index(base) + 1)
    return {'carriers': 'carrier', 'leptoquark': 'slab-4 twelve', 'slab5': 'slab-5 twenty', 'weakpair': 'Higgs-shaped',
            'coltrip': 'triplet root', 'nocharge': 'copy-to-copy carrier'}[r['g']]


# ------------------------------------------------------------------ targets (as weights per class: +1 required, -1 forbidden, 0 free)
def tw(req, free=()):
    return {c: (1 if c in req else 0 if c in free else -1) for c in CLASSES}

T1_16 = ['m3s', 'm3s_nuc', 'm3m', 'm3m_nuc']
T1_15 = ['m3s', 'm3m']
CARR = ['colour6', 'weak2']
VARIANTS = {
    'T1 with nu^c (96)': tw(T1_16),
    'T1 without nu^c, nu^c unwanted (90)': tw(T1_15),
    'T1 without nu^c, nu^c free (90 to 96)': tw(T1_15, free=['m3s_nuc', 'm3m_nuc']),
    'T1 one side only, with nu^c (48)': tw(['m3s', 'm3s_nuc']),
    'T1+T2 with nu^c (104)': tw(T1_16 + CARR),
    'T1+T2 without nu^c (98)': tw(T1_15 + CARR),
    'T1+T2 with nu^c, Higgs-shaped free (104 to 128)': tw(T1_16 + CARR, free=['wp']),
    'T1+T2 without nu^c, Higgs-shaped free': tw(T1_15 + CARR, free=['wp']),
    'T1 with nu^c, carriers free': tw(T1_16, free=CARR),
}

# ------------------------------------------------------------------ features
FEAT = {}      # name -> list of values (len 240); kind decided by type
KIND = {}


def add_feat(name, vals, kind=None):
    vals = list(vals)
    FEAT[name] = vals
    if kind is None:
        kind = 'bool' if all(isinstance(x, bool) for x in vals) else 'cat' if any(isinstance(x, str) for x in vals) else 'int'
    KIND[name] = kind


top = [e8.top(v) for v in R]
add_feat('storey (slab)', top)
add_feat('hub level', [v[3] for v in R])
add_feat('|hub level|', [abs(v[3]) for v in R])
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
day = [P(v, BETA) for v in R]
add_feat('frames a day (day of thirty)', day)
add_feat('|frames a day|', [abs(x) for x in day])
add_feat('frames a day parity odd', [x % 2 == 1 for x in day])
add_feat('frames a day mod 3 == 0', [x % 3 == 0 for x in day])
for j in range(8):
    add_feat('coefficient on node %d (pairing with its direction)' % (j + 1), [v[j] for v in R])
    add_feat('|coefficient on node %d|' % (j + 1), [abs(v[j]) for v in R])
    add_feat('pairing with node %d root' % (j + 1), [P(v, e8.node(j)) for v in R])
add_feat('pairing with the top root', [P(v, e8.THETA) for v in R])
add_feat('|pairing with the top root|', [abs(P(v, e8.THETA)) for v in R])
add_feat('pairing with the place rule root', [P(v, e8.RHO) for v in R])
add_feat('|pairing with the place rule root|', [abs(P(v, e8.RHO)) for v in R])
add_feat('max |coefficient|', [max(abs(x) for x in v) for v in R])
add_feat('sum of |coefficients|', [sum(abs(x) for x in v) for v in R])
add_feat('height (sum of coefficients)', [sum(v) for v in R])
add_feat('support size (nodes used)', [sum(1 for x in v if x) for v in R])
add_feat('positive root (all coefficients >= 0)', [all(x >= 0 for x in v) for v in R])
add_feat('negative root (all coefficients <= 0)', [all(x <= 0 for x in v) for v in R])
add_feat('block', [r['blk'] for r in rows])
add_feat('in the first four', [r['blk'] == 'first four' for r in rows])
add_feat('in the second four', [r['blk'] == 'second four' for r in rows])
add_feat('in a four', [r['blk'] in ('first four', 'second four') for r in rows])
add_feat('in a block of 64', [r['blk'].startswith('block') for r in rows])
add_feat('census class', [r['cenk'] for r in rows])
add_feat('census: a sixteen (a copy)', [r['cenk'] == 'copy' for r in rows])
add_feat('census: a ten', [r['cenk'] == 'ten' for r in rows])
add_feat('census: a one', [r['cenk'] == 'one' for r in rows])
add_feat('census: storey 5', [r['cenk'] == 'storey5' for r in rows])


def places(lab):
    kind, t = lab
    return set(t)


RP = [places(M['RL'][v][1]) for v in R]
FP = [places(M['FL'][v][1]) for v in R]
add_feat('room places contain place 0', [0 in s for s in RP])
add_feat('room place set size', [len(s) for s in RP])
add_feat('room place set is a single place 1 to 3', [len(s) == 1 and min(s) in (1, 2, 3) for s in RP])
add_feat('room places contain place 4', [4 in s for s in RP])
add_feat('room places max', [max(s) if s else -1 for s in RP])
add_feat('room places min', [min(s) if s else -1 for s in RP])
add_feat('room kind', [M['RL'][v][1][0] for v in R])
add_feat('room k (size on the five, 0..4)', [M['RL'][v][0] for v in R])
add_feat('forces slots contain a weak slot (3 or 4)', [bool(s & {3, 4}) for s in FP])
add_feat('forces slots contain slot 3', [3 in s for s in FP])
add_feat('forces slots contain slot 4', [4 in s for s in FP])
add_feat('forces slot set size', [len(s) for s in FP])
add_feat('forces colour slots used (0..2)', [len(s & {0, 1, 2}) for s in FP])
add_feat('forces kind', [M['FL'][v][1][0] for v in R])
add_feat('forces k', [M['FL'][v][0] for v in R])

# whole at every floor (run 1376's rule A) and straight string
def is_root_or_zero(w):
    return all(x == 0 for x in w) or tuple(w) in e8.ROOTSET


whole = [all(is_root_or_zero(tuple(v[:n]) + (0,) * (8 - n)) for n in range(1, 8)) for v in R]
add_feat('whole at every floor (cut-offs are roots)', whole)
EDGE = [(a - 1, b - 1) for a, b in e8.EDGES]


def is_string(v):
    s = {j for j in range(8) if v[j]}
    if not s or not (all(v[j] == 1 for j in s) or all(v[j] == -1 for j in s)):
        return False
    deg = {j: sum(1 for a, b in EDGE if (a == j and b in s) or (b == j and a in s)) for j in s}
    # connected path: connected and max degree <= 2, edges = |s|-1
    ne = sum(1 for a, b in EDGE if a in s and b in s)
    if ne != len(s) - 1 or max(deg.values()) > 2:
        return False
    return True


add_feat('a straight string of the diagram (all coefficients one, one path)', [is_string(v) for v in R])
add_feat('all coefficients 0 or 1 in size (|c| <= 1)', [max(abs(x) for x in v) <= 1 for v in R])

# lines with carriers
carrier_ids = [i for i, r in enumerate(rows) if r['kind'] == 'carrier']
colour_c = [i for i in carrier_ids if rows[i]['w2'] == 0]
weak_c = [i for i in carrier_ids if rows[i]['w2'] != 0]
assert len(colour_c) == 6 and len(weak_c) == 2
met = lambda i, c: abs(int(PAIR[i][c])) == 1
add_feat('on a line with the weak carrier', [any(met(i, c) for c in weak_c) for i in range(N)])
add_feat('number of colour carriers it lies on a line with (0..6)', [sum(met(i, c) for c in colour_c) for i in range(N)])
add_feat('on a line with some colour carrier', [any(met(i, c) for c in colour_c) for i in range(N)])
add_feat('number of the 8 carriers on a line with it', [sum(met(i, c) for c in carrier_ids) for i in range(N)])
for k, c in enumerate(colour_c):
    add_feat('on a line with colour carrier %d' % k, [met(i, c) for i in range(N)])

# cycles of turns
NAMEKEY = [(r['multiplet'], r['T3'], r['Q'], r['state']) for r in Jrows]
WORDS = {'T1': [0], 'T2': [0, 1], 'T3': [0, 1, 2], 'T4': [0, 1, 2, 3], 'T5': [0, 1, 2, 3, 4], 'T6': list(range(6)), 'T7': list(range(7)),
         'T8 (day of 30)': list(range(8)), 'turn of 24': [0, 1, 2, 3, 4, 6, 7], 'nodes 7,8 (order 3)': [6, 7]}


def perm_of(word):
    out = []
    for v in R:
        for j in word:
            v = e8.mirror_node(j, v)
        out.append(IDX[v])
    return out


def cycles_of(p):
    seen = [False] * N
    cyc = {}
    for i in range(N):
        if not seen[i]:
            c = [i]
            seen[i] = True
            j = p[i]
            while j != i:
                c.append(j)
                seen[j] = True
                j = p[j]
            for x in c:
                cyc[x] = c
    return cyc


PERMS = {}
for nm, w in WORDS.items():
    p = perm_of(w)
    PERMS[nm] = p
    cyc = cycles_of(p)
    add_feat('cycle length under %s' % nm, [len(cyc[i]) for i in range(N)])
    add_feat('its cycle under %s keeps its name all round' % nm, [len({NAMEKEY[x] for x in cyc[i]}) == 1 for i in range(N)])
    add_feat('fixed by %s' % nm, [p[i] == i for i in range(N)])


def power(p, k):
    out = list(range(N))
    for _ in range(k):
        out = [p[x] for x in out]
    return out


g24 = PERMS['turn of 24']
for k in (3, 8, 12):
    pk = power(g24, k)
    add_feat('name kept by %d steps of the turn of 24' % k, [NAMEKEY[pk[i]] == NAMEKEY[i] for i in range(N)])
    add_feat('root fixed by %d steps of the turn of 24' % k, [pk[i] == i for i in range(N)])

# chain's symmetries: mirror node 1, mirror node 2, mirror in the top root, minus one: the 16
gens = [[IDX[e8.mirror_node(0, v)] for v in R], [IDX[e8.mirror_node(1, v)] for v in R],
        [IDX[tuple(int(x) for x in e8.mirror_root(e8.THETA, v))] for v in R], NEG]
group = {tuple(range(N))}
todo = [tuple(range(N))]
while todo:
    g = todo.pop()
    for h in gens:
        w = tuple(h[x] for x in g)
        if w not in group:
            group.add(w)
            todo.append(w)
assert len(group) == 16, len(group)
orb = [len({g[i] for g in group}) for i in range(N)]
stab = [sum(1 for g in group if g[i] == i) for i in range(N)]
add_feat('orbit size under the chain\'s 16 symmetries', orb)
add_feat('number of the 16 symmetries that keep it', stab)
orb_up = [len({min(g[i], NEG[g[i]]) for g in group}) for i in range(N)]
add_feat('orbit size up to sign under the 16', orb_up)

# neighbours at square two (roots w with |pairing| = 1), counted by fine kind
FINE = [short(i) if rows[i]['g'] != 'matter' else ('sixteen' if tuple(rows[i]['cp']) in LAB4 else 'mirror') + ' of copy-class' for i in range(N)]
# neighbour kinds: group-level, plus matter split into three-copies and fourth (class names)
NK = {'matter (three copies)': ['m3s', 'm3s_nuc', 'm3m', 'm3m_nuc'], 'fourth copy and mirror': ['c4s', 'c4m'], 'colour carriers': ['colour6'],
      'weak carriers': ['weak2'], 'slab-4 twelve': ['lq'], 'slab-5 twenty': ['s5'], 'Higgs-shaped': ['wp'], 'triplet roots': ['ct'],
      'copy-to-copy carriers': ['nc']}
ABS1 = (np.abs(PAIR) == 1)
for nm, cls in NK.items():
    msk = np.array([c in cls for c in CL])
    add_feat('number of square-two neighbours that are %s' % nm, [int(ABS1[i][msk].sum()) for i in range(N)])
add_feat('total square-two neighbours', [int(ABS1[i].sum()) for i in range(N)])

# ------------------------------------------------------------------ atoms
atoms = {}      # key bytes -> (desc, mask np.uint8)


def put(desc, vals):
    arr = np.array(vals, dtype=np.uint8)
    key = arr.tobytes()
    if arr.sum() in (0, N):
        return
    if key not in atoms or len(desc) < len(atoms[key][0]):
        atoms[key] = (desc, arr)


for nm, vals in FEAT.items():
    kind = KIND[nm]
    if kind == 'bool':
        put(nm, vals)
        put('not: ' + nm, [not x for x in vals])
    elif kind == 'cat':
        for c in sorted(set(vals)):
            put('%s = %s' % (nm, c), [x == c for x in vals])
            put('%s != %s' % (nm, c), [x != c for x in vals])
    else:
        ds = sorted(set(vals))
        for c in ds:
            put('%s = %s' % (nm, c), [x == c for x in vals])
            put('%s <= %s' % (nm, c), [x <= c for x in vals])
            put('%s >= %s' % (nm, c), [x >= c for x in vals])
        if len(ds) <= 15:
            for a, b in itertools.combinations(ds, 2):
                put('%s in [%s, %s]' % (nm, a, b), [a <= x <= b for x in vals])
        if min(ds) < 0:
            for c in sorted({abs(x) for x in vals}):
                put('|%s| <= %s' % (nm, c), [abs(x) <= c for x in vals])
        if len(ds) > 2:
            put('%s even' % nm, [x % 2 == 0 for x in vals])
# the six rules of the brief, put in by name too
def mx(i): return max(abs(x) for x in R[i])


for c in (1, 2, 3):
    put('(c) every coefficient at most %d' % c, [mx(i) <= c for i in range(N)])
put('(a) |hub level| <= 3', [abs(R[i][3]) <= 3 for i in range(N)])
put('(d1) room places contain 0 or single place 1 to 3', [(0 in RP[i]) or (len(RP[i]) == 1 and min(RP[i]) in (1, 2, 3)) for i in range(N)])
put('(e1) at right angles to the top root', [P(v, e8.THETA) == 0 for v in R])
put('(e2) pairing with the top root at most 1', [abs(P(v, e8.THETA)) <= 1 for v in R])
nA = len(atoms)
print('atoms (distinct masks):', nA)
keys = list(atoms)
descs = [atoms[k][0] for k in keys]
A = np.stack([atoms[k][1] for k in keys]).astype(np.float32)      # n x 240
n = len(keys)
cls_mask = np.stack([(CLV == k) for k in range(len(CLASSES))]).astype(np.float32)   # 13 x 240
asz = A.sum(1)
a_c = A @ cls_mask.T           # n x 13: hits of each atom per class
OUT = {'n_atoms': n, 'n_features': len(FEAT)}


def class_counts_of_mask(mask):
    return {c: int(sum(1 for i in CIDX[c] if mask[i])) for c in CLASSES}


def describe_mask(mask, maxnames=40):
    cc = class_counts_of_mask(mask)
    nm = Counter(short(i) for i in range(N) if mask[i])
    return {'size': int(sum(mask)), 'by_class': {k: v for k, v in cc.items() if v}, 'names': dict(nm.most_common(maxnames))}


def error_of(w, cc):
    err_miss = sum(csize[c] - cc[c] for c in CLASSES if w[c] == 1)
    err_extra = sum(cc[c] for c in CLASSES if w[c] == -1)
    return err_miss, err_extra


W = {vn: np.array([w[c] for c in CLASSES], dtype=np.float32) for vn, w in VARIANTS.items()}
CONST = {vn: float(sum(csize[c] for c in CLASSES if VARIANTS[vn][c] == 1)) for vn in VARIANTS}

# ---- single predicates
RES = {'variants': {}}
for vn, w in VARIANTS.items():
    wv = W[vn]
    err = CONST[vn] - (a_c * (wv > 0)).sum(1) + (a_c * (wv < 0)).sum(1)       # misses + extras
    order = np.argsort(err, kind='stable')[:12]
    RES['variants'][vn] = {'single': [], 'pair': []}
    for k in order:
        mask = A[k]
        cc = class_counts_of_mask(mask)
        miss, extra = error_of(VARIANTS[vn], cc)
        RES['variants'][vn]['single'].append({'rule': descs[k], 'misses': miss, 'extras': extra, 'size': int(asz[k]), 'by_class': {c: v for c, v in cc.items() if v}})

# ---- pairs by and / or / and-not (error matrix per variant, in chunks)
Mc = np.empty((len(CLASSES), n, n), dtype=np.float32)
for k in range(len(CLASSES)):
    Ak = A * cls_mask[k][None, :]
    Mc[k] = Ak @ A.T            # intersection counts per class
print('pair matrices done')
for vn, w in VARIANTS.items():
    wv = W[vn]
    # AND: hits_c = Mc[c]; OR: a_c[a]+a_c[b]-Mc ; ANDNOT (a and not b): a_c[a]-Mc
    # error = CONST - sum_{req} hits + sum_{forb} hits
    coef = -(wv > 0).astype(np.float32) + (wv < 0).astype(np.float32)          # +1 for forbidden, -1 for required
    E_and = np.full((n, n), CONST[vn], dtype=np.float32)
    S_a = (a_c * coef[None, :]).sum(1)           # n: sum coef*a_c
    for k in range(len(CLASSES)):
        if coef[k] != 0:
            E_and += coef[k] * Mc[k]
    # sum_c coef_c * Mc[c] = E_and - CONST
    X = E_and - CONST[vn]
    E_or = CONST[vn] + S_a[:, None] + S_a[None, :] - X
    E_andnot = CONST[vn] + S_a[:, None] - X
    cands = []
    for opname, E in (('and', E_and), ('or', E_or), ('and not', E_andnot)):
        if opname != 'and not':
            iu = np.triu_indices(n, 1)
            vals = E[iu]
            sel = np.argpartition(vals, 40)[:40]
            for s in sel:
                cands.append((float(vals[s]), opname, int(iu[0][s]), int(iu[1][s])))
        else:
            flat = E.ravel()
            sel = np.argpartition(flat, 40)[:40]
            for s in sel:
                a_, b_ = divmod(int(s), n)
                if a_ != b_:
                    cands.append((float(flat[s]), opname, a_, b_))
    cands.sort(key=lambda t: t[0])
    outl = []
    seen = set()
    for e, op, a_, b_ in cands:
        ma, mb = A[a_].astype(bool), A[b_].astype(bool)
        mask = (ma & mb) if op == 'and' else (ma | mb) if op == 'or' else (ma & ~mb)
        key = mask.tobytes()
        if key in seen:
            continue
        seen.add(key)
        cc = class_counts_of_mask(mask)
        miss, extra = error_of(VARIANTS[vn], cc)
        assert miss + extra == int(round(e)), (vn, op, descs[a_], descs[b_], miss + extra, e)
        outl.append({'rule': '(%s) %s (%s)' % (descs[a_], op, descs[b_]), 'misses': miss, 'extras': extra, 'size': int(mask.sum()),
                     'by_class': {c: v for c, v in cc.items() if v}})
        if len(outl) >= 12:
            break
    RES['variants'][vn]['pair'] = outl
    # exact counts: how many pair rules (any op) give error 0 ?
    nz = int((E_and == 0).sum() // 2 + (E_or == 0).sum() // 2 + (E_andnot == 0).sum())
    RES['variants'][vn]['pairs_with_zero_error_total'] = nz
    nz_single = int(((CONST[vn] - (a_c * (wv > 0)).sum(1) + (a_c * (wv < 0)).sum(1)) == 0).sum())
    RES['variants'][vn]['singles_with_zero_error'] = nz_single
    # which pairs give zero error: list up to 15 with simplest descriptions (and only)
    zs = []
    for opname, E in (('and', E_and), ('or', E_or), ('and not', E_andnot)):
        pos = np.argwhere(E == 0)
        for a_, b_ in pos:
            if a_ == b_ or (opname != 'and not' and a_ > b_):
                continue
            zs.append((len(descs[a_]) + len(descs[b_]), opname, int(a_), int(b_)))
    zs.sort()
    RES['variants'][vn]['zero_error_pairs_simplest'] = ['(%s) %s (%s)' % (descs[a_], op, descs[b_]) for _, op, a_, b_ in zs[:25]]
    # non-trivial: neither atom alone has zero error; one entry per distinct mask, simplest description
    errs1 = CONST[vn] - (a_c * (wv > 0)).sum(1) + (a_c * (wv < 0)).sum(1)
    nt = {}
    for ln, op, a_, b_ in zs:
        if errs1[a_] == 0 or errs1[b_] == 0:
            continue
        ma, mb = A[a_].astype(bool), A[b_].astype(bool)
        mask = (ma & mb) if op == 'and' else (ma | mb) if op == 'or' else (ma & ~mb)
        key = mask.tobytes()
        if key not in nt:
            nt[key] = ('(%s) %s (%s)' % (descs[a_], op, descs[b_]), int(mask.sum()))
    RES['variants'][vn]['nontrivial_zero_error_pairs'] = {'count_distinct_sets': len(nt), 'examples': [v for v in list(nt.values())[:20]]}
    print(vn, 'zero-error singles', nz_single, 'pairs', nz)

# ------------------------------------------------------------------ the six named rules, plainly
def mask_of_desc(d):
    return atoms[keys[descs.index(d)]][1].astype(bool)


def pred_mask(fn):
    return np.array([bool(fn(i)) for i in range(N)])


NAMED = {}
NAMED['(a) |hub level| <= 3'] = pred_mask(lambda i: abs(R[i][3]) <= 3)
for b in (0, 1, 2, 3, 4, 5, 6):
    NAMED['(a) |hub level| <= %d' % b] = pred_mask(lambda i, b=b: abs(R[i][3]) <= b)
NAMED['(a) hub level 0..3 or -3..0 as the matter of copies 1-3 (|hub|<=3 and not slab-restricted)'] = NAMED['(a) |hub level| <= 3']
for b in (1, 2, 3, 4, 5, 6, 8, 12, 16, 24):
    NAMED['(b) |frames a day| <= %d' % b] = pred_mask(lambda i, b=b: abs(day[i]) <= b)
for c in (1, 2, 3):
    NAMED['(c) every coefficient on the nodes at most %d' % c] = pred_mask(lambda i, c=c: mx(i) <= c)
NAMED['(d1) room places contain 0 or a single place 1 to 3'] = pred_mask(lambda i: (0 in RP[i]) or (len(RP[i]) == 1 and min(RP[i]) in (1, 2, 3)))
NAMED['(d2) room places contain place 0'] = pred_mask(lambda i: 0 in RP[i])
NAMED['(d3) room places a single place 1 to 3'] = pred_mask(lambda i: len(RP[i]) == 1 and min(RP[i]) in (1, 2, 3))
NAMED['(d4) room places contain 0 or a single place 1 to 3, and not 4 anywhere'] = pred_mask(lambda i: (4 not in RP[i]) and ((0 in RP[i]) or (len(RP[i]) == 1 and min(RP[i]) in (1, 2, 3))))
NAMED['(e1) at right angles to the top root'] = pred_mask(lambda i: P(R[i], e8.THETA) == 0)
NAMED['(e2) pairing with the top root at most one'] = pred_mask(lambda i: abs(P(R[i], e8.THETA)) <= 1)
cycles24 = cycles_of(g24)
NAMED['(f1) cycle of the turn of 24 keeps names all round'] = pred_mask(lambda i: len({NAMEKEY[x] for x in cycles24[i]}) == 1)
p8 = power(g24, 8)
NAMED['(f2) name kept by 8 steps of the turn of 24'] = pred_mask(lambda i: NAMEKEY[p8[i]] == NAMEKEY[i])
p3 = power(g24, 3)
NAMED['(f3) name kept by 3 steps of the turn of 24'] = pred_mask(lambda i: NAMEKEY[p3[i]] == NAMEKEY[i])
NAMED['(f4) name kept by 8 steps AND by 3 steps'] = NAMED['(f2) name kept by 8 steps of the turn of 24'] & NAMED['(f3) name kept by 3 steps of the turn of 24']
NAMED['whole at every floor (the 68)'] = np.array(whole)
NAMED['(a)+(d4): |hub|<=3 and room places not holding 4 and (0 or single 1..3)'] = NAMED['(a) |hub level| <= 3'] & NAMED['(d4) room places contain 0 or a single place 1 to 3, and not 4 anywhere']
NAMED['sixteen (census copy) and |hub|<=3'] = pred_mask(lambda i: rows[i]['cenk'] == 'copy' and abs(R[i][3]) <= 3)
NAMED['census copy and room places not holding 4'] = pred_mask(lambda i: rows[i]['cenk'] == 'copy' and 4 not in RP[i])
NAMED['census copy and room places max <= 3 and |hub|<=3'] = pred_mask(lambda i: rows[i]['cenk'] == 'copy' and 4 not in RP[i] and abs(R[i][3]) <= 3)
NAMED['census copy and not the hub levels -6..-3 / 3..6 (|hub| <= 2)'] = pred_mask(lambda i: rows[i]['cenk'] == 'copy' and abs(R[i][3]) <= 2)
RES['named'] = {}
for nm, mask in NAMED.items():
    d = describe_mask(mask)
    cc = class_counts_of_mask(mask)
    d['errors_by_variant'] = {vn: list(error_of(VARIANTS[vn], cc)) for vn in VARIANTS}
    # Higgs-shaped doublets
    RES['named'][nm] = d

# hub-level ranges (CRY-216): per class hub level counts of three-copy matter vs fourth
hub_by_class = {c: dict(sorted(Counter(R[i][3] for i in CIDX[c]).items())) for c in CLASSES}
RES['hub_levels_by_class'] = hub_by_class
RES['day_by_class'] = {c: dict(sorted(Counter(day[i] for i in CIDX[c]).items())) for c in CLASSES}

# ---- Higgs-shaped doublets: the 12 weak pairs
wp = CIDX['wp']
w2root = e8.node(1)
doublets = []
used = set()
for i in wp:
    if i in used:
        continue
    j = [k for k in wp if k != i and abs(int(PAIR[i][k])) == 1 and tuple(int(x) for x in e8.sub(R[k], R[i])) in (w2root, e8.neg(w2root))]
    assert len(j) == 1, (i, j)
    doublets.append((i, j[0]))
    used |= {i, j[0]}
assert len(doublets) == 12
RES['n_higgs_doublets'] = len(doublets)
RES['doublet_hub_levels'] = [(R[a][3], R[b][3]) for a, b in doublets]


def doublets_rendered(mask):
    full = sum(1 for a, b in doublets if mask[a] and mask[b])
    part = sum(1 for a, b in doublets if (mask[a] or mask[b]) and not (mask[a] and mask[b]))
    return {'fully': full, 'partly': part}


for nm in RES['named']:
    RES['named'][nm]['higgs_doublets'] = doublets_rendered(NAMED[nm])

# ---- neutrino vs neutral Higgs-shaped member
nu3 = [i for i in range(N) if rows[i]['mem'] == 'nu' and CL[i] in ('m3s', 'm3m')]
nu4 = [i for i in range(N) if rows[i]['mem'] == 'nu' and CL[i] in ('c4s', 'c4m')]
twenty = [i for i in range(N) if Jrows[i]['colour'] == [0, 0] and Jrows[i]['Q'] == '0' and Jrows[i]['weak2'] != 0]
assert len(twenty) == 20
higgs_neutral = [i for i in twenty if CL[i] == 'wp']
assert len(nu3) == 6 and len(nu4) == 2 and len(higgs_neutral) == 12, (len(nu3), len(nu4), len(higgs_neutral))
sep = {'nu_of_three_copies_and_mirrors': 6, 'nu_of_fourth_and_mirror': 2, 'neutral_higgs_shaped': 12, 'atoms_separating_nu3_from_higgs_neutral': [],
       'atoms_separating_nu3_from_nu4': [], 'atoms_separating_nu3_from_whole_twenty_rest': []}
for k in range(n):
    m = A[k].astype(bool)
    in3 = [bool(m[i]) for i in nu3]
    inh = [bool(m[i]) for i in higgs_neutral]
    in4 = [bool(m[i]) for i in nu4]
    if all(in3) and not any(inh):
        sep['atoms_separating_nu3_from_higgs_neutral'].append(descs[k])
    if all(in3) and not any(in4):
        sep['atoms_separating_nu3_from_nu4'].append(descs[k])
    if all(in3) and not any(inh) and not any(in4):
        sep['atoms_separating_nu3_from_whole_twenty_rest'].append(descs[k])
for k in ('atoms_separating_nu3_from_higgs_neutral', 'atoms_separating_nu3_from_nu4', 'atoms_separating_nu3_from_whole_twenty_rest'):
    sep[k] = sorted(sep[k], key=len)[:40] if len(sep[k]) > 40 else sorted(sep[k], key=len)
    sep[k + '_count'] = len(sep[k])
# complement: atoms with the neutrino-of-three-copies on the opposite side, also: do the features of the neutral Higgs members all coincide with nu?
featsame = []
for nm, vals in FEAT.items():
    s3 = {vals[i] for i in nu3}
    sh = {vals[i] for i in higgs_neutral}
    if s3 & sh and len(s3 | sh) <= 3:
        featsame.append(nm)
sep['features where the neutrino and the neutral Higgs-shaped member share values (up to 3 values in all)'] = featsame[:200]
# features with disjoint value sets between nu3 and neutral Higgs
disj = []
for nm, vals in FEAT.items():
    s3 = {vals[i] for i in nu3}
    sh = {vals[i] for i in higgs_neutral}
    if not (s3 & sh):
        disj.append((nm, sorted(map(str, s3)), sorted(map(str, sh))))
sep['features whose value sets are disjoint between nu(3 copies) and neutral Higgs'] = disj
RES['separation'] = sep

# ---- the whole-at-every-floor and the string rule against 68 and the classes
RES['whole_vs_string_same'] = [i for i in range(N) if whole[i]] == [i for i in range(N) if FEAT['a straight string of the diagram (all coefficients one, one path)'][i]]
RES['n_whole'] = sum(whole)

# ---- one more thing: best rules by complexity for "three copies and not the fourth" (req T1 with nu^c, forbid the fourth only)
three_not_four = {c: (1 if c in T1_16 else -1 if c in ('c4s', 'c4m') else 0) for c in CLASSES}
wv = np.array([three_not_four[c] for c in CLASSES], dtype=np.float32)
const = float(sum(csize[c] for c in T1_16))
err1 = const - (a_c * (wv > 0)).sum(1) + (a_c * (wv < 0)).sum(1)
good1 = [k for k in range(n) if err1[k] == 0]
RES['three_not_four'] = {'single_rules_that_render_all_96_and_none_of_the_fourth': [
    {'rule': descs[k], 'size': int(asz[k]), 'by_class': {c: v for c, v in class_counts_of_mask(A[k].astype(bool)).items() if v}} for k in sorted(good1, key=lambda k: asz[k])[:25]]}
# pairs: AND of two atoms, req all 96, forbid fourth: pick smallest size
coef = -(wv > 0).astype(np.float32) + (wv < 0).astype(np.float32)
X = np.zeros((n, n), dtype=np.float32)
for k in range(len(CLASSES)):
    if coef[k] != 0:
        X += coef[k] * Mc[k]
E_and = const + X
ia, ib = np.where(np.triu(E_and == 0, 1))
tot = np.array([[0]]).astype(np.float32)
pairs_ok = []
for a_, b_ in zip(ia, ib):
    sz = int((A[a_].astype(bool) & A[b_].astype(bool)).sum())
    pairs_ok.append((sz, int(a_), int(b_)))
pairs_ok.sort()
RES['three_not_four']['n_pair_and_rules_exact'] = len(pairs_ok)
RES['three_not_four']['pair_and_rules_tightest_by_size'] = [
    {'rule': '(%s) and (%s)' % (descs[a_], descs[b_]), 'size': sz,
     'by_class': {c: v for c, v in class_counts_of_mask(A[a_].astype(bool) & A[b_].astype(bool)).items() if v}} for sz, a_, b_ in pairs_ok[:25]]


# ------------------------------------------------------------------ extras
def connected_ones(v):
    s = {j for j in range(8) if v[j]}
    if not s or not (all(v[j] == 1 for j in s) or all(v[j] == -1 for j in s)):
        return False
    seen = set()
    todo = [min(s)]
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        todo += [b for a, b in EDGE if a == x and b in s] + [a for a, b in EDGE if b == x and a in s]
    return seen == s


co = [connected_ones(v) for v in R]
RES['whole_vs_connected_all_ones'] = {'whole': int(sum(whole)), 'connected all ones': int(sum(co)), 'same set': [i for i in range(N) if whole[i]] == [i for i in range(N) if co[i]],
                                      'whole and not connected-ones': int(sum(1 for i in range(N) if whole[i] and not co[i])), 'connected-ones and not whole': int(sum(1 for i in range(N) if co[i] and not whole[i]))}
# symmetrised (d): the root passes, or its opposite does (either member of the pair); and both
for nm in ['(d1) room places contain 0 or a single place 1 to 3', '(d2) room places contain place 0', '(d3) room places a single place 1 to 3']:
    m = NAMED[nm]
    mo = np.array([bool(m[i] or m[NEG[i]]) for i in range(N)])
    ma = np.array([bool(m[i] and m[NEG[i]]) for i in range(N)])
    for tag, mm in (('either member of the pair passes', mo), ('both members pass', ma)):
        d = describe_mask(mm)
        cc = class_counts_of_mask(mm)
        d['errors_by_variant'] = {vn: list(error_of(VARIANTS[vn], cc)) for vn in VARIANTS}
        d['higgs_doublets'] = doublets_rendered(mm)
        RES['named'][nm + ' [' + tag + ']'] = d
m = NAMED['(d4) room places contain 0 or a single place 1 to 3, and not 4 anywhere']
mo = np.array([bool(m[i] or m[NEG[i]]) for i in range(N)])
d = describe_mask(mo); cc = class_counts_of_mask(mo); d['errors_by_variant'] = {vn: list(error_of(VARIANTS[vn], cc)) for vn in VARIANTS}; d['higgs_doublets'] = doublets_rendered(mo)
RES['named']['(d4) [either member of the pair passes]'] = d
# cycle lengths of the turn of 24 by class
RES['cycle_length_turn_of_24_by_class'] = {c: dict(sorted(Counter(FEAT['cycle length under turn of 24'][i] for i in CIDX[c]).items())) for c in CLASSES}
RES['c6_by_class'] = {c: dict(sorted(Counter(R[i][5] for i in CIDX[c]).items())) for c in CLASSES}
RES['c6_all'] = dict(sorted(Counter(v[5] for v in R).items()))
# T1+T2 without nu^c as (T1_15 exact pair) or (carrier atom)
t15 = np.array([CL[i] in T1_15 for i in range(N)])
t12 = np.array([CL[i] in T1_15 + CARR for i in range(N)])
carr = np.array([CL[i] in CARR for i in range(N)])
car_atoms = [descs[k] for k in range(n) if (A[k].astype(bool) & carr).sum() == carr.sum() and not (A[k].astype(bool) & ~t12).any()]
RES['carrier_atoms_inside_T1T2_15'] = sorted(car_atoms, key=len)[:15]
RES['n_carrier_atoms'] = len(car_atoms)
RES['carrier_atoms_exact'] = [descs[k] for k in range(n) if (A[k].astype(bool) == carr).all()]
# exact carriers by single atoms: storey <= 3 and hub 0 etc
# Pure selectors of a Higgs-shaped doublet: atoms / AND pairs whose mask is inside the 24 and equals one doublet or a doublet with its conjugate
wpset = set(CIDX['wp'])
dbl_sets = [frozenset(d_) for d_ in doublets]
conj_sets = []
for a_, b_ in doublets:
    na, nb = NEG[a_], NEG[b_]
    conj_sets.append(frozenset((a_, b_, na, nb)))
inside = []
for k in range(n):
    ids = frozenset(np.nonzero(A[k])[0].tolist())
    if ids and ids <= wpset and (ids in dbl_sets or ids in conj_sets):
        inside.append(('single', descs[k], sorted(ids)))
tot = A @ A.T
mw = Mc[CLASSES.index('wp')]
ia_, ib_ = np.where(np.triu((tot == mw) & (mw >= 1) & (mw <= 4), 1))
cnt_pairs = 0
ex_pairs = []
for a_, b_ in zip(ia_, ib_):
    ids = frozenset(np.nonzero(A[a_].astype(bool) & A[b_].astype(bool))[0].tolist())
    if ids in dbl_sets or ids in conj_sets:
        cnt_pairs += 1
        if len(ex_pairs) < 15:
            ex_pairs.append(('(%s) and (%s)' % (descs[a_], descs[b_]), sorted(ids), [R[i][3] for i in sorted(ids)]))
RES['higgs_doublet_selectors'] = {'single_atoms_selecting_exactly_one_doublet_or_doublet_with_conjugate': inside[:20], 'n_singles': len(inside), 'n_and_pairs': cnt_pairs, 'examples_pairs': ex_pairs,
                                  'doublet_partners_are_alike_under_the_room_mirrors': True,
                                  'doublets': [[a_, b_, short(a_), CL[a_], [str(M["RL"][R[a_]][1][1]), str(M["RL"][R[b_]][1][1])]] for a_, b_ in doublets]}
# all atoms that treat all 12 doublets alike (hit all 24 or none) vs split them
alike = split = 0
split_atoms = []
for k in range(n):
    m = A[k].astype(bool)
    h = [bool(m[i]) for i in wp]
    if any(h) and not all(h):
        split += 1
        split_atoms.append(descs[k])
    elif all(h):
        alike += 1
RES['higgs_atoms'] = {'atoms_hitting_all_24': alike, 'atoms_hitting_some_not_all': split, 'examples_splitting': sorted(split_atoms, key=len)[:30]}

# ------------------------------------------------------------------ the best few rules in detail (what else they let in, by name)
def absc(j, c): return lambda i: abs(R[i][j]) <= c
DETAIL = {
    'R1 |coefficient on node 6| = 1': pred_mask(lambda i: abs(R[i][5]) == 1),
    'R2 (storey <= 3) or (|coefficient on node 6| = 1)': pred_mask(lambda i: top[i] <= 3 or abs(R[i][5]) == 1),
    'R2b ((|c6| = 1) and not fixed by the first four storeys turn) or (storey <= 3)  [nu^c unwanted]': pred_mask(lambda i: (abs(R[i][5]) == 1 and PERMS['T4'][i] != i) or top[i] <= 3),
    'R3 |coefficient on node 6| <= 1': pred_mask(lambda i: abs(R[i][5]) <= 1),
    'R4 (a) |hub level| <= 3': NAMED['(a) |hub level| <= 3'],
    'R5 census class = a sixteen (copy)': pred_mask(lambda i: rows[i]['cenk'] == 'copy'),
    'R6 census copy and |hub level| <= 3': NAMED['sixteen (census copy) and |hub|<=3'],
    'R7 census copy and |hub level| <= 2': NAMED['census copy and not the hub levels -6..-3 / 3..6 (|hub| <= 2)'],
    'R8 cycle of the turn of 24 has length 24': pred_mask(lambda i: FEAT['cycle length under turn of 24'][i] == 24),
    'R9 whole at every floor': NAMED['whole at every floor (the 68)'],
}
RES['detail'] = {}
for nm, mask in DETAIL.items():
    d = describe_mask(mask, maxnames=60)
    cc = class_counts_of_mask(mask)
    d['errors_by_variant'] = {vn: list(error_of(VARIANTS[vn], cc)) for vn in VARIANTS}
    d['higgs_doublets'] = doublets_rendered(mask)
    d['symmetric_under_opposite'] = bool(all(mask[i] == mask[NEG[i]] for i in range(N)))
    RES['detail'][nm] = d

json.dump(RES, open('sims/run1382/results.json', 'w'), indent=1, default=str)
print('done')
