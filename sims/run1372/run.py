"""run1372: the turn of 24 and the roof's turn of 30 on the 240 roots, sorted by kind. Exact (integers, Fractions).
Run from the repo root: .venv/bin/python sims/run1372/run.py   (writes sims/run1372/results.json)

PUT IN (labels, said once): the labels of every root are those of run 1369 (notes/storeys/the-240-sorted.json:
E8 and its node order; colour = pairings with nodes 1 and 3; weak = pairing with node 2; hypercharge reading A;
electric charge = T3 + hypercharge; the tower's four copies of the sixteen against their mirrors; blocks).
Tens and ones are read off the coefficients on nodes 6, 7, 8 (a ten: sum of two copy labels of one kind; a one:
sum of two copy labels of opposite kinds), as in notes/nuts/the-tower-drawn.md (copied idea, own code).
The words: apply node 1 first (as Physics/Tick/StoreyTurns). Nothing here is derived from bits and ticks.
"""
import json, sys, itertools
from fractions import Fraction as F
from collections import Counter, defaultdict
import numpy as np
import sympy
sys.path.insert(0, '.')
from tower import e8, stack

R = e8.ROOTS
IDX = e8.INDEX
N240 = len(R)
J = json.load(open('notes/storeys/the-240-sorted.json'))
ROW = {tuple(r['root']): r for r in J['roots']}
assert len(ROW) == 240 and all(ROW[v]['id'] == IDX[v] for v in R)
rows = [ROW[v] for v in R]

# ------------------------------------------------------------------ labels
trip = lambda v: (v[5], v[6], v[7])
copies = sorted({tuple(r['copy']) for r in rows if r['copy']})
assert len(copies) == 8
LAB = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]
kind_c = {t: ('sixteen' if t in LAB else 'mirror') for t in copies}
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
tens_t, ones_t = set(), set()
for a, b in itertools.combinations(copies, 2):
    s = add(a, b)
    if s in copies or s == (0, 0, 0):
        continue
    (tens_t if kind_c[a] == kind_c[b] else ones_t).add(s)
assert not (tens_t & ones_t), "a triple is both a ten and a one"
def part(v):
    t = trip(v)
    if t == (0, 0, 0): return 'storey5'
    if t in copies: return 'copy'
    if t in tens_t: return 'ten'
    if t in ones_t: return 'one'
    return 'unsorted'
PART = [part(v) for v in R]
cnt = Counter(PART)
assert cnt == {'storey5': 40, 'copy': 128, 'ten': 60, 'one': 12}, cnt
TRIP = [trip(v) for v in R]
def cl(i):
    r = rows[i]
    return (tuple(r['colour']), r['weak2'], r['Y'], r['Q'], r['T3'])
CARRIER = [r['kind'] == 'carrier' for r in rows]
TWENTY = [(r['colour'] == [0, 0] and r['Q'] == '0' and r['weak2'] != 0) for r in rows]
ROOM = [(r['colour'] == [0, 0] and r['weak2'] == 0 and r['Y'] == '0') for r in rows]
assert sum(CARRIER) == 8, sum(CARRIER)
assert sum(TWENTY) == 20 and sum(ROOM) == 20, (sum(TWENTY), sum(ROOM))
assert all(abs(rows[i]['hub_level']) == 3 for i in range(240) if TWENTY[i])

def name(i):
    r = rows[i]; return (r['multiplet'], r['T3'], r['Q'], r['state'])

PARTITIONS = {
    'copy (8 copies, the rest one class)': [rows[i]['copy'] and tuple(rows[i]['copy']) or 'no copy' for i in range(240)],
    'copy kind (sixteen / mirror / none)': [rows[i]['copy_kind'] or 'no copy' for i in range(240)],
    'coefficients on nodes 6,7,8 (storey 5, copies, tens, ones, one class each triple)': TRIP,
    'kind (storey 5 / copies / tens / ones)': PART,
    'carriers (the 8: 6 colour roots, 2 weak roots) or not': [('carrier' if CARRIER[i] else 'other') for i in range(240)],
    'the twenty chargeless weak-half roots, by weak sign': [(('twenty', rows[i]['T3']) if TWENTY[i] else 'other') for i in range(240)],
    'the room (20 roots with no charge of any kind) or not': [('room' if ROOM[i] else 'other') for i in range(240)],
    'two fours and three blocks': [rows[i]['block'] for i in range(240)],
    'multiplet type (colour, weak, hypercharge)': [rows[i]['multiplet'] for i in range(240)],
    'name (multiplet type, T3, Q, state; the copy not part of it)': [name(i) for i in range(240)],
    'electric charge Q': [rows[i]['Q'] for i in range(240)],
    'colour label': [tuple(rows[i]['colour']) for i in range(240)],
    'weak T3': [rows[i]['T3'] for i in range(240)],
    'hypercharge Y': [rows[i]['Y'] for i in range(240)],
    'storey (first storey holding the root)': [rows[i]['storey'] for i in range(240)],
    'hub level (coefficient on node 4)': [rows[i]['hub_level'] for i in range(240)],
}

# ------------------------------------------------------------------ turns as permutations of the 240
def apply_word(word, v):
    for j in word:
        v = e8.mirror_node(j, v)
    return v
def perm_of(word):
    return [IDX[apply_word(word, v)] for v in R]
def compose(p, q):   # first q then p ... here: (p after q)[i] = p[q[i]]
    return [p[q[i]] for i in range(N240)]
def power(p, k):
    out = list(range(N240))
    for _ in range(k):
        out = [p[x] for x in out]
    return out
def cycles(p):
    seen = [False] * len(p); out = []
    for i in range(len(p)):
        if not seen[i]:
            c = [i]; seen[i] = True; j = p[i]
            while j != i:
                c.append(j); seen[j] = True; j = p[j]
            out.append(c)
    return out
def ctype(p):
    c = Counter(len(x) for x in cycles(p))
    return ' '.join('%d^%d' % (l, n) if n > 1 else '%d' % l for l, n in sorted(c.items()))
def order_of(p):
    k = 1; q = list(p)
    while q != list(range(len(p))):
        q = [p[x] for x in q]; k += 1
    return k

def status(pk, labels):
    mapping = {}; consistent = True; kept = 0
    for i in range(N240):
        c, d = labels[i], labels[pk[i]]
        kept += (c == d)
        if c in mapping and mapping[c] != d: consistent = False
        mapping.setdefault(c, d)
    if kept == N240:
        return {'code': 'K', 'kept': kept}
    if consistent:
        classes = set(labels)
        if set(mapping.values()) == classes and len(set(mapping.values())) == len(mapping):
            # permutation of the classes: cycle type
            seen = set(); ct = Counter()
            for c in mapping:
                if c in seen: continue
                L = 0; x = c
                while x not in seen:
                    seen.add(x); x = mapping[x]; L += 1
                ct[L] += 1
            s = ' '.join('%d^%d' % (l, n) if n > 1 else '%d' % l for l, n in sorted(ct.items()))
            return {'code': 'P', 'classes': len(classes), 'cycle_type_of_classes': s, 'kept': kept}
        return {'code': 'merge', 'kept': kept}
    return {'code': 'M', 'kept': kept}

def table_for(p, kmax):
    out = []; pk = list(range(N240))
    for k in range(1, kmax + 1):
        pk = [p[x] for x in pk]
        row = {'k': k, 'root_cycles': ctype(pk), 'fixed_roots': sum(1 for i in range(N240) if pk[i] == i)}
        row['partitions'] = {nm: status(pk, lab) for nm, lab in PARTITIONS.items()}
        out.append(row)
    return out

def short(st):
    if st['code'] == 'K': return 'K'
    if st['code'] == 'P': return 'P(%s)' % st['cycle_type_of_classes']
    return '%s %d' % (st['code'], st['kept'])

# ------------------------------------------------------------------ words
WORDS = {
    'P24': [0, 1, 2, 3, 4, 6, 7],
    'T5': [0, 1, 2, 3, 4],
    'A78': [6, 7],
    'ROOF30': list(range(8)),
    'T6': list(range(6)),
    'T7': list(range(7)),
    'T3': [0, 1, 2],
    'TF': [1, 2, 3, 4],
}
PERM = {k: perm_of(w) for k, w in WORDS.items()}
ORD = {k: order_of(p) for k, p in PERM.items()}
print('orders', ORD)
assert ORD == {'P24': 24, 'T5': 8, 'A78': 3, 'ROOF30': 30, 'T6': 12, 'T7': 18, 'T3': 6, 'TF': 6}

RES = {'orders': ORD}
ident = list(range(N240))
g = PERM['P24']
# which factor is which
fac = {
    'g^8 == A78^2': power(g, 8) == power(PERM['A78'], 2),
    'g^16 == A78': power(g, 16) == PERM['A78'],
    'g^3 == T5^3': power(g, 3) == power(PERM['T5'], 3),
    'g^9 == T5': power(g, 9) == PERM['T5'],
    'g^8 == T5^0 * A78^2 (T5^8 = 1)': power(PERM['T5'], 8) == ident,
    'g = A78 after T5 = T5 after A78': compose(PERM['A78'], PERM['T5']) == g == compose(PERM['T5'], PERM['A78']),
}
print(fac); assert all(fac.values())
RES['turn24_factors'] = fac

# cycles of P24 on the 240 by kind
def cycle_kinds(p):
    out = Counter()
    for c in cycles(p):
        key = (len(c), tuple(sorted(Counter(PART[i] for i in c).items())),
               tuple(sorted(Counter((tuple(rows[i]['copy']) if rows[i]['copy'] else None) for i in c).items(), key=str)))
        out[key] += 1
    return out
def cyc_summary(p):
    L = []
    for (l, parts, cps), n in sorted(cycle_kinds(p).items(), key=lambda kv: str(kv[0])):
        L.append({'length': l, 'count': n, 'kinds': dict(parts),
                  'copies': {str(k): v for k, v in cps}})
    return L
RES['cycles_P24'] = cyc_summary(g)
RES['cycles_ROOF30'] = cyc_summary(PERM['ROOF30'])
RES['cycles_T6'] = cyc_summary(PERM['T6'])
RES['cycles_T7'] = cyc_summary(PERM['T7'])
RES['cycles_T5'] = cyc_summary(PERM['T5'])
RES['cycles_A78'] = cyc_summary(PERM['A78'])

# ---- tables of every power
RES['table_P24'] = table_for(g, 24)
RES['table_ROOF30'] = table_for(PERM['ROOF30'], 30)
RES['table_T6'] = table_for(PERM['T6'], 12)
RES['table_T7'] = table_for(PERM['T7'], 18)
RES['table_T5'] = table_for(PERM['T5'], 8)
RES['table_A78'] = table_for(PERM['A78'], 3)

# ---- g^8 in detail: copies
def copy_map(pk):
    m = {}
    for i in range(N240):
        c = tuple(rows[i]['copy']) if rows[i]['copy'] else None
        d = tuple(rows[pk[i]]['copy']) if rows[pk[i]]['copy'] else None
        m.setdefault(c, set()).add(d)
    return {str(k): sorted(map(str, v)) for k, v in m.items()}
g8 = power(g, 8)
RES['g8_copy_map'] = copy_map(g8)
RES['g8_fixed_roots_by_kind'] = dict(Counter((PART[i], rows[i]['copy_kind']) for i in range(N240) if g8[i] == i))
RES['g8_name_kept_in_copies'] = all(name(i) == name(g8[i]) for i in range(N240) if rows[i]['copy'])
RES['g8_Q_kept_all'] = all(rows[i]['Q'] == rows[g8[i]]['Q'] for i in range(N240))
RES['g8_moved_roots_by_kind'] = dict(Counter((PART[i], rows[i]['copy_kind']) for i in range(N240) if g8[i] != i))
# the cycle order of the three copies under g^8 by label
cm = {}
for i in range(N240):
    if rows[i]['copy']:
        cm[tuple(rows[i]['copy'])] = tuple(rows[g8[i]]['copy']) if rows[g8[i]]['copy'] else None
RES['g8_copy_to_copy'] = {str(k): str(v) for k, v in sorted(cm.items())}
RES['g8_copy_to_copy_kinds'] = {str(k): (kind_c[k], str(v)) for k, v in sorted(cm.items())}

# ---- g^3 (and T5^k): names inside a copy
def name_crosstab(pk, only_kind=None):
    c = Counter()
    for i in range(N240):
        if rows[i]['copy'] and (only_kind is None or rows[i]['copy_kind'] == only_kind):
            a, b = rows[i], rows[pk[i]]
            c[(a['state'] or a['multiplet'], b['state'] or b['multiplet'])] += 1
    return c
def quark_lepton(pk, kind='sixteen'):
    q2l = l2q = q2q = l2l = 0
    for i in range(N240):
        r = rows[i]
        if r['copy'] and r['copy_kind'] == kind:
            a = tuple(r['colour']) != (0, 0); b = tuple(rows[pk[i]]['colour']) != (0, 0)
            if a and not b: q2l += 1
            elif not a and b: l2q += 1
            elif a: q2q += 1
            else: l2l += 1
    return {'coloured_to_colourless': q2l, 'colourless_to_coloured': l2q, 'coloured_to_coloured': q2q, 'colourless_to_colourless': l2l}
def same_copy(pk):
    return all(rows[i]['copy'] == rows[pk[i]]['copy'] for i in range(N240) if rows[i]['copy'])
g3 = power(g, 3)
RES['g3'] = {
    'keeps_every_copy': same_copy(g3),
    'name_kept_roots_in_sixteen_copies': sum(1 for i in range(N240) if rows[i]['copy'] and rows[i]['copy_kind'] == 'sixteen' and name(i) == name(g3[i])),
    'of_roots_in_sixteen_copies': sum(1 for i in range(N240) if rows[i]['copy'] and rows[i]['copy_kind'] == 'sixteen'),
    'quark_lepton': quark_lepton(g3),
    'Q_kept_roots': sum(1 for i in range(N240) if rows[i]['Q'] == rows[g3[i]]['Q']),
    'crosstab': {'%s -> %s' % k: v for k, v in sorted(name_crosstab(g3, 'sixteen').items(), key=str)},
}
# cycle type of T5^k inside each copy
def inside_copy_cycles(p):
    out = {}
    for t in copies:
        idxs = [i for i in range(N240) if rows[i]['copy'] and tuple(rows[i]['copy']) == t]
        sub = set(idxs)
        if not all(p[i] in sub for i in idxs):
            out[str(t)] = 'leaves the copy'; continue
        seen = set(); ct = Counter()
        for i in idxs:
            if i in seen: continue
            L = 0; x = i
            while x not in seen:
                seen.add(x); x = p[x]; L += 1
            ct[L] += 1
        out[str(t)] = dict(ct)
    return out
RES['g3']['cycle_type_inside_one_copy'] = inside_copy_cycles(g3)
RES['T5_cycles_inside_copies'] = inside_copy_cycles(PERM['T5'])
# every power of g and T5: quark -> lepton counts, names kept
RES['T5_powers_names'] = []
pk = list(range(N240))
for k in range(1, 9):
    pk = [PERM['T5'][x] for x in pk]
    RES['T5_powers_names'].append({'k': k, 'quark_lepton_in_sixteens': quark_lepton(pk), 'names_kept_in_sixteens':
        sum(1 for i in range(N240) if rows[i]['copy'] and rows[i]['copy_kind'] == 'sixteen' and name(i) == name(pk[i])),
        'Q_kept': sum(1 for i in range(N240) if rows[i]['Q'] == rows[pk[i]]['Q'])})

# ---- wires: the action on the eight wire directions (the whole 8-space), fixed dimension of each power
def matrix_of(word):
    M = e8.mat_of(lambda v: apply_word(word, v))
    return sympy.Matrix(M)
def wire_info(word, kmax):
    M = matrix_of(word)
    x = sympy.symbols('x')
    cp = sympy.factor(M.charpoly(x).as_expr())
    P = sympy.eye(8); fx = []
    for k in range(1, kmax + 1):
        P = P * M
        fx.append((k, 8 - (P - sympy.eye(8)).rank()))
    return {'charpoly_factored': str(cp), 'fixed_dimension_by_power': fx}
RES['wires_P24'] = wire_info(WORDS['P24'], 24)
RES['wires_ROOF30'] = wire_info(WORDS['ROOF30'], 30)

# ---- the roof turn: hub level along each cycle, charges
rp = PERM['ROOF30']
cyc30 = []
for c in cycles(rp):
    cyc30.append({
        'length': len(c),
        'hub_levels_along': [rows[i]['hub_level'] for i in c],
        'copies_visited': dict(Counter(str(tuple(rows[i]['copy'])) if rows[i]['copy'] else 'no copy' for i in c)),
        'kinds': dict(Counter(PART[i] for i in c)),
        'sum_hub': sum(rows[i]['hub_level'] for i in c),
        'Q_along': [rows[i]['Q'] for i in c]})
RES['roof30_cycles_detail'] = cyc30
RES['roof30_g15_is_minus_one'] = all(R[power(rp, 15)[i]] == tuple(-x for x in R[i]) for i in range(N240))
RES['roof30_cycles_hub_multiset'] = [dict(sorted(Counter(c['hub_levels_along']).items())) for c in cyc30]

# ================================================================== the stack: with the closing mirror
C9 = np.array(stack.C9, dtype=object)
def smat9(i):
    M = np.eye(9, dtype=object)
    for j in range(9):
        M[i, j] -= C9[i, j]
    return M
def wordmat(seq):
    """seq: list of node indices 0..8 or 'neg'; apply first element first."""
    M = np.eye(9, dtype=object)
    for s in seq:
        if s == 'neg':
            S = np.eye(9, dtype=object)
            for i in range(8): S[i, i] = -1
            # of_pair(a, n) -> of_pair(-a, n): v -> -v + 2 n delta (n = v[8]); matrix: columns
            S = np.zeros((9, 9), dtype=object)
            for j in range(9):
                e = [0] * 9; e[j] = 1
                n = e[8]
                w = [e[i] - n * stack.DELTA[i] for i in range(8)]
                out = [-w[i] + n * stack.DELTA[i] for i in range(8)] + [n]
                for i in range(9): S[i, j] = out[i]
            M = S.dot(M)
        else:
            M = smat9(s).dot(M)
    return M
def is_pure_shift(D):
    """D = P - I: every column a multiple of delta."""
    d = stack.DELTA
    for j in range(9):
        c = None
        for i in range(9):
            if D[i, j] * d[0] != D[0, j] * d[i]:
                return False
    return True
def scan(N, kmax):
    P = np.eye(9, dtype=object); I = np.eye(9, dtype=object)
    first_shift = None; ident_at = None
    for k in range(1, kmax + 1):
        P = N.dot(P)
        D = P - I
        if all(D[i, j] == 0 for i in range(9) for j in range(9)):
            ident_at = k; break
        if first_shift is None and is_pure_shift(D):
            first_shift = k
    return first_shift, ident_at

NINE = {
    'roof nine-turn (nodes 1..8 then the closing mirror)': list(range(9)),
    'turn of 24 with the closing mirror (nodes 1-5, 7, 8, 9)': [0, 1, 2, 3, 4, 6, 7, 8],
    'turn of 24, E8 part sign-turned (minus one on the E8 part), then the closing mirror': [0, 1, 2, 3, 4, 6, 7, 'neg', 8],
    'storey 5 turn with the closing mirror (nodes 1-5, 9)': [0, 1, 2, 3, 4, 8],
    'A78 with the closing mirror (nodes 7, 8, 9)': [6, 7, 8],
}
NMAT = {}
RES['stack_scan'] = {}
for nm, seq in NINE.items():
    N = wordmat(seq); NMAT[nm] = N
    fs, idt = scan(N, 400)
    RES['stack_scan'][nm] = {'first_power_that_is_a_pure_shift_or_identity': fs, 'identity_at': idt}
    print(nm, fs, idt)

# frames moved: orbit of the 240 roots at frame 0
def frames_after(N, k):
    P = np.eye(9, dtype=object)
    for _ in range(k): P = N.dot(P)
    out = []
    for a in R:
        v = np.array(list(a) + [0], dtype=object)
        w = P.dot(v)
        out.append((tuple(int(x) for x in w)))
    return out
def check_e8_part_back(vs):
    return all(stack.w_of(vs[i]) == R[i] for i in range(N240))

GROUPS = []   # (name, indices)
def add_group(nm, pred):
    GROUPS.append((nm, [i for i in range(N240) if pred(i)]))
add_group('storey 5 (40)', lambda i: PART[i] == 'storey5')
for t in copies:
    add_group('copy %s %s' % (t, kind_c[t]), lambda i, t=t: rows[i]['copy'] and tuple(rows[i]['copy']) == t)
add_group('the tens (60)', lambda i: PART[i] == 'ten')
add_group('the ones (12)', lambda i: PART[i] == 'one')
add_group('carriers (8)', lambda i: CARRIER[i])
add_group('the twenty (20)', lambda i: TWENTY[i])
add_group('the room (20)', lambda i: ROOM[i])
add_group('first four', lambda i: rows[i]['block'] == 'first four')
add_group('second four', lambda i: rows[i]['block'] == 'second four')
add_group('block 0', lambda i: rows[i]['block'] == 'block 0')
add_group('block 1', lambda i: rows[i]['block'] == 'block 1')
add_group('block 2', lambda i: rows[i]['block'] == 'block 2')

def by_kind(vals):
    """vals: list of 240 numbers. Returns table by group: distribution, sum, strict sign."""
    out = {}
    for nm, ix in GROUPS:
        c = Counter(vals[i] for i in ix)
        out[nm] = {'n': len(ix), 'dist': {str(k): v for k, v in sorted(c.items())}, 'sum': sum(vals[i] for i in ix),
                   'all_one_strict_sign': (all(vals[i] > 0 for i in ix) or all(vals[i] < 0 for i in ix)) if ix else None}
    return out
def twenty_list(vals):
    return [{'root_id': i, 'T3': rows[i]['T3'], 'hub_level': rows[i]['hub_level'], 'copy_membership': 'none (outside copies)' if not rows[i]['copy'] else str(tuple(rows[i]['copy'])), 'value': vals[i]} for i in range(N240) if TWENTY[i]]

RES['stack_frames'] = {}
roof = NMAT['roof nine-turn (nodes 1..8 then the closing mirror)']
f30 = frames_after(roof, 30)
RES['stack_frames']['roof_30'] = {
    'e8_part_returns': check_e8_part_back(f30),
    'frames': by_kind([v[8] for v in f30]),
    'twenty': twenty_list([v[8] for v in f30]),
    'hub_level_equals_frame_moved_roots': sum(1 for i in range(N240) if f30[i][8] == rows[i]['hub_level']),
    'frame_equals_minus_hub_level_roots': sum(1 for i in range(N240) if f30[i][8] == -rows[i]['hub_level']),
    'frame_counts': dict(sorted(Counter(v[8] for v in f30).items())),
    'frame_by_pairing_with_beta': all(f30[i][8] == e8.pair(R[i], (-7, -9, -12, -15, -10, -6, -3, -1)) for i in range(N240)) or
        all(f30[i][8] == -e8.pair(R[i], (-7, -9, -12, -15, -10, -6, -3, -1)) for i in range(N240)),
    'sign_of_pairing_with_beta': 1 if all(f30[i][8] == e8.pair(R[i], (-7, -9, -12, -15, -10, -6, -3, -1)) for i in range(N240)) else (-1 if all(f30[i][8] == -e8.pair(R[i], (-7, -9, -12, -15, -10, -6, -3, -1)) for i in range(N240)) else 0),
}
# frames of the roof along the way? (frames after each k, by copy: mean) - only the period matters
nm24 = 'turn of 24 with the closing mirror (nodes 1-5, 7, 8, 9)'
N24 = NMAT[nm24]
steps24 = []
for k in range(1, 25):
    fk = frames_after(N24, k)
    steps24.append({'k': k, 'e8_part_back': check_e8_part_back(fk),
                    'frames_by_kind': by_kind([v[8] for v in fk])})
RES['stack_frames']['turn24_closing_steps'] = [
    {'k': s['k'], 'e8_part_back': s['e8_part_back'],
     'frames_by_copy': {nm: s['frames_by_kind'][nm] for nm in s['frames_by_kind'] if nm.startswith('copy') or nm.startswith('storey')}} for s in steps24]
RES['stack_frames']['turn24_closing_at_8'] = by_kind([v[8] for v in frames_after(N24, 8)])
RES['stack_frames']['turn24_closing_at_24'] = by_kind([v[8] for v in frames_after(N24, 24)])
# the sign-turned variant: find its shift, frames by kind
nmS = 'turn of 24, E8 part sign-turned (minus one on the E8 part), then the closing mirror'
NS = NMAT[nmS]
sc = RES['stack_scan'][nmS]
kS = sc['first_power_that_is_a_pure_shift_or_identity'] or sc['identity_at']
if kS:
    fS = frames_after(NS, kS)
    RES['stack_frames']['turn24_signturned'] = {'k': kS, 'e8_part_returns': check_e8_part_back(fS), 'frames': by_kind([v[8] for v in fS]),
                                                'frame_counts': dict(sorted(Counter(v[8] for v in fS).items()))}
# the shifts as vectors: for the roof the vector beta; for a pure shift N^k = I + delta r^T: r = the row
def shift_vector(N, k):
    P = np.eye(9, dtype=object)
    for _ in range(k): P = N.dot(P)
    D = P - np.eye(9, dtype=object)
    return [int(D[0, j]) // stack.DELTA[0] if D[0, j] % stack.DELTA[0] == 0 else None for j in range(9)]
RES['stack_frames']['roof_30_shift_row'] = shift_vector(roof, 30)
if kS: RES['stack_frames']['turn24_signturned_shift_row'] = shift_vector(NS, kS)

# ================================================================== other proven shifts: frames moved by kind
THETA = e8.THETA
rOne = (0, 1, 0, 0, 0, 0, 0, 0)
def hlf(x, y, z): return (0, (1 + z) // 2, (x + z) // 2, z, (z - y) // 2, 0, 0, 0)
arms = [tuple(a - b for a, b in zip(hlf(*s), rOne)) for s in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]]
assert all(e8.is_root(a) for a in arms), arms
assert all(e8.pair(a, rOne) == -1 for a in arms)
rho = e8.RHO
beta = (-7, -9, -12, -15, -10, -6, -3, -1)
minus2one = tuple(-2 * x for x in rOne)
assert tuple(sum(a[i] for a in arms) for i in range(8)) == minus2one
SHIFTS = {
    'place rule root rho (two mirrors in rho a frame apart)': rho,
    'arm 1 of the place': arms[0], 'arm 2': arms[1], 'arm 3': arms[2], 'arm 4': arms[3],
    'minus twice the place (the four arm shifts in turn)': minus2one,
    "the day's shift beta (thirty nine-turns)": beta,
    "the top root (closing mirror with the top root's mirror)": THETA,
}
RES['other_shifts'] = {}
for nm, d in SHIFTS.items():
    vals = [e8.pair(R[i], d) for i in range(N240)]
    RES['other_shifts'][nm] = {'vector': list(d), 'length_squared': e8.pair(d, d), 'frames': by_kind(vals), 'twenty': twenty_list(vals),
                               'counts': dict(sorted(Counter(vals).items()))}
# a root's two mirrors a frame apart, for every root beta: class of beta x class of a (values seen)
classes = [(nm, ix) for nm, ix in GROUPS if nm.startswith('copy') or nm.startswith('storey') or nm in ('the tens (60)', 'the ones (12)', 'carriers (8)')]
tab = {}
for nb, ib in classes:
    for na, ia in classes:
        vals = Counter(e8.pair(R[a], R[b]) for b in ib for a in ia)
        tab['%s | moved by a root of | %s' % (na, nb)] = {str(k): v for k, v in sorted(vals.items())}
RES['root_shift_table'] = tab
# the twenty and the roof's turn, and the closing node's shift: the machine shifts agree on which groups are kept still?
# a day of thirty and the hub level: see roof_30 above.

# whether rho/arm/beta shifts split copies
RES['splits'] = {}
for nm, d in SHIFTS.items():
    r = RES['other_shifts'][nm]['frames']
    RES['splits'][nm] = {k: v['all_one_strict_sign'] for k, v in r.items() if k.startswith('copy')}

# ------------------------------------------------------------------ counts for the readable file
RES['sizes'] = {'tens_triples': sorted(map(str, tens_t)), 'ones_triples': sorted(map(str, ones_t)),
                'carriers': sum(CARRIER), 'twenty': sum(TWENTY), 'room': sum(ROOM)}
RES['groups'] = [(nm, len(ix)) for nm, ix in GROUPS]

# ------------------------------------------------------------------ extras
tw = [i for i in range(N240) if TWENTY[i]]
RES['twenty_facts'] = {
    'by_kind': dict(Counter(PART[i] for i in tw)),
    'by_copy': dict(Counter(str(tuple(rows[i]['copy'])) if rows[i]['copy'] else 'no copy' for i in tw)),
    'hub_levels': dict(Counter(rows[i]['hub_level'] for i in tw)),
    'by_weak_sign': dict(Counter(rows[i]['T3'] for i in tw)),
    'blocks': dict(Counter(rows[i]['block'] for i in tw)),
    'fixed_by_g8': sum(1 for i in tw if g8[i] == i),
    'g8_cycles_on_the_twenty': dict(Counter(len(c) for c in cycles([g8[i] if g8[i] in set(tw) else i for i in range(N240)]) if c[0] in set(tw))),
    'g8_keeps_each_weak_sign': all(rows[g8[i]]['T3'] == rows[i]['T3'] for i in tw),
}
rm = [i for i in range(N240) if ROOM[i]]
RES['room_facts'] = {'by_kind': dict(Counter(PART[i] for i in rm)), 'by_copy': dict(Counter(str(tuple(rows[i]['copy'])) if rows[i]['copy'] else 'no copy' for i in rm)),
                     'fixed_by_g8': sum(1 for i in rm if g8[i] == i)}
RES['carrier_facts'] = {'colour': [i for i in range(N240) if CARRIER[i] and rows[i]['colour'] != [0, 0]].__len__(),
                        'weak': [i for i in range(N240) if CARRIER[i] and rows[i]['colour'] == [0, 0]].__len__(),
                        'storeys': dict(Counter(rows[i]['storey'] for i in range(N240) if CARRIER[i])),
                        'g8_fixed': sum(1 for i in range(N240) if CARRIER[i] and g8[i] == i)}
# hub level along the roof's cycles
RES['roof30_hub_cycle_stats'] = [{'max_abs_level': max(abs(x) for x in c['hub_levels_along']),
    'max_step': max(abs(c['hub_levels_along'][(i + 1) % 30] - c['hub_levels_along'][i]) for i in range(30)),
    'sum': c['sum_hub']} for c in cyc30]
# the sign-turned turn of 24 with the closing mirror: its shift vector d (pair(a, d) = frame moved)
Cm = sympy.Matrix(e8.CARTAN)
row = RES['stack_frames'].get('turn24_signturned_shift_row')
if row:
    rhs = sympy.Matrix([row[0:8]]).T
    # frame move of a at frame 0 = sum_j row[j] a_j = pair(a, d) = sum_i a_i (C d)_i  => C d = row[0:8]
    d = Cm.inv() * rhs
    d = tuple(int(x) for x in d)
    RES['signturned_shift_vector'] = {'d': list(d), 'length_squared': e8.pair(d, d), 'is_root': e8.is_root(d),
                                      'blind_to_nodes_1_to_5': all(e8.pair(d, e8.node(j)) == 0 for j in range(5)),
                                      'pairings_with_nodes_6_7_8': [e8.pair(d, e8.node(j)) for j in (5, 6, 7)],
                                      'check_frames_equal_pair': all(frames_after(NS, kS)[i][8] == e8.pair(R[i], d) for i in range(N240))}
# per-copy frame move of the sign-turned shift (value constant on each copy)
RES['stack_frames']['signturned_value_per_copy'] = {str(t): sorted({frames_after(NS, kS)[i][8] for i in range(N240) if rows[i]['copy'] and tuple(rows[i]['copy']) == t}) for t in copies} if kS else None
# the roof's frame moves, mean per root of each copy
RES['stack_frames']['roof30_copy_sums'] = {str(t): sum(f30[i][8] for i in range(N240) if rows[i]['copy'] and tuple(rows[i]['copy']) == t) for t in copies}
# linear in the label?  sums for labels (1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)

# fixed roots of every power of the turn of 24, by kind
fx = {}
pk = list(range(N240))
for k in range(1, 25):
    pk = [g[x] for x in pk]
    fx[k] = {'by_kind': dict(Counter(PART[i] + (':' + rows[i]['copy_kind'] if rows[i]['copy_kind'] else '') for i in range(N240) if pk[i] == i)),
             'carriers_fixed': sum(1 for i in range(N240) if CARRIER[i] and pk[i] == i),
             'twenty_fixed': sum(1 for i in range(N240) if TWENTY[i] and pk[i] == i),
             'room_fixed': sum(1 for i in range(N240) if ROOM[i] and pk[i] == i)}
RES['P24_fixed_by_power'] = fx

def clean(x):
    if isinstance(x, dict): return {str(k): clean(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)): return [clean(v) for v in x]
    if isinstance(x, (Fraction_t,)): return str(x)
    return x
Fraction_t = F
json.dump(clean(RES), open('sims/run1372/results.json', 'w'), indent=1, default=str)
print('done')
