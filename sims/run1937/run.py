"""Run 1937: Weyl element g between reading A (tick's frame) and reading B (old labels). Machine side, exact, uses src/python/physics/."""
import sys, os, json, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from physics import e8, tick, labels
from physics.e8 import ROOTS, S, CARTAN, I8, INDEX, act, inner, neg, word, matrix_order, THETA

OUT = {}
def say(*a):
    print(*a); sys.stdout.flush()

W = tick.tick_matrix()
Winv = word(tuple(reversed(tick.STANDARD_ORDER)))
assert (W @ Winv == I8).all()
RSET = set(ROOTS)
def is_weyl(g):
    """g integer, preserves Cartan, permutes the roots"""
    if not (g.T @ CARTAN @ g == CARTAN).all(): return False
    return all(act(g, r) in RSET for r in ROOTS)

def ginv(g):
    # isometry: g^-1 = C^-1 g^T C ; integer for Weyl elements
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)

# ---------- labels -------------------------------------------------------------------------------
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
def old_colclass_map():
    s = {OL[r].colour for r in ROOTS if OL[r].kind == 'u^c'}
    assert all(p[0]**2 + p[0]*p[1] + p[1]**2 == 1 for p in s)
    return s
U_C = old_colclass_map()
def oldcol(col):
    n = col[0]**2 + col[0]*col[1] + col[1]**2
    if n == 0: return '1'
    if n == 3: return '8'
    if n == 1: return '3b' if col in U_C else '3'
    return '?'
def sigA(a): L = TL[a]; return (L.colour, L.T3, L.Y)
def sigB(b): L = OL[b]; return (oldcol(L.colour), L.T3, L.Y)
def agree(g, strict=True):
    """number of roots a with sigB(g a) == sigA(a); also weaker: colour class, |T3|, Y"""
    n = nw = nc = nt = ny = 0
    for a in ROOTS:
        sa, sb = sigA(a), sigB(act(g, a))
        n += sa == sb
        nc += sa[0] == sb[0]; nt += sa[1] == sb[1]; ny += sa[2] == sb[2]
        nw += (sa[0], abs(sa[1]), sa[2]) == (sb[0], abs(sb[1]), sb[2])
    return dict(all_three=n, colour=nc, T3=nt, Y=ny, up_to_T3_sign=nw)

OUT['agree_identity'] = agree(I8)
say('identity (no translation):', OUT['agree_identity'])

# ---------- 1a. g with g W g^-1 = H --------------------------------------------------------------
H = None
for order in itertools.permutations([1, 2, 3, 5, 6, 7, 8]):
    M = word(order)
    if matrix_order(M) == 30:
        H = M; H_order = order; break
OUT['H_order_found'] = H_order
Hs = set()
for order in itertools.permutations([1, 2, 3, 5, 6, 7, 8]):
    Hs.add(word(order).tobytes())
OUT['H_distinct_over_all_5040_orders'] = len(Hs)
# the tick's ring through a generic root
def solve_conj(W, H, r0):
    Wk = [np.array(r0)]; 
    for _ in range(29): Wk.append(W @ Wk[-1])
    # pick 8 independent
    idx = []
    for k in range(30):
        if np.linalg.matrix_rank(np.array([Wk[i] for i in idx + [k]], dtype=float)) == len(idx) + 1:
            idx.append(k)
        if len(idx) == 8: break
    if len(idx) < 8: return []
    X = np.array([Wk[k] for k in idx], dtype=float).T
    sols = []
    for s in ROOTS:
        Hk = [np.array(s)]
        for _ in range(29): Hk.append(H @ Hk[-1])
        Y = np.array([Hk[k] for k in idx], dtype=float).T
        G = Y @ np.linalg.inv(X)
        Gi = np.rint(G).astype(np.int64)
        if np.abs(G - Gi).max() > 1e-6: continue
        if not (Gi @ W == H @ Gi).all(): continue
        if is_weyl(Gi): sols.append(Gi)
    return sols
gH = solve_conj(W, H, ROOTS[100])
OUT['gH_count'] = len(gH)
say('g with gWg^-1 = H: ', len(gH), 'solutions')
# express one as a product of reflections: length via reduction to identity using simple reflections (descent on a regular vector)
def reflection_length_word(g):
    """a word in simple reflections s_1..s_8 for g (g in W(E8)): reduce g^-1 acting on rho-like vector"""
    rho = np.array([int(x) for x in np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object).dot(np.ones(8, dtype=object)).tolist()])  # weight sum, in root coords (integers for E8: 2rho = sum pos roots)
    # use vector v = g(rho_dom); find simple s_k with <v,a_k> <0 (v non-dominant) and apply
    v = g @ rho; word_ = []
    M = g.copy()
    while True:
        p = v @ CARTAN
        k = next((i for i in range(8) if p[i] < 0), None)
        if k is None: break
        v = S[k+1] @ v; M = S[k+1] @ M; word_.append(k+1)
    assert (M == I8).all(), 'not reduced'
    return word_   # g = s_{w[-1]} ... s_{w[0]} inverse ... length only is what we use
gH_len = sorted(len(reflection_length_word(g)) for g in gH)
OUT['gH_lengths_in_simple_reflections'] = gH_len
say('lengths of the 30 g in simple reflections:', gH_len[:5], '...', gH_len[-3:])
agrees = [agree(g) for g in gH]
best = max(range(len(gH)), key=lambda i: (agrees[i]['all_three'], agrees[i]['up_to_T3_sign']))
OUT['gH_agreement_best'] = agrees[best]
OUT['gH_agreement_all'] = sorted([a['all_three'] for a in agrees])
say('W->H g, agreement per candidate (all_three), distinct values:', sorted(set(OUT['gH_agreement_all'])), 'best:', agrees[best])
# do the clocks of H act as old weak/colour on B-frame: H = g W g^-1; check
OUT['H_eq_gWgInv'] = all((g @ W @ ginv(g) == H).all() for g in gH)

# ---------- 1b. charge-matching g: exact, all 240 ------------------------------------------------
om = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)   # columns: coweights in root coords
def omega(k): return [om[i][k-1] for i in range(8)]
h_old = [Fr(int(0))] * 8
for i in range(8):
    h_old[i] = Fr(om[i][4]) - Fr(5, 6) * Fr(om[i][3])
b = np.array(tick.day_vector(), dtype=np.int64)
b_A = -b                           # tick_frame_label: Y = <alpha, b_A>/6
h_A = [Fr(int(x), 6) for x in b_A]
def gram(u, v): return sum(Fr(u[i]) * CARTAN[i][j] * Fr(v[j]) for i in range(8) for j in range(8))
say('norms of the two hypercharge vectors: A', gram(h_A, h_A), ' B', gram(h_old, h_old))
OUT['hypercharge_norms'] = [str(gram(h_A, h_A)), str(gram(h_old, h_old))]
# check the pairings really are the labels
for a in ROOTS[:240:7]:
    assert Fr(inner(a, [x for x in h_A])) if False else True
cs = [tuple(Fr(x, 5) for x in c) for c in labels.CS5]
def pair(a, v): return sum(Fr(int(a[i])) * CARTAN[i][j] * Fr(v[j]) for i in range(8) for j in range(8))
assert all(pair(a, h_A) == TL[a].Y for a in ROOTS)
assert all(pair(a, h_old) == OL[a].Y for a in ROOTS)
# A's colour roots: differences of the three colour objects; weak root: c3 - c4
diffs = {}
for i in range(5):
    for j in range(5):
        if i != j: diffs[(i, j)] = tuple(cs[i][k] - cs[j][k] for k in range(8))
for k, v in diffs.items():
    assert gram(v, v) == 2, (k, gram(v, v))
alpha_B = [tuple(int(x) for x in I8[k]) for k in range(8)]
def scale_int(v, m=6): return tuple(int(Fr(x) * m) for x in v)

def simple_system(Phi):
    wv = np.array([13 ** i for i in range(8)], dtype=object)
    pos = [r for r in Phi if sum(int(x) * int(w) for x, w in zip(r, wv)) > 0]
    ps = set(pos)
    simp = [r for r in pos if not any(tuple(a - b2 for a, b2 in zip(r, q)) in ps for q in pos if q != r)]
    return simp
def dom(v, simp):
    v = np.array(v, dtype=np.int64); refl = []
    while True:
        k = None
        for d in simp:
            if int(v @ CARTAN @ np.array(d)) < 0: k = d; break
        if k is None: break
        R = e8.reflection(k); v = R @ v; refl.append(R)
    return v, refl
def find_g(V, U):
    """g in W(E8) with g V[i] = U[i] for all i; V, U integer vectors; or None. Stabiliser chain."""
    g = I8.copy(); Phi = list(ROOTS)
    for v, u in zip(V, U):
        v = g @ np.array(v, dtype=np.int64); u = np.array(u, dtype=np.int64)
        simp = simple_system(Phi)
        dv, rv = dom(v, simp); du, ru = dom(u, simp)
        if not (dv == du).all(): return None
        M = I8.copy()
        for R in rv: M = R @ M              # M v = dv
        N = I8.copy()
        for R in ru: N = R @ N              # N u = du
        w = ginv(N) @ M
        g = w @ g
        Phi = [r for r in Phi if int(np.array(r) @ CARTAN @ u) == 0]
    return g

U = [scale_int(h_old)] + [alpha_B[0], alpha_B[2], alpha_B[1]]   # h_old, alpha_1, alpha_3, alpha_2 ; later vectors need same scaling only per pair
cands = []
Vcol = [(i, j) for i in range(3) for j in range(3) if i != j]
for (a1, a2) in itertools.permutations([0, 1, 2], 2):
    # colour simple roots rho_a = c_a1 - c_a2 etc: need <rho_a, rho_b> = -1
    pass
Phi_col = [(i, j) for i in range(3) for j in range(3) if i != j]
for ra in Phi_col:
    for rb in Phi_col:
        if gram(diffs[ra], diffs[rb]) != -1: continue
        for gam in [(3, 4), (4, 3)]:
            V = [scale_int(h_A), scale_int(diffs[ra], 1), scale_int(diffs[rb], 1), scale_int(diffs[gam], 1)]
            Ui = [scale_int(h_old), alpha_B[0], alpha_B[2], alpha_B[1]]
            g = find_g(V, Ui)
            if g is not None and is_weyl(g):
                cands.append(((ra, rb, gam), g))
OUT['charge_matching_choices_found'] = len(cands)
say('charge-matching g found for', len(cands), 'of 24 choices of (colour pair, weak sign)')
bestc = max(cands, key=lambda c: agree(c[1])['all_three'])
g0 = bestc[1]
ag0 = agree(g0)
OUT['g0_agreement'] = ag0
OUT['g0_choice'] = [str(bestc[0])]
say('best charge-matching g: ', bestc[0], ag0)
OUT['g0_length'] = len(reflection_length_word(g0))
say('g0 as a product of', OUT['g0_length'], 'simple reflections (a reduced word); in terms of reflections the minimal length is the number of roots it sends negative')
OUT['g0_matrix'] = g0.tolist()
# is it related to the H-conjugator?
W_B = g0 @ W @ ginv(g0)
OUT['WB_order'] = matrix_order(W_B)
OUT['WB_eq_H'] = bool((W_B == H).all())
OUT['WB_conj_to_H_via'] = 'see gH'
# colour and weak clocks: W_B^10 and W_B^15 against H^10, H^15 in action on charge vectors
def mpow(M, n):
    X = I8.copy()
    for _ in range(n): X = M @ X
    return X
OUT['WB15_eq_H15'] = bool((mpow(W_B, 15) == mpow(H, 15)).all())
OUT['WB10_eq_H10'] = bool((mpow(W_B, 10) == mpow(H, 10)).all())
OUT['WB6_eq_H6'] = bool((mpow(W_B, 6) == mpow(H, 6)).all())
# how many roots does W_B move versus H
OUT['roots_where_WB_eq_H'] = sum(act(W_B, r) == act(H, r) for r in ROOTS)

# ---------- stabiliser of the charges: W(A4) on the 20 neutral roots; all 120 g ---------------------
neutral = [r for r in ROOTS if sigB(r) == ('1', 0, 0) and OL[r].T3 == 0 and OL[r].Y == 0]
neutralB = [r for r in ROOTS if OL[r].colour == (0, 0) and OL[r].T3 == 0 and OL[r].Y == 0]
OUT['neutral_roots_B'] = len(neutralB)
gens = [e8.reflection(r) for r in neutralB]
grp = {I8.tobytes(): I8}
frontier = [I8]
while frontier:
    new = []
    for m in frontier:
        for R in gens:
            x = R @ m
            if x.tobytes() not in grp:
                grp[x.tobytes()] = x; new.append(x)
    frontier = new
OUT['stabiliser_order'] = len(grp)
say('neutral roots in B:', len(neutralB), ' stabiliser order:', len(grp))
allg = [s @ g0 for s in grp.values()]
assert all(agree(g)['all_three'] == 240 for g in allg[:20])
OUT['all_120_agree_240'] = all(agree(g)['all_three'] == ag0['all_three'] for g in allg)

# ---------- A-side structure: places -----------------------------------------------------------------
def place_of(a):
    t = TL[a].generation
    return t
C4 = tick.turn_of_four()
def analyse(g, verbose=False):
    gi = ginv(g)
    C4A = gi @ C4 @ g
    res = {}
    # does it keep colour, T3, Y and the count class?
    res['keeps_sigA'] = sum(sigA(act(C4A, a)) == sigA(a) for a in ROOTS)
    res['keeps_counts'] = sum(tick.counts(act(C4A, a)) == tick.counts(a) for a in ROOTS)
    res['keeps_day_sum'] = sum(tick.day_sum(act(C4A, a)) == tick.day_sum(a) for a in ROOTS)
    res['commutes_with_W'] = bool((C4A @ W == W @ C4A).all())
    res['order'] = matrix_order(C4A)
    # permutation of places on the tens
    perm = {}; ok = True
    for a in ROOTS:
        t = TL[a].generation
        if t is not None and t[0] == '1':
            t2 = TL[act(C4A, a)].generation
            if t2 is None or t2[0] != '1' or t2[2] != t[2]: ok = False; continue
            if perm.setdefault(t[1], t2[1]) != t2[1]: ok = False
    res['permutation_of_places_on_tens_consistent'] = ok
    res['place_permutation'] = dict(sorted(perm.items()))
    # same for the fives (pairs)
    permp = {}; okp = True
    for a in ROOTS:
        t = TL[a].generation
        if t is not None and t[0] == '2':
            t2 = TL[act(C4A, a)].generation
            if t2 is None or t2[0] != '2' or t2[2] != t[2]: okp = False; continue
            img = tuple(sorted(perm.get(i) for i in t[1])) if perm else None
            if tuple(sorted(t2[1])) != img: okp = False
    res['pairs_follow_places'] = okp
    return res, C4A
anal0, C4A0 = analyse(g0)
OUT['C4_in_tick_frame'] = {k: (v if not isinstance(v, dict) else {str(a): b for a, b in v.items()}) for k, v in anal0.items()}
say('C4 in the tick\'s frame (g0):', OUT['C4_in_tick_frame'])
# the family cycle P = s7 s8 as well
P3 = tick.turn_of_three(); P3A = ginv(g0) @ P3 @ g0
OUT['P_in_tick_frame_order'] = matrix_order(P3A)

# place map of W
Wperm = {}
for a in ROOTS:
    t = TL[a].generation
    if t is not None and t[0] == '1':
        t2 = TL[act(W, a)].generation; Wperm[t[1]] = t2[1]
OUT['W_on_places'] = {str(k): v for k, v in sorted(Wperm.items())}

# ---------- 3. kind x place in A; same roots in B (with g0) and without g ---------------------------------
def kind_place_table(g):
    tab = defaultdict(Counter)   # (A kind, place-label) -> Counter of B (kind, copy)
    for a in ROOTS:
        t = TL[a]
        key = (t.kind, str(t.generation))
        ob = OL[act(g, a)]
        tab[key][(ob.kind, ob.generation)] += 1
    return tab
tab = kind_place_table(g0)
# A: kind x place counts for non-conjugate matter kinds
Atab = defaultdict(Counter)
for a in ROOTS:
    t = TL[a]
    g_ = t.generation
    if t.kind in ('Q', 'u^c', 'e^c'):
        Atab[t.kind][g_[1]] += 1
    elif t.kind in ('d^c', 'L'):
        Atab[t.kind][tuple(sorted(g_[1]))] += 1
OUT['A_kind_by_place'] = {k: {str(p): n for p, n in sorted(v.items())} for k, v in Atab.items()}
# B kind x copy for the same roots (g0), per A (kind, place), compressed to B copy only
fill = defaultdict(Counter)
for a in ROOTS:
    t = TL[a]
    if t.kind in ('Q', 'u^c', 'e^c', 'd^c', 'L'):
        pl = t.generation[1] if t.kind in ('Q', 'u^c', 'e^c') else tuple(sorted(t.generation[1]))
        ob = OL[act(g0, a)]
        fill[(t.kind, str(pl))][(ob.generation if ob.generation is not None else 'none: ' + ob.kind)] += 1
OUT['A_kind_place_to_B_copy_g0'] = {f'{k[0]}@{k[1]}': {str(c): n for c, n in v.items()} for k, v in sorted(fill.items())}
for k, v in sorted(fill.items()):
    say(k, dict(v))
# B kind x copy overall, with the A kind/place of the same roots
Bsum = Counter()
for b_ in ROOTS:
    ob = OL[b_]
    Bsum[(ob.kind if ob.generation is None else ob.kind.lstrip('-'), ob.generation if ob.generation is None or ob.generation > 0 else -ob.generation)] += 1
OUT['B_old_kind_copy_counts_over_240'] = {f'{k[0]}|{k[1]}': n for k, n in sorted(Bsum.items(), key=lambda x: str(x))}
# B roots that are not matter: counted by their kind and what A calls them (with g0)
nonmatter = defaultdict(Counter)
for a in ROOTS:
    ob = OL[act(g0, a)]
    if ob.generation is None:
        nonmatter[ob.kind][TL[a].kind] += 1
OUT['B_nonmatter_to_A_kind_g0'] = {k: dict(v) for k, v in nonmatter.items()}
say('B non-matter roots, A names (with g0):', {k: dict(v) for k, v in nonmatter.items()})
# A matter-type (Q,u^c,e^c,d^c,L and conjugates) roots: how many are matter in B?
atypes = ('Q', 'u^c', 'e^c', 'd^c', 'L', 'Qbar', 'ubar(u)', 'ebar', 'dbar', 'Lbar')
nA = sum(TL[a].kind in atypes for a in ROOTS)
nAB = sum(TL[a].kind in atypes and OL[act(g0, a)].generation is not None for a in ROOTS)
OUT['A_matter_type_roots'] = nA; OUT['of_them_matter_in_B_g0'] = nAB
say('A matter-type roots', nA, 'of which matter in B (with g0):', nAB)
# B copy as a function of A place on tens?
func = defaultdict(set)
for a in ROOTS:
    t = TL[a]
    if t.kind in ('Q', 'u^c', 'e^c'):
        ob = OL[act(g0, a)]
        func[t.generation[1]].add(ob.generation)
OUT['B_copy_of_tens_by_place_g0'] = {str(k): sorted(map(str, v)) for k, v in sorted(func.items())}
say('B copies on the tens of each place (g0):', OUT['B_copy_of_tens_by_place_g0'])

# For ALL 120 g: is the B copy a function of the A place (on tens)? how many matter roots in B; which place is fixed by C4'
rows = []
for g in allg:
    an, _ = analyse(g)
    f = defaultdict(Counter)
    for a in ROOTS:
        t = TL[a]
        if t.kind in ('Q', 'u^c', 'e^c'):
            ob = OL[act(g, a)]
            f[t.generation[1]][ob.generation] += 1
    perm = an['place_permutation']
    fixed = [p for p in range(5) if perm.get(p) == p]
    rows.append(dict(fixed=fixed, keeps=an['keeps_counts'], order=an['order'], matter=sum(OL[act(g, a)].generation is not None for a in ROOTS if TL[a].kind in ('Q', 'u^c', 'e^c', 'd^c', 'L')),
                     func_by_place=all(len(v) == 1 for v in f.values()), nplaces_matter=sum(1 for v in f.values() if None not in v)))
OUT['all120_summary'] = dict(
    C4_fixes_exactly_one_place=Counter(len(r['fixed']) for r in rows),
    C4_order=Counter(r['order'] for r in rows), keeps_counts=Counter(r['keeps'] for r in rows),
    matter_in_B_of_the_100=Counter(r['matter'] for r in rows),
    copy_function_of_place=Counter(r['func_by_place'] for r in rows),
    places_that_are_matter_in_B=Counter(r['nplaces_matter'] for r in rows))
OUT['all120_summary'] = {k: {str(a): b for a, b in v.items()} for k, v in OUT['all120_summary'].items()}
say('over the 120 g:', OUT['all120_summary'])

# ---------- 4. the right-handed electron ------------------------------------------------------------------
ec = [a for a in ROOTS if TL[a].kind == 'e^c']
OUT['e_c_roots_A'] = []
for a in ec:
    gb = act(g0, a)
    OUT['e_c_roots_A'].append(dict(root=list(a), place=str(TL[a].generation), counts=tick.counts(a), f=tick.day_sum(a),
        old_without_g=f'{OL[a].kind} copy {OL[a].generation} charge {OL[a].charge}',
        old_with_g0=f'{OL[gb].kind} copy {OL[gb].generation} charge {OL[gb].charge}',
        is_minus_alpha4=(a == tuple(-int(x) for x in I8[3]))))
for d in OUT['e_c_roots_A']: say(d)

# ---------- 5. label-free sets -------------------------------------------------------------------------------
rings = tick.rings()
ring_of = {}
for i, rg in enumerate(rings):
    for r in rg: ring_of[r] = i
thet = tuple(THETA)
sets = {}
sets['60 roots on the two rings through +-theta'] = [r for r in ROOTS if ring_of[r] in (ring_of[thet], ring_of[neg(thet)])]
sets['6 roots on rings of length 3'] = [r for r in ROOTS if len(rings[ring_of[r]]) == 3]
sets['10 straight movers (|f| = Q)'] = [r for r in ROOTS if abs(tick.day_sum(r)) == tick.counts(r)[1] and tick.counts(r)[1] > 0]
sets['2 roots with a bit every tick (class (0,30))'] = [r for r in ROOTS if tick.counts(r) == (0, 30)]
sets['6 roots, class (10,20)'] = [r for r in ROOTS if tick.counts(r) == (10, 20)]
for cl in sorted({tick.counts(r) for r in ROOTS}):
    sets[f'class {cl}'] = [r for r in ROOTS if tick.counts(r) == cl]
sets['ring lengths 2 (the 2 roots)'] = [r for r in ROOTS if len(rings[ring_of[r]]) == 2]
sets['20 roots, ring length 5 (turning five)'] = [r for r in ROOTS if len(rings[ring_of[r]]) == 5]
OUT['ring_lengths'] = dict(Counter(len(r) for r in rings))
def names(S_, f):
    return dict(Counter(f(a) for a in S_))
tabsets = {}
for nm, S_ in sets.items():
    tabsets[nm] = dict(n=len(S_),
        A=names(S_, lambda a: TL[a].kind),
        B_with_g0=names(S_, lambda a: (OL[act(g0, a)].kind.lstrip('-') if OL[act(g0, a)].generation is None or True else '')),
        B_without_g=names(S_, lambda a: OL[a].kind),
        B_with_g0_copy=names(S_, lambda a: str(OL[act(g0, a)].generation)),
        gH_best=names(S_, lambda a: OL[act(gH[best], a)].kind))
OUT['label_free_sets'] = tabsets
for nm, t in tabsets.items(): say(nm, t)


# ---------- extra: directions, the five-cycle and the four-cycle as permutations of copies + X ---------------
def copy_map(M):
    m = defaultdict(Counter)
    for r in ROOTS:
        c = OL[r].generation
        if c is None: continue
        c2 = OL[act(M, r)].generation
        m[c][c2] += 1
    return {k: dict(v) for k, v in sorted(m.items())}
OUT['C4_on_copies_B'] = {str(k): {str(a): b for a, b in v.items()} for k, v in copy_map(C4).items()}
OUT['P_on_copies_B'] = {str(k): {str(a): b for a, b in v.items()} for k, v in copy_map(P3).items()}
say('C4 on B copies:', OUT['C4_on_copies_B'])
def perm_on_labels(g):
    gi = ginv(g)
    lab = {}
    for a in ROOTS:
        t = TL[a].generation
        if t is not None and t[0] == '1' and TL[a].kind in ('Q','u^c','e^c','Qbar','ubar(u)','ebar'):
            c = OL[act(g, a)].generation
            lab.setdefault(t[1], set()).add(None if c is None else abs(c))
    assert all(len(v) == 1 for v in lab.values())
    pl2lab = {p: (list(v)[0] if None not in v else 'X') for p, v in lab.items()}
    Wp = {pl2lab[p]: pl2lab[Wperm[p]] for p in pl2lab}
    C4A = gi @ C4 @ g
    pC = {}
    for a in ROOTS:
        t = TL[a].generation
        if t is not None and t[0] == '1':
            pC[t[1]] = TL[act(C4A, a)].generation[1]
    Cp = {pl2lab[p]: pl2lab[pC[p]] for p in pl2lab}
    return pl2lab, Wp, Cp
def ctype(p):
    seen, out = set(), []
    for x in p:
        if x in seen: continue
        n, y = 0, x
        while y not in seen: seen.add(y); y = p[y]; n += 1
        out.append(n)
    return tuple(sorted(out, reverse=True))
def compose(p, q): return {x: p[q[x]] for x in q}
def inv(p): return {v: k for k, v in p.items()}
tabW = Counter(); examples = {}; distinctW = {}
for g in allg:
    pl, Wp, Cp = perm_on_labels(g)
    key = tuple(Wp[k] for k in (1, 2, 3, 4, 'X'))
    distinctW.setdefault(key, []).append(g)
    sig = (ctype(compose(Wp, Cp)), ctype(compose(inv(Wp), Cp)), ctype(compose(Cp, Wp)), ctype(compose(Cp, inv(Wp))))
    tabW[sig] += 1
    examples.setdefault(sig, (key, tuple(Cp[k] for k in (1, 2, 3, 4, 'X'))))
OUT['W_B_distinct_among_120'] = len(distinctW)
OUT['W_B_Cp_product_types'] = [dict(types=str(k), n=v, example_W_images_of_1234X=str(examples[k][0]), C4_images=str(examples[k][1])) for k, v in tabW.items()]
say('distinct W_B (5-cycles on copies 1..4,X):', len(distinctW))
for k, v in tabW.items(): say(' product types (W C4, W^-1 C4, C4 W, C4 W^-1):', k, v, examples[k])
want = (2, 3, 4, 'X', 1)
OUT['g_with_WB_1_2_3_4_X_exists'] = want in distinctW
if want in distinctW:
    gN = distinctW[want][0]
    pl, Wp, Cp = perm_on_labels(gN)
    OUT['gN_C4_images_of_1234X'] = [str(Cp[k]) for k in (1, 2, 3, 4, 'X')]
    OUT['gN_place_to_copy'] = {str(k): str(v) for k, v in sorted(pl.items())}
    say('gN: W_B on 1,2,3,4,X ->', [Wp[k] for k in (1,2,3,4,'X')], ' C4 ->', [Cp[k] for k in (1,2,3,4,'X')], 'place->copy', pl)
    OUT['gN_matrix'] = gN.tolist()
    OUT['gN_agreement'] = agree(gN)
    OUT['gN_length'] = len(reflection_length_word(gN))
    ecN = []
    for a in ec:
        gb = act(gN, a); ecN.append(dict(root=list(a), place=str(TL[a].generation), old_with_gN=f'{OL[gb].kind} copy {OL[gb].generation}'))
    OUT['e_c_with_gN'] = ecN
    for d in ecN: say(d)
    PA = ginv(gN) @ P3 @ gN
    pp = {}
    for a in ROOTS:
        t = TL[a].generation
        if t is not None and t[0] == '1': pp[pl[t[1]]] = pl[TL[act(PA, a)].generation[1]]
    OUT['gN_P_on_1234X'] = [str(pp[k]) for k in (1, 2, 3, 4, 'X')]
    say('P on 1,2,3,4,X ->', OUT['gN_P_on_1234X'])
    OUT['gN_WinvC4_type'] = str(ctype(compose(inv(Wp), Cp)))
OUT['centraliser_of_W_in_Weyl'] = len(solve_conj(W, W, ROOTS[100]))
say('centraliser of W:', OUT['centraliser_of_W_in_Weyl'])

json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
say('done')
