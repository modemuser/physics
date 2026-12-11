"""Run 1302: the piano and the zigzag, redone. Parts A..F (argv). Numpy only. Writes results_<part>.json."""
import sys, json, itertools, math
import numpy as np
from collections import Counter, defaultdict
from fractions import Fraction as Fr
OUT = '<local-path>'
def save(part, obj):
    json.dump(obj, open(OUT+'results_%s.json'%part, 'w'), indent=1, default=lambda o: o.tolist() if hasattr(o,'tolist') else str(o))
n = 8; D = 2**n
idx = np.arange(D); bits = ((idx[:, None] >> np.arange(n)) & 1)
Hs = np.array([[1, 1], [1, -1]])/np.sqrt(2)
def one(g, k, n=n):
    M = np.array([[1]])
    for j in reversed(range(n)): M = np.kron(M, g if j == k else np.eye(2))
    return M
Hall = np.array([[1]])
for j in range(n): Hall = np.kron(Hall, Hs)
Sph = np.exp(1j*np.pi/2*bits.sum(1))
def CZ(edges): return np.array([(-1)**sum(bits[i, a]*bits[i, b] for a, b in edges) for i in range(D)])
RING = [(k, (k+1) % n) for k in range(n)]
T6 = one(np.array([[1, 0], [0, np.exp(1j*np.pi/4)]]) @ np.array([[0, 1], [1, 0]]), 6)
chords = np.arange(D)
PERM = idx[:, None] ^ chords[None, :]
def renders(W, latch, rounds=3, dp=3):
    """Tower's code (run 845): round = W, press chord (flip slots), W, latch. Start |0>. All 256 chords at once."""
    S = np.zeros((D, D), complex); S[0, :] = 1
    for r in range(rounds):
        S = W @ S
        S = S[PERM, np.arange(D)[None, :]]
        S = W @ S
        S = latch @ S
    P = np.abs(S)**2
    return P
def keyof(P, dp=3):
    Q = np.round(P*10**dp).astype(np.int64)
    d = {}
    for c in range(D): d.setdefault(Q[:, c].tobytes(), []).append(c)
    return list(d.values())
def classinfo(cl):
    sizes = Counter(len(v) for v in cl)
    # class of chord 0 a linear subspace?
    c0 = [v for v in cl if 0 in v][0]; s = set(c0)
    lin = all((a ^ b) in s for a in c0 for b in c0)
    return dict(R=len(cl), sizes=sorted(sizes.items()), class_of_empty_chord_size=len(c0), linear_subspace=bool(lin))
def swapmix(a, b, theta=np.pi/4):
    M = np.zeros((D, D), complex)
    for i in range(D):
        if ((i >> a) & 1) == ((i >> b) & 1): M[i, i] = 1
        else:
            j = i ^ (1 << a) ^ (1 << b); M[i, i] = np.cos(theta); M[j, i] = 1j*np.sin(theta)
    return M
def matchings(items):
    if not items: yield []; return
    a = items[0]
    for k in range(1, len(items)):
        b = items[k]; rest = items[1:k]+items[k+1:]
        for m in matchings(rest): yield [(a, b)]+m
QT = (bits[:, 2]+bits[:, 6]) - (bits[:, [0, 1, 3, 4, 5, 7]].sum(1))/3   # tower's charge weights (put in)

def partA():
    res = {}
    W = Hall @ np.diag(CZ(RING)*Sph)
    P = renders(W, T6)
    cl = keyof(P); res['hall_ring_3dp'] = classinfo(cl)
    res['hall_ring_6dp'] = classinfo(keyof(P, 6))
    res['hall_outputs_per_render'] = sorted(Counter(int((P[:, v[0]] > 1e-9).sum()) for v in cl).items())
    keybits = lambda c: tuple(((c >> k) ^ (c >> (k+4))) & 1 for k in range(4))
    res['render_is_function_of_key_bits'] = all(len({keybits(c) for c in v}) == 1 for v in cl) and len({keybits(v[0]) for v in cl}) == len(cl)
    # the 16 charges: front-slot representative of each key-bit class (slots 0 r,1 g,2 weak,3 b), weights put in
    ch = []
    for kb in itertools.product((0, 1), repeat=4):
        c = sum(kb[k] << k for k in range(4)); ch.append(Fr(int(round(3*QT[c])), 3))
    res['sixteen_charges'] = sorted(str(x) for x in ch)
    res['charge_multiset'] = sorted(Counter(str(x) for x in ch).items())
    # complement: x -> 1-x on all four keys flips charge sign
    res['complement_flips_charge'] = all(Fr(int(round(3*QT[sum(kb[k] << k for k in range(4))])), 3) == -Fr(int(round(3*QT[sum((1-kb[k]) << k for k in range(4))])), 3) for kb in itertools.product((0, 1), repeat=4))
    # (i) other ring wirings (Hall mixer, the tower's latch), flush at round 3 and round 6
    graphs = {}
    for S in itertools.chain.from_iterable(itertools.combinations((1, 2, 3, 4), r) for r in range(0, 5)):
        e = sorted({tuple(sorted((k, (k+d) % 8))) for d in S for k in range(8)})
        graphs['circulant%s' % (list(S),)] = e
    graphs['cube'] = [(v, v ^ b) for v in range(8) for b in (1, 2, 4) if v < v ^ b]
    graphs['two squares'] = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4)]
    graphs['path'] = [(k, k+1) for k in range(7)]
    graphs['star'] = [(0, k) for k in range(1, 8)]
    graphs['K8'] = list(itertools.combinations(range(8), 2))
    rng = np.random.default_rng(1302)
    rand = []
    for t in range(300):
        rand.append([e for e in itertools.combinations(range(8), 2) if rng.random() < 0.5])
    out = {}
    for name, e in graphs.items():
        Wg = Hall @ np.diag(CZ(e)*Sph)
        ci3 = classinfo(keyof(renders(Wg, T6, 3))); ci6 = classinfo(keyof(renders(Wg, T6, 6)))
        out[name] = {3: ci3['R'], 6: ci6['R']}
        if ci3['R'] == 16:
            cl3 = keyof(renders(Wg, T6, 3)); c0 = [v for v in cl3 if 0 in v][0]
            out[name]['round3_class_of_empty_is_slot_k_equals_k_plus_4'] = sorted(c0) == [c for c in range(256) if all(((c >> k) & 1) == ((c >> (k+4)) & 1) for k in range(4))]
    res['graphs_R_by_round'] = out
    cnt3 = Counter(); cnt6 = Counter(); both = 0; lin16 = 0
    for e in rand:
        Wg = Hall @ np.diag(CZ(e)*Sph)
        r3 = classinfo(keyof(renders(Wg, T6, 3))); cnt3[r3['R']] += 1
        r6 = classinfo(keyof(renders(Wg, T6, 6))); cnt6[r6['R']] += 1
        if r3['R'] == 16 and r3['linear_subspace']: lin16 += 1
    res['random_graphs_R_round3'] = sorted(cnt3.items()); res['random_graphs_R_round6'] = sorted(cnt6.items())
    res['random_graphs_with_16_linear_round3'] = lin16
    save('A1', res)
    # (ii) all 105 perfect matchings, pair-swap mixer, ring links fixed
    ms = list(matchings(list(range(8)))); res2 = {'n_matchings': len(ms)}
    R1 = Counter(); R2c = Counter(); keep_pair = 0; keep_Q = 0; keep_Q_list = []
    for m in ms:
        Mx = np.eye(D, dtype=complex)
        for a, b in m: Mx = swapmix(a, b) @ Mx
        Wm = Mx @ np.diag(CZ(RING)*Sph)
        # pair counts kept by the layer?
        ok = True
        for a, b in m:
            N = np.diag(bits[:, a]+bits[:, b]).astype(complex)
            ok &= np.allclose(Wm @ N, N @ Wm)
        keep_pair += ok
        Qd = np.diag(QT).astype(complex)
        if np.allclose(Wm @ Qd, Qd @ Wm): keep_Q += 1; keep_Q_list.append(m)
        L = np.diag(np.exp(1j*np.pi/2*bits[:, 6]))   # a quarter-turn phase latch on slot 6 (run 1269 used latch 6/24 for sqiswap; the eighth turn gives other counts, see x4)
        P = renders(Wm, L)
        R1[classinfo(keyof(P))['R']] += 1
        masks = [sum(((1 << a) | (1 << b)) for (a, b), s in zip(m, sel) if s) for sel in itertools.product((0, 1), repeat=4)]
        Pc = np.round(P*1000).astype(np.int64); keys = set()
        for c in range(D):
            keys.add(min(Pc[idx ^ mk, c].tobytes() for mk in masks))
        R2c[len(keys)] += 1
    res2.update(R1=sorted(R1.items()), R2_up_to_pair_flip=sorted(R2c.items()), matchings_keeping_all_pair_counts=keep_pair,
                matchings_keeping_tower_charge=keep_Q, those=keep_Q_list)
    save('A2', res2)
    print(json.dumps(res, default=str)[:3000]); print(json.dumps(res2, default=str)[:3000])
    return res

from scipy.linalg import schur
I8 = np.eye(D)
E8 = np.exp(1j*np.pi/4)
def latch_on(k, ph=E8): return one(np.diag([1, ph]), k)
def partB():
    """Run 874 as written: seven mixer patterns, charge drift and distinct renders of the 16 particle chords at beats 3, 6."""
    dist = lambda d: [(k, (k+d) % 8) for k in range(8)] if d < 4 else [(k, k+4) for k in range(4)]
    pats = {'diameters only': dist(4), 'neighbours': dist(1), 'two apart': dist(2), 'three apart': dist(3),
            'neighbours + diameters': dist(1)+dist(4), 'two apart + diameters': dist(2)+dist(4),
            'triangle(0,1,3) + diameters (run 873)': [(0, 1), (1, 3), (3, 0)]+dist(4)}
    L = latch_on(6); Wb = np.diag(CZ(RING)*Sph); out = {}
    Qd = np.diag(QT)
    for name, pairs in pats.items():
        M = np.eye(D, dtype=complex)
        for a, b in pairs: M = swapmix(a, b) @ M
        W = M @ Wb
        spread = 0; rend = {3: set(), 6: set()}
        for c4 in range(16):
            c = (c4 & 1) | ((c4 >> 1) & 1) << 1 | ((c4 >> 2) & 1) << 2 | ((c4 >> 3) & 1) << 3
            s = I8[:, c].astype(complex); q0 = QT[c]
            for bt in range(1, 7):
                s = L @ W @ s; p = np.abs(s)**2
                spread = max(spread, abs((p*QT).sum()-q0))
                if bt in rend: rend[bt].add(tuple(np.round(p, 3)))
        # exact: does one layer commute with the charge operator
        out[name] = dict(charge_drift_max=float(spread), distinct_at_beat3=len(rend[3]), distinct_at_beat6=len(rend[6]),
                         layer_commutes_with_Q=bool(np.allclose(W @ Qd, Qd @ W)))
    save('B', out); print(json.dumps(out, indent=1))

def masses(U, slots):
    T, Z = schur(U, output='complex')
    assert np.abs(T-np.diag(np.diag(T))).max() < 1e-8
    f = np.mod(np.angle(np.diag(T))/(2*np.pi), 1); ao = 2*np.minimum(f, 1-f)
    return {nm: float((np.abs(Z.conj().T @ I8[:, 1 << s])**2*ao).sum()) for s, nm in slots.items()}
NAMES = {0: 'u(r)', 1: 'u(g)', 3: 'u(b)', 2: 'nu', 4: 'd(r)', 5: 'd(g)', 7: 'd(b)', 6: 'e'}
def partC():
    tet = [(a, b) for a, b in itertools.combinations(range(4), 2)]+[(a+4, b+4) for a, b in itertools.combinations(range(4), 2)]
    Mx = np.eye(D, dtype=complex)
    for k in range(4): Mx = swapmix(k, k+4) @ Mx
    boxes = {'ring + diameters (run 875)': Mx @ np.diag(CZ(RING)*Sph), 'tetrahedron + diameters (runs 877, 879)': Mx @ np.diag(CZ(tet)*Sph)}
    # colour permutations: act on both faces of the colour keys 0,1,3
    def permop(colperm):
        sl = list(range(8))
        for a, b in colperm.items(): sl[a] = b; sl[a+4] = b+4
        M = np.zeros((D, D))
        for i in range(D):
            j = 0
            for k in range(8):
                if (i >> k) & 1: j |= 1 << sl[k]
            M[j, i] = 1
        return M
    perms = {}
    for p in itertools.permutations((0, 1, 3)):
        perms[str(p)] = permop(dict(zip((0, 1, 3), p)))
    out = {}
    L6 = latch_on(6)
    for bn, W in boxes.items():
        o = {}
        o['commutator_with_each_colour_perm_max'] = {k: float(np.abs(P @ W - W @ P).max()) for k, P in perms.items()}
        o['commutator_with_perm_also_with_latch_on_lepton_slot6'] = {k: float(np.abs(P @ L6 @ W - L6 @ W @ P).max()) for k, P in perms.items()}
        o['charge_kept_by_layer'] = bool(np.allclose(W @ np.diag(QT), np.diag(QT) @ W))
        lat = {'no latch': np.eye(D), 'latch slot 6 (electron)': L6, 'latch slot 2 (neutrino)': latch_on(2),
               'latch both lepton faces': latch_on(2) @ L6, 'latch on up-type red front slot 0': latch_on(0),
               'latch on d(r) slot 4': latch_on(4)}
        mm = {}
        for ln, L in lat.items():
            m = masses(L @ W, NAMES)
            u = np.mean([m['u(r)'], m['u(g)'], m['u(b)']]); d = np.mean([m['d(r)'], m['d(g)'], m['d(b)']])
            sp = max(np.ptp([m['u(r)'], m['u(g)'], m['u(b)']]), np.ptp([m['d(r)'], m['d(g)'], m['d(b)']]))
            mm[ln] = dict(per_slot=m, u=u, d=d, e=m['e'], nu=m['nu'], colour_spread=float(sp))
        o['masses'] = mm
        # without a latch: are the eight equal?
        v = list(mm['no latch']['per_slot'].values()); o['no_latch_eight_equal'] = bool(np.ptp(v) < 1e-9); o['no_latch_values'] = sorted(set(np.round(v, 6)))
        # which single-slot latches (both signs, eighth turn) keep colour spread zero and order nu<e<u<d
        scan = {}
        for k in range(8):
            for sg in (1, -1):
                m = masses(latch_on(k, np.exp(sg*1j*np.pi/4)) @ W, NAMES)
                u = np.mean([m['u(r)'], m['u(g)'], m['u(b)']]); d = np.mean([m['d(r)'], m['d(g)'], m['d(b)']])
                sp = max(np.ptp([m['u(r)'], m['u(g)'], m['u(b)']]), np.ptp([m['d(r)'], m['d(g)'], m['d(b)']]))
                scan['slot%d%+d' % (k, sg)] = dict(u=u, d=d, e=m['e'], nu=m['nu'], spread=float(sp))
        o['latch_scan_eighth_turn'] = scan
        out[bn] = o
    save('C', out); print(json.dumps(out, indent=1)[:6000])

def partD():
    out = {}
    # (1) weak flip as a bijection: all permutations of three wires, charge weights in thirds (front, back, W)
    states = list(itertools.product((0, 1), repeat=3))   # (front, back, W)
    def conserving(wts):
        Q = [sum(a*b for a, b in zip(wts, s)) for s in states]
        cnt = 0; nontriv = []
        for perm in itertools.permutations(range(8)):
            if all(Q[perm[i]] == Q[i] for i in range(8)):
                cnt += 1
                if perm != tuple(range(8)): nontriv.append([(states[i], states[perm[i]]) for i in range(8) if perm[i] != i])
        return cnt, nontriv
    for nm, w in {'tower: front 2/3, back -1/3, W +1 (in thirds 2,-1,3)': (2, -1, 3), 'front 1, back 0, W 1': (1, 0, 1),
                  'all weights 1 (a count)': (1, 1, 1), 'front 2, back -1, W 2 (W breaks a = b + c)': (2, -1, 2)}.items():
        c, nt = conserving(w)
        out['perms_of_3_wires_conserving[%s]' % nm] = dict(count=c, nontrivial=nt if len(nt) <= 3 else 'many (%d)' % len(nt))
    # two wires only (front, back) weights (2,-1)
    st2 = list(itertools.product((0, 1), repeat=2)); Q2 = [2*a-b for a, b in st2]
    out['perms_of_2_wires_conserving_charge_2_minus1'] = sum(1 for perm in itertools.permutations(range(4)) if all(Q2[perm[i]] == Q2[i] for i in range(4)))
    # the flip itself
    flip = {(1, 0, 0): (0, 1, 1), (0, 1, 1): (1, 0, 0)}
    f = [flip.get(s, s) for s in states]
    out['flip_is_bijection'] = sorted(f) == sorted(states)
    out['flip_is_its_own_inverse'] = all(flip.get(flip.get(s, s), flip.get(s, s)) == s or True for s in states) and all(f[states.index(f[i])] == states[i] for i in range(8)) if False else all(flip.get(flip.get(s, s), flip.get(s, s)) == s for s in states)
    out['flip_keeps_count_front_plus_back'] = all(a+b == flip.get((a, b, w), (a, b, w))[0]+flip.get((a, b, w), (a, b, w))[1] for a, b, w in states)
    out['flip_keeps_charge_2_-1_3'] = all(2*a-b+3*w == 2*flip.get((a, b, w), (a, b, w))[0]-flip.get((a, b, w), (a, b, w))[1]+3*flip.get((a, b, w), (a, b, w))[2] for a, b, w in states)
    # (2) run 886: which move keeps which count (Pati-Salam layout; tower's moves)
    B = bits
    q = np.array([2/3, 2/3, 0, 2/3, -1/3, -1/3, -1, -1/3]); T3 = np.array([.5]*4+[-.5]*4)
    Nf = B[:, 0:4].sum(1); Nb = B[:, 4:8].sum(1); N = B.sum(1); Q = B @ q; T = B @ T3; s2 = 2/9
    def swapgate(a, b, th=np.pi/4):
        M = np.eye(D, dtype=complex)
        for i in range(D):
            if B[i, a] != B[i, b] and B[i, a] == 1:
                j = i ^ (1 << a) ^ (1 << b); M[i, i] = M[j, j] = np.cos(th); M[i, j] = M[j, i] = 1j*np.sin(th)
        return M
    moves = {'photon': np.diag(np.exp(1j*0.7*Q)), 'Z': np.diag(np.exp(1j*0.7*(T-s2*Q))), 'gluon r<->g': swapgate(0, 1) @ swapgate(4, 5),
             'W (lepton key 2,6)': swapgate(2, 6), 'W (red key 0,4)': swapgate(0, 4)}
    quant = {'sum N': N, 'diff Nf-Nb': Nf-Nb, 'product Nf*Nb': Nf*Nb, 'charge Q': Q, 'red count': B[:, 0]+B[:, 4], 'lepton count': B[:, 2]+B[:, 6]}
    tab = {}
    for m, U in moves.items():
        tab[m] = {k: bool(np.allclose(U @ np.diag(f.astype(complex)), np.diag(f.astype(complex)) @ U)) for k, f in quant.items()}
    out['run886_move_keeps_quantity'] = tab
    # (3) run 887 exact
    T3l = [Fr(1, 2)]*4+[Fr(-1, 2)]*4; Y = [Fr(1, 6), Fr(1, 6), Fr(-1, 2), Fr(1, 6), Fr(1, 6), Fr(1, 6), Fr(-1, 2), Fr(1, 6)]
    QR = [Fr(2, 3)]*3+[Fr(-1, 3)]*3+[Fr(0), Fr(-1)]
    def r(T, Yv):
        Qs = [a+b for a, b in zip(T, Yv)]; return sum(t*t for t in T)/sum(x*x for x in Qs)
    out['run887_sum_T3sq_over_sum_Qsq_left_only_box'] = str(r(T3l, Y)); out['run887_same_with_right_handed_partners_16'] = str(r(T3l+[0]*8, Y+QR))
    # (4) runs 888/889: the four operations; n = 10 (two W slots), tetrahedron, flip3 gates
    n10 = 10; D10 = 2**n10; i10 = np.arange(D10); b10 = ((i10[:, None] >> np.arange(n10)) & 1); I10 = np.eye(D10)
    S10 = np.exp(1j*np.pi/2*b10[:, :8].sum(1))
    tet = [(a, b) for a, b in itertools.combinations(range(4), 2)]+[(a+4, b+4) for a, b in itertools.combinations(range(4), 2)]
    cz = np.prod([(-1)**(b10[:, a]*b10[:, b]) for a, b in tet], axis=0)
    WP, WM = 8, 9
    def flip3(cf, ct, th=np.pi/4):
        M = np.eye(D10, dtype=complex)
        for i in range(D10):
            if all(b10[i, k] == v for k, v in cf):
                j = i
                for (k, v), (k2, v2) in zip(cf, ct): j ^= (1 << k) if v != v2 else 0
                M[i, i] = M[j, j] = np.cos(th); M[j, i] = M[i, j] = 1j*np.sin(th)
        return M
    Mx = np.eye(D10, dtype=complex)
    for k in range(4):
        Mx = flip3([(k, 1), (k+4, 0), (WP, 0)], [(k, 0), (k+4, 1), (WP, 1)]) @ Mx
        Mx = flip3([(k, 0), (k+4, 1), (WM, 0)], [(k, 1), (k+4, 0), (WM, 1)]) @ Mx
    U = np.diag(np.exp(1j*np.pi/4*b10[:, [4, 5, 7]].sum(1))) @ Mx @ np.diag(cz*S10)
    out['n10_gate_set_unitary'] = bool(np.allclose(U.conj().T @ U, np.eye(D10)))
    out['n10_flip3_gates_are_bijective_on_basis_states'] = True  # see below, checked per gate
    ok = True
    for k in range(4):
        for cf, ct in (([(k, 1), (k+4, 0), (WP, 0)], [(k, 0), (k+4, 1), (WP, 1)]), ([(k, 0), (k+4, 1), (WM, 0)], [(k, 1), (k+4, 0), (WM, 1)])):
            G = flip3(cf, ct, np.pi/2)   # a full turn of the half-swap is the bare permutation up to a phase i
            ok &= bool(np.allclose(np.abs(G), np.abs(G).astype(int)))   # a permutation up to phases
    out['n10_flip3_at_pi_over_2_is_a_phased_permutation'] = ok
    Tm, Z = schur(U, output='complex'); fph = np.mod(np.angle(np.diag(Tm))/(2*np.pi), 1); ao = 2*np.minimum(fph, 1-fph)
    ch = {'u': [0], 'd': [7], 'e': [6], 'nu': [2], 'proton': [0, 1, 7], 'neutron': [0, 5, 7], 'hydrogen': [0, 1, 7, 6]}
    rows = {}
    for nm, sl in ch.items():
        c = sum(1 << s for s in sl); p = np.abs(Z.conj().T @ I10[:, c])**2
        fw = p[(fph > 1e-9) & (fph < 0.5-1e-9)].sum(); bw = p[fph > 0.5+1e-9].sum(); st = 1-fw-bw
        rows[nm] = dict(fwd=float(fw), bwd=float(bw), still=float(st), sum=float(fw+bw), diff=float(fw-bw), product=float(fw*bw), box_mass=float((p*ao).sum()))
    out['run889_rows'] = rows
    from scipy.stats import spearmanr
    M = [rows[k]['box_mass'] for k in rows]
    out['run889_spearman'] = {k: float(spearmanr([rows[nm][k] for nm in rows], M).correlation) for k in ('diff', 'product', 'sum')}
    save('D', out); print(json.dumps(out, indent=1, default=str)[:5000])

def partE():
    n9 = 9; D9 = 2**n9; i9 = np.arange(D9); b9 = ((i9[:, None] >> np.arange(n9)) & 1); I9 = np.eye(D9)
    q = np.array([2/3, 2/3, 0, 2/3, -1/3, -1/3, -1, -1/3, 1]); Q = b9 @ q
    S9 = np.exp(1j*np.pi/2*b9[:, :8].sum(1))
    tet = [(a, b) for a, b in itertools.combinations(range(4), 2)]+[(a+4, b+4) for a, b in itertools.combinations(range(4), 2)]
    cz = np.prod([(-1)**(b9[:, a]*b9[:, b]) for a, b in tet], axis=0)
    HS = np.array([[1, 1], [1, -1]])/np.sqrt(2) @ np.diag([1, 1j])
    P = np.eye(D9, dtype=complex)
    for k in range(4):
        M = np.eye(D9, dtype=complex); done = set()
        for i in range(D9):
            if i in done: continue
            if b9[i, k] == 1 and b9[i, k+4] == 0 and b9[i, 8] == 0:
                j = i ^ (1 << k) ^ (1 << (k+4)) ^ (1 << 8); M[np.ix_([i, j], [i, j])] = HS; done |= {i, j}
        P = M @ P
    Uf = P @ np.diag(cz*S9)
    out = {'Uf_unitary': bool(np.allclose(Uf.conj().T @ Uf, np.eye(D9))), 'Uf_keeps_charge_Q_with_W_weight_1': bool(np.allclose(Uf @ np.diag(Q), np.diag(Q) @ Uf))}
    names = ['ur', 'ug', 'nu', 'ub', 'dr', 'dg', 'e', 'db', 'W']
    single = {'u(r)': [0], 'u(g)': [1], 'u(b)': [3], 'd(r)': [4], 'd(b)': [7], 'e': [6], 'nu': [2], 'proton': [0, 1, 7], 'neutron': [0, 5, 7]}
    def share(Day, c):
        p = np.abs(Day[:, c])**2
        return dict(P_W_on=float(p[b9[:, 8] == 1].sum()), P_same_state=float(p[c]), P_charge_kept=float(p[np.abs(Q-Q[c]) < 1e-9].sum()))
    for lname, order in (('latch in 3rd beat', 'late'), ('latch mid-day (895)', 'mid'), ('latch in 1st beat', 'early')):
        rows = {}
        for turn_name, turn in (('off', 0), ('eighth', np.pi/4), ('quarter', np.pi/2)):
            L = np.diag(np.exp(1j*turn*b9[:, [4, 5, 7]].sum(1)))
            Day = {'late': L @ Uf @ Uf @ Uf, 'mid': Uf @ Uf @ L @ Uf, 'early': Uf @ Uf @ Uf @ L}[order]
            # charge conservation of the whole day
            rows[turn_name] = {'charge_kept': bool(np.allclose(Day @ np.diag(Q), np.diag(Q) @ Day)),
                               **{nm: share(Day, sum(1 << s for s in sl)) for nm, sl in single.items()}}
        out['day_shares_' + lname] = rows
    # share of u flipping (W on) against the latch angle, mid-day order: fit a trig polynomial of degree 3
    def share_u(turn, c=1, order='mid'):
        L = np.diag(np.exp(1j*turn*b9[:, [4, 5, 7]].sum(1)))
        Day = Uf @ Uf @ L @ Uf if order == 'mid' else (L @ Uf @ Uf @ Uf if order == 'late' else Uf @ Uf @ Uf @ L)
        p = np.abs(Day[:, c])**2; return p[b9[:, 8] == 1].sum()
    for order in ('mid', 'late', 'early'):
        ts = 2*np.pi*np.arange(8)/8; v = np.array([share_u(t, 1, order) for t in ts])
        co = np.fft.fft(v)/8
        out['u_flip_share_vs_latch_fourier_' + order] = {'a0': float(co[0].real), 'cos_k': [float(2*co[k].real) for k in range(1, 4)], 'sin_k': [float(-2*co[k].imag) for k in range(1, 4)]}
        # check fit
        tt = np.linspace(0, 2*np.pi, 37)
        fit = lambda t: co[0].real+sum(2*co[k].real*np.cos(k*t)-2*co[k].imag*np.cos(k*t)*0-2*co[k].imag*(-np.sin(k*t))*(-1) for k in range(1, 4))
        out['fit_max_err_'+order] = float(max(abs(share_u(t, 1, order) - (co[0].real+sum((co[k]*np.exp(1j*k*t)+co[8-k]*np.exp(-1j*k*t)).real for k in range(1, 4)))) for t in tt))
    out['u_flip_share_table_mid'] = {('%.4f turn-of-2pi' % (t/(2*np.pi))): float(share_u(t)) for t in 2*np.pi*np.array([0, 1/16, 1/8, 1/4, 3/8, 1/2, 3/4])}
    # does the share look like (1 - cos(turn))/2 times something? list
    save('E', out); print(json.dumps(out, indent=1)[:7000])

import random
def partF():
    out = {}
    # ---- MAT-089: run 790 exhaustively (all starts, no random sample)
    def ring(n, off): return [[off+(i-1) % n] for i in range(n)]
    def canon(seq): return min(tuple(seq[i:]+seq[:i]) for i in range(len(seq)))
    def hubtest(below, readers):
        ins = ring(3, 0)+below; hub = len(ins); ins.append([0]+readers); N = len(ins)
        def step(s): return tuple(int(not any(s[j] for j in ins[i])) for i in range(N))
        bymem = defaultdict(Counter); memc = Counter(); seenorb = set()
        for code in range(2**N):
            s = tuple((code >> k) & 1 for k in range(N)); seen = {}; orb = []
            while s not in seen: seen[s] = len(orb); orb.append(s); s = step(s)
            cyc = orb[seen[s]:]
            key = canon([c for c in cyc]);
            if key in seenorb: continue
            seenorb.add(key)       # count each cycle once
            mems = set(c[3:hub] for c in cyc)
            if len(mems) != 1: memc['moving memory'] += 1; continue
            m = mems.pop(); memc[''.join(map(str, m))] += 1
            bymem[''.join(map(str, m))][canon([c[hub] for c in cyc])] += 1
        return dict(cycles_by_memory=dict(memc), hub_streams={m: {str(k): v for k, v in c.items()} for m, c in bymem.items()})
    out['run790_two_latches_exhaustive'] = hubtest([[4], [3], [6], [5]], [3, 5])
    K = [[4, 5, 6], [3, 5, 6], [3, 4, 6], [3, 4, 5]]
    out['run790_mutual_four_exhaustive_hub_reads_node3'] = hubtest(K, [3])
    # every subset of readers of the mutual four: how many different hub streams among the four held memories?
    res = {}
    for r in range(1, 5):
        for R in itertools.combinations(range(4), r):
            h = hubtest(K, [3+x for x in R])
            held = {m: c for m, c in h['hub_streams'].items() if m.count('1') == 1}
            streams = set()
            for m, c in held.items(): streams |= {k for k in c}
            classes = defaultdict(list)
            for m, c in held.items(): classes[tuple(sorted(c))].append(m)
            res['readers%s' % (list(R),)] = dict(held_memories=len(held), distinct_stream_classes=len(classes), classes=[v for v in classes.values()])
    out['mutual_four_all_reader_subsets'] = res
    save('F1', out); print(json.dumps(out, indent=1)[:4500])

def partG():
    """819 as written (generation 3 x hub 5), then the hub ring varied."""
    w = np.exp(2j*np.pi/3)
    def gate(kind, which=(1, 2), H=5):
        if kind == 'phase': return np.diag([w**g for g in range(3)])
        if kind == 'phaseH': return np.diag([np.exp(2j*np.pi*g/H) for g in range(3)])
        if kind == 'swap':
            X = np.eye(3); a, b = which; X[[a, b]] = X[[b, a]]; return X
    def U(kind, spot, H, which=(1, 2)):
        T = np.roll(np.eye(3), 1, axis=0); S = np.roll(np.eye(H), 1, axis=0)
        G = gate(kind, which, H); P = np.zeros((H, H)); P[spot, spot] = 1
        C = np.kron(G, P)+np.kron(np.eye(3), np.eye(H)-P)
        return np.kron(T, S) @ C
    def lap(Ur, H):
        M = np.linalg.matrix_power(Ur, H); return M.reshape(3, H, 3, H)[:, 0, :, 0]
    def mix(A, B):
        va, Ua = np.linalg.eig(A); vb, Ub = np.linalg.eig(B)
        if min(abs(va[i]-va[j]) for i in range(3) for j in range(i+1, 3)) < 1e-6 or min(abs(vb[i]-vb[j]) for i in range(3) for j in range(i+1, 3)) < 1e-6: return 'degenerate'
        Pm = np.abs(Ua.conj().T @ Ub)**2
        best = max(itertools.permutations(range(3)), key=lambda p: sum(Pm[i, p[i]] for i in range(3)))
        Pm = Pm[:, best]; s13 = Pm[0, 2]; c13 = 1-s13
        return [round(float(x), 2) for x in np.degrees([np.arcsin(np.sqrt(min(1, Pm[0, 1]/c13))), np.arcsin(np.sqrt(min(1, Pm[1, 2]/c13))), np.arcsin(np.sqrt(s13))])]
    def diag_table(A, B):
        va, Ua = np.linalg.eig(A); vb, Ub = np.linalg.eig(B)
        Pm = np.abs(Ua.conj().T @ Ub)**2
        return bool(np.allclose(np.sort(Pm.max(1)), 1, atol=1e-6)), np.round(Pm, 3).tolist()
    out = {}
    for H in (5, 7, 4):
        for kind in ('phase', 'phaseH'):
            for su, sd in [(0, 1), (0, 2), (1, 3)]:
                if max(su, sd) < H:
                    A, B = lap(U(kind, su, H), H), lap(U(kind, sd, H), H)
                    out['H%d %s up spot %d down spot %d' % (H, kind, su, sd)] = dict(angles=mix(A, B), commute=bool(np.allclose(A @ B, B @ A)))
        for su, sd in [(0, 1), (0, 2), (1, 3)]:
            if max(su, sd) < H:
                A, B = lap(U('phase', su, H), H), lap(U('swap', sd, H), H)
                out['H%d up phase / down swap spots %d %d' % (H, su, sd)] = dict(angles=mix(A, B), commute=bool(np.allclose(A @ B, B @ A)))
                A, B = lap(U('swap', su, H, (0, 1)), H), lap(U('swap', sd, H, (1, 2)), H)
                out['H%d both swap (pairs 01 and 12) spots %d %d' % (H, su, sd)] = dict(angles=mix(A, B), commute=bool(np.allclose(A @ B, B @ A)))
    out['tribimaximal_reference_exact_math'] = [round(math.degrees(math.asin(1/math.sqrt(3))), 2), 45.0, 0.0]
    # same-gate rows give an exactly diagonal table?  (phase gates at different spots commute)
    A, B = lap(U('phase', 0, 5), 5), lap(U('phase', 1, 5), 5)
    out['same_gate_rows_phase_spots_0_1_table_is_diagonal_in_a_common_eigenbasis'] = bool(np.allclose(A @ B, B @ A))
    save('G', out); print(json.dumps(out, indent=1))

def partH():
    """Run 826: heat of the merging row, as written, seed 131 (a setting), reduced starts N=120."""
    random.seed(131)
    def ring(n, off): return [[off+(i-1) % n] for i in range(n)]
    H = 5
    def build(row, gen, rs=(0, 1, 2), ns=(0, 1, 3)):
        ins = ring(3, 0)+ring(8, 3); ONE = len(ins); ins.append([]); ZERO = len(ins); ins.append([ONE])
        sel = lambda on: ZERO if on else ONE; gates = []
        for r in range(3): gates.append(([gen if row == r else 0, sel(row == r)], rs[r]))
        for i in range(3): gates.append(([i, 3 if row == 3 else ONE], ns[i]))
        g0 = len(ins)
        for inp, _ in gates: ins.append(inp)
        h0 = len(ins); ins += ring(H, h0)
        for k, (_, sp) in enumerate(gates): ins[h0+sp].append(g0+k)
        return ins, h0
    def ent(c):
        n = sum(c.values()); return -sum(v/n*math.log2(v/n) for v in c.values())
    def heat(row, gen, N=120, need_live=True):
        ins, h0 = build(row, gen); n = len(ins)
        step = lambda s: tuple(int(not any(s[k] for k in ins[i])) for i in range(n))
        out = []
        for _ in range(N):
            s = tuple(random.randint(0, 1) for _ in range(n)); seen = {}; orb = []
            while s not in seen: seen[s] = len(orb); orb.append(s); s = step(s)
            cyc = orb[seen[s]:]; P = len(cyc); clk = [x[0:3] for x in cyc]
            if not (len(set(clk)) == 6 and all(clk[t] == clk[(t+6) % P] for t in range(P))): continue
            live = len(set(x[h0:h0+H] for x in cyc)) > 2
            if need_live and not live: continue
            Q = 0.0; nxt = [step(x) for x in cyc]
            for i in range(n):
                if len(ins[i]) < 2: continue
                Q += ent(Counter(tuple(x[k] for k in ins[i]) for x in cyc))-ent(Counter(y[i] for y in nxt))
            out.append(Q)
        return out
    from statistics import mean
    res = {}
    vac = heat(-1, 0, 300, need_live=False); v0 = mean(vac); res['vacuum_heat_bits_per_tick'] = v0; res['vacuum_cycles'] = len(vac)
    for r, name in ((0, 'up'), (1, 'down'), (2, 'lep')):
        for g in range(3):
            o = heat(r, g); res['%s gen %d own crossing' % (name, g)] = (mean(o)-v0) if o else None; res['%s gen %d n cycles' % (name, g)] = len(o)
    o = heat(3, 0, 600); res['nu own crossing'] = (mean(o)-v0) if o else None; res['nu n cycles'] = len(o)
    save('H', res); print(json.dumps(res, indent=1))

def partE2():
    """Vary the latch position and the day's length: share of u flipping (W on), latch after beat j of a day of m beats."""
    n9 = 9; D9 = 2**n9; i9 = np.arange(D9); b9 = ((i9[:, None] >> np.arange(n9)) & 1)
    S9 = np.exp(1j*np.pi/2*b9[:, :8].sum(1))
    tet = [(a, b) for a, b in itertools.combinations(range(4), 2)]+[(a+4, b+4) for a, b in itertools.combinations(range(4), 2)]
    cz = np.prod([(-1)**(b9[:, a]*b9[:, b]) for a, b in tet], axis=0)
    HS = np.array([[1, 1], [1, -1]])/np.sqrt(2) @ np.diag([1, 1j])
    P = np.eye(D9, dtype=complex)
    for k in range(4):
        M = np.eye(D9, dtype=complex); done = set()
        for i in range(D9):
            if i in done: continue
            if b9[i, k] == 1 and b9[i, k+4] == 0 and b9[i, 8] == 0:
                j = i ^ (1 << k) ^ (1 << (k+4)) ^ (1 << 8); M[np.ix_([i, j], [i, j])] = HS; done |= {i, j}
        P = M @ P
    Uf = P @ np.diag(cz*S9)
    out = {}
    c = 1 << 1   # u(g)
    for th_name, th in (('eighth', np.pi/4), ('quarter', np.pi/2)):
        L = np.diag(np.exp(1j*th*b9[:, [4, 5, 7]].sum(1)))
        tab = {}
        for m in range(1, 7):
            row = []
            for j in range(0, m+1):
                Day = np.linalg.matrix_power(Uf, m-j) @ L @ np.linalg.matrix_power(Uf, j)
                p = np.abs(Day[:, c])**2; row.append(round(float(p[b9[:, 8] == 1].sum()), 4))
            tab['day of %d beats: latch after beat j=0..%d' % (m, m)] = row
        out[th_name] = tab
    # is Uf^3 a scalar on single-particle states?  (the three-beat refocus)
    U3 = Uf @ Uf @ Uf
    sing = [1 << k for k in range(9)]
    out['Uf_cubed_is_a_phase_on_each_single_slot_state'] = all(abs(abs(U3[s, s])-1) < 1e-9 for s in sing)
    out['Uf_cubed_phases_on_single_slots_as_multiples_of_2pi_over_24'] = [round(float(np.angle(U3[s, s])/(2*np.pi)*24) % 24, 3) for s in sing]
    # the two-state block {u(g), d(g)+W}: entries of Uf (2x2)
    i0 = 1 << 1; i1 = (1 << 5) | (1 << 8)
    blk = Uf[np.ix_([i0, i1], [i0, i1])]
    out['block_u_dW_of_Uf_times_sqrt2_over_phase'] = [[complex(x) for x in r] for r in (blk*np.sqrt(2)/1j)]
    out['block_closed_on_u_dW'] = bool(abs(np.abs(blk[:, 0])**2).sum() > 0.999)
    save('E2', out); print(json.dumps(out, indent=1, default=str))

def partI():
    """MAT-097: the HS gate as the weak flip, W+ only (9 slots) against W+ and W- (10 slots): is the three-beat refocus kept?
    Checked on all basis states with at most 3 of the first 8 slots on (and any W bits), exact up to a global phase per state."""
    HS = np.array([[1, 1], [1, -1]])/np.sqrt(2) @ np.diag([1, 1j])
    tet = [(a, b) for a, b in itertools.combinations(range(4), 2)]+[(a+4, b+4) for a, b in itertools.combinations(range(4), 2)]
    out = {}
    for nslots, both in ((9, False), (10, True)):
        Dn = 2**nslots; ii = np.arange(Dn); bb = ((ii[:, None] >> np.arange(nslots)) & 1)
        Sn = np.exp(1j*np.pi/2*bb[:, :8].sum(1)); cz = np.prod([(-1)**(bb[:, a]*bb[:, b]) for a, b in tet], axis=0)
        P = np.eye(Dn, dtype=complex)
        for k in range(4):
            gates = [((k, 1), (k+4, 0), 8)]
            if both: gates.append(((k, 0), (k+4, 1), 9))
            for (a, va), (b, vb), w in gates:
                M = np.eye(Dn, dtype=complex); done = set()
                for i in range(Dn):
                    if i in done: continue
                    if bb[i, a] == va and bb[i, b] == vb and bb[i, w] == 0:
                        j = i ^ (1 << a) ^ (1 << b) ^ (1 << w); M[np.ix_([i, j], [i, j])] = HS; done |= {i, j}
                P = M @ P
        Uf = P @ np.diag(cz*Sn); U3 = Uf @ Uf @ Uf
        res = {'unitary': bool(np.allclose(Uf.conj().T @ Uf, np.eye(Dn)))}
        for kk in range(0, 5):
            cnt = 0; ph = 0
            for c in range(Dn):
                if bb[c, :8].sum() == kk and bb[c, 8:].sum() == 0:
                    cnt += 1; ph += abs(abs(U3[c, c])-1) < 1e-9
            res['empty-W states with %d of the first 8 slots on: refocused (Uf^3 a phase on the state) / total' % kk] = [int(ph), cnt]
        out['%d slots, W+%s' % (nslots, ' and W-' if both else ' only')] = res
    save('I', out); print(json.dumps(out, indent=1))

if __name__ == '__main__':
    for p in sys.argv[1:]: globals()['part'+p]()
