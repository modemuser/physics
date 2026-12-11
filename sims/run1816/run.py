"""Run 1816: the tick's seat statements (runs 1810, 1815) over all 256 orders of the nine reflections (exact).
Head of sims/run1815/run.py exec'd (which execs the head of sims/run1804/run.py): E12 form, s_1..s_12, seats, rho, the 35 cuts."""
import sys, itertools, json, io, contextlib, collections, time
import numpy as np
src15 = open('<local-path>').read().split("# ---------- 1. the tick's orbit")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src15)
out.clear(); RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
t0 = time.time()
I12 = np.eye(12, dtype=np.int64)

# ------------------------------------------------------------ 1. the 256 orientations
EDG = [(4, 3), (3, 1), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]   # (hub side, far side); bit 1 = hub side applied first
ENAME = "ABCDEFGH"
def order_of(bits):
    before = {k: set() for k in range(1, 10)}
    for (a, b), s in zip(EDG, bits):
        if s: before[b].add(a)
        else: before[a].add(b)
    order = []; left = set(range(1, 10))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order)); order.append(nxt[0]); left.remove(nxt[0])
    return order
def orient_of(order):
    pos = {k: i for i, k in enumerate(order)}
    return tuple(1 if pos[a] < pos[b] else 0 for a, b in EDG)
def tick(order):   # order = application order (first listed applied first)
    return prod(list(reversed(order)))
BITS = list(itertools.product((1, 0), repeat=8))
TICK = {bt: tick(order_of(bt)) for bt in BITS}
assert (TICK[(1,)*8] == Mc).all()
assert all(orient_of(order_of(bt)) == bt for bt in BITS)
say("1. the diagram (project numbering): edges 1-3, 3-4, 4-2, 4-5, 5-6, 6-7, 7-8, 8-9; edge letters A=(4,3) B=(3,1) C=(4,2) D=(4,5) E=(5,6) F=(6,7) G=(7,8) H=(8,9); bit 1 = hub-side node applied first")
say("   project's c: application order 4,2,3,5,1,6,7,8,9 -> orientation", orient_of([4, 2, 3, 5, 1, 6, 7, 8, 9]), "(all outward = bits all 1)")
distinct = len({TICK[bt].tobytes() for bt in BITS})
say("   distinct 12x12 matrices among the 256 orientations:", distinct)
# brute force over all 9! orders: same orientation -> same matrix
canon = {bt: TICK[bt].tobytes() for bt in BITS}
bad = 0; nperm = 0; cover = set()
pos = [0]*10
def dfs(order, M, used):
    global bad, nperm
    if len(order) == 9:
        nperm += 1
        p = {k: i for i, k in enumerate(order)}
        bt = tuple(1 if p[a] < p[b] else 0 for a, b in EDG)
        cover.add(bt)
        if M.tobytes() != canon[bt]: bad += 1
        return
    for k in range(1, 10):
        if k not in used:
            used.add(k); order.append(k); dfs(order, Sm[k] @ M, used); order.pop(); used.discard(k)
dfs([], I12, set())
say(f"   brute force over all {nperm} = 9! orders: orientations met {len(cover)}; orders whose matrix differs from their orientation's representative: {bad}")
RES["brute"] = dict(perms=nperm, orientations=len(cover), bad=bad, distinct=distinct)
named = {"project c (out from hub)": [4, 2, 3, 5, 1, 6, 7, 8, 9],
         "reverse of project (c^-1)": [9, 8, 7, 6, 1, 5, 3, 2, 4],
         "batch7 reverse [8,7,..,0] -> nodes 9,8,..,1": [9, 8, 7, 6, 5, 4, 3, 2, 1],
         "batch7 'bipartite' [8,0,3,5,7,1,2,4,6] -> nodes 9,1,4,6,8,2,3,5,7": [9, 1, 4, 6, 8, 2, 3, 5, 7],
         "even class first (1,4,6,8 then 2,3,5,7,9)": [1, 4, 6, 8, 2, 3, 5, 7, 9],
         "odd class first (2,3,5,7,9 then 1,4,6,8)": [2, 3, 5, 7, 9, 1, 4, 6, 8]}
NAMEDBITS = {}
for nm, od in named.items():
    bt = orient_of(od); NAMEDBITS[nm] = bt
    say(f"   {nm}: bits (A..H) {''.join(map(str, bt))}; matrix equals its orientation's: {(tick(od) == TICK[bt]).all()}")
say("   hub 4 neighbours 3,2,5; bipartite classes of the tree: {1,4,6,8} / {2,3,5,7,9}")
RES["named"] = {k: ''.join(map(str, v)) for k, v in NAMEDBITS.items()}

# ------------------------------------------------------------ conjugacy by source -> sink flips
def flip(bt, node):
    bl = list(bt)
    for i, (a, b) in enumerate(EDG):
        if node in (a, b): bl[i] = 1 - bl[i]
    return tuple(bl)
def sources(bt):
    od = order_of(bt); res = []
    for k in range(1, 10):
        if all((bt[i] == 1 if a == k else bt[i] == 0) for i, (a, b) in enumerate(EDG) if k in (a, b)) and True:
            # k is a source iff for every incident edge k is applied first
            pass
    pos_ = {k: i for i, k in enumerate(od)}
    for k in range(1, 10):
        inc = [(a, b) for (a, b) in EDG if k in (a, b)]
        if all(pos_[k] < pos_[b if a == k else a] for a, b in inc): res.append(k)
    return res
root_bt = (1,)*8
conj = {root_bt: (I12, [])}; fr_ = [root_bt]
while fr_:
    nf = []
    for bt in fr_:
        for k in sources(bt):
            nb = flip(bt, k)
            if nb not in conj:
                # c_new = s_k c_old s_k  (k first in c_old; last in c_new)
                U, wd = conj[bt]
                conj[nb] = (Sm[k] @ U, [k] + wd); nf.append(nb)
    fr_ = nf
Uinv = lambda U: np.rint(np.linalg.inv(U)).astype(np.int64)
ok_conj = all((conj[bt][0] @ Mc @ Uinv(conj[bt][0]) == TICK[bt]).all() for bt in BITS)
say(f"   all 256 reached from the project's order by source->sink flips (conjugation by one reflection each): {len(conj)}; explicit conjugator U with U c U^-1 = c' checked on all: {ok_conj}; conjugator word lengths: {sorted(collections.Counter(len(conj[bt][1]) for bt in BITS).items())}")
RES["conj"] = dict(reached=len(conj), ok=bool(ok_conj))
# one explicit flip, written out
bt1 = flip(root_bt, 4); say("   example: flipping the source 4 of c (4 first) to last: s_4 c s_4 has orientation", ''.join(map(str, bt1)), "and equals the tick of order 2,3,5,1,6,7,8,9,4:", (Sm[4] @ Mc @ Sm[4] == tick([2, 3, 5, 1, 6, 7, 8, 9, 4])).all())

# ------------------------------------------------------------ tools for the analysis
E2 = np.array([[int(2*v) for v in rowE[a]] for a in range(7)], dtype=np.int64)       # 2 E_a
rho2 = np.array([int(2*v) for v in rho], dtype=np.int64)
tau2 = np.array([[int(2*v) for v in tau[j]] for j in range(4)], dtype=np.int64)
assert all(2*v == int(2*v) for r in list(rowE) + [rho] + tau for v in r)
E2dict = {tuple(E2[a]): a for a in range(7)}
# the 5040 permutations of the row: matrices from nodes 7..12
PM = [I12]; seenP = {I12.tobytes()}; fr_ = [I12]
while fr_:
    nf = []
    for p in fr_:
        for k in range(7, 13):
            q = Sm[k] @ p; kq = q.tobytes()
            if kq not in seenP: seenP.add(kq); nf.append(q); PM.append(q)
    fr_ = nf
PMa = np.array(PM)
PMf = PMa.astype(np.float64)
SIG = []
for P in PMa:
    img = P @ E2.T       # columns = 2 * P E_a
    SIG.append(tuple(E2dict[tuple(img[:, a])] for a in range(7)))
assert len(set(SIG)) == 5040
SIGa = np.array(SIG)
say(f"\n   row permutations: {len(PM)} matrices, {len(set(SIG))} distinct seat permutations")
fixes123 = np.all(SIGa[:, :3] == np.arange(3), axis=1)          # S4 on seats 4..7 (0-based 3..6)
fixes1234 = np.all(SIGa[:, :4] == np.arange(4), axis=1)         # S3 on seats 5,6,7
F12 = Sm[7] @ Sm[8]; F8 = F12[:8, :8]
Wf = lambda W: np.linalg.matrix_power(W, 1)
copy_roots = [(tuple(int(v) for v in r[:8])) for r in R8I]
def copymap_class(Mx):
    res = {}
    for t8_ in copy_roots:
        cp = copy_of(t8_)
        if cp is None: continue
        im = tuple(int(v) for v in (Mx @ np.array(t8_, dtype=np.int64)))
        res.setdefault(cp, collections.Counter())[copy_of(im)] += 1
    ok = all(len(c_) == 1 and list(c_.values())[0] == 16 and list(c_.keys())[0] is not None for c_ in res.values())
    if ok: return tuple(list(res[cp].keys())[0] for cp in sorted(res))
    return None
t8d = np.array([[int(2*v) for v in tau[j][:8]] for j in range(4)], dtype=np.int64)
def charpoly(M):
    n_ = M.shape[0]; A = M.astype(object); I_ = np.eye(n_, dtype=object); Mk_ = I_.copy(); coeffs = [1]
    for k in range(1, n_ + 1):
        AM = A @ Mk_; c_ = -sum(AM[i, i] for i in range(n_)) // k
        coeffs.append(int(c_)); Mk_ = AM + c_ * I_
    return tuple(coeffs)
def lbl(z8):
    return lab(tuple(int(v) for v in z8))
tau_minus = [tau2[a] - tau2[3] for a in range(3)]

def period(seq):
    L = len(seq)
    for p in range(1, L):
        if all(seq[k] == seq[k+p] for k in range(L - p)): return p
    return None

def analyze(bt, M):
    r = {}
    Mk = [I12]
    for k in range(1, 61): Mk.append(M @ Mk[-1])
    img = [M @ x for x in n_int]; X = [img[j] - n_int[j] for j in range(4)]
    r['n1fix'] = bool((X[0] == 0).all()); r['rigid'] = bool((X[1] == X[2]).all() and (X[2] == X[3]).all())
    z, h = e8part(X[1]); zl = [int(v) for v in z]
    nz2 = ipI(emb(z), emb(z))
    r['z'] = zl; r['z_norm'] = nz2; r['z_delta'] = h
    r['z_form_ok'] = bool(nz2 == 2 and h == -1)          # X = z + n_1 with z a root
    r['z_label'] = lbl(z)
    r['z_pair_tau'] = [str(ip(emb(z), tau[a])) for a in range(4)]
    X2 = 2*X[1]
    r['X_is_tau_a_minus_tau4_plus_n1'] = [a+1 for a in range(3) if (X2 == tau_minus[a] + 2*n_int[0]).all()]
    r['X_key'] = (tuple(zl), h)
    # day
    M30 = Mk[30]
    X30 = M30 @ n_int[1] - n_int[1]; z30, h30 = e8part(X30); bvec = emb(z30)
    T30 = np.array([tr(-bvec, I12[:, i]) for i in range(12)]).T
    r['day_translation'] = bool((T30 == M30).all()); r['b_norm'] = ipI(bvec, bvec); r['b_delta'] = h30
    r['b_E8'] = [int(v) for v in z30]
    r['read_E'] = tuple(Fr(ipI(bvec, E2[a]), 2) for a in range(7))
    r['read_tau'] = tuple(Fr(ipI(bvec, tau2[j]), 2) for j in range(4))
    r['read_rho'] = Fr(ipI(bvec, rho2), 2)
    r['links_eq'] = len(set(r['read_E'][3:])) == 1
    r['read_sorted'] = tuple(sorted(r['read_E'][:4]))
    # c^30 E_a = E_a + r_a n_1 for a <= 4 ?
    r['c30_seats_shift'] = all((Mk[30] @ E2[a] == E2[a] + ipI(bvec, E2[a])*n_int[0]).all() for a in range(4))
    # cuts
    seq = []
    for k in range(1, 31):
        ls = frozenset(tuple((Mk[k] @ x).tolist()) for x in n_int)
        hit = None
        for S in subsets:
            if linkset[S] == ls:
                im = frozenset(map(tuple, (R8I @ Mk[k].T).tolist()))
                if im == E8S[S]: hit = S
        seq.append(hit)
    r['cuts'] = tuple((k+1, S) for k, S in enumerate(seq) if S)
    r['cut_first3'] = tuple(seq[:3])
    # c^15 on E_1..E_4
    d15 = []
    for a in range(4):
        v2 = Mk[15] @ E2[a]; desc = None
        for b_ in range(7):
            for sg in (1, -1):
                df = v2 - sg*E2[b_]
                if df[8] % 2 == 0 and (df == 2*(df[8]//2)*delta0).all():
                    desc = (b_+1, sg, int(df[8]//2))
        d15.append(desc)
    r['c15'] = tuple(d15)
    # stabiliser / centraliser
    stab = np.all((PMf @ bvec.astype(np.float64)) == bvec.astype(np.float64), axis=1)
    Mf = M.astype(np.float64)
    cen = np.all((PMf @ Mf) == (Mf @ PMf), axis=(1, 2))
    def orbits(mask):
        parent = list(range(7))
        def f(x):
            while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
            return x
        for s_ in SIGa[mask]:
            for a in range(7): parent[f(a)] = f(int(s_[a]))
        cl = collections.defaultdict(list)
        for a in range(7): cl[f(a)].append(a+1)
        return tuple(sorted(tuple(v) for v in cl.values()))
    r['stab_n'] = int(stab.sum()); r['cen_n'] = int(cen.sum())
    r['stab_is_S4links'] = bool(stab.sum() == 24 and (stab == fixes123).all())
    r['cen_is_S3_fix_link1'] = bool(cen.sum() == 6 and (cen == fixes1234).all())
    r['stab_orbits'] = orbits(stab); r['cen_orbits'] = orbits(cen)
    # seats decomposition
    nz48 = np.zeros((7, 61), dtype=np.int64); XY = {}
    for k in range(61):
        V = Mk[k] @ E2.T            # 12 x 7  (2 c^k E_a)
        G = V.T @ Cn @ E2.T         # 4<c^k E_a, E_b>
        Y = V.T @ Cn @ rho2         # 4<c^k E_a, rho>
        for a in range(7):
            nz48[a, k] = 48 - 3*int((G[a]**2).sum()) + int(Y[a])**2
            XY[(a, k)] = (tuple(int(v) for v in G[a]), int(Y[a]))
    inL = {a+1: [k for k in range(1, 31) if nz48[a, k] == 0] for a in range(7)}
    r['inL'] = {a: v for a, v in inL.items() if a <= 4}
    gen_all = [k for k in range(1, 31) if all(nz48[a, k] == 0 for a in range(3))]
    r['gen_all_inL'] = gen_all
    r['first_gen_all_inL'] = gen_all[0] if gen_all else None
    r['first_each_gen'] = tuple((inL[a][0] if inL[a] else None) for a in (1, 2, 3, 4))
    r['seven_in_L'] = [k for k in range(1, 31) if all(nz48[a, k] == 0 for a in range(7))]
    r['per_nz'] = tuple(period(list(nz48[a])) for a in range(7))
    r['per_full'] = tuple(period([XY[(a, k)] for k in range(61)]) for a in range(4))
    r['bad_period'] = any(p in (1, 2, 3, 5, 6, 10) for p in r['per_nz'] + r['per_full'] if p)
    # spectrum
    cols = []
    for i in range(8):
        zz, hh = e8part(M @ I12[:, i]); cols.append(zz)
    W = np.array(cols, dtype=np.int64).T
    Wp = [np.eye(8, dtype=np.int64)]
    for k in range(1, 31): Wp.append(W @ Wp[-1])
    r['w_order'] = next(k for k in range(1, 61) if (np.linalg.matrix_power(W, k) == np.eye(8, dtype=np.int64)).all())
    W10 = Wp[10]
    r['w10_order'] = next(k for k in (1, 2, 3, 5, 6, 10, 15, 30) if (np.linalg.matrix_power(W10, k) == np.eye(8, dtype=np.int64)).all())
    r['w10_is_F'] = bool((W10 == F8).all()); r['w10_is_Finv'] = bool((W10 == np.linalg.matrix_power(F8, 2)).all())
    r['w10_cmap'] = copymap_class(W10); r['F_cmap'] = copymap_class(F8)
    r['w10_charpoly_is_F'] = bool(charpoly(W10) == charpoly(F8))
    r['w_perm_tau123'] = [k for k in range(1, 31) if all(any((Wp[k] @ t8d[j] == sg*t8d[i]).all() for i in range(3) for sg in (1, -1)) for j in range(3))]
    r['w_perm_tau1234'] = [k for k in range(1, 31) if all(any((Wp[k] @ t8d[j] == sg*t8d[i]).all() for i in range(4) for sg in (1, -1)) for j in range(4))]
    r['F_commutes_c'] = bool((F12 @ M == M @ F12).all())
    r['F_commutes_c10'] = bool((F12 @ Mk[10] == Mk[10] @ F12).all())
    r['charpoly_c'] = charpoly(M)
    return r, dict(nz48=nz48)

say("\n2. analysing the 256 ticks (this takes a while)")
R = {}
for i, bt in enumerate(BITS):
    R[bt], _ = analyze(bt, TICK[bt])
    if i % 32 == 0: say(f"   {i} done, {round(time.time()-t0)} s")
say(f"   done, {round(time.time()-t0)} s")

def cnt(f): return collections.Counter(f(R[bt]) for bt in BITS)
def pbits(bt): return ''.join(map(str, bt))

# ------------------------------------------------------------ 2a
say("\n2a. links and the shift X'")
say("   n_1 fixed in all 256:", all(R[bt]['n1fix'] for bt in BITS), "; links 2,3,4 move by one common vector in all 256:", all(R[bt]['rigid'] for bt in BITS), "; X' = z + n_1 with z an E8 root (|z|^2 = 2, delta coefficient -1) in all 256:", all(R[bt]['z_form_ok'] for bt in BITS))
cX = collections.Counter(R[bt]['X_key'] for bt in BITS)
say("   distinct X' (z in E8 coordinates):", len(cX))
xs_detail = {}
for bt in BITS: xs_detail.setdefault(R[bt]['X_key'], []).append(bt)
for key, lst in sorted(xs_detail.items(), key=lambda kv: -len(kv[1])):
    r0 = R[lst[0]]
    say(f"     z={list(key[0])} x{len(lst)}: label {r0['z_label']}, <z,tau_1..4> = {r0['z_pair_tau']}, of the form tau_a - tau_4 + n_1 for a = {r0['X_is_tau_a_minus_tau4_plus_n1']}")
say("   ticks whose X' = tau_a - tau_4 + n_1 for a in {1,2,3}:", sum(1 for bt in BITS if R[bt]['X_is_tau_a_minus_tau4_plus_n1']), "of 256, by a:", dict(collections.Counter(tuple(R[bt]['X_is_tau_a_minus_tau4_plus_n1']) for bt in BITS)))
say("   distinct pairing vectors <z,tau_1..3>:", dict(collections.Counter(tuple(R[bt]['z_pair_tau'][:3]) for bt in BITS)))
RES["X"] = {str(k[0]): len(v) for k, v in xs_detail.items()}

# ------------------------------------------------------------ 2b
say("\n2b. the day vector b' and its readings")
say("   c'^30 is a translation, <b',b'> = 30, delta coefficient -15 for all 256:", all(R[bt]['day_translation'] and R[bt]['b_norm'] == 30 and R[bt]['b_delta'] == -15 for bt in BITS))
say("   readings equal on the four link seats E_4..E_7 in all 256:", all(R[bt]['links_eq'] for bt in BITS))
say("   c'^30 E_a = E_a + r_a n_1 for a <= 4 (r = readings) in all 256:", all(R[bt]['c30_seats_shift'] for bt in BITS))
cRE = collections.Counter(R[bt]['read_E'] for bt in BITS)
say("   distinct readings on the seven seats (E_1..E_7), multiplicity:")
for k_, v_ in sorted(cRE.items(), key=lambda kv: -kv[1]): say("     ", k_, "x", v_)
say("   readings a permutation of (1,0,-1,-2) on tau_1..4:", sum(1 for bt in BITS if sorted(R[bt]['read_tau']) == [-2, -1, 0, 1]), "; up to sign:", sum(1 for bt in BITS if sorted(abs(v) for v in R[bt]['read_tau']) == [0, 1, 1, 2]) , "; multiset of generation readings {tau1,tau2,tau3} sorted:", dict(collections.Counter(tuple(sorted(R[bt]['read_E'][:3])) for bt in BITS)))
say("   reading of tau_4 (the shared link seat value):", dict(collections.Counter(R[bt]['read_tau'][3] for bt in BITS)), "; <b',rho>:", dict(collections.Counter(R[bt]['read_rho'] for bt in BITS)))
RES["readings"] = {str(k): v for k, v in cRE.items()}

# ------------------------------------------------------------ 2c
say("\n2c. the cuts of the 35 met by c'^k(our cut), k = 1..30")
cC = collections.Counter(R[bt]['cuts'] for bt in BITS)
say("   distinct sequences (k, cut):", len(cC))
for k_, v_ in sorted(cC.items(), key=lambda kv: -kv[1]): say("     ", k_, "x", v_)
cF3 = collections.Counter(R[bt]['cut_first3'] for bt in BITS)
say("   first three ticks (cut or None):", dict(cF3))
say("   number of ticks k in 1..30 in the 35, by tick:", dict(collections.Counter(len(R[bt]['cuts']) for bt in BITS)))
seat_seq = lambda r: tuple((tuple(set(S) - {5, 6, 7}) if S else None) for k_, S in [(k, dict(r['cuts']).get(k)) for k in (1, 2, 3)])
say("   the stack's seat (the member of {1..4} replaced) in ticks 1,2,3, over the 256:", dict(collections.Counter(seat_seq(R[bt]) for bt in BITS)))
RES["cuts"] = {str(k): v for k, v in cC.items()}

# ------------------------------------------------------------ 2d
say("\n2d. c'^15 on E_1..E_4: (seat b, sign, delta-shifts m) of E_a -> sign E_b + m delta, or None")
cD = collections.Counter(R[bt]['c15'] for bt in BITS)
for k_, v_ in sorted(cD.items(), key=lambda kv: -kv[1]): say("     ", k_, "x", v_)
def c15_kind(r):
    d = r['c15']
    if any(x is None for x in d): return "not all four seats go to seats"
    gens = d[:3]; fixed = [a+1 for a in range(3) if gens[a][0] == a+1]
    return f"gens: {[(g[0], g[1]) for g in gens]}, fixed {fixed}; E_4 -> {d[3][1]:+d}E_{d[3][0]} + {d[3][2]} delta"
say("   kinds:", dict(collections.Counter(c15_kind(R[bt]) for bt in BITS)))
fix0 = 0; fixa = collections.Counter()
for bt in BITS:
    r = R[bt]; d = r['c15']
    if any(x is None for x in d[:3]): continue
    fx = [a for a in range(3) if d[a][0] == a+1]
    zero = [a for a in range(3) if r['read_E'][a] == 0]
    fixa[(tuple(fx), tuple(zero))] += 1
say("   (fixed generation(s) (0-based), generation(s) with reading 0 (0-based)) over ticks where the three generations go to seats:", dict(fixa))

# ------------------------------------------------------------ 2e
say("\n2e. stabiliser of b' and centraliser of c' among the row's 5040")
say("   stabiliser order:", dict(collections.Counter(R[bt]['stab_n'] for bt in BITS)), "; equals the S4 of the link seats:", sum(1 for bt in BITS if R[bt]['stab_is_S4links']), "of 256; seat orbits:", dict(collections.Counter(R[bt]['stab_orbits'] for bt in BITS)))
say("   centraliser order:", dict(collections.Counter(R[bt]['cen_n'] for bt in BITS)), "; equals the S3 fixing link 1 (seats 5,6,7):", sum(1 for bt in BITS if R[bt]['cen_is_S3_fix_link1']), "of 256; seat orbits:", dict(collections.Counter(R[bt]['cen_orbits'] for bt in BITS)))

# ------------------------------------------------------------ 2f
say("\n2f. seats into span(row, rho); periods")
say("   least k with all of E_1..E_3 in span(row,rho):", dict(collections.Counter(R[bt]['first_gen_all_inL'] for bt in BITS)))
say("   set of k in 1..30 with E_1..E_3 all in L:", dict(collections.Counter(tuple(R[bt]['gen_all_inL']) for bt in BITS)))
say("   per-seat first k in L for E_1..E_4:", dict(collections.Counter(R[bt]['first_each_gen'] for bt in BITS)))
say("   k with all seven seats in L:", dict(collections.Counter(tuple(R[bt]['seven_in_L']) for bt in BITS)))
say("   periods of |z|^2(k) on seats 1..7:", dict(collections.Counter(R[bt]['per_nz'] for bt in BITS)))
say("   periods of the (x,y) data on seats 1..4:", dict(collections.Counter(R[bt]['per_full'] for bt in BITS)))
say("   any period in {1,2,3,5,6,10}:", sum(1 for bt in BITS if R[bt]['bad_period']), "of 256")

# ------------------------------------------------------------ 2g
say("\n2g. w' (the tick's projection to E8), w'^10 against F = s7 s8")
say("   order of w':", dict(collections.Counter(R[bt]['w_order'] for bt in BITS)), "; order of w'^10:", dict(collections.Counter(R[bt]['w10_order'] for bt in BITS)), "; char poly of w'^10 equals F's:", sum(1 for bt in BITS if R[bt]['w10_charpoly_is_F']))
say("   w'^10 = F:", sum(1 for bt in BITS if R[bt]['w10_is_F']), "; w'^10 = F^-1:", sum(1 for bt in BITS if R[bt]['w10_is_Finv']), "; w'^10 permutes the sixteen-plets (copy map):", dict(collections.Counter(R[bt]['w10_cmap'] for bt in BITS)), "; F's copy map:", R[(1,)*8]['F_cmap'])
say("   k in 1..30 with w'^k a signed permutation of tau_1..3:", dict(collections.Counter(tuple(R[bt]['w_perm_tau123']) for bt in BITS)))
say("   k in 1..30 with w'^k a signed permutation of tau_1..4:", dict(collections.Counter(tuple(R[bt]['w_perm_tau1234']) for bt in BITS)))
say("   F commutes with c':", sum(1 for bt in BITS if R[bt]['F_commutes_c']), "of 256; with c'^10:", sum(1 for bt in BITS if R[bt]['F_commutes_c10']))
say("   distinct char polys of c' on E12:", len(set(R[bt]['charpoly_c'] for bt in BITS)))

# ------------------------------------------------------------ 3. which bits decide
def decides(feature):
    keys = {bt: feature(R[bt]) for bt in BITS}
    good = []
    for m in range(0, 256):
        S = [i for i in range(8) if m >> i & 1]
        d = {}; ok = True
        for bt in BITS:
            kk = tuple(bt[i] for i in S)
            if kk in d and d[kk] != keys[bt]: ok = False; break
            d.setdefault(kk, keys[bt])
        if ok: good.append(frozenset(S))
    mins = [g for g in good if not any(h < g for h in good)]
    return sorted(("".join(ENAME[i] for i in sorted(g)) or "(none)") for g in mins)
feats = {
 "X' (z)": lambda r: r['X_key'],
 "X' of the form tau_a - tau_4 + n_1": lambda r: tuple(r['X_is_tau_a_minus_tau4_plus_n1']),
 "readings on the seven seats": lambda r: r['read_E'],
 "reading sorted": lambda r: r['read_sorted'],
 "first three cuts": lambda r: r['cut_first3'],
 "all cuts of the 35 in 30 ticks": lambda r: r['cuts'],
 "c'^15 on E_1..E_4": lambda r: r['c15'],
 "stabiliser orbits": lambda r: r['stab_orbits'],
 "centraliser (order, orbits)": lambda r: (r['cen_n'], r['cen_orbits']),
 "first k, E_1..E_3 in L": lambda r: tuple(r['gen_all_inL']),
 "periods on seats": lambda r: (r['per_nz'], r['per_full']),
 "w'^10 copy map": lambda r: r['w10_cmap'],
 "w'^k signed permutation of tau_1..3": lambda r: tuple(r['w_perm_tau123']),
 "w' order, charpoly of c' (invariants)": lambda r: (r['w_order'], r['charpoly_c']),
}
say("\n3. minimal sets of edge bits that decide each feature (edges A=(4,3) B=(3,1) C=(4,2) D=(4,5) E=(5,6) F=(6,7) G=(7,8) H=(8,9)); '(none)' = the feature is the same for all 256")
RES["decides"] = {}
for nm, f in feats.items():
    d = decides(f); RES["decides"][nm] = d
    say(f"   {nm}: {d}   [{len(set(f(R[bt]) for bt in BITS))} distinct values]")

# ------------------------------------------------------------ 4. what singles out the project's order
proj = (1,)*8; inw = (0,)*8
S1p = lambda r: r['X_is_tau_a_minus_tau4_plus_n1'] == [3]
S2p = lambda r: r['cuts'] == ((1, (3, 5, 6, 7)), (2, (2, 5, 6, 7)), (3, (1, 5, 6, 7)))
S3p = lambda r: r['c15'] is not None and all(d is not None for d in r['c15']) and [(d[0], d[1]) for d in r['c15']] == [(3, -1), (2, 1), (1, -1), (4, 1)] and r['c15'][3][2] == 1   # modulo delta-shifts on E_1..E_3
S3lit = lambda r: r['c15'] == ((3, -1, 0), (2, 1, 0), (1, -1, 0), (4, 1, 1))
S4p = lambda r: r['read_E'] == (1, 0, -1, -2, -2, -2, -2)
S5p = lambda r: r['stab_is_S4links'] and r['cen_is_S3_fix_link1']
S6p = lambda r: (not r['F_commutes_c']) and (not r['w10_is_F']) and r['w10_charpoly_is_F'] and r['w10_order'] == 3
S7p = lambda r: (not r['bad_period']) and r['per_nz'][:4] == (15, 15, 15, 15)
stat0 = None
stat = {"S1 X'=tau_3-tau_4+n_1": S1p, "S2 cuts 3,2,1 then none": S2p, "S3 c^15 as in project": S3p, "S4 readings (1,0,-1,-2,-2,-2,-2)": S4p, "S5 stab=S4(links) & cen=S3(fix link1)": S5p, "S6 F not commuting, w^10 not F, charpoly F": S6p, "S7 period 15 on seats 1..4 & none in 1,2,3,5,6,10": S7p}
say("\n4. the project's statements S1..S7 as literal tests, over the 256")
RES["S"] = {}
for nm, f in stat.items():
    holds = [bt for bt in BITS if f(R[bt])]
    say(f"   {nm}: holds for {len(holds)} of 256: {[pbits(b) for b in holds[:12]]}{'...' if len(holds) > 12 else ''}; project (11111111): {f(R[proj])}; all-inward (00000000): {f(R[inw])}")
    RES["S"][nm] = [pbits(b) for b in holds]
both = [bt for bt in BITS if S2p(R[bt]) and S4p(R[bt])]
say("   ticks with exactly the cut sequence 3,2,1 and readings (1,0,-1,-2):", len(both), [pbits(b) for b in both])
allS = [bt for bt in BITS if all(f(R[bt]) for f in stat.values())]
say("   ticks for which all of S1..S7 (literal) hold:", len(allS), [pbits(b) for b in allS])
for nm, bt in [("project c, all outward", proj), ("c^-1, all inward", inw)]:
    r = R[bt]
    say(f"   {nm}: X' z label {r['z_label']}, pairings {r['z_pair_tau']}; readings {r['read_E']}; cuts {r['cuts']}; c15 {r['c15']}; stab {r['stab_n']} orbits {r['stab_orbits']}; cen {r['cen_n']} orbits {r['cen_orbits']}; L-set gens {r['gen_all_inL']}; periods {r['per_nz']}; w10 order {r['w10_order']} is F {r['w10_is_F']} F^-1 {r['w10_is_Finv']} cmap {r['w10_cmap']}; w'^k perm tau1..3: {r['w_perm_tau123']}")
say("\n   named orders:")
for nm, bt in NAMEDBITS.items():
    r = R[bt]
    say(f"   {nm} [{pbits(bt)}]: z {r['X_key'][0]} {r['z_label']}; readings {r['read_E']}; cuts {r['cuts']}; c15 {r['c15']}; stab {r['stab_n']}; cen {r['cen_n']}; w10 is F/Finv {r['w10_is_F']}/{r['w10_is_Finv']}; first gen L {r['first_gen_all_inL']}")

# which tick gives, e.g., 1,2,3 order etc
say("\n   readings of the project's c versus c^-1: c^-1 has the day vector -b?  readings of c^-1:", R[inw]['read_E'])


# ---------------- extra reports
say("\n5. extra")
say("   literal S3 with no delta-shift on E_1..E_3 (as 1815 wrote it): holds for", sum(1 for bt in BITS if S3lit(R[bt])), "of 256 (the project's c has E_3 -> -E_1 + delta, E_1 -> -E_3)")
def trans_type(r):
    d = r['c15']
    if any(x is None for x in d): return None
    return tuple(a+1 for a in range(4) if d[a][0] != a+1)
say("   c'^15 on E_1..E_4: the pair of seats exchanged (None = not seats to seats):", dict(collections.Counter(trans_type(R[bt]) for bt in BITS)))
say("   decided by bits:", decides(lambda r: trans_type(r)), "; and 'seats to seats' by", decides(lambda r: all(x is not None for x in r['c15'])))
say("   c'^15 sign on the exchanged pair always -1 (both):", all(all(R[bt]['c15'][a][1] == -1 for a in range(4) if R[bt]['c15'][a][0] != a+1) for bt in BITS if all(x is not None for x in R[bt]['c15'])))
say("   sorted readings of tau_1..4 are four consecutive numbers in all 256:", all([b - a for a, b in zip(sorted(R[bt]['read_tau']), sorted(R[bt]['read_tau'])[1:])] == [1, 1, 1] for bt in BITS), "; lowest value:", dict(collections.Counter(str(min(R[bt]['read_tau'])) for bt in BITS)))
say("   cut-sequence pattern by bits F,G,H (6-7, 7-8, 8-9):")
for f_ in (1, 0):
    for g_ in (1, 0):
        for h_ in (1, 0):
            bts = [bt for bt in BITS if bt[5] == f_ and bt[6] == g_ and bt[7] == h_]
            pats = set(R[bt]['cuts'] for bt in bts); assert len(pats) == 1
            say(f"     FGH = {f_}{g_}{h_}: {list(pats)[0]}")
say("   generation order of the stack's seat in ticks 1,2,3 = which of 3,2,1 appear (see above); a pattern 'x then y' has the seat 'x' when F=1 etc.")
say("   readings: sorted-reading type decided by bits", decides(lambda r: r['read_sorted']), "; the permutation of the four consecutive values on (tau_1,tau_2,tau_3,tau_4):")
say("   X' z in the 11 values by number of bits of H..: z label 'carrier' (|z|^2=2 root of the three carriers tau_a - tau_4) for", sum(1 for bt in BITS if R[bt]['X_is_tau_a_minus_tau4_plus_n1']), "ticks")
say("   projects order c vs 'c^-1': c^-1's X' pairings with tau (<z,tau_1..4>):", R[(0,)*8]['z_pair_tau'])

RES["rows"] = {pbits(bt): {k: (v if not isinstance(v, (np.integer,)) else int(v)) for k, v in R[bt].items() if k != 'charpoly_c'} for bt in BITS}
json.dump(RES, open('<local-path>', 'w'), default=str)
open('<local-path>', 'w').write("\n".join(out))
say(f"\ntotal {round(time.time()-t0)} s")
