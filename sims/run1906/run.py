"""run 1906: the tower is the same every time; what is fed is the chi, turned (chi, I chi, J chi, K chi).
Machine side: E8 and whole numbers. The reading of four numbers (T, e2) is the observer's side."""
import os, sys, json, itertools, random, time
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
R = {}; T0 = time.time()
# ---- E8 (copied from run 1905)
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2*np.eye(8, dtype=np.int64)
for a,b in edges: C[a-1,b-1] = C[b-1,a-1] = -1
Cinv = np.rint(np.linalg.inv(C)).astype(np.int64)
I8 = np.eye(8, dtype=np.int64)
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C@r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}; frontier = list(roots)
while frontier:
    new = []
    for r in frontier:
        for k in range(1, 9):
            q = tuple(S[k] @ np.array(r))
            if q not in roots: roots.add(q); new.append(q)
    frontier = new
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = len(ROOTS); assert NR == 240
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
NEG = np.array([IDX[tuple(-r)] for r in ROOTS])
GR = ROOTS @ C @ ROOTS.T
THETA = np.array((2,3,4,6,5,4,3,2)); assert tuple(THETA) in IDX
S_TH = refl(THETA)
STD = [4,2,3,5,1,6,7,8,0]
def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
def mpow_order(M, cap=400):
    X = M.copy()
    for n in range(1, cap+1):
        if (X == I8).all(): return n
        X = M @ X
W = word(STD); C8 = word(STD[:-1]); Winv = np.rint(np.linalg.inv(W)).astype(np.int64)
P("run 1906: the same tower W = s_theta c_8, fed chi, I chi, J chi, K chi. E8 only; (T, e2) is the observer's reading.")
P("order of W:", mpow_order(W))
# bits: g_t(alpha) = <W^t alpha, theta>, t = 1..30 (= the bit of run 1905's day with chi = theta)
Wp = [I8]
for t in range(30): Wp.append(W @ Wp[-1])
assert (Wp[30] == I8).all()
BITS = np.array([ROOTS @ Wp[t].T @ C @ THETA for t in range(1, 31)]).T      # [240, 30]
f = BITS.sum(1)
Bv = Cinv @ np.array([f[IDX[tuple(I8[k])]] for k in range(8)])                  # b in simple-root coords
assert (ROOTS @ C @ Bv == f).all()
ip = lambda u, v: int(np.asarray(u) @ C @ np.asarray(v))
P("b =", Bv.tolist(), " <b,b> =", ip(Bv, Bv), " W b = b:", bool((W @ Bv == Bv).all()), " f(alpha) = <alpha,b> for all 240:", True)
R["b"] = Bv.tolist(); R["bb"] = ip(Bv, Bv)
# ---- quaternion triple (copied from run 1905)
A = np.zeros((8, 8)); A[0] = [.5,-.5,-.5,-.5,-.5,-.5,-.5,.5]; A[1] = [1,1,0,0,0,0,0,0]
for k in range(2, 8): A[k, k-1] = 1; A[k, k-2] = -1
assert np.allclose(A @ A.T, C)
def qm(p, q):
    a1,b1,c1,d1 = p; a2,b2,c2,d2 = q
    return np.array([a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2])
def left(u):
    M = np.zeros((8, 8))
    for j in range(8):
        e = np.zeros(8); e[j] = 1
        M[:4, j] = qm(u, e[:4]); M[4:, j] = qm(u, e[4:])
    return M
def to_simple(M):
    T = A @ M.T @ np.linalg.inv(A); Ti = np.rint(T).astype(np.int64); assert np.allclose(T, Ti); return Ti.T
Iq = to_simple(left([0,1,0,0])); Jq = to_simple(left([0,0,1,0])); Kq = to_simple(left([0,0,0,1]))
UN = [I8, Iq, Jq, Kq]
# ---- 1. by-hand statements
P("\n1. by-hand statements")
chk = {}
chk["I,J,K roots to roots"] = all(tuple(M @ r) in IDX for M in (Iq, Jq, Kq) for r in ROOTS)
chk["I^2=J^2=K^2=-1, IJ=K"] = bool((Iq@Iq == -I8).all() and (Jq@Jq == -I8).all() and (Kq@Kq == -I8).all() and (Iq@Jq == Kq).all())
chk["isometries"] = all((M.T@C@M == C).all() for M in (Iq, Jq, Kq))
chk["C-adjoint of I,J,K is minus itself (C I antisymmetric)"] = all((( C@M) == -(C@M).T).all() for M in (Iq, Jq, Kq))
chk["<Iu,v> = -<u,Iv> on all root pairs (and J,K)"] = all(((ROOTS @ M.T @ C @ ROOTS.T) == -(ROOTS @ C @ (M@ROOTS.T))).all() for M in (Iq, Jq, Kq))
V = [Bv, Iq@Bv, Jq@Bv, Kq@Bv]
Gv = np.array([[ip(x, y) for y in V] for x in V])
chk["Gram of b, Ib, Jb, Kb = 30 x identity"] = bool((Gv == 30*np.eye(4, dtype=int)).all())
# four numbers of a root: f(M alpha) = <M alpha, b> = -<alpha, M b>
Q = np.array([[ROOTS[a] @ C @ (-Mv) for Mv in V[1:]] for a in range(NR)])        # -<alpha, I b>, ...
Qf = np.array([[f[IDX[tuple(M @ ROOTS[a])]] for M in UN] for a in range(NR)])    # direct: f(M alpha)
Qhand = np.column_stack([f, Q])
chk["f(I a)=-<a,I b> etc. (and f(a)=<a,b>), all 240 roots"] = bool((Qf == Qhand).all())
R["checks"] = chk
for k, v in chk.items(): P("  ", k, ":", v)
# conjugated ticks: W_u = u^-1 W u; fed chi it reads u chi through W (same numbers)
P("  towers turned by the units (W_u = u^-1 W u, reading root u^-1 theta):")
for nm, M in zip("1 I J K".split(), UN):
    Mi = np.rint(np.linalg.inv(M)).astype(np.int64); Wu = Mi @ W @ M; fv = Mi @ Bv
    ok = (Wu @ fv == fv).all(); od = mpow_order(Wu)
    # day sum read with the same chi equals f(u chi)
    bits_u = np.array([ROOTS @ np.linalg.matrix_power(Wu, t).T @ C @ (Mi @ THETA) for t in range(1, 31)]).T
    P(f"    u={nm}: order {od}; fixed vector u^-1 b = {fv.tolist()} fixed:{bool(ok)}; <fv,fv>={ip(fv,fv)}; day sums = f(u chi) for all 240:", bool((bits_u.sum(1) == Qf[:, ["1","I","J","K"].index(nm)] ).all()))
# ---- 2. the 30 frames
P("\n2. the 30 frames: 240 roots into Q8-orbits with opposites (sets of eight)")
def orbit(i): return [IDX[tuple(M @ ROOTS[i])] for M in UN]
sets = {}
for i in range(NR):
    o = orbit(i); key = frozenset(o + [int(NEG[x]) for x in o]); sets.setdefault(key, i)
reps = list(sets.values()); P("number of sets:", len(reps), "; sizes", set(len(k) for k in sets))
# rule: frame of I chi, J chi, K chi in terms of q of chi
rule = {}
for nm, M, cmp_ in zip("IJK", UN[1:], (1, 2, 3)):
    rr = set()
    for a in range(NR):
        qa = Qf[a]; qb = Qf[IDX[tuple(M @ ROOTS[a])]]
        # express qb as signed permutation of qa
        perm = []
        for x in qb:
            m = [(j, s) for j in range(4) for s in (1, -1) if s*qa[j] == x]
            perm.append(m)
        # use generic roots (all four |q| distinct and nonzero) to read the rule
        if len(set(abs(int(x)) for x in qa)) == 4 and 0 not in qa:
            rr.add(tuple((m[0][0], m[0][1]) for m in perm))
    rule[nm] = sorted(rr)
    P(f"  rule for chi -> {nm} chi on generic roots (position, sign of the old numbers):", rule[nm])
R["rule"] = {k: [list(map(list, r)) for r in v] for k, v in rule.items()}
def e2T(q): q = np.asarray(q); T = q.sum(-1); return T, (T*T - (q*q).sum(-1))//2
frames = []
P(" frame: rep root index, (q1,q2,q3,q4), sum T, sumsq, e2  [q = (f(chi), f(I chi), f(J chi), f(K chi))]")
for n, i in enumerate(sorted(reps)):
    q = Qf[i]; T, e2 = e2T(q); frames.append((i, [int(x) for x in q], int(T), int((q*q).sum()), int(e2)))
    P(f"  {n:2d}: root {i:3d} {tuple(int(x) for x in q)} T={int(T)} sumsq={int((q*q).sum())} e2={int(e2)}")
R["frames"] = frames
# ---- 3. sum of squares
P("\n3. sum of the four squares = 30 |projection of chi on the four-space H b|^2")
SS = (Qf**2).sum(1); P("values of q1^2+...+q4^2 over 240 roots, with counts:", dict(sorted(Counter(SS.tolist()).items())))
R["sumsq"] = {str(k): v for k, v in Counter(SS.tolist()).items()}
# four-space and its perpendicular
Vm = np.array(V).T.astype(float)   # columns
# perp space: vectors of E8 orthogonal to all four (in simple coords): null space of V^T C
N = np.linalg.svd((np.array(V) @ C).astype(float))[2][4:]       # 4 x 8 orthonormal in euclid basis of coords; (V C) x = 0
def perp_proj_sq(a):  # squared norm of the part of root a perpendicular to span(V): 2 - SS/30
    return 2 - SS[a]/30
P("squared length of chi's part in the perpendicular four-space = 2 - SS/30: values", dict(Counter(np.round(2 - SS/30, 6).tolist())))
# closure under I,J,K of the four-space and its perp
Vs = np.array(V)
P("H b closed under I, J, K (rank of [b,Ib,Jb,Kb, I(Ib).. ] stays 4):", np.linalg.matrix_rank(np.vstack([Vs] + [(M@Vs.T).T for M in UN[1:]])) == 4)
# quaternion component: h = sum_k chi_k conj(b_k) (chi, b as pairs of quaternions in orthonormal coordinates)
Eo = ROOTS @ A; bo = Bv @ A
def qconj(p): return np.array([p[0], -p[1], -p[2], -p[3]])
def hq(x):
    return qm(x[:4], qconj(bo[:4])) + qm(x[4:], qconj(bo[4:]))
Hs = np.array([hq(Eo[a]) for a in range(NR)])
P("h(chi) = chi_1 conj(b_1) + chi_2 conj(b_2) (quaternion) equals (q1, -q2, -q3, -q4) for all 240:", bool(np.allclose(Hs, Qf * np.array([1, -1, -1, -1]))), "; |h|^2 = SS:", bool(np.allclose((Hs**2).sum(1), SS)))
# is the frame simply a coordinate in a basis? b as pair of quaternions
P("b as a pair of quaternions (orthonormal coords):", np.round(bo[:4], 3).tolist(), np.round(bo[4:], 3).tolist(), " |b_1|^2, |b_2|^2:", round(float((bo[:4]**2).sum()), 3), round(float((bo[4:]**2).sum()), 3))
# ---- 4. bit sequences
P("\n4. bit sequences through the day for chi, I chi, J chi, K chi (30 numbers each, g_t(alpha) = <W^t alpha, theta>)")
def seqs(i): return np.array([BITS[IDX[tuple(M @ ROOTS[i])]] for M in UN])
sums_ok = all((seqs(i).sum(1) == Qf[i]).all() for i in range(NR)); P("four day sums = the q's, all 240:", sums_ok)
msq = [float((seqs(i)**2).sum()/120) for i in reps]; 
P("mean square of the bit over the four renderings and 30 ticks, per frame: values", dict(Counter(np.round(msq, 4).tolist())), "; over all 240 roots mean:", float((BITS**2).mean()))
def relation(i):
    s = seqs(i); out = []
    for a in range(4):
        for b in range(a+1, 4):
            sh = [(k, sg) for k in range(30) for sg in (1, -1) if (np.roll(s[b], k) == sg*s[a]).all()]
            out.append(bool(sh))
    return out
nrel = Counter(); rk = Counter()
for i in reps:
    nrel[sum(relation(i))] += 1; rk[int(np.linalg.matrix_rank(seqs(i).astype(float)))] += 1
P("per frame: number of the 6 pairs of the four sequences that are a cyclic shift (up to sign) of each other:", dict(nrel), "; rank of the 4x30 matrix:", dict(rk))
Z = np.abs(np.fft.fft(BITS, axis=1))   # which ticks-frequencies occur
P("distinct sequences among 240 roots:", len({tuple(r) for r in BITS}), "; roots with the sequence period dividing 15 / 10 / 6 / 5 / 3 / 2:", {d: int(sum(all((np.roll(r, d) == r).all() for _ in [0]) for r in BITS)) for d in (15, 10, 6, 5, 3, 2)})
fr = Counter()
for r in BITS:
    c = np.abs(np.fft.fft(r)) > 1e-6; fr[tuple(np.nonzero(c)[0].tolist())] += 1
P("frequencies (of 30) present in a root's sequence, by pattern (top 6):", fr.most_common(6))
# linear relations among the four: cross-correlation of seq(chi) with seq(I chi) averaged
cc = Counter()
for i in reps:
    s = seqs(i)
    cc[tuple(int((s[a] * s[b]).sum()) for a in range(4) for b in range(a+1, 4))] += 1
P("sum over the day of g(chi)*g(I chi) etc (6 pairs) -- distinct patterns:", len(cc), "; top 3:", cc.most_common(3))
# ---- 5. the reading (observer's side)
P("\n5. the reading of the four numbers (OBSERVER'S SIDE; run 1903's convention): T = sum; e2 = sum_{i<j} f_i f_j")
sys.path[:0] = ["<local-path>", "<local-path>", "<local-path>"]
import re
import lib_batch9 as L
LR = [tuple(int(x) for x in r) for r in L.ROOTS]; assert set(LR) == set(IDX)
KA = [None]*NR; KB = [None]*NR
for j, r in enumerate(LR):
    i = IDX[r]; a = L.RA["labels"][j]; bb = L.RB["labels"][j]
    KA[i] = a["kind"] + (" (Q=0)" if a["Q"] == 0 else "")
    KB[i] = re.sub(r"\[[-0-9]+\]", "", bb["cls"]) + (" (Q=0)" if bb["Q"] == 0 else "")
def kind(q):
    q = np.asarray(q); T = q.sum(-1); e2 = (T*T - (q*q).sum(-1))//2
    z = (q == 0).all(-1); rest = (q == q[..., :1]).all(-1) & ~z
    return np.where(z, "zero", np.where(rest, "rest", np.where(e2 == 0, "light", np.where(e2 > 0, "time", "space"))))
KD = kind(Qf); TT, EE = e2T(Qf)
P("all 240 roots as starting chi: kinds", dict(Counter(KD.tolist())))
hist = Counter(zip(TT.tolist(), EE.tolist())); P("histogram of (T, e2) over 240 roots:", sorted(hist.items()))
R["hist_T_e2"] = {str(k): v for k, v in sorted(hist.items())}
R["kinds_all"] = dict(Counter(KD.tolist()))
P("per frame (30 sets): kinds of its 8 members, and label kinds A / B of the 8 members")
fk = []
for n, i in enumerate(sorted(reps)):
    mem = sorted(k for k, r in sets.items() if i in k)[0] if False else None
    mem = [k for k in sets if sets[k] == i][0]
    mem = sorted(mem)
    kc = Counter(KD[m] for m in mem); ka = Counter(KA[m] for m in mem); kb = Counter(KB[m] for m in mem)
    P(f"  {n:2d}: kinds {dict(kc)} | A {dict(ka)} | B {dict(kb)}")
    fk.append({"frame": n, "kinds": dict(kc), "A": dict(ka), "B": dict(kb)})
R["frame_kinds"] = fk
P("backward links: flip signs of subsets (opposites), 8 classes mod global sign: counts over all 240 starting roots")
R["flips"] = {}
for s in itertools.product((1, -1), repeat=4):
    if s[0] != 1: continue
    q = Qf * np.array(s); K2 = kind(q); c = Counter(K2.tolist())
    P("   signs", s, dict(c)); R["flips"][str(s)] = dict(c)
# ---- 6. does the triple matter: whole class of (I, J) under conjugation by W(E8)
P("\n6. the class of the triple under W(E8): breadth-first search over ordered pairs (I, J), conjugation by the 8 simple reflections")
gens = [S[k].astype(np.int8) for k in range(1, 9)]
Ii = Iq.astype(np.int8); Ji = Jq.astype(np.int8)
seen = {Ii.tobytes() + Ji.tobytes(): 0}; pairs = [(Ii, Ji)]; frontier = [0]
while frontier:
    nf = []
    for idx in frontier:
        a, b = pairs[idx]
        for g in gens:                      # reflections are involutions: g^-1 = g
            a2 = (g @ a @ g).astype(np.int8); b2 = (g @ b @ g).astype(np.int8)
            key = a2.tobytes() + b2.tobytes()
            if key not in seen: seen[key] = len(pairs); pairs.append((a2, b2)); nf.append(len(pairs)-1)
    frontier = nf
    if time.time() - T0 > 600: P("time cap hit"); break
NP = len(pairs); P("size of the class (ordered pairs I, J):", NP, "(expected 362880 =", 696729600//1920, ")", "; time", round(time.time()-T0))
IA = np.array([p[0] for p in pairs]).astype(np.int64); JA = np.array([p[1] for p in pairs]).astype(np.int64)
del seen
# b rows: u b for u in 1, I, J, K -> vectors; frame numbers q_k(alpha) = <alpha, u_k^T b>  (sign convention: f(u alpha) = <alpha, u^T b>)
CR = C @ ROOTS.T      # [8,240]
sigs = {}; stats = []
CH = 20000
crit = Counter(); nlight = []; nrest = []; ntime = []
Bset = {}
# set of fixed vectors b_x of the turns s_x c_8, for roots x of order 30 (from run 1903: f_x = <alpha,b_x>)
ORD = []; Bx = []
for x in range(NR):
    Mx = refl(ROOTS[x]) @ C8; ORD.append(mpow_order(Mx))
    bits_x = np.zeros(NR, dtype=np.int64); X = ROOTS.copy()
    for t in range(30):
        for k in STD:
            X = X @ (refl(ROOTS[x]) if k == 0 else S[k]).T
        bits_x += X @ C @ ROOTS[x]
    Bx.append(Cinv @ np.array([bits_x[IDX[tuple(I8[k])]] for k in range(8)]))
Bx = np.array(Bx); ORD = np.array(ORD)
P("order-30 chi:", int((ORD == 30).sum()), "; b_x for them (squared lengths):", Counter(int(Bx[x] @ C @ Bx[x]) for x in range(NR) if ORD[x] == 30))
b30 = {tuple(Bx[x]) for x in range(NR) if ORD[x] == 30}
sigcount = Counter(); coarse = Counter(); n_th = n_Winv = n_Wfix = n_nat = n_nat3 = 0
chiW = np.array([ROOTS[IDX[tuple(THETA)]]])
for s in range(0, NP, CH):
    Ib = IA[s:s+CH] @ Bv; Jb = JA[s:s+CH] @ Bv; Kb = np.einsum('nij,nj->ni', np.einsum('nij,njk->nik', IA[s:s+CH], JA[s:s+CH]), Bv[None, :].repeat(len(Ib), 0)[:, :, None][..., 0][:, :]) if False else (np.einsum('nij,njk->nik', IA[s:s+CH], JA[s:s+CH]) @ Bv)
    Vv = np.stack([np.broadcast_to(Bv, Ib.shape), Ib, Jb, Kb], 1)           # [n,4,8]
    Qn = -np.einsum('nkj,ja->nka', Vv, CR) * np.array([-1, 1, 1, 1])[None, :, None]   # f(u alpha) = <alpha, u^T b> = -<alpha, u b>; k=0 gives +<alpha,b>
    # (above: k=0 term sign handled: -(-1) = +1)
    q = np.transpose(Qn, (0, 2, 1))                                          # [n,240,4]
    T = q.sum(2); E = (T*T - (q*q).sum(2))//2
    key = np.sort(T*100000 + E, axis=1)
    h = np.ascontiguousarray(key).view(np.dtype((np.void, key.dtype.itemsize*240))).ravel()
    for hh in h: sigcount[bytes(hh)] += 1
    z = (q == 0).all(2); rest = (q == q[:, :, :1]).all(2) & ~z
    light = ((E == 0) & ~z & ~rest).sum(1); space = (E < 0).sum(1); tm = ((E > 0) & ~rest).sum(1)
    for a_, b_, c_ in zip(light, space, tm): coarse[(int(a_), int(b_), int(c_))] += 1
    # criteria for a singled-out triple
    WIb = Ib @ W.T; WJb = Jb @ W.T; WKb = Kb @ W.T
    for n in range(len(Ib)):
        M = np.vstack([Vv[n], WIb[n], WJb[n], WKb[n]])
        inV = np.linalg.matrix_rank(M.astype(float)) == 4
        wf = bool((WIb[n] == Ib[n]).all() and (WJb[n] == Jb[n]).all() and (WKb[n] == Kb[n]).all())
        thin = np.linalg.matrix_rank(np.vstack([Vv[n], THETA]).astype(float)) == 4
        nat = sum(tuple(v) in b30 or tuple(-v) in b30 for v in (Ib[n], Jb[n], Kb[n]))
        n_Winv += inV; n_Wfix += wf; n_th += thin; crit[nat] += 1
P("distinct (T,e2)-histograms over the whole class:", len(sigcount), "; most common sizes:", [c for _, c in sigcount.most_common(6)])
P("coarse (light-like, space-like, time-like counts over the 240 roots) patterns:", len(coarse), "; top 6:", coarse.most_common(6))
P("criteria over the class of", NP, "triples: four-space H b mapped to itself by W:", n_Winv, "; I b, J b, K b all fixed by W:", n_Wfix, "; theta in H b:", n_th)
P("number of {I b, J b, K b} that are +-b_x of an order-30 turn s_x c_8 (distribution over triples):", dict(sorted(crit.items())))
R["class"] = {"size": NP, "distinct_hist": len(sigcount), "top_hist_sizes": [c for _, c in sigcount.most_common(10)], "coarse": [[list(k), v] for k, v in coarse.most_common(20)],
              "W_maps_Hb_to_itself": n_Winv, "Wfix_Ib_Jb_Kb": n_Wfix, "theta_in_Hb": n_th, "natural_fixed_vectors": dict(sorted(crit.items()))}
# 200 random conjugates, as asked: histograms of (T,e2) of the first the original and 200 sampled from the class
rs = random.Random(1906); samp = rs.sample(range(NP), 200)
sg = Counter()
for n in samp:
    Ib = IA[n] @ Bv; Jb = JA[n] @ Bv; Kb = IA[n] @ JA[n] @ Bv
    q = np.column_stack([ROOTS @ C @ Bv, -(ROOTS @ C @ Ib), -(ROOTS @ C @ Jb), -(ROOTS @ C @ Kb)])
    T, E = e2T(q); sg[tuple(sorted(zip(T.tolist(), E.tolist())))] += 1
P("200 random members of the class: distinct (T,e2)-histograms:", len(sg), "; counts:", sorted(sg.values(), reverse=True)[:8])
P("original triple's histogram is among them / class size of its histogram:", None)
R["sample200_distinct"] = len(sg)
P("\ntotal time", round(time.time()-T0), "s")
def san(o):
    if isinstance(o, dict): return {str(k): san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [san(v) for v in o]
    if hasattr(o, "tolist"): return o.tolist()
    if isinstance(o, (np.integer,)): return int(o)
    return o
json.dump(san(R), open(os.path.join(HERE, "results.json"), "w"), indent=1)
