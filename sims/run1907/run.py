"""run 1907: one chi turned four times about its own direction. Nothing chosen.
Part A (continuous chi, by hand and checked); part B (E8). (T, e2) = observer's reading."""
import os, sys, json, random, time
sys.dont_write_bytecode = True
import numpy as np
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.path.join(HERE, "out.txt"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.write(s + "\n"); OUT.flush()
R = {}; rng = np.random.default_rng(1907); random.seed(1907)
sig = [np.array([[0,1],[1,0]],complex), np.array([[0,-1j],[1j,0]]), np.array([[1,0],[0,-1]],complex)]
def expm_n(beta, n):   # exp(-i beta/2 n.sigma)
    return np.cos(beta/2)*np.eye(2) - 1j*np.sin(beta/2)*sum(n[k]*sig[k] for k in range(3))
P("A. continuous chi: unit spinor v=(z1,z2), table X=v v*, direction n = v* sigma v")
err = {"table_blind": 0, "phase_exact": 0, "q_ok": 0, "e2": 0, "light": 0, "rest": 0, "T": 0, "closure": []}
for _ in range(2000):
    v = rng.normal(size=2) + 1j*rng.normal(size=2); v /= np.linalg.norm(v)
    n = np.array([np.real(np.conj(v) @ s @ v) for s in sig])            # inherent direction, unit
    X = np.outer(v, np.conj(v))
    t, xyz = 0.5, 0.5*n
    err["q_ok"] = max(err["q_ok"], np.abs(X - (t*np.eye(2) + sum(xyz[k]*sig[k] for k in range(3)))).max())
    for beta in (np.pi/2, np.pi, 2*np.pi, 3*np.pi):
        v2 = expm_n(beta, n) @ v
        err["phase_exact"] = max(err["phase_exact"], np.abs(v2 - np.exp(-1j*beta/2)*v).max())
        err["table_blind"] = max(err["table_blind"], np.abs(np.outer(v2, np.conj(v2)) - X).max())
    # reading: reference spinor r (the tower's), c = <r,v>
    r = rng.normal(size=2) + 1j*rng.normal(size=2); r /= np.linalg.norm(r)
    c = np.vdot(r, v); A = abs(c)**2
    # reading I: four phase steps i^k (beta = 0, pi, 2pi, 3pi): v -> e^{-i beta/2} v = (-i)^k v ; amplitude <r,v> (-i)^k
    mk = np.array([np.real(np.vdot(r, expm_n(k*np.pi, n) @ v)) for k in range(4)])
    x_, y_ = c.real, c.imag
    # Re(c (-i)^k) = (x', -y'... ) with (-i)^k: k=1: Re(-i c)= y'
    err["closure"].append(np.abs(expm_n(4*np.pi, n) - np.eye(2)).max())
    mk_formula = np.array([x_, y_, -x_, -y_])
    assert np.allclose(mk, mk_formula)
    m = A + mk                                         # reading II: A + Re(c (-i)^k)
    T = m.sum(); e2 = (T*T - (m*m).sum())/2
    assert abs(T - 4*A) < 1e-12 and abs(e2 - (6*A*A - x_**2 - y_**2)) < 1e-12
    e2_0 = (mk.sum()**2 - (mk*mk).sum())/2
    assert abs(e2_0 + x_**2 + y_**2) < 1e-12 and abs(mk.sum()) < 1e-12
P("  v is an eigenvector of n.sigma: exp(-i beta/2 n.sigma) v = exp(-i beta/2) v : max err", err["phase_exact"])
P("  table X unchanged by any turn about n: max err", err["table_blind"], "; X = 1/2 + n.sigma/2 : max err", err["q_ok"])
P("  quarter turns beta = pi/2 (phase e^{-i pi/4}) four times: spinor returns -1 at beta=2pi, +1 only at 4pi; exp(-i 4pi n.sigma/2)=1: max err", max(err["closure"]))
P("  reading I  m_k = Re<r, v_k>, v_k = exp(-i k pi n.sigma/2) v (k = 0..3, beta = k pi): (x', y', -x', -y') with c=<r,v>=x'+i y': T = 0, e2 = -(x'^2+y'^2): checked on 2000 random chi")
P("  reading II m_k = A + Re(...) with A = |<r,v>|^2 = Tr(R X) (phase-blind part): T = 4A, e2 = 6A^2 - |c|^2: checked")
P("  rest iff c = 0 (then all four numbers equal A = 0: nothing); light-like iff |c|^2 = 6A^2 = 6|c|^4 i.e. |c|^2 = 1/6 (reading II); reading I: e2 = -|c|^2 <= 0 never time-like, at best light-like only for c = 0")
P("  the other 'four': quarter turns of the chi, beta = k pi/2, k=0..3, phase e^{-i k pi/4}: amplitudes Re<r,v e^{-i k pi/4}> = Re(c e^{-ik pi/4}): 4 of them give 1,e^{-i pi/4},-i,e^{-3 i pi/4}: they do not close (4th step gives -1); closing needs 8 (two full turns of the chi)")
P("  what the frame recovers: |c| (= sqrt A) and arg c: TWO real numbers of the chi's three (latitude against r, phase against r); the azimuth of n about r is lost; so not three of four, but two of three: time (phase-blind, = |c|^2) is not independent of |c|")
R["A"] = {k: (v if not isinstance(v, list) else max(v)) for k, v in err.items()}
# ---------------- B: E8
P("\nB. E8")
edges = [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]
C = 2*np.eye(8, dtype=np.int64)
for a,b in edges: C[a-1,b-1] = C[b-1,a-1] = -1
I8 = np.eye(8, dtype=np.int64)
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C@r)
S = [None] + [refl(I8[k]) for k in range(8)]
roots = {tuple(I8[k]) for k in range(8)}; fr = list(roots)
while fr:
    new = []
    for r in fr:
        for k in range(1, 9):
            q = tuple(S[k] @ np.array(r))
            if q not in roots: roots.add(q); new.append(q)
    fr = new
ROOTS = np.array(sorted(roots), dtype=np.int64); NR = 240
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
THETA = np.array((2,3,4,6,5,4,3,2)); S_TH = refl(THETA)
STD = [4,2,3,5,1,6,7,8,0]
def word(order):
    M = I8.copy()
    for k in order: M = (S_TH if k == 0 else S[k]) @ M
    return M
W = word(STD); Wp = [I8]
for t in range(30): Wp.append(W @ Wp[-1])
assert (Wp[30] == I8).all()
def order(M, cap=100):
    X = M.copy()
    for n in range(1, cap+1):
        if (X == I8).all(): return n
        X = M @ X
ip = lambda u, v: int(np.asarray(u) @ C @ np.asarray(v))
f = np.array([sum(ROOTS[a] @ Wp[t].T @ C @ THETA for t in range(1, 31)) for a in range(NR)])   # f(alpha) = day sum
Msum = sum(Wp[t].T for t in range(1, 31)) @ C   # m(chi, psi) = chi^T Msum psi  =  sum_t <W^t chi, psi>
Bv = np.rint(np.linalg.inv(C) @ np.array([f[IDX[tuple(I8[k])]] for k in range(8)])).astype(int)
P("W order", order(W), "; b =", Bv.tolist(), " <b,b> =", ip(Bv, Bv), "; f(theta) =", int(f[IDX[tuple(THETA)]]))
fv = lambda x: int(np.asarray(x) @ C @ Bv)
# (i) rings of the tick
seen = set(); lens = Counter()
for i in range(NR):
    if i in seen: continue
    x = ROOTS[i]; L = 0; cur = x.copy()
    while True:
        seen.add(IDX[tuple(cur)]); cur = W @ cur; L += 1
        if (cur == x).all(): break
    lens[L] += 1
P("(i) rings of W on the 240 roots: length -> number of rings:", dict(sorted(lens.items())), "; no ring of length 4")
R["rings"] = dict(sorted(lens.items()))
# (ii) quarter turn in the plane of chi and a partner
A8 = np.zeros((8, 8)); A8[0] = [.5,-.5,-.5,-.5,-.5,-.5,-.5,.5]; A8[1] = [1,1,0,0,0,0,0,0]
for k in range(2, 8): A8[k, k-1] = 1; A8[k, k-2] = -1
assert np.allclose(A8 @ A8.T, C); A8i = np.linalg.inv(A8)
Eo = ROOTS @ A8
def quarter(chi_i, pe):
    u = Eo[chi_i]/np.sqrt(2); pp = pe - (pe@u)*u; nn = np.linalg.norm(pp)
    if nn < 1e-9: return None
    w = pp/nn
    Rm = np.eye(8) - np.outer(u,u) - np.outer(w,w) + np.outer(w,u) - np.outer(u,w)
    # act on row vectors e: e' = Rm @ e ; as matrix on simple coords x (rows): x' = (Rm @ (x@A8)) @ A8i
    Mx = (A8 @ Rm.T @ A8i)   # x' = x @ Mx
    return Rm, Mx
u0_ = Eo[5]/np.sqrt(2); Rt = np.eye(8) - 2*np.outer(u0_,u0_); Mt = A8 @ Rt.T @ A8i
P("sanity: a root reflection through the same conversion is integral:", bool(np.allclose(Mt, np.rint(Mt))))
def test_partner(name, partner_fn):
    cnt = Counter(); good = []
    for i in range(NR):
        pe = partner_fn(i)
        q = quarter(i, pe)
        if q is None: cnt["parallel"] += 1; continue
        Rm, Mx = q
        lat = np.allclose(Mx, np.rint(Mx), atol=1e-9)
        rc = Rm @ Eo[i]; xr = np.rint(rc @ A8i).astype(int)
        isroot = np.allclose(rc @ A8i, xr, atol=1e-9) and tuple(xr) in IDX
        cnt[("preserves E8" if lat else "not an automorphism", "R chi a root" if isroot else "R chi not a root")] += 1
        if lat: good.append(i)
    P(f"(ii) partner {name}: ", dict(cnt)); return good, cnt
ig = lambda i: ROOTS[i] @ C @ ROOTS[i]
gW, cW = test_partner("W chi", lambda i: Eo[IDX[tuple(W @ ROOTS[i])]])
gT, cT = test_partner("theta", lambda i: THETA @ A8)
gB, cB = test_partner("b", lambda i: Bv @ A8)
R["quarter"] = {n: {str(k): v for k, v in c.items()} for n, c in (("Wchi", cW), ("theta", cT), ("b", cB))}
ipv = Counter(int(ROOTS[i] @ C @ (W @ ROOTS[i])) for i in range(NR)); P("    <chi, W chi> values:", dict(sorted(ipv.items())))
for nm, g in (("W chi", gW), ("theta", gT), ("b", gB)):
    if g:
        P(f"    {nm}: lattice-preserving quarter turns for {len(g)} chi; the four numbers (a,b,-a,-b) with a=f(chi), b=f(R chi) where R chi is a root:")
# (iii) E7 = stabiliser of theta
orth = [k for k in range(1, 9) if (I8[k-1] @ C @ THETA) == 0]
P("(iii) simple roots orthogonal to theta (E7):", orth)
gens = [S[k] for k in orth]
def rand_elt(gs, n=80):
    M = I8.copy()
    for _ in range(n): M = random.choice(gs) @ M
    return M
c7 = word([4,2,3,5,1,6,7]); P("  Coxeter element of E7 (nodes 1..7): order", order(c7), "; its centraliser in W(E7) is <c7> x <-1>: no element of order 4 (orders divide 18 or 2)")
def eigi_mult(M):  # multiplicity of eigenvalue i of M
    return int(np.sum(np.abs(np.linalg.eigvals(M.astype(float)) - 1j) < 1e-6))
def eig_mult(M, z):
    return int(np.sum(np.abs(np.linalg.eigvals(M.astype(float)) - z) < 1e-6))
cls = {}
for _ in range(4000):
    g = rand_elt(gens)
    if order(g) == 4:
        tr = int(np.trace(g)); cyc = []
        seen_ = set()
        perm = [IDX[tuple(g @ r)] for r in ROOTS]
        for i in range(NR):
            if i in seen_: continue
            L = 0; j = i
            while j not in seen_: seen_.add(j); j = perm[j]; L += 1
            cyc.append(L)
        key = (tr, eigi_mult(g), tuple(sorted(Counter(cyc).items())))
        cls.setdefault(key, g)
P("  order-4 elements of W(E7) sampled (4000 random words): classes by (trace, mult of eigenvalue i, cycle type on 240):", len(cls))
for k in sorted(cls): P("    trace", k[0], " mult(i) =", k[1], " cycles", k[2])
reg = [g for k, g in cls.items() if k[1] == 2]
P("  regular order-4 class (eigenvalue i of multiplicity 2 = number of degrees 8, 12 divisible by 4, Springer): found", len(reg), "class(es); W(E7) regular number 12 also gives it as the cube of the regular element of order 12")
R["e7_order4_classes"] = len(cls)
# regular element of order 12 in W(E7): search, then its cube
g12 = None
for _ in range(20000):
    g = rand_elt(gens, 60)
    if order(g) == 12 and eig_mult(g, np.exp(2j*np.pi/12)) == 1:
        g12 = g; break
if g12 is not None:
    g4 = np.linalg.matrix_power(g12, 3); P("  regular element of order 12 found; its cube has order", order(g4), "; eigenvalue i multiplicity", eigi_mult(g4), "(regular)")
    reg_g = g4
else:
    P("  no regular order-12 element found in 20000 samples"); reg_g = reg[0] if reg else None
# frames. (a) tower turned about the chi's direction: g in Stab(chi), g^k W g^-k, reading theta, chi fed
# conj: for chi = h theta, Stab(chi) = h W(E7) h^-1
hmap = {tuple(THETA): I8.copy()}; fr = [tuple(THETA)]
while fr:
    new = []
    for r in fr:
        for k in range(1, 9):
            q = tuple(S[k] @ np.array(r))
            if q not in hmap: hmap[q] = S[k] @ hmap[r]; new.append(q)
    fr = new
assert len(hmap) == 240 and all((hmap[tuple(r)] @ THETA == r).all() for r in ROOTS)
Wi = np.rint(np.linalg.inv(W)).astype(int)
def tower_numbers(i, g):
    chi = ROOTS[i]; assert (g @ chi == chi).all()
    gi = np.rint(np.linalg.inv(g)).astype(int)
    # direct: tower W_j = g^j W g^-j, chi fed, reading theta
    out = []
    for j in range(4):
        gj = np.linalg.matrix_power(g, j); gji = np.linalg.matrix_power(gi, j)
        Wj = gj @ W @ gji; X = chi.copy(); s = 0
        for t in range(30):
            X = Wj @ X; s += int(X @ C @ THETA)
        assert (Wj @ np.linalg.matrix_power(Wj, 29) == I8).all()
        out.append(s)
    return tuple(out)
def e2T(q): q = np.asarray(q); T = q.sum(-1); return int(T), int((T*T - (q*q).sum(-1))//2)
if reg_g is not None:
    # chi = theta: degenerate
    qq = tower_numbers(IDX[tuple(THETA)], reg_g)
    P("  chi = theta, g = regular order 4 in W(E7): four towers g^k W g^-k fed theta:", qq, "(all equal: g fixes the reading root theta)")
    # check orders of the four towers and law m_j = f(chi) f(g^-j theta)
    ok_law = True; distinct_per_chi = []; allfr = {}
    ordok = True
    for i in range(NR):
        chi = ROOTS[i]; h = hmap[tuple(chi)]; hi = np.rint(np.linalg.inv(h)).astype(int)
        seenfr = set()
        for s_ in range(6 if i % 8 == 0 else 1):     # several conjugates inside Stab(chi) for a sample of chi
            k = rand_elt(gens, 40) if s_ else I8; ki = np.rint(np.linalg.inv(k)).astype(int)
            g = h @ k @ reg_g @ ki @ hi
            assert (g @ chi == chi).all() and order(g) == 4
            q = tower_numbers(i, g)
            gi_ = np.rint(np.linalg.inv(g)).astype(int)
            law = tuple(int(f[i]) * fv(np.linalg.matrix_power(gi_, j) @ THETA) for j in range(4))
            ok_law &= (q == law)
            if s_ == 0: allfr[i] = q
            seenfr.add(q)
        if i % 8 == 0: distinct_per_chi.append(len(seenfr))
        if i % 40 == 0:
            for j in (1, 2, 3):
                gj = h @ reg_g @ hi; ordok &= order(np.linalg.matrix_power(gj, j) @ W @ np.linalg.matrix_power(np.rint(np.linalg.inv(gj)).astype(int), j)) == 30
    P("  all 240 chi, g = h g0 h^-1 (one element of the class in Stab(chi)): four numbers = f(chi) * f(g^-j theta) (law checked, also on 5 further conjugates for 30 chi):", ok_law, "; towers g^k W g^-k of order 30:", ordok)
    P("  number of different four-tuples among 6 elements of the class in Stab(chi) (30 chi, histogram):", dict(Counter(distinct_per_chi)))
    fr_all = np.array([allfr[i] for i in range(NR)])
    P("  distinct four-tuples over 240 chi (one element each):", len({tuple(x) for x in fr_all}), "; rank of the 240 x 4 matrix:", int(np.linalg.matrix_rank(fr_all.astype(float))), "(for one fixed g it would be rank 1; g changes with chi)")
    kinds = Counter()
    for q in fr_all:
        T, e2 = e2T(q)
        kinds["zero" if not q.any() else "rest" if len(set(q)) == 1 else "light" if e2 == 0 else "time" if e2 > 0 else "space"] += 1
    P("  reading (observer's side) over 240:", dict(kinds))
    fth = [fv(np.linalg.matrix_power(np.rint(np.linalg.inv(reg_g)).astype(int), j) @ THETA) for j in range(4)]
    P("  f(g^-j theta), j=0..3 (trivial for g fixing theta)", fth)
    R["tower_turn"] = dict(law=bool(ok_law), distinct_over_240=len({tuple(x) for x in fr_all}), kinds=dict(kinds), same_in_class=dict(Counter(distinct_per_chi)))
    # (b) the other way round: g in Stab(theta) (about the TOWER's direction), chi turned: numbers f(g^k chi)
    fs = np.array([[fv(np.linalg.matrix_power(reg_g, j) @ ROOTS[i]) for j in range(4)] for i in range(NR)])
    kinds2 = Counter()
    for q in fs:
        T, e2 = e2T(q)
        kinds2["zero" if not q.any() else "rest" if len(set(q)) == 1 else "light" if e2 == 0 else "time" if e2 > 0 else "space"] += 1
    P("  contrast: g regular order 4 fixing theta (a turn about the tower's own direction, chi turned): numbers f(g^k chi): distinct", len({tuple(x) for x in fs}), "; rank", int(np.linalg.matrix_rank(fs.astype(float))), "; kinds", dict(kinds2))
    # sum of squared lengths of the 4 fixed vectors: g^j b ; (a) all parallel to b
    P("  fixed vectors of the four towers g^k W g^-k: g^k b; Gram matrix of b, g b, g^2 b, g^3 b (chi=theta: g b = b so all equal; general chi g from Stab(chi)):")
    h = hmap[tuple(ROOTS[1])]; g = h @ reg_g @ np.rint(np.linalg.inv(h)).astype(int)
    V = [np.linalg.matrix_power(g, j) @ Bv for j in range(4)]
    G = np.array([[ip(x, y) for y in V] for x in V]); P(G.tolist(), " sum of squared lengths", int(np.trace(G)))
    R["gram_example"] = G.tolist()
# (ii) best: results of lattice-preserving R
for nm, g in (("W chi", gW), ("theta", gT), ("b", gB)):
    if g:
        qs = []
        for i in g:
            Rm, Mx = quarter(i, {"W chi": Eo[IDX[tuple(W @ ROOTS[i])]], "theta": THETA @ A8, "b": Bv @ A8}[nm])
            xr = np.rint((Rm @ Eo[i]) @ A8i).astype(int)
            qs.append((int(f[i]), fv(xr)))
        P(f"    {nm}: (f(chi), f(R chi)) first 6:", qs[:6])
R["time_s"] = time.time()
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
P("done")
