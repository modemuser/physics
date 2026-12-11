"""Run 1880: seven and one inside the day's count (E8's Coxeter orbit of theta), carried to the eight links, and E16's own orbits.
Exact (Fractions / Python integers). Stages:  list | compute | score.   `compute` has NO measured number in it; `score` reads pdg_raw.json.
Writes only inside sims/run1880. Reuses (imports, unedited) tower/e8.py and sims/batch9/lib_batch9.py; code of sims/run1849, run1877 and batch12 B6 is copied, not executed.
"""
import sys, json, itertools, random, math, time, os
sys.dont_write_bytecode = True
ROOT = "<local-path>"; HERE = ROOT + "/sims/batch16/ReviewC2/run1880"
sys.path.insert(0, ROOT); sys.path.insert(0, ROOT + "/sims/batch9")
from fractions import Fraction as Fr
import numpy as np, sympy as sp
from tower import e8
import lib_batch9 as ln9

STAGE = sys.argv[1] if len(sys.argv) > 1 else "compute"
T0 = time.time(); OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
def O(a): return np.array(a, dtype=object)

# ---------------------------------------------------------------- exact linear algebra on object arrays
def det_frac(M):
    A = [[Fr(x) for x in row] for row in M]; n = len(A); d = Fr(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None: return Fr(0)
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            if f != 0:
                for c in range(i, n): A[r][c] -= f * A[i][c]
    return d
def det_int(M):             # Bareiss, integers
    A = [[int(x) for x in row] for row in M]; n = len(A); sign = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            p = next((r for r in range(k + 1, n) if A[r][k] != 0), None)
            if p is None: return 0
            A[k], A[p] = A[p], A[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]
def charpoly_frac(M):       # Faddeev-LeVerrier; returns c[0..n], p(x) = sum c_i x^i
    n = len(M); A = O([[Fr(x) for x in r] for r in M]); I = O([[Fr(int(i == j)) for j in range(n)] for i in range(n)])
    c = [Fr(0)] * (n + 1); c[n] = Fr(1); Mk = O([[Fr(0)] * n for _ in range(n)])
    for k in range(1, n + 1):
        Mk = A @ Mk + c[n - k + 1] * I
        AM = A @ Mk; c[n - k] = -sum(AM[i, i] for i in range(n)) / k
    return c
def pseudo_det(GS):         # product of the nonzero eigenvalues of GS = e_d, d the largest with e_d != 0 ; returns (d, value)
    c = charpoly_frac(GS); n = len(GS)
    for m in range(n, 0, -1):
        v = (-1) ** m * c[n - m]
        if v != 0: return m, v
    return 0, Fr(0)
n_ = sp.Symbol('n')
def polyfit(vals):          # Newton, points n = 0..len-1
    n = len(vals); xs = list(range(n)); dd = [Fr(v) for v in vals]; coef = [dd[0]]
    for j in range(1, n):
        dd = [(dd[i + 1] - dd[i]) / (xs[i + j] - xs[i]) for i in range(len(dd) - 1)]; coef.append(dd[0])
    P = sp.Integer(0); basis = sp.Integer(1)
    for j in range(n):
        P += sp.Rational(coef[j].numerator, coef[j].denominator) * basis; basis *= (n_ - j)
    return sp.Poly(sp.expand(P), n_)

# ---------------------------------------------------------------- E8: Coxeter elements, orbit, vectors u
C8 = np.array(e8.CARTAN, dtype=np.int64); C8o = O(C8.tolist())
THETA = np.array(e8.THETA, dtype=np.int64)
def Sm(G, i):
    M = np.eye(len(G), dtype=np.int64); M[i - 1, :] -= G[i - 1]; return M
def wordM(G, ws):
    M = np.eye(len(G), dtype=np.int64)
    for k in ws: M = Sm(G, k) @ M
    return M
def cart(n):
    G = 2 * np.eye(n, dtype=np.int64)
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]: G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G
def bip_classes(n):
    G = cart(n); dist = {4: 0}; fr = [4]
    while fr:
        nx = []
        for u in fr:
            for v in range(1, n + 1):
                if v != u and G[u - 1, v - 1] == -1 and v not in dist: dist[v] = dist[u] + 1; nx.append(v)
        fr = nx
    return [k for k in range(1, n + 1) if dist[k] % 2 == 0], [k for k in range(1, n + 1) if dist[k] % 2 == 1]
def bip(n):
    G = cart(n); A, B = bip_classes(n); return wordM(G, B) @ wordM(G, A)
assert (cart(8) == C8).all()
COX = {"bip": bip(8), "out": wordM(C8, [4, 2, 3, 5, 1, 6, 7, 8])}
def orbit(c):
    v = THETA.copy(); out = []
    for k in range(30): out.append(v.copy()); v = c @ v
    return out
RHO = {name: orbit(c) for name, c in COX.items()}
for name, r in RHO.items():
    assert all((r[(k + 15) % 30] == -r[k]).all() for k in range(30)), name
GAMMA = np.array([1, 2, 2, 3, 2, 2, 1, 1]); BVEC = np.array([3, 6, 8, 15, 10, 6, 3, 1])
ALPHA4 = np.eye(8, dtype=np.int64)[3]
WEYL = np.rint(np.linalg.solve(C8.astype(float), np.ones(8))).astype(np.int64)
assert (C8 @ WEYL == 1).all()
def ulist(name):
    d = {"theta": THETA, "gamma": GAMMA, "b": BVEC, "alpha4": ALPHA4, "weyl": WEYL}
    for m in range(1, 15): d[f"rho{m}"] = RHO[name][m]
    return d
ULIST = {name: ulist(name) for name in COX}
WINDOWS = (11, 20, 28)

def G_of(rhos, k, w=None):
    G = np.zeros((8, 8), dtype=object)
    for j in range(k):
        v = rhos[j % 30]; wj = 1 if w is None else w(j)
        if wj: G = G + wj * np.outer(v, v).astype(object)
    return G
def Vk(rhos, k, w=None): return det_int((C8o @ G_of(rhos, k, w)).tolist())
def ip8(x, y): return int(np.asarray(x) @ C8 @ np.asarray(y))

def perp_parts(G, u):
    """G = sum rho rho^T (coordinates). Returns rank d, D7 (7-dim count, orthonormal basis of u-perp), m_uu (1-dim part), <u,u>."""
    u = O([Fr(int(x)) for x in u]); f = C8o @ u; nn = sum(f[i] * u[i] for i in range(8))
    P = O([[Fr(int(i == j)) - u[i] * f[j] / nn for j in range(8)] for i in range(8)])
    Gp = P @ G @ P.T
    cp = charpoly_frac(C8o @ Gp)
    assert cp[0] == 0                      # u-perp is 7-dimensional: e_8 = 0
    D7 = cp[1] * (-1) ** 7                 # e_7 (zero when the vectors span less than 7 dimensions)
    d = 7 if D7 != 0 else 6
    m_uu = (f @ G @ f) / nn
    return d, D7, m_uu, nn
def D7_basis_method(vs, u):   # independent check
    u = sp.Matrix([int(x) for x in u]); f = sp.Matrix(C8.tolist()) * u
    ns = f.T.nullspace(); B = sp.Matrix.hstack(*ns); Cm = sp.Matrix(C8.tolist()); Gu = B.T * Cm * B
    S = sp.zeros(7, 7)
    for v in vs:
        y = Gu.inv() * B.T * Cm * sp.Matrix([int(x) for x in v]); S += y * y.T
    return Gu.det() * S.det()

SEQ_NAMES = ["D7", "H", "m1", "S7", "Nsgn", "Nsgnb", "Navoid", "Ndiff"]
def line_sign(rhos, u):
    f = C8 @ np.asarray(u); return [int(np.sign(int(f @ rhos[j]))) for j in range(15)]
def family_at(rhos, u, k):
    G = G_of(rhos, k); V = Fr(det_int((C8o @ G).tolist()))
    d, D7, m1, nn = perp_parts(G, u)
    assert d == 7, (d, k)
    sg = line_sign(rhos, u)
    Nsg = Fr(Vk(rhos, k, lambda j: sg[j % 15] if sg[j % 15] != 0 else 1))
    Nsb = Fr(Vk(rhos, k, lambda j: 1 if sg[j % 15] != 0 else -1))
    Nav = Fr(Vk(rhos, k, lambda j: 1 if sg[j % 15] != 0 else 0))
    return dict(V=V, D7=D7, H=V / D7 if D7 else None, m1=m1, S7=V / m1 if m1 else None, Nsgn=Nsg, Nsgnb=Nsb, Navoid=Nav, Ndiff=2 * Nav - V)
def cand_count_list():
    return [(cn, un, sq, mode) for cn in COX for un in ULIST[cn] for sq in SEQ_NAMES for mode in ("pure", "mixed")]

if STAGE == "list":
    L = cand_count_list()
    say("E8 day-orbit candidates: Coxeter elements", list(COX), "x u per element", len(ULIST['bip']), "x sequences", len(SEQ_NAMES), "x modes 2 =", len(L))
    sys.exit()

if STAGE == "compute":
    RES = {}
    say(f"Run 1880. Stage {STAGE}. Coxeter elements: bip = bipartite, out = outward (node order 4,2,3,5,1,6,7,8, the tick's c8).")
    say("-- base counts (check): V_11, V_20, V_28 for both Coxeter elements")
    base = {}
    for cn in COX:
        base[cn] = {k: Vk(RHO[cn], k) for k in WINDOWS}
        say(f"  {cn}: V_11, V_20, V_28 =", [base[cn][k] for k in WINDOWS])
    RES["base"] = {cn: {str(k): str(v) for k, v in d.items()} for cn, d in base.items()}
    assert base["bip"] == {11: 80, 20: 16625, 28: 278208}

    Gchk = G_of(RHO["bip"], 20); dchk, D7chk, m1chk, _ = perp_parts(Gchk, THETA)
    alt = D7_basis_method([RHO["bip"][j % 30] for j in range(20)], THETA)
    say("-- check of the 7-part by a second method (basis of theta-perp, k = 20):", D7chk, alt, "equal:", Fr(D7chk) == Fr(int(alt.p), int(alt.q)))
    RES["check_D7"] = [str(D7chk), str(alt)]

    CLASSES = list(range(15)); NPTS = 10
    SEQ_POLY = ["V", "D7", "m1", "Navoid", "Nsgn", "Nsgnb"]
    polyres = {}; t1 = time.time()
    for cn in COX:
        for un, u in ULIST[cn].items():
            sg = line_sign(RHO[cn], u); per_class = {}
            for r in CLASSES:
                vals = {s: [] for s in SEQ_POLY}
                for n in range(NPTS):
                    k = 15 * n + r; G = G_of(RHO[cn], k)
                    vals["V"].append(Fr(det_int((C8o @ G).tolist())))
                    d, D7, m1, _ = perp_parts(G, u); vals["D7"].append(D7); vals["m1"].append(m1)
                    vals["Navoid"].append(Fr(Vk(RHO[cn], k, lambda j: 1 if sg[j % 15] != 0 else 0)))
                    vals["Nsgn"].append(Fr(Vk(RHO[cn], k, lambda j: sg[j % 15] if sg[j % 15] != 0 else 1)))
                    vals["Nsgnb"].append(Fr(Vk(RHO[cn], k, lambda j: 1 if sg[j % 15] != 0 else -1)))
                per_class[r] = {s: polyfit(vals[s]) for s in SEQ_POLY}
            polyres[(cn, un)] = per_class
        say(f"  polynomial fits done for {cn} ({time.time()-t1:.0f}s)")
    def deg_of(P): return -1 if P.is_zero else P.degree()
    summary_poly = {}
    for (cn, un), pcl in polyres.items():
        div_D7 = []; div_m1 = []
        for r in CLASSES:
            V = pcl[r]["V"]; D7 = pcl[r]["D7"]; m1 = pcl[r]["m1"]
            div_D7.append(bool(not D7.is_zero and sp.div(V, D7)[1].is_zero)); div_m1.append(bool(not m1.is_zero and sp.div(V, m1)[1].is_zero))
        summary_poly[(cn, un)] = dict(degD7=[deg_of(pcl[r]["D7"]) for r in CLASSES], degm1=[deg_of(pcl[r]["m1"]) for r in CLASSES], divD7=sum(div_D7), divm1=sum(div_m1),
                                      divD7_classes=[r for r in CLASSES if div_D7[r]], divm1_classes=[r for r in CLASSES if div_m1[r]],
                                      degNavoid=[deg_of(pcl[r]["Navoid"]) for r in CLASSES], degNsgn=[deg_of(pcl[r]["Nsgn"]) for r in CLASSES],
                                      degNsgnb=[deg_of(pcl[r]["Nsgnb"]) for r in CLASSES], degV=[deg_of(pcl[r]["V"]) for r in CLASSES])
    say("-- class polynomials in n (k = 15 n + r), 10 points each (degree <= 8 is then checked by the tenth point; a degree 9 would show):")
    for (cn, un), s in summary_poly.items():
        say(f"   ({cn},{un}): deg D7 over r=0..14 {s['degD7']} | D7 divides V in {s['divD7']}/15 {s['divD7_classes']} | deg m1 {sorted(set(s['degm1']))}, m1 divides V in {s['divm1']}/15 {s['divm1_classes']} | deg Navoid {sorted(set(s['degNavoid']))}, Nsgn {sorted(set(s['degNsgn']))}, Nsgnb {sorted(set(s['degNsgnb']))}, V {sorted(set(s['degV']))}")
    RES["poly_summary"] = {f"{cn}:{un}": s for (cn, un), s in summary_poly.items()}
    for r in (5, 11, 13):
        pc = polyres[("bip", "theta")][r]
        say(f"   (bip,theta) r={r}: V = {sp.factor(pc['V'].as_expr())};  D7 = {sp.factor(pc['D7'].as_expr())};  m1 = {sp.factor(pc['m1'].as_expr())}")
        RES.setdefault("theta_polys", {})[str(r)] = dict(V=str(sp.factor(pc['V'].as_expr())), D7=str(sp.factor(pc['D7'].as_expr())), m1=str(sp.factor(pc['m1'].as_expr())))

    say("-- sides: eigenvalues of A^-1 B_r (A = sum over the fifteen lines, B_r over the first r); overlap of u with a side's eigenspace in the A-metric (1 = u lies in it)")
    side_res = {}
    for cn in COX:
        A = sp.Matrix(G_of(RHO[cn], 15).tolist())
        for r in (5, 11, 13):
            Br = sp.Matrix(G_of(RHO[cn], r).tolist())
            lam = sorted((A.inv() * Br).eigenvals().items())
            spaces = {}
            for l, mult in lam:
                ns = (Br - l * A).nullspace(); assert len(ns) == mult, (cn, r, l, len(ns), mult)
                spaces[l] = sp.Matrix.hstack(*ns)
            say(f"  {cn} r={r}: sides lambda (multiplicity) {[(str(l), m) for l, m in lam]}")
            for un, u in ULIST[cn].items():
                fu = sp.Matrix((C8 @ np.asarray(u)).tolist()); den = (fu.T * A * fu)[0]
                ov = {l: ((fu.T * A * Vl) * (Vl.T * A * Vl).inv() * (Vl.T * A * fu))[0] / den for l, Vl in spaces.items()}
                assert sum(ov.values()) == 1
                best = max(ov.items(), key=lambda kv: kv[1])
                side_res[f"{cn}:{un}:{r}"] = dict(lams=[(str(l), m) for l, m in lam], best_lambda=str(best[0]), best_overlap=str(best[1]), best_overlap_f=float(best[1]), overlaps={str(l): str(o) for l, o in ov.items()})
    for key, d in side_res.items():
        cn, un, r = key.split(":")
        if un in ("theta", "gamma", "b", "alpha4", "weyl"):
            say(f"   {key}: best side lambda = {d['best_lambda']}, overlap {d['best_overlap']} ({d['best_overlap_f']:.4f})")
    exact1 = [k for k, d in side_res.items() if d["best_overlap_f"] > 0.9999999]
    nonone = [(k, d["best_overlap_f"]) for k, d in side_res.items() if d["best_overlap_f"] <= 0.9999999]
    mx = max(nonone, key=lambda t: t[1])
    say("   overlap exactly 1 (u inside one side's eigenspace) for:", exact1, "; largest overlap otherwise:", mx)
    RES["sides"] = side_res

    say("-- window values: 7-part D7, 1-part H = V/D7 (and m1, S7 = V/m1) at k = 11, 20, 28 with ratios 20/11, 28/20, 28/11")
    fam = {}
    for cn in COX:
        for un, u in ULIST[cn].items(): fam[(cn, un)] = {k: family_at(RHO[cn], u, k) for k in WINDOWS}
    for (cn, un), d in fam.items():
        if un in ("theta", "gamma", "b", "alpha4", "weyl") or (cn == "bip" and un in ("rho1", "rho7")):
            for sq in ("D7", "H", "m1", "S7"):
                v = [d[k][sq] for k in WINDOWS]
                say(f"   ({cn},{un}) {sq:3s}: {[float(x) for x in v]}   ratios = {[float(v[1]/v[0]), float(v[2]/v[1]), float(v[2]/v[0])]}")
    RES["fam"] = {f"{cn}:{un}": {str(k): {s: (str(x) if x is not None else None) for s, x in dd.items()} for k, dd in d.items()} for (cn, un), d in fam.items()}
    fu = O((C8 @ THETA).tolist()); nn = ip8(THETA, THETA); Cu = C8o - 2 * np.outer(fu, fu) / nn
    flip = [det_frac((Cu @ G_of(RHO['bip'], k)).tolist()) / det_int((C8o @ G_of(RHO['bip'], k)).tolist()) for k in WINDOWS]
    say("-- the form with theta made time-like, C_u = C - 2 (Cu)(Cu)^T/<u,u>: det(C_u G_k)/det(C G_k) at k = 11, 20, 28:", [str(x) for x in flip])
    RES["flip"] = [str(x) for x in flip]

    # ============================ PART 2
    say("\n== PART 2: the count carried to the eight links")
    seen = set(); stack = [tuple(int(i == j) for i in range(8)) for j in range(8)]
    while stack:
        v = stack.pop()
        if v in seen: continue
        seen.add(v)
        for i in range(8):
            w = list(v); w[i] -= int(np.array(v) @ C8[i]); stack.append(tuple(w))
    R240a = np.array(sorted(seen), dtype=np.int64); assert len(R240a) == 240
    PRm = R240a @ C8 @ R240a.T
    def a7_from_perp(u, rng):
        f = C8 @ np.asarray(u); perp = [i for i in range(240) if int(R240a[i] @ f) == 0]
        adj = {i: [j for j in perp if PRm[i, j] == -1] for i in perp}
        while True:
            ch = [rng.choice(perp)]
            while len(ch) < 7:
                cand = [j for j in adj[ch[-1]] if all(PRm[j, k] == 0 for k in ch[:-1])]
                if not cand: break
                ch.append(rng.choice(cand))
            if len(ch) == 7: return len(perp), [R240a[i] for i in ch]
    def objects8(chain):
        e = [sum((8 - (k + 1)) * chain[k] for k in range(7))]
        for i in range(7): e.append(e[-1] - 8 * chain[i])
        return np.array(e, dtype=np.int64)
    rng = random.Random(1880)
    FJ = O([[Fr(0) if i == j else Fr(-1) for j in range(8)] for i in range(8)])     # Gram of the eight links, 1 - J
    def S_phi(Eobj, k):
        S = O([[Fr(0)] * 8 for _ in range(8)])
        for j in range(k):
            c = O([Fr(int(RHO["bip"][j % 30] @ C8 @ Eobj[i]), 8) for i in range(8)]); S = S + np.outer(c, c)
        return S
    part2 = {}
    for un in ("theta", "gamma"):
        nperp, ch = a7_from_perp(ULIST["bip"][un], rng); Eobj = objects8(ch)
        gram = Eobj @ C8 @ Eobj.T
        assert all(gram[i, j] == (56 if i == j else -8) for i in range(8) for j in range(8))
        outs = []
        for k in WINDOWS:
            d, val = pseudo_det(FJ @ S_phi(Eobj, k)); D7 = fam[("bip", un)][k]["D7"]
            outs.append((k, d, str(val), str(D7), bool(val == D7)))
        say(f"  phi from an A7 of {un}-perp ({nperp} roots): (k, rank, det((1-J) sum phi phi^T), D7, equal) =", outs)
        part2[un] = outs
    RES["phi_counts"] = part2
    eq_all = True
    for un in ("theta", "gamma"):
        for _ in range(6):
            nperp, ch = a7_from_perp(ULIST["bip"][un], rng); Eobj = objects8(ch)
            eq_all &= (pseudo_det(FJ @ S_phi(Eobj, 20))[1] == fam[("bip", un)][20]["D7"])
    say("  six more random A7s each for theta and gamma, k = 20: all equal to D7:", eq_all)
    RES["phi_all_A7_equal"] = eq_all

    say("-- vectors (rho_j, g_j n_*) with g_j = <rho_j, theta>, the tick's bit sent to a link; pseudo-determinant in the form of E8 + links (rank, value)")
    Gc = O([[0] * 16 for _ in range(16)])
    for i in range(8):
        for j in range(8): Gc[i, j] = int(C8[i, j])
    for i in range(8):
        for j in range(8): Gc[8 + i, 8 + j] = 0 if i == j else -1
    SEQ_LINK = {}
    for mode in ("n1", "cyc", "N8"):
        vals = {}
        for k in (8, 11, 15, 20, 28, 30):
            if mode == "N8":
                S = O([[Fr(0)] * 9 for _ in range(9)]); Gm = O([[Fr(0)] * 9 for _ in range(9)])
                for i in range(8):
                    for j in range(8): Gm[i, j] = Fr(int(C8[i, j]))
                Gm[8, 8] = Fr(-7, 8)         # m = N_8/8 has norm -56/64
                for j in range(k):
                    v = [int(x) for x in RHO["bip"][j % 30]] + [ip8(RHO["bip"][j % 30], THETA)]; S = S + np.outer(O(v), O(v))
                vals[k] = pseudo_det(Gm @ S)
            else:
                S = O([[0] * 16 for _ in range(16)])
                for j in range(k):
                    g = ip8(RHO["bip"][j % 30], THETA); y = [0] * 8; y[0 if mode == "n1" else j % 8] = g
                    v = [int(x) for x in RHO["bip"][j % 30]] + y; S = S + np.outer(O(v), O(v))
                vals[k] = pseudo_det(Gc @ S)
        SEQ_LINK[mode] = vals
        say(f"   bit on {mode}:", {k: (v[0], str(v[1])) for k, v in vals.items()})
    RES["link_vec"] = {m: {str(k): [v[0], str(v[1])] for k, v in d.items()} for m, d in SEQ_LINK.items()}

    # ============================ PART 3
    say("\n== PART 3: E16's own orbits")
    t3 = time.time(); C16 = cart(16)
    def link16(j):
        v = [0] * 16
        for i in range(8): v[i] = -int(THETA[i])
        for k in range(9, 9 + j): v[k - 1] = -1
        return v
    cols = [[1 if i == k else 0 for i in range(16)] for k in range(8)] + [link16(j) for j in range(1, 9)]
    Bm = sp.Matrix(cols).T; Binv = Bm.inv(); assert all(x == int(x) for x in Binv)
    Bn = O(Bm.tolist()); Binv_n = O([[int(x) for x in r] for r in Binv.tolist()])
    G16 = Bn.T @ O(C16.tolist()) @ Bn
    assert all(G16[i, j] == (C8[i, j] if i < 8 and j < 8 else ((0 if i == j else -1) if i >= 8 and j >= 8 else 0)) for i in range(16) for j in range(16))
    say("  split basis (E8, n_1..n_8) of E16 is unimodular with Gram diag(C8, 1 - J): True")
    Wm = O(ln9.W_MAT.astype(np.int64).tolist()); I16 = O(np.eye(16, dtype=np.int64).tolist())
    def build_T(j):          # copied from batch12 B6: T_j = S_(theta + n_j) o diag(s_theta W, 1)
        u = O([0] * 16); u[:8] = O(THETA.tolist()); u[8 + j] = 1
        Su = I16 - np.outer(u, G16 @ u)
        s_rc = O(np.eye(8, dtype=np.int64).tolist()) - np.outer(O(THETA.tolist()), C8o @ O(THETA.tolist()))
        D = I16.copy(); D[:8, :8] = s_rc @ Wm
        return Su @ D
    TJ = [build_T(j) for j in range(8)]
    assert all(((T.T @ G16 @ T) == G16).all() for T in TJ)
    say("  T_j (j = 1..8) are isometries of E16's form: True")
    Pall = TJ[0]
    for j in range(1, 8): Pall = TJ[j] @ Pall
    M16 = O(bip(16).tolist()); Mc = Binv_n @ M16 @ Bn
    assert ((Mc.T @ G16 @ Mc) == G16).all()
    rho16 = max(abs(np.linalg.eigvals(bip(16).astype(float))))
    say(f"  E16 Coxeter element (bipartite): spectral radius {rho16:.6f}"); RES["rho16"] = float(rho16)
    NK = 120
    FJi = O([[0 if i == j else -1 for j in range(8)] for i in range(8)])
    def counts_of_orbit(M, x0, nk=NK):
        S = O([[0] * 16 for _ in range(16)]); x = x0.copy(); V16 = [0]; V8 = [0]; VL = [0]
        for k in range(1, nk + 1):
            S = S + np.outer(x, x); x = M @ x
            V16.append(det_int((G16 @ S).tolist())); V8.append(det_int((C8o @ S[:8, :8]).tolist())); VL.append(det_int((FJi @ S[8:, 8:]).tolist()))
        return dict(V16=V16, V8=V8, VL=VL)
    x_theta = O([int(t) for t in THETA] + [0] * 8); x_n1 = O([0] * 8 + [1] + [0] * 7)
    ORB = {"T1_theta": (TJ[0], x_theta), "P8_theta": (Pall, x_theta), "T1_n1": (TJ[0], x_n1), "P8_n1": (Pall, x_n1), "Cox16_theta": (Mc, x_theta), "Cox16_n1": (Mc, x_n1)}
    E16SEQ = {}
    for name, (M, x0) in ORB.items():
        s = E16SEQ[name] = counts_of_orbit(M, x0)
        fz = lambda q: next((k for k, v in enumerate(q) if v), None)
        say(f"  {name}: first nonzero k: V16 {fz(s['V16'])}, V8 {fz(s['V8'])}, VL {fz(s['VL'])}; signs V16 {sorted(set(int(np.sign(v)) for v in s['V16'] if v))}, V8 {sorted(set(int(np.sign(v)) for v in s['V8'] if v))}, VL {sorted(set(int(np.sign(v)) for v in s['VL'] if v))}; V8 at 11,20,28 {[s['V8'][k] for k in WINDOWS]}; VL at 11,20,28 {[s['VL'][k] for k in WINDOWS]}; V16 at 20,28,40 {[s['V16'][k] for k in (20,28,40)]}")
    say(f"  ({time.time()-t3:.0f}s)")
    def class_degrees(seq, period, k0):
        out = {}
        for r in range(period):
            vals = [seq[k] for k in range(k0, NK + 1) if k % period == r]
            if len(vals) >= 4: P = polyfit([Fr(v) for v in vals]); out[r] = -1 if P.is_zero else P.degree()
        return out
    for name in ("T1_theta", "P8_theta"):
        for key in ("V8", "VL"):
            for per in (30, 15):
                degs = class_degrees(E16SEQ[name][key], per, 8)
                say(f"   {name} {key}: classes mod {per}: degree of the polynomial through all points of a class (npts = {min(len([k for k in range(8, NK+1) if k % per == r]) for r in range(per))}-{max(len([k for k in range(8, NK+1) if k % per == r]) for r in range(per))}; degree = npts-1 means NOT polynomial of lower degree): {sorted(set(degs.values()))}")
    RES["E16_seq"] = {n: {k: [str(v) for v in s] for k, s in d.items()} for n, d in E16SEQ.items()}

    Sm16 = [O(Sm(C16, i).tolist()) for i in range(1, 17)]
    def random_isometry(rg, nperm):      # product of nperm random orderings of ALL sixteen simple reflections (nperm = 1: a random Coxeter element)
        M = I16.copy()
        for _ in range(nperm):
            order = list(range(16)); rg.shuffle(order)
            for i in order: M = Sm16[i] @ M
        return Binv_n @ M @ Bn
    NNULL = 200; rg = random.Random(18800); NULLSEQ = []; t4 = time.time()
    for t in range(NNULL):
        NULLSEQ.append(counts_of_orbit(random_isometry(rg, 1 if t < 100 else 3), x_theta))
        if t % 50 == 0: say(f"   null orbit {t} done ({time.time()-t4:.0f}s)")
    RES["null_E16_seq"] = [{k: [str(v) for v in s] for k, s in d.items()} for d in NULLSEQ]

    say("-- random-u null for the E8 family (windows only)")
    rgu = random.Random(18801); NU = 300; null_fam = []
    for t in range(NU):
        while True:
            u = np.array([rgu.randint(-6, 6) for _ in range(8)])
            if ip8(u, u) > 0: break
        try: null_fam.append({str(k): {s: (str(x) if x is not None else None) for s, x in family_at(RHO["bip"], u, k).items()} for k in WINDOWS})
        except AssertionError: pass
    say(f"   {len(null_fam)} random u evaluated"); RES["null_fam"] = null_fam
    RES["E8cand_count"] = len(cand_count_list()); RES["time"] = time.time() - T0
    json.dump(RES, open(HERE + "/results_compute.json", "w"))
    open(HERE + "/out_compute.txt", "w").write("\n".join(OUT))
    say(f"compute stage finished in {time.time()-T0:.0f}s")

if STAGE == "score":
    RES = json.load(open(HERE + "/results_compute.json"))
    me = Fr(str(json.load(open(HERE + "/pdg_S004M.json"))["pdg_values"][0]["value"])) / Fr(str(json.load(open(HERE + "/pdg_S003M.json"))["pdg_values"][0]["value"]))
    te = Fr(str(json.load(open(HERE + "/pdg_S035M.json"))["pdg_values"][0]["value"])) / Fr(str(json.load(open(HERE + "/pdg_S003M.json"))["pdg_values"][0]["value"]))
    MUE, TAUE = float(me), float(te); TAUMU = TAUE / MUE
    say(f"measured (PDG API, 2026 edition: e 0.51099895069, mu 105.6583755, tau 1776.93246513409 MeV): mu/e = {MUE:.6f}, tau/e = {TAUE:.4f}, tau/mu = {TAUMU:.4f}")
    def rel(x, ref): return float("inf") if (x is None or x <= 0) else abs(x / ref - 1)
    def cand_miss(vals, mode):    # vals = {11: X11, 20: X20, 28: X28} floats
        x11, x20, x28 = vals
        if mode == "pure":
            a, b = rel(x20 / x11 if x11 else None, MUE), rel(x28 / x11 if x11 else None, TAUE)
        else:
            a, b = rel(x20 / 80.0, MUE) if x20 else float("inf"), rel(278208.0 / x20 if x20 > 0 else None, TAUMU)
        return a, b, max(a, b)
    FAM = RES["fam"]; rows = []
    for key, d in FAM.items():
        cn, un = key.split(":")
        for sq in SEQ_NAMES:
            vals = [float(Fr(d[str(k)][sq])) for k in WINDOWS]
            for mode in ("pure", "mixed"):
                a, b, m = cand_miss(vals, mode); rows.append((m, a, b, cn, un, sq, mode, vals))
    rows.sort(key=lambda r: r[0])
    say(f"-- E8-family candidates: {len(rows)} (look-elsewhere count; V itself: mu/e miss {rel(16625/80, MUE):.3e}, tau/e miss {rel(278208/80, TAUE):.3e}, tau/mu miss {rel(278208/16625, TAUMU):.3e})")
    say("   best 10 (max of the two relative misses; mixed: ends from V; for mixed the tau/e miss of V, 1.2e-4, is common to all):")
    for r in rows[:10]: say(f"   miss {r[0]:.3e} (mu/e {r[1]:.3e}, second {r[2]:.3e}) {r[3]},{r[4]},{r[5]},{r[6]}  X11,X20,X28 = {[round(x, 4) for x in r[7]]}")
    for thr in (1e-2, 5e-3, 1e-3):
        say(f"   candidates with both misses <= {thr:g}: {sum(1 for r in rows if r[0] <= thr)}")
    say("   those within 1e-2:", [(r[3], r[4], r[5], r[6], f"{r[0]:.2e}") for r in rows if r[0] <= 1e-2][:20])
    mixed_mu = sorted(((r[1], r[3], r[4], r[5]) for r in rows if r[6] == "mixed"))[:5]
    say("   best five by mu/e alone, mixed mode (middle replaced, ends fixed):", [(f"{a:.2e}", c, u, s) for a, c, u, s in mixed_mu])
    # random-u null: per u best of 16
    best_null = []
    for d in RES["null_fam"]:
        bm = float("inf")
        for sq in SEQ_NAMES:
            vals = [float(Fr(d[str(k)][sq])) for k in WINDOWS]
            for mode in ("pure", "mixed"): bm = min(bm, cand_miss(vals, mode)[2])
        best_null.append(bm)
    best_null.sort(); N = len(best_null)
    real_by_u = {}
    for r in rows: real_by_u[(r[3], r[4])] = min(real_by_u.get((r[3], r[4]), 9), r[0])
    say(f"-- null: {N} random lines u; best-of-16 miss quantiles 1%, 10%, 50%: {best_null[N//100]:.3e}, {best_null[N//10]:.3e}, {best_null[N//2]:.3e}")
    for thr in (1e-2, 5e-3, 1e-3):
        p = sum(1 for x in best_null if x <= thr) / N
        say(f"   P(best of a random line's 16 <= {thr:g}) = {p:.3f}; for the 38 lines tried at least one: {1-(1-p)**38:.3f}; real lines with best <= {thr:g}: {sum(1 for v in real_by_u.values() if v <= thr)} of 38")
    RES_S = {"MUE": MUE, "TAUE": TAUE, "n_cand_E8": len(rows), "best10": [(r[0], r[1], r[2], r[3], r[4], r[5], r[6]) for r in rows[:10]]}
    # link candidates
    LV = RES["link_vec"]
    for mode in ("N8", "cyc"):
        v = [float(Fr(LV[mode][str(k)][1])) for k in WINDOWS]; v = [abs(x) for x in v]
        for md in ("pure", "mixed"):
            a, b, m = cand_miss(v, md); say(f"   link candidate bit on {mode}, {md}: |X| at 11,20,28 = {v}; misses {a:.3e}, {b:.3e}")
    # E8 day-orbit V itself over k, for the scan reference
    VE8 = [0] * 8 + [Vk(RHO["bip"], k) for k in range(8, 121)]
    def scan(seq, lo=1):
        L = np.array([math.log(abs(int(v))) if int(v) != 0 else np.nan for v in seq]); n = len(L)
        ok = np.where(~np.isnan(L))[0]; ok = ok[ok >= lo]
        La = L[ok]; m = len(ok)
        if m < 3: return None, 0
        r1 = np.exp(La[None, :, None] - La[:, None, None]); r2 = np.exp(La[None, None, :] - La[:, None, None])   # [a, b, c]
        idx = np.indices((m, m, m)); valid = (idx[0] < idx[1]) & (idx[1] < idx[2])
        miss = np.maximum(np.abs(r1 / MUE - 1), np.abs(r2 / TAUE - 1)); miss = np.where(valid, miss, np.inf)
        flat = np.argsort(miss, axis=None)[:5]; best = []
        for f in flat:
            a, b, c = np.unravel_index(f, miss.shape); best.append((float(miss[a, b, c]), int(ok[a]), int(ok[b]), int(ok[c])))
        return best, int(valid.sum())
    b, nt = scan(VE8, 8)
    say(f"-- scan of the day's own V_k (k = 8..120) as a reference: {nt} triples; best five (miss, a, b, c): {[(round(x[0], 5), *x[1:]) for x in b]}")
    E16 = RES["E16_seq"]; real_best = {}
    tot_triples = 0
    for name, d in E16.items():
        for key in ("V16", "V8", "VL"):
            seq = [int(x) for x in d[key]]
            b, nt = scan(seq, 1)
            if b is None: say(f"   {name} {key}: fewer than 3 nonzero values"); continue
            tot_triples += nt
            real_best[(name, key)] = b[0][0]
            say(f"   {name} {key}: {nt} triples; best five (miss, a, b, c): {[(round(x[0], 4), *x[1:]) for x in b]}")
    say(f"   total triples scanned in the real E16 sequences: {tot_triples} over {len(real_best)} sequences")
    per_orbit = {}
    for (name, key), v in real_best.items(): per_orbit[name] = min(per_orbit.get(name, 9), v)
    say("   best miss per orbit (best of the three counts):", {k: round(v, 4) for k, v in per_orbit.items()})
    nullbest = []; nullA = []; nullB = []
    for ti, d in enumerate(RES["null_E16_seq"]):
        bm = 9
        for key in ("V16", "V8", "VL"):
            b, nt = scan([int(x) for x in d[key]], 1)
            if b: bm = min(bm, b[0][0])
        nullbest.append(bm); (nullA if ti < 100 else nullB).append(bm)
    for nm, lst in (("A: 100 random Coxeter elements of E16 (one random ordering of the 16 reflections)", nullA), ("B: 100 products of three random orderings (length 48)", nullB)):
        ls = sorted(lst); say(f"-- null {nm}: orbit of (theta,0), best-of-three miss quantiles 1%, 10%, 50%, 90%: {ls[len(ls)//100]:.4f}, {ls[len(ls)//10]:.4f}, {ls[len(ls)//2]:.4f}, {ls[9*len(ls)//10]:.4f}; orbits with no triple (rank-deficient): {sum(1 for x in ls if x == 9)}")
    nullbest.sort(); NN = len(nullbest)
    say(f"-- null: {NN} random isometries of E16 (40 reflections) acting on (theta, 0); best-of-three miss quantiles 1%, 10%, 50%, 90%: {nullbest[NN//100]:.4f}, {nullbest[NN//10]:.4f}, {nullbest[NN//2]:.4f}, {nullbest[9*NN//10]:.4f}")
    for orb, v in per_orbit.items():
        say(f"   real {orb}: best miss {v:.4f}; fraction of null orbits at least as good: {sum(1 for x in nullbest if x <= v)/NN:.3f}")
    RES_S["per_orbit"] = per_orbit; RES_S["null_E16_quantiles"] = [nullbest[NN//100], nullbest[NN//10], nullbest[NN//2], nullbest[9*NN//10]]
    RES_S["null_E8_quantiles"] = [best_null[N//100], best_null[N//10], best_null[N//2]]
    json.dump(dict(RES_S, poly_summary=RES.get("poly_summary"), theta_polys=RES.get("theta_polys"), base=RES["base"], phi_counts=RES["phi_counts"], phi_all_A7_equal=RES["phi_all_A7_equal"], flip=RES["flip"], link_vec=RES["link_vec"], rho16=RES["rho16"], sides=RES["sides"]), open(HERE + "/results.json", "w"), indent=1)
    open(HERE + "/out_score.txt", "w").write("\n".join(OUT))
