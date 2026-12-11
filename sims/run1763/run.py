"""Run 1763: the Coxeter stretch lambda above E9: boost plane, angles, place vs E8 / null links, expansion test.
Exact integers (python ints) for lattice work; mpmath 150 digits for eigenvectors/angles. Output: results.json"""
import sympy as sp, mpmath as mp, numpy as np, json, random, math, sys
from sympy.polys.matrices import DomainMatrix
mp.mp.dps = 150
X = sp.symbols('x')
OUT = {}
def P(*a): print(*a, flush=True)
def fl(v, d=12): return float(mp.nstr(v, d)) if not isinstance(v, (int, float)) else v

# ---------- lattice (Lean's labelling): chain 0..n-2, extra node n-1 hung on node 2 ----------
def cartan(n):
    C = np.zeros((n, n), dtype=object)
    for i in range(n): C[i, i] = 2
    for a, b in [(i, i+1) for i in range(n-2)] + [(2, n-1)]:
        C[a, b] = C[b, a] = -1
    return C
def refl(C, k):
    n = C.shape[0]; M = np.eye(n, dtype=object)
    M[k, :] = M[k, :] - C[k, :]
    return M
def coxeter(C, order):
    n = C.shape[0]; M = np.eye(n, dtype=object)
    for k in order: M = refl(C, k).dot(M)
    return M
def orders(n):
    # bipartite: colour by tree-distance parity from node 0
    adj = {i: [] for i in range(n)}
    for a, b in [(i, i+1) for i in range(n-2)] + [(2, n-1)]: adj[a].append(b); adj[b].append(a)
    d = {0: 0}; q = [0]
    for u in q:
        for v in adj[u]:
            if v not in d: d[v] = d[u]+1; q.append(v)
    ev = [i for i in range(n) if d[i] % 2 == 0]; od = [i for i in range(n) if d[i] % 2 == 1]
    return {"bipartite": ev + od, "plain 0..n-1": list(range(n)),
            "E8 first then tail": list(range(7)) + [n-1] + list(range(7, n-1))}
def charpoly(M):
    dm = DomainMatrix.from_Matrix(sp.Matrix(M.tolist())).convert_to(sp.ZZ)
    return sp.Poly(dm.charpoly(), X, domain=sp.ZZ)
def split_factors(cp):
    fac = sp.factor_list(cp.as_expr())[1]
    cyc, sal = [], None
    for f, e in fac:
        pf = sp.Poly(f, X)
        m = None
        for mm in range(1, 400):
            if sp.Poly(sp.cyclotomic_poly(mm, X), X) == pf: m = mm; break
        if m is not None: cyc.append((m, e))
        else: sal = pf
    return cyc, sal

def mpmat(M): return mp.matrix([[mp.mpf(int(x)) for x in row] for row in M])
def vec_ip(G, u, v): return (u.T * G * v)[0]
def eigvec(M, lam):
    n = M.rows
    A = M - (lam * (1 + mp.mpf(10)**-60)) * mp.eye(n)
    v = mp.matrix([1 + mp.mpf(i)/7 for i in range(n)])
    for _ in range(4):
        v = mp.lu_solve(A, v); v = v / mp.norm(v)
    return v

def null_links(n):
    # n_1 = delta of E9 (coeffs 2,4,6,5,4,3,2,1 on nodes 0..7, 3 on the extra node), n_k = n_{k-1} + e_{7+k-1}
    base = [2, 4, 6, 5, 4, 3, 2, 1] + [0]*(n-9) + [3]
    out = [list(base)]
    for k in range(1, n-8):
        v = list(out[-1]); v[7+k] += 1; out.append(v)
    return out

def analyse(n, orname, order, full=True, dps=150):
    mp.mp.dps = dps
    C = cartan(n); M = coxeter(C, order); G = mpmat(C); Mm = mpmat(M)
    cp = charpoly(M); cyc, sal = split_factors(cp)
    R = {"n": n, "order": orname, "charpoly": str(sp.factor(cp.as_expr())), "cyclotomic": cyc,
         "salem_degree": sal.degree()}
    # Salem roots
    co = [int(c) for c in sal.all_coeffs()]
    rts = mp.polyroots(co, maxsteps=3000, extraprec=3000)
    lam = max([r for r in rts if abs(mp.im(r)) < mp.mpf(10)**-50 and mp.re(r) > 1.0001], key=lambda r: mp.re(r)); lam = mp.re(lam)
    ang = sorted([mp.arg(r) / (2*mp.pi) for r in rts if abs(abs(r)-1) < mp.mpf(10)**-40 and mp.im(r) > 0])
    R["lambda"] = mp.nstr(lam, 40); R["log_lambda"] = mp.nstr(mp.log(lam), 40)
    R["angles_over_2pi"] = [mp.nstr(a, 32) for a in ang]
    vp = eigvec(Mm, lam); vm = eigvec(Mm, 1/lam)
    nn_p, nn_m, pm = vec_ip(G, vp, vp), vec_ip(G, vm, vm), vec_ip(G, vp, vm)
    resp = mp.norm(Mm*vp - lam*vp); resm = mp.norm(Mm*vm - vm/lam)
    # scale so that v+.v- = -1 (sign choice of v-)
    s = -1/pm; vm = vm * s; pm = -1
    R["resid_eig"] = [mp.nstr(resp, 3), mp.nstr(resm, 3)]
    R["v+.v+"] = mp.nstr(nn_p/mp.norm(vp)**2, 5); R["v-.v-"] = mp.nstr(nn_m/mp.norm(vm)**2, 5)
    R["v+.v- (v+ unit euclid, v- scaled to -1 pairing)"] = "-1"
    # plane signature and complement
    gram2 = mp.matrix([[nn_p, pm], [pm, vec_ip(G, vm, vm)]])
    ev2 = mp.eigsy(gram2, eigvals_only=True)
    R["plane_gram_eigs"] = [mp.nstr(e, 6) for e in ev2]
    # orthogonal complement of plane: nullspace of [vp^T G; vm^T G] -> basis, then signature of G there
    A = mp.matrix(2, n)
    for j in range(n):
        A[0, j] = (vp.T*G)[j]; A[1, j] = (vm.T*G)[j]
    # complement basis via QR-like: use SVD nullspace
    U, S, V = mp.svd_r(A, full_matrices=True)
    B = V[2:, :].T          # n x (n-2) orthonormal (euclid) basis of nullspace
    Gc = B.T * G * B
    eigsc = mp.eigsy(Gc, eigvals_only=True)
    R["complement_dim"] = n-2
    R["complement_min_eig"] = mp.nstr(min(eigsc), 6); R["complement_positive_definite"] = bool(min(eigsc) > 0)
    # T on complement: rotation? check orthogonality: T B = B R
    TB = Mm*B; Rm = mp.inverse(B.T*B)*(B.T*TB)   # coordinates
    Rg = Rm.T*Gc*Rm - Gc
    R["T_on_complement_isometry_err"] = mp.nstr(mp.norm(Rg), 3)
    rotev = mp.eig(Rm, left=False, right=False)
    R["complement_spectrum_modulus_max_dev"] = mp.nstr(max(abs(abs(e)-1) for e in rotev), 3)
    if not full: return R, locals()
    # ---------- (3) E8 / complement ----------
    e8 = list(range(7)) + [n-1]
    G8 = mp.matrix([[G[i, j] for j in e8] for i in e8])
    def parts(v):
        gv = G*v; rhs = mp.matrix([gv[i] for i in e8]); a = mp.lu_solve(G8, rhs)
        pe = mp.zeros(n, 1)
        for ii, i in enumerate(e8): pe[i] = a[ii]
        return pe, v - pe
    pe_p, c_p = parts(vp); pe_m, c_m = parts(vm)
    ip = lambda u, v: vec_ip(G, u, v)
    R["E8part_norm_v+"] = mp.nstr(ip(pe_p, pe_p), 12); R["compl_norm_v+"] = mp.nstr(ip(c_p, c_p), 12)
    R["E8part_norm_v-"] = mp.nstr(ip(pe_m, pe_m), 12); R["compl_norm_v-"] = mp.nstr(ip(c_m, c_m), 12)
    eps_E8 = ip(pe_p, pe_m)/pm; eps_c = ip(c_p, c_m)/pm
    R["pairing_share_E8"] = mp.nstr(eps_E8, 15); R["pairing_share_complement"] = mp.nstr(eps_c, 15)
    # null links
    L = null_links(n); Lm = [mp.matrix([mp.mpf(x) for x in l]) for l in L]
    q = len(L)
    gram = [[int((sum(L[i][a]*sum(int(C[a, b])*L[j][b] for b in range(n)) for a in range(n)))) for j in range(q)] for i in range(q)]
    R["null_links_gram_is_1_minus_J"] = all(gram[i][j] == (0 if i == j else -1) for i in range(q) for j in range(q))
    R["null_links_orth_E8"] = all(sum(int(C[a, b])*L[i][b] for b in range(n)) == 0 for i in range(q) for a in e8)
    # complement coordinates in link basis
    Nmat = mp.matrix(q, q)
    for i in range(q):
        for j in range(q): Nmat[i, j] = gram[i][j]
    def link_coords(c):
        rhs = mp.matrix([ip(Lm[i], c) for i in range(q)]); b = mp.lu_solve(Nmat, rhs)
        res = c - sum((b[i]*Lm[i] for i in range(q)), mp.zeros(n, 1))
        return b, mp.norm(res)
    bp, rp = link_coords(c_p); bm, rm_ = link_coords(c_m)
    R["link_basis_residual"] = [mp.nstr(rp, 3), mp.nstr(rm_, 3)]
    def tsplit(b):
        S = sum(b); mean = S/q
        spatial = [bi - mean for bi in b]
        # c = mean*w + sum(spatial_i n_i); norm: -(q-1)... use general form via Gram
        cc = (b.T*Nmat*b)[0]; ww = sum(Nmat[i, j] for i in range(q) for j in range(q))   # w.w
        tt = mean*mean*ww                       # time part norm (negative)
        ss = cc - tt                            # spatial part norm (>=0)
        return tt, ss
    tt, ss = tsplit(bp)
    R["v+ complement part in link basis (normalised to sum 1)"] = [mp.nstr(b/sum(bp), 10) for b in bp]
    R["v- complement part in link basis (normalised to sum 1)"] = [mp.nstr(b/sum(bm), 10) for b in bm]
    R["v+ compl: time-part norm, space-part norm, space/time"] = [mp.nstr(tt, 10), mp.nstr(ss, 10), mp.nstr(-ss/tt, 10)]
    tt2, ss2 = tsplit(bm)
    R["v- compl: time-part norm, space-part norm, space/time"] = [mp.nstr(tt2, 10), mp.nstr(ss2, 10), mp.nstr(-ss2/tt2, 10)]
    R["v+ complement sign (c.c)"] = "timelike" if ip(c_p, c_p) < 0 else ("null" if abs(ip(c_p, c_p)) < 1e-40 else "spacelike")
    R["v- complement sign (c.c)"] = "timelike" if ip(c_m, c_m) < 0 else ("null" if abs(ip(c_m, c_m)) < 1e-40 else "spacelike")
    # compressed map on complement: B = P_c T restricted to complement
    Bq = mp.matrix(q, q)
    for j in range(q):
        _, cj = parts(Mm*Lm[j]); bj, _ = link_coords(cj)
        for i in range(q): Bq[i, j] = bj[i]
    R["compressed_P_c_T_on_complement_eigs_abs"] = sorted([mp.nstr(abs(e), 10) for e in mp.eig(Bq, left=False, right=False)])
    # overlaps of v+ with each link
    R["n_i . v+ (v-=-1 norm)"] = [mp.nstr(ip(Lm[i], vp), 10) for i in range(q)]
    R["n_i . v-"] = [mp.nstr(ip(Lm[i], vm), 10) for i in range(q)]
    return R, locals()

def equidist(angs, Ns=(100, 1000, 10000, 100000), dig=300):
    mp.mp.dps = dig
    res = {}
    for j, a in enumerate(angs):
        a = mp.mpf(a)
        A = int(a * mp.mpf(2)**256); Mod = 2**256
        ks = np.arange(1, max(Ns)+1, dtype=object)
        fr = np.array([((k*A) % Mod) / Mod for k in range(1, max(Ns)+1)], dtype=np.float64)
        rows = {}
        for N in Ns:
            x = np.sort(fr[:N]); i = np.arange(1, N+1)
            Dstar = max(np.max(i/N - x), np.max(x - (i-1)/N))
            gaps = np.diff(np.concatenate([[0], x, [1]]))
            near = np.minimum(fr[:N], 1-fr[:N]); kk = np.arange(1, N+1)
            rows[N] = {"Dstar": float(Dstar), "N*Dstar": float(N*Dstar), "largest_gap": float(gaps.max()),
                       "min_dist_to_0": float(near.min()), "min_k*dist": float((kk*near).min())}
        res[j] = rows
        if j == 0: OUT.setdefault("_frac0", fr)
    return res

def pslq_test(angs, dig):
    mp.mp.dps = dig
    a = [mp.mpf(x) for x in angs]
    rel = mp.pslq(a + [mp.mpf(1)], maxcoeff=10**8, maxsteps=10**6)
    return None if rel is None else [int(r) for r in rel]

if __name__ == "__main__":
    allres = {}
    for n in [10, 11, 12, 13, 18, 25, 38]:
        for orname, order in orders(n).items():
            full = n <= 13
            if not full and orname != "bipartite": continue
            P("=== E%d  %s" % (n, orname))
            R, loc = analyse(n, orname, order, full=full, dps=150 if n <= 13 else 120)
            for k, v in R.items():
                if k in ("angles_over_2pi",): continue
                P("  ", k, ":", v)
            allres.setdefault("E%d" % n, {})[orname] = R
    OUT["analysis"] = allres
    # angles / PSLQ / equidistribution (angles from bipartite; charpoly class-invariant)
    OUT["angles"] = {}
    for n in [10, 11, 12, 13, 18, 25, 38]:
        R = allres["E%d" % n]["bipartite"]
        angs = R["angles_over_2pi"]
        mp.mp.dps = 150
        # recompute full-precision angles
        C = cartan(n); M = coxeter(C, orders(n)["bipartite"]); cp = charpoly(M); cyc, sal = split_factors(cp)
        rts = mp.polyroots([int(c) for c in sal.all_coeffs()], maxsteps=3000, extraprec=3000)
        a = sorted([mp.arg(r)/(2*mp.pi) for r in rts if abs(abs(r)-1) < mp.mpf(10)**-40 and mp.im(r) > 0])
        rel = pslq_test(a, 150)
        info = {"n_pairs": len(a), "angles_over_2pi_32digits": [mp.nstr(x, 32) for x in a],
                "pslq_relation_among_angles_and_1_maxcoeff_1e8": rel,
                "cyclotomic_orders": cyc, "independent_irrational_angles": len(a) if rel is None else "relation found"}
        if n <= 13:
            eq = equidist(a)
            info["equidist"] = eq
            fr0 = OUT.pop("_frac0", None)
        OUT["angles"]["E%d" % n] = info
        P("E%d angles/2pi:" % n, [mp.nstr(x, 20) for x in a], "pslq:", rel)
        if n <= 13:
            for j in eq: P("   angle", j, "N*D*:", [round(eq[j][N]["N*Dstar"], 2) for N in eq[j]], "min k*dist:", [round(eq[j][N]["min_k*dist"], 3) for N in eq[j]])
    json.dump(OUT, open("results.json", "w"), indent=1, default=str)
