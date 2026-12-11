"""Run 1767: order-3 part of the E12 turn vs the family operator P = s_e7 s_e8; candidate angles for 2/9.
Exact (sympy rational nullspaces, integer matrices); mpmath for angles. Reuses run1763's lattice code (exec'd, not edited).
Labelling (run 1763 / Lean Storeys): chain nodes 0..n-2, extra node n-1 hung on node 2; E8 = nodes 0..6 and n-1.
Bourbaki (tower, FamilyHelix) node b <-> this labelling: 1->0, 3->1, 4->2, 5->3, 6->4, 7->5, 8->6, 2->n-1.
So P = s_{e7} s_{e8} (tower) = s_5 s_6 here, acting on the whole E_n root space."""
import sys, json, random, itertools
import numpy as np, sympy as sp, mpmath as mp
src = open('<local-path>').read()
src = src[:src.index('def equidist')]
exec(src)
mp.mp.dps = 60
OUT = {}
def P(*a): print(*a, flush=True)

# ---------- Part 1 ----------
def Pmat(n):
    C = cartan(n)
    return refl(C, 5).dot(refl(C, 6))          # s5 s6 (apply s6 first); inverse is s6 s5, same plane
def to_sp(M): return sp.Matrix(M.tolist())
def part1_one(n, order, exact=True):
    C = cartan(n); M = coxeter(C, order); Pm = Pmat(n)
    Ms = to_sp(M); Ps = to_sp(Pm); I = sp.eye(n)
    Gs = to_sp(C)
    assert Ps**3 == I and Ps != I
    # P's rotation plane = span(e5,e6)
    A2 = sp.zeros(n, 2); A2[5, 0] = 1; A2[6, 1] = 1
    assert (Ps*A2).rank() == 2 and sp.Matrix.hstack(A2, Ps*A2).rank() == 2
    cyc = (Ms**2 + Ms + I)
    Kb = cyc.nullspace()
    R = {"order": list(order), "dim_Phi3_kernel": len(Kb)}
    if len(Kb) == 0: return R
    K = sp.Matrix.hstack(*Kb)
    R["Phi3_basis_integer"] = [[int(x) for x in sp.Matrix(k*sp.ilcm(*[sp.fraction(x)[1] for x in k])).T] for k in Kb]
    # E8 / complement split (G-orth). E8 nodes 0..6, n-1
    e8 = list(range(7)) + [n-1]
    G8 = Gs.extract(e8, e8)
    def proj8(v):
        rhs = sp.Matrix([ (Gs*v)[i] for i in e8]); a = G8.LUsolve(rhs)
        pe = sp.zeros(n, 1)
        for ii, i in enumerate(e8): pe[i] = a[ii]
        return pe
    Gk = (K.T*Gs*K)
    R["Gram_Phi3_plane"] = [[str(x) for x in r] for r in Gk.tolist()]
    pe = sp.Matrix.hstack(*[proj8(K[:, j]) for j in range(K.shape[1])])
    G8k = pe.T*Gs*pe                                  # E8-part form on the plane
    # fraction of norm in E8 for unit vectors: generalized eigenvalues of (G8k, Gk)
    ev = sp.Matrix(Gk.inv()*G8k).eigenvals()
    R["E8_share_eigenvalues_on_Phi3_plane"] = {str(sp.nsimplify(k)): v for k, v in ev.items()}
    # does P preserve the Phi3 plane?
    R["P_preserves_Phi3_plane"] = bool(sp.Matrix.hstack(K, Ps*K).rank() == K.shape[1])
    R["dim(Phi3 + A2)"] = int(sp.Matrix.hstack(K, A2).rank())
    R["dim(Phi3 meet A2)"] = int(K.shape[1] + 2 - sp.Matrix.hstack(K, A2).rank())
    R["T_commutes_with_P"] = bool(Ms*Ps == Ps*Ms)
    R["T_preserves_A2_plane"] = bool(sp.Matrix.hstack(A2, Ms*A2).rank() == 2)
    R["rank(TP-PT)"] = int((Ms*Ps - Ps*Ms).rank())
    R["dim ker(T-P)"] = int(n - (Ms-Ps).rank()); R["dim ker(T-P^-1)"] = int(n - (Ms-Ps**2).rank())
    # principal angles via G (both planes positive definite): cos^2 = eig of Gk^-1 (K^T G A2) GA^-1 (A2^T G K)
    GA = A2.T*Gs*A2; X = K.T*Gs*A2
    Mx = Gk.inv()*X*GA.inv()*X.T
    cs = Mx.eigenvals()
    R["cos2_principal_angles_Phi3_vs_A2"] = {str(sp.nsimplify(k)): v for k, v in cs.items()}
    R["cos2_float"] = sorted([float(sp.re(sp.N(k, 20))) for k, v in cs.items() for _ in range(v)], reverse=True)
    return R

def part1():
    out = {}
    for n in (12,):
        ords = orders(n)
        res = {}
        for name, od in ords.items():
            res[name] = part1_one(n, od)
            P(n, name, {k: res[name][k] for k in res[name] if k in ("dim_Phi3_kernel","P_preserves_Phi3_plane","dim(Phi3 meet A2)","T_commutes_with_P","cos2_float","E8_share_eigenvalues_on_Phi3_plane")})
        rnd = random.Random(1767); rs = []
        for t in range(12):
            od = list(range(n)); rnd.shuffle(od)
            r = part1_one(n, od); rs.append(r)
            P(n, "random", od, r["P_preserves_Phi3_plane"], r["dim(Phi3 meet A2)"], r["T_commutes_with_P"], r["cos2_float"], r["E8_share_eigenvalues_on_Phi3_plane"])
        res["random12"] = rs
        out[n] = res
    return out

def exhaustive_orient(n, tail_checks=True):
    """all 2^(n-1) acyclic orientations of the tree = all distinct Coxeter elements; float-exact integer matrices."""
    C = cartan(n); Cn = C.astype(np.int64)
    edges = [(i, i+1) for i in range(n-2)] + [(2, n-1)]
    refls = [np.eye(n, dtype=np.int64) for _ in range(n)]
    for k in range(n): refls[k][k, :] = refls[k][k, :] - Cn[k, :]
    Pm = (refls[5] @ refls[6]); I = np.eye(n, dtype=np.int64)
    stats = {"count": 0, "dim_meet_hist": {}, "commute": 0, "preserve_A2": 0, "P_pres_Phi3": 0, "min_cos2": 1.0, "max_cos2": 0.0,
             "distinct_cos2": set()}
    A2 = np.zeros((n, 2)); A2[5, 0] = 1; A2[6, 1] = 1
    Gf = Cn.astype(float)
    ex = []
    for mask in range(2**len(edges)):
        # orientation: edge (a,b): bit 0 -> a before b, 1 -> b before a ; topological order
        before = {i: set() for i in range(n)}
        for bi, (a, b) in enumerate(edges):
            if (mask >> bi) & 1: before[a].add(b)
            else: before[b].add(a)
        order = []; seen = set()
        while len(order) < n:
            for v in range(n):
                if v not in seen and before[v] <= seen: order.append(v); seen.add(v)
        M = I.copy()
        for k in order: M = refls[k] @ M
        S = M @ M + M + I
        u, s, vt = np.linalg.svd(S.astype(float))
        d = int(np.sum(s < 1e-8))
        stats["count"] += 1
        if d != 2: stats["dim_meet_hist"]["bad_dim%d" % d] = stats["dim_meet_hist"].get("bad_dim%d" % d, 0) + 1; continue
        K = vt[-2:].T
        Gk = K.T @ Gf @ K
        # orthonormalise wrt G
        Lc = np.linalg.cholesky(Gk) if np.all(np.linalg.eigvalsh(Gk) > 0) else None
        if Lc is None: stats["dim_meet_hist"]["Phi3 not pos def"] = stats["dim_meet_hist"].get("Phi3 not pos def", 0)+1; continue
        Kn = K @ np.linalg.inv(Lc).T
        GA = A2.T @ Gf @ A2; LA = np.linalg.cholesky(GA); An = A2 @ np.linalg.inv(LA).T
        sv = np.linalg.svd(Kn.T @ Gf @ An, compute_uv=False)
        c2 = sorted(sv**2, reverse=True)
        key = (round(c2[0], 9), round(c2[1], 9)); stats["distinct_cos2"].add(key)
        stats["min_cos2"] = min(stats["min_cos2"], c2[0]); stats["max_cos2"] = max(stats["max_cos2"], c2[0])
        meet = int(np.sum(np.array(c2) > 1 - 1e-9))
        stats["dim_meet_hist"][meet] = stats["dim_meet_hist"].get(meet, 0) + 1
        if np.array_equal(M @ Pm, Pm @ M): stats["commute"] += 1; ex.append(order)
        if np.linalg.matrix_rank(np.hstack([A2, (M @ A2)]), tol=1e-8) == 2: stats["preserve_A2"] += 1
    stats["distinct_cos2"] = sorted(stats["distinct_cos2"])[:40]
    stats["n_distinct_cos2_pairs"] = len(stats["distinct_cos2"])
    stats["commuting_examples"] = ex[:3]
    return stats

def random_orders_check(n, trials=300):
    C = cartan(n); Cn = C.astype(np.int64)
    refls = [np.eye(n, dtype=np.int64) for _ in range(n)]
    for k in range(n): refls[k][k, :] = refls[k][k, :] - Cn[k, :]
    Pm = refls[5] @ refls[6]; I = np.eye(n, dtype=np.int64); Gf = Cn.astype(float)
    A2 = np.zeros((n, 2)); A2[5, 0] = 1; A2[6, 1] = 1
    GA = A2.T @ Gf @ A2; An = A2 @ np.linalg.inv(np.linalg.cholesky(GA)).T
    rnd = random.Random(18); hist = {}; comm = 0; best = 0.0
    for t in range(trials):
        od = list(range(n)); rnd.shuffle(od)
        M = I.copy()
        for k in od: M = refls[k] @ M
        S = M @ M + M + I
        s = np.linalg.svd(S.astype(float), compute_uv=False)
        d = int(np.sum(s < 1e-6)); u, s, vt = np.linalg.svd(S.astype(float)); K = vt[n-d:].T
        Gk = K.T @ Gf @ K
        ev = np.linalg.eigvalsh(Gk)
        if d == 0 or ev.min() <= 0: hist[("d", d, "indef")] = hist.get(("d", d, "indef"), 0) + 1; continue
        Kn = K @ np.linalg.inv(np.linalg.cholesky(Gk)).T
        sv = np.linalg.svd(Kn.T @ Gf @ An, compute_uv=False)
        best = max(best, sv[0]**2)
        hist[("dim", d)] = hist.get(("dim", d), 0) + 1
        if np.array_equal(M @ Pm, Pm @ M): comm += 1
    return {"trials": trials, "hist": {str(k): v for k, v in hist.items()}, "commuting": comm, "max_cos2": best}

if __name__ == "__main__":
    OUT["part1_E12_exact"] = part1()
    P("exhaustive E12 orientations...")
    OUT["part1_E12_all_2048_coxeter"] = exhaustive_orient(12)
    P(OUT["part1_E12_all_2048_coxeter"])
    # E18: charpoly factors & Phi3 plane, named orders + random
    for n in (18,):
        for name, od in orders(n).items():
            M = coxeter(cartan(n), od); cp = charpoly(M); cyc, sal = split_factors(cp)
            P("E18", name, cyc)
    OUT["part1_E18_random300"] = random_orders_check(18)
    P(OUT["part1_E18_random300"])
    OUT["part1_E18_named"] = {name: {k: v for k, v in part1_one(18, od).items() if k in
        ("dim_Phi3_kernel","P_preserves_Phi3_plane","dim(Phi3 meet A2)","T_commutes_with_P","cos2_float","E8_share_eigenvalues_on_Phi3_plane")}
        for name, od in orders(18).items()}
    P(OUT["part1_E18_named"])
    json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
