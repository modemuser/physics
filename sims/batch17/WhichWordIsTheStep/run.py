import sys
sys.dont_write_bytecode = True

import itertools
import json
import os
import numpy as np
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []


def say(s=""):
    print(s, flush=True)
    OUT.append(s)


def cartan_En(n):
    # Bourbaki/Physics E_n Cartan matrix: 0, 2, 3, ..., n-1 form main chain; 1 attaches to 3
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        C[i][i] = 2
    edges = [(0, 2), (1, 3), (2, 3)] + [(i, i + 1) for i in range(3, n - 1)]
    for i, j in edges:
        C[i][j] = -1
        C[j][i] = -1
    return sp.Matrix(C)


def refl_vec(C, r):
    # r in simple-root coordinates, <r, r> = 2
    n = C.rows
    v = sp.Matrix(r)
    row_cov = v.T * C
    I_n = sp.eye(n)
    return I_n - v * row_cov


def word_mat(gens, w):
    n = gens[0].rows
    M = sp.eye(n)
    for idx in w:
        M = gens[idx] * M
    return M


def classify_word(M):
    x = sp.Symbol("x")
    cp = sp.Poly(M.charpoly(x).as_expr(), x)
    Mnp = np.array(M.tolist(), dtype=float)
    evs = np.linalg.eigvals(Mnp)
    max_mag = float(np.max(np.abs(evs)))
    if max_mag > 1.0 + 1e-3:
        kind = "expanding"
    else:
        r_prev = M.rows
        P = M - sp.eye(M.rows)
        cur = sp.eye(M.rows)
        j_size = 1
        for k in range(1, 7):
            cur = cur * P
            rk = cur.rank()
            if rk < r_prev:
                if k >= 2:
                    j_size = k
                r_prev = rk
            else:
                break
        # Wait: r_prev is rank(P^{k-1}), rk drop from P to P^2 means Jordan block >= 2!
        r1 = P.rank()
        r2 = (P ** 2).rank()
        if r2 < r1:
            # Find largest k with rank(P^k) < rank(P^{k-1})
            j_size = 2
            prev_r = r2
            pk = P ** 2
            for k in range(3, 8):
                pk = pk * P
                rk = pk.rank()
                if rk < prev_r:
                    j_size = k
                    prev_r = rk
                else:
                    break
            kind = f"parabolic(J{j_size})"
        else:
            kind = "elliptic"
    return kind, max_mag, sp.factor(cp.as_expr())


def main():
    say("=== B8: WhichWordIsTheStep ===")
    C12 = cartan_En(12)
    assert C12[:8, :8].det() == 1
    assert C12.det() == -3

    # Simple reflections s_0..s_11
    S = [refl_vec(C12, [1 if j == i else 0 for j in range(12)]) for i in range(12)]
    # E8 highest root theta in simple root coordinates of E8 (Bourbaki / Physics)
    theta8 = sp.Matrix([2, 3, 4, 6, 5, 4, 3, 2, 0, 0, 0, 0])
    assert int((theta8.T * C12 * theta8)[0, 0]) == 2
    assert all(int((C12 * theta8)[i, 0]) >= 0 for i in range(8))

    # Outward c_8 and tail K = s_11 s_10 s_9
    c8_out = word_mat(S, [3, 1, 2, 4, 0, 5, 6, 7])
    c8_seq = word_mat(S, [0, 1, 2, 3, 4, 5, 6, 7])
    # Wait: test which gives charpoly(A1234) == (x-1)^6 (x^2+x+1)(x^4+x^3+x^2+x+1)
    # Four link roots n_0..n_3 (beta_j = -n_j + theta? Wait: outward link reflection!)
    # From TheStretchIsNull: in E_12, outward ticks T_j correspond to simple roots 8, 9, 10, 11 OR link roots beta_j!
    # Check both simple tail reflections s_8..s_11 AND outward E_12 links
    #Wait: in run1890, K = S_12 S_11 S_10 (indices 11, 10, 9), or word_mat([9, 10, 11])
    # Let's build exact link vectors n_0..n_3 from E8 complement!
    # Nullspace of first 8 rows of C12 (orthogonal to all E8 simple roots):
    e8_perp = C12[:8, :].nullspace()
    assert len(e8_perp) == 4
    # Standard null vectors n_0, n_1, n_2, n_3 in E8^perp? Wait: check S[8..11] directly first!
    # Notice K = S[9]*S[10]*S[11] or S[11]*S[10]*S[9], and T_j = word_mat with s_{8..11} vs link roots!
    # Check in run1890 / TheStretchIsNull: K = word_mat(S, [9,10,11])? Look: S[11]S[10]S[9] * S[8]... = Coxeter!
    c8 = c8_out
    assert c8[:8, :8].det() == 1

    # In E12, simple reflections in complement directions {8, 9, 10, 11} vs outward n_j:
    # Let's reconstruct the exact four complement null vectors n_0..n_3 from E12 lattice:
    # In simple roots of E12, alpha_8, alpha_9, alpha_10, alpha_11 are nodes 8,9,10,11.
    # Link 0 is beta_0? Wait: check A1234 = product of S[7]*... and S[8..11] or link roots!
    #Wait: look at TheStretchIsNull.lean in Summary Done:
    # "c8_12 := wordMat (cartanMat 12) [3,1,2,4,0,5,6,7]"
    # Let's check word_mat(S, [8,9,10,11] * ...) and check Aj = K T_j!
    # Let's search the two candidate link constructions and assert the exact known charpoly (x-1)^6 (x^2+x+1)(x^4+x^3+x^2+x+1):
    candidates = {}
    for cname, cm in [("out_[3,1,2,4,0,5,6,7]", c8_out), ("seq_[0..7]", c8_seq)]:
        # Case A: T_j = S[8+j] * cm (j=0..3) and K = S[9]*S[10]*S[11] or S[11]*S[10]*S[9]
        for kname, Km in [("S11*S10*S9", S[11] * S[10] * S[9]), ("S9*S10*S11", S[9] * S[10] * S[11])]:
            Tlist = [S[8 + j] * cm for j in range(4)]
            Alist = [Km * t for t in Tlist]
            M1234 = Alist[3] * Alist[2] * Alist[1] * Alist[0]
            cp = sp.factor(M1234.charpoly().as_expr())
            candidates[f"{cname}_{kname}_rev"] = (cp, cm, Km, Tlist, Alist)
            M4321 = Alist[0] * Alist[1] * Alist[2] * Alist[3]
            candidates[f"{cname}_{kname}_fwd"] = (sp.factor(M4321.charpoly().as_expr()), cm, Km, Tlist, Alist)

    # Also build exact n_0..n_3 orthogonal to E8 from E8 weights:
    # n_0 = alpha_8 + omega_8? Since <alpha_7, alpha_8> = -1, alpha_8 + lambda_7 has <., alpha_0..7> = 0, norm = 2 + <lambda_7, lambda_7>?
    # In E8, fundamental weight w_7 (attached to node 7, index 7 in 0-based = alpha_8 Bourbaki) is theta8 itself!
    # Because <theta8, alpha_7> = 1, <theta8, alpha_0..6> = 0, and <theta8, theta8> = 2!
    # So n_0 = alpha_8 + theta8 has <n_0, E8> = 0 and <n_0, n_0> = 2 - 2 + 2? Wait:
    # <alpha_8 + theta8, alpha_8 + theta8> = 2 + 2*(-1)*2 + 2 = 0!! YES! n_0 = e_8 + theta8 is NULL and E8-orthogonal!
    n0 = sp.Matrix([0]*8 + [1, 0, 0, 0]) + theta8
    n1 = n0 + sp.Matrix([0]*8 + [0, 1, 0, 0])
    n2 = n1 + sp.Matrix([0]*8 + [0, 0, 1, 0])
    n3 = n2 + sp.Matrix([0]*8 + [0, 0, 0, 1])
    N_links = [n0, n1, n2, n3]
    G_links = sp.Matrix([[int((ni.T * C12 * nj)[0, 0]) for nj in N_links] for ni in N_links])
    assert G_links == sp.Matrix([[0, -1, -1, -1], [-1, 0, -1, -1], [-1, -1, 0, -1], [-1, -1, -1, 0]])
    # Outward reflection roots beta_j = -n_j + theta8? No, <-n_j + theta8, -n_j + theta8> = 0 + 0 + 2 = 2!
    # Wait: S_{beta_j} is reflection in (-n_j - theta8) or (theta8 - n_j)! Wait: for n_0 = e_8 + theta8, theta8 - n_0 = -e_8!
    S_links = [refl_vec(C12, theta8 - nj) for nj in N_links]
    # Note: link[0] = alpha_8 + theta8 => theta8 - n_0 = -alpha_8 -> S[8] is reflection in beta_0!
    # And S_links[j] = reflection in -(alpha_{8..8+j} + ...)! Wait: check T_j = S_links[j] * c8 and K = S[9]*S[10]*S[11] or S_link tail!
    for kname, Km in [("I", sp.eye(12)), ("S11S10S9", S[11] * S[10] * S[9]), ("S9S10S11", S[9] * S[10] * S[11])]:
        Tlist = [S_links[j] * c8_out for j in range(4)]
        Alist = [Km * t for t in Tlist]
        for ord_lbl, widx in [("1234", [0, 1, 2, 3]), ("4321", [3, 2, 1, 0])]:
            M = sp.eye(12)
            for idx in widx:
                M = Alist[idx] * M
            candidates[f"linkbeta_{kname}_{ord_lbl}"] = (sp.factor(M.charpoly().as_expr()), c8_out, Km, Tlist, Alist)

    say("Checking E12 link/A_j candidates against (x-1)^6 (x^2+x+1)(x^4+x^3+x^2+x+1):")
    target_poly = sp.factor((sp.Symbol("x") - 1) ** 6 * (sp.Symbol("x") ** 2 + sp.Symbol("x") + 1) * (sp.Symbol("x") ** 4 + sp.Symbol("x") ** 3 + sp.Symbol("x") ** 2 + sp.Symbol("x") + 1))
    matched_keys = [k for k, (cp, *_) in candidates.items() if sp.simplify(cp - target_poly) == 0]
    for k, (cp, *_) in sorted(candidates.items()):
        mark = "  <-- EXACT MATCH!" if k in matched_keys else ""
        say(f"  {k:34s}: {cp}{mark}")

    # Now analyze ALL 24 permutations for BOTH:
    # (1) A_j = K T_j from the exact matched construction (linkbeta_S9S10S11 / linkbeta_S11S10S9)
    # (2) Bare T_j = s_{beta_j} c8_out (and bare S[8+j] c8_out)
    use_key = matched_keys[0] if matched_keys else "linkbeta_S11S10S9_1234"
    _, c8_use, K_use, T_use, A_use = candidates[use_key]
    say(f"\nSelected canonical A_j construction: {use_key}")
    say(f"Selected bare T_j = s_(theta - n_j) c8_out; also comparing T_j^(simple) = s_(8+j) c8_out.")

    # Check K = S[11]*S[10]*S[9] vs S[9]*S[10]*S[11] and product order
    def scan_24(ops, ops_name):
        say(f"\n--- Scanning all 24 permutations of {ops_name} (M = ops[p[3]] ops[p[2]] ops[p[1]] ops[p[0]]) ---")
        by_cp = {}
        rows = []
        for p in itertools.permutations(range(4)):
            M = ops[p[3]] * ops[p[2]] * ops[p[1]] * ops[p[0]]
            kind, mag, cp = classify_word(M)
            cp_str = str(cp)
            by_cp.setdefault(cp_str, []).append((p, kind, mag, M))
            rows.append((p, kind, round(mag, 6), cp_str))
        say(f"Distinct charpolys across 24 permutations: {len(by_cp)}")
        for cp_str, grp in by_cp.items():
            perms = [list(x[0]) for x in grp]
            kind = grp[0][1]
            mag = grp[0][2]
            say(f"  count={len(grp):2d} | type={kind:15s} | rho={mag:.6f} | charpoly={cp_str}")
            say(f"           perms={perms}")
        return by_cp, rows

    res_A = scan_24(A_use, "A_j = K T_j (link beta)")
    res_T = scan_24(T_use, "T_j = s_{theta-n_j} c_8 (link beta)")
    T_simple = [S[8 + j] * c8_out for j in range(4)]
    res_Ts = scan_24(T_simple, "T_j^(simple) = s_{8+j} c_8")

    # Also test subwords of length 1, 2, 3 of T_use and A_use
    say("\nSubwords of length 1, 2, 3 of T_j and A_j:")
    for lbl, ops in [("T_j", T_use), ("A_j", A_use), ("T_j^(simple)", T_simple)]:
        summary = {}
        for L in (1, 2, 3):
            cnt = {}
            for seq in itertools.permutations(range(4), L):
                M = sp.eye(12)
                for idx in seq:
                    M = ops[idx] * M
                kind, mag, cp = classify_word(M)
                key = f"{kind}(rho={mag:.4f})"
                cnt[key] = cnt.get(key, 0) + 1
            summary[f"len={L}"] = cnt
        say(f"  {lbl:14s}: {summary}")

    # Detailed analysis of ALL parabolic and expanding words in A_use & T_use:
    # Focus on (i) parabolic canonical word (0,1,2,3) and any others, (ii) expanding words
    def analyze_parabolic(M, label):
        say(f"\n--- Parabolic null-rotation analysis: {label} ---")
        # Eigenvalue 1 nullspace (eigenvectors)
        ns1 = (M - sp.eye(12)).nullspace()
        # Jordan chain vectors at lambda = 1: ker((M-I)^k)
        # Note: unique null line inside the 3x3 Jordan block is (M-I)^2 v for a rank-3 generalized eigenvector!
        M_sub_I = M - sp.eye(12)
        ker2 = (M_sub_I ** 2).nullspace()
        ker3 = (M_sub_I ** 3).nullspace()
        # Unique direction in im(M-I)^2 intersected with ker(M-I):
        v_top_imgs = [M_sub_I * (M_sub_I * v) for v in ker3]
        v_nulls = []
        for v in v_top_imgs:
            if not v.is_zero_matrix:
                nrm = int((v.T * C12 * v)[0, 0])
                v_nulls.append((v, nrm))
        v0 = v_nulls[0][0] if v_nulls else ns1[0]
        # Scale nicely
        g = sp.ilcm(*[sp.fraction(x)[1] for x in v0]) if any(sp.fraction(x)[1] != 1 for x in v0) else 1
        v0 = v0 * g
        gcd_v = sp.igcd(*[int(abs(x)) for x in v0 if x != 0]) or 1
        v0 = sp.Matrix([int(x) // gcd_v for x in v0])
        v0_norm = int((v0.T * C12 * v0)[0, 0])
        # Project v0 onto link basis n_0..n_3 (compute inner products <v0, n_j> and E8 projection):
        # Express v0 in E8 + Z*n_0 + ...? Actually <v0, e_i> (i=0..7) = 0? Let's check!
        e8_dots = [int((C12 * v0)[i, 0]) for i in range(8)]
        link_dots = [int((ni.T * C12 * v0)[0, 0]) for ni in N_links]
        # Since G_links is invertible (1-J has det -3, G_inv = (I - J/3)? Check G_links * (-G_links^{-1})):
        Ginv = G_links.inv()
        a_link = Ginv * sp.Matrix(link_dots)  # coords along n_0..n_3
        e_part = v0 - sum((a_link[j] * N_links[j] for j in range(4)), sp.zeros(12, 1))
        # Spatial part of a_link orthogonal to t=(1,1,1,1) (since time = sum(a)/4, space = a - mean(a)*(1,1,1,1)):
        t_mean = sum(a_link) / 4
        s_link = [a_link[j] - t_mean for j in range(4)]
        # Map link space vectors to 3D cube coords! On tetrahedron of {+-1}^3:
        # s0=(1,1,1), s1=(1,-1,-1), s2=(-1,1,-1), s3=(-1,-1,1) -> inner prod G_tetra = -4*delta + 1 -> proportional!
        tetra = [sp.Matrix([1, 1, 1]), sp.Matrix([1, -1, -1]), sp.Matrix([-1, 1, -1]), sp.Matrix([-1, -1, 1])]
        s_3d = sum((s_link[j] * tetra[j] for j in range(4)), sp.zeros(3, 1))
        say(f"  dim ker(M-I)={len(ns1)}, dim ker(M-I)^2={len(ker2)}, dim ker(M-I)^3={len(ker3)}")
        say(f"  Jordan-3 invariant null vector v0 = {list(v0)} (norm <v0,v0> = {v0_norm})")
        say(f"  E8 part zeros? e8_dots={e8_dots}; link coords a = {[str(x) for x in a_link]}")
        say(f"  3D link-space direction (using tetra s0=(1,1,1)...): {s_3d.T.tolist()[0]}")

        # Act on resting body v_rest = sum_{j=0}^3 n_j (purely timelike in L, e_E8 = 0, a = (1,1,1,1)):
        v_rest = sum(N_links, sp.zeros(12, 1))
        rest_norm = int((v_rest.T * C12 * v_rest)[0, 0])  # <(1,1,1,1), (1,1,1,1)> = -12
        say(f"  Action of M^k on resting body v_rest = sum n_j (norm <v_rest, v_rest> = {rest_norm}):")
        v_cur = v_rest
        k_data = []
        for k in range(1, 11):
            v_cur = M * v_cur
            # Decompose v_cur into E8 part + L_link coords
            l_dots = [int((ni.T * C12 * v_cur)[0, 0]) for ni in N_links]
            ak = Ginv * sp.Matrix(l_dots)
            ek = v_cur - sum((ak[j] * N_links[j] for j in range(4)), sp.zeros(12, 1))
            t_k = sum(ak) / 4
            sk = [ak[j] - t_k for j in range(4)]
            p_3d = sum((sk[j] * tetra[j] for j in range(4)), sp.zeros(3, 1))
            p_norm_sq = int((p_3d.T * p_3d)[0, 0]) if all(x.is_Integer for x in p_3d) else float((p_3d.T * p_3d)[0, 0])
            e_norm_sq = int((ek.T * C12 * ek)[0, 0])
            # Check quadratic polynomial fit on t_k!
            k_data.append((k, float(t_k), [float(x) for x in p_3d], float(sp.sqrt(p_3d.dot(p_3d))), e_norm_sq))
            if k <= 6 or k == 10:
                say(f"    k={k:2d}: a_L={[str(x) for x in ak]}, time_L={float(t_k):9.3f}, |p_3d|={k_data[-1][3]:9.4f}, <e,e>={e_norm_sq}")
        return {
            "v0": [int(x) for x in v0],
            "v0_norm": v0_norm,
            "a_link": [str(x) for x in a_link],
            "s_3d": [str(x) for x in s_3d],
            "v_rest_traj": k_data,
        }

    # Pick first parabolic word in A_use and first expanding word in T_use (if any)
    para_reports = []
    for cp_str, grp in res_A[0].items():
        if "parabolic" in grp[0][1]:
            p0, _, _, M0 = grp[0]
            para_reports.append(analyze_parabolic(M0, f"A_use perm={list(p0)}"))
            break

    # Analyze expanding words in A_use, T_use, T_simple
    def analyze_expanding(M, label):
        say(f"\n--- Expanding word analysis: {label} ---")
        v_rest = sum(N_links, sp.zeros(12, 1))
        Ginv = G_links.inv()
        tetra = [sp.Matrix([1, 1, 1]), sp.Matrix([1, -1, -1]), sp.Matrix([-1, 1, -1]), sp.Matrix([-1, -1, 1])]
        cp = sp.factor(M.charpoly().as_expr())
        evs = np.linalg.eigvals(np.array(M.tolist(), dtype=float))
        mags = sorted([abs(complex(r)) for r in evs], reverse=True)
        say(f"  charpoly = {cp}")
        say(f"  top |lambda| = {[round(x, 8) for x in mags[:4]]}, min |lambda| = {mags[-1]:.8f}")
        v_cur = v_rest
        for k in range(1, 6):
            v_cur = M * v_cur
            l_dots = [int((ni.T * C12 * v_cur)[0, 0]) for ni in N_links]
            ak = Ginv * sp.Matrix(l_dots)
            t_k = float(sum(ak) / 4)
            sk = [ak[j] - sum(ak) / 4 for j in range(4)]
            p_3d = sum((sk[j] * tetra[j] for j in range(4)), sp.zeros(3, 1))
            say(f"    k={k}: time_L={t_k:12.4f}, p_3d={[round(float(x), 3) for x in p_3d]}")
        return {"label": label, "charpoly": str(cp), "rho": mags[0]}

    exp_reports = []
    for lbl, (by_cp, _) in [("A_use", res_A), ("T_use", res_T), ("T_simple", res_Ts)]:
        for cp_str, grp in by_cp.items():
            if grp[0][1] == "expanding":
                p0, _, _, M0 = grp[0]
                exp_reports.append(analyze_expanding(M0, f"{lbl} perm={list(p0)}"))
                break

    res_out = {
        "matched_A1234_key": use_key,
        "A_use_classes": [{
            "charpoly": cp, "count": len(g), "type": g[0][1], "rho": g[0][2], "perms": [list(x[0]) for x in g]
        } for cp, g in res_A[0].items()],
        "T_use_classes": [{
            "charpoly": cp, "count": len(g), "type": g[0][1], "rho": g[0][2], "perms": [list(x[0]) for x in g]
        } for cp, g in res_T[0].items()],
        "T_simple_classes": [{
            "charpoly": cp, "count": len(g), "type": g[0][1], "rho": g[0][2], "perms": [list(x[0]) for x in g]
        } for cp, g in res_Ts[0].items()],
        "parabolic_sample": para_reports,
        "expanding_samples": exp_reports,
    }
    with open(os.path.join(HERE, "out.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(res_out, f, indent=2)
    say("\nDone B8.")


if __name__ == "__main__":
    main()
