import sys
sys.dont_write_bytecode = True

import os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "../../..")))

import numpy as np
import sympy as sp
import mpmath as mp

from physics.e8 import CARTAN, THETA

mp.mp.dps = 50


def build_C10() -> np.ndarray:
    C10 = 2 * np.eye(10, dtype=np.int64)
    C10[:8, :8] = CARTAN
    C10[7, 8] = C10[8, 7] = -1
    C10[8, 9] = C10[9, 8] = -1
    return C10


def simple_reflection(C: np.ndarray, idx: int) -> np.ndarray:
    n = C.shape[0]
    I = np.eye(n, dtype=np.int64)
    e = I[idx]
    return I - np.outer(e, e @ C)


def word_mat(S_list: list[np.ndarray], order: list[int]) -> np.ndarray:
    n = S_list[0].shape[0]
    M = np.eye(n, dtype=np.int64)
    for k in order:
        M = S_list[k] @ M
    return M


def main():
    C10 = build_C10()
    C10s = sp.Matrix([[int(v) for v in row] for row in C10])
    print("=== S3: E10 turn T10 vs cosmological billiard bounces ===")
    print(f"det(C10) = {int(C10s.det())}")

    # Simple reflections S_0 .. S_9
    S10 = [simple_reflection(C10, i) for i in range(10)]
    for i, Si in enumerate(S10):
        assert (Si.T @ C10 @ Si == C10).all()
        assert (Si @ Si == np.eye(10, dtype=np.int64)).all()

    # Bipartition of E10 tree diagram:
    # Edges (0-based): (0,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,3),(7,8),(8,9)
    # Color classes:
    # A = {0, 1, 3, 5, 7, 9} ? Wait check (1,3) edge! Node 3 is neighbor of 1, 2, 4.
    # Let's 2-color the tree explicitly:
    # color(0)=0 -> color(2)=1 -> color(3)=0 -> color(1)=1, color(4)=1 -> color(5)=0 -> color(6)=1 -> color(7)=0 -> color(8)=1 -> color(9)=0
    # So Part 0 = [0, 3, 5, 7, 9], Part 1 = [1, 2, 4, 6, 8].
    edges = [(0, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (1, 3), (7, 8), (8, 9)]
    for u, v in edges:
        assert C10[u, v] == -1
    part0 = [0, 3, 5, 7, 9]
    part1 = [1, 2, 4, 6, 8]
    for a in part0:
        for b in part0:
            if a != b:
                assert C10[a, b] == 0
    for a in part1:
        for b in part1:
            if a != b:
                assert C10[a, b] == 0

    T_lin = word_mat(S10, list(range(10)))         # s_9 ... s_0 (apply 0 first, 9 last)
    T_lit = word_mat(S10, list(range(9, -1, -1)))  # s_0 ... s_9 (apply 9 first, 0 last)
    T_bip = word_mat(S10, part0 + part1)           # bipartite Coxeter element: C1 * C0

    x = sp.Symbol("x")
    lehmer = x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1
    print(f"Lehmer polynomial P_10(x) = {lehmer}")
    print(f"P_10(1) = {lehmer.subs(x, 1)}, irreducible over Q: {sp.Poly(lehmer, x).is_irreducible}")

    for name, T in [("T_lin (s_9...s_0)", T_lin), ("T_lit (s_0...s_9)", T_lit), ("T_bip (part1*part0)", T_bip)]:
        Ts = sp.Matrix([[int(v) for v in row] for row in T])
        ok_C = bool((T.T @ C10 @ T == C10).all())
        det_T = int(Ts.det())
        cp = sp.Poly(Ts.charpoly(x).as_expr(), x).as_expr()
        det_TmI = int((Ts - sp.eye(10)).det())
        print(f"  {name}: preserves_C10={ok_C}, det={det_T}, det(T-I)={det_TmI}, charpoly == P_10: {sp.simplify(cp - lehmer) == 0}")

    # Null vectors delta and delta' in E10 (S1)
    delta10 = np.array(list(THETA) + [1, 0], dtype=np.int64)
    # Verify delta10 . E8 = 0 and delta10 . alpha_8 = -1, delta10 . alpha_9 = 0
    # Wait: check ComplementOfE8.deltaN 10! On alpha_8 (index 8): <theta + e_8, e_8> = theta_7*(-1) + 2 = 2*(-1) + 2 = 0!
    # Right! deltaN 10 = (2,3,4,6,5,4,3,2,1,0) is orthogonal to E9, pairs 0 with alpha_8 and -1 with alpha_9!
    #Wait: let's check both (theta, 1, 0) and (2 theta, 2, 1)? No, deltaPrimeN 10 = deltaN 10 + e_9 = (2,3,4,6,5,4,3,2,1,1) has <delta', alpha_9> = -1 + 2 = +1? No, check!
    print("\nChecking integer null basis from S1 (delta, delta'):")
    delta_prime = np.array(list(THETA) + [1, 1], dtype=np.int64)
    print(f"  delta10 = {delta10.tolist()}, C10@delta10 = {(C10 @ delta10).tolist()}, norm^2 = {int(delta10 @ C10 @ delta10)}")
    print(f"  delta'  = {delta_prime.tolist()}, C10@delta'  = {(C10 @ delta_prime).tolist()}, norm^2 = {int(delta_prime @ C10 @ delta_prime)}")
    print(f"  <delta10, delta'> = {int(delta10 @ C10 @ delta_prime)}")
    # Test action of T_lin on delta10 and delta_prime
    print(f"  T_lin @ delta10 = {(T_lin @ delta10).tolist()}")
    print(f"  T_lin @ delta'  = {(T_lin @ delta_prime).tolist()}")

    # High precision eigendecomposition of T_lin and T_bip
    C10_mp = mp.matrix(C10.tolist())
    for label, T in [("T_lin", T_lin), ("T_bip", T_bip)]:
        print(f"\n--- Spectral & Billiard Axis Analysis for {label} ---")
        T_mp = mp.matrix(T.tolist())
        # Compute Lehmer root rho > 1 to 50 digits
        rho = mp.findroot(lambda z: z**10 + z**9 - z**7 - z**6 - z**5 - z**4 - z**3 + z + 1, mp.mpf("1.17628"))
        inv_rho = 1 / rho
        print(f"  rho     = {mp.nstr(rho, 25)}")
        print(f"  1/rho   = {mp.nstr(inv_rho, 25)}")
        print(f"  ln(rho) = {mp.nstr(mp.log(rho), 25)}")

        # Exact algebraic null eigenvectors via adjugate / QR nullspace of (T - rho I)
        def nullvec(lam):
            A = T_mp - lam * mp.eye(10)
            # Replace first column/row via SVD to get 1D nullvector cleanly
            _, _, Vt = mp.svd_r(A)
            # Wait: svd_r for real matrix returns U, S, V^T; smallest singular vector is last row of Vt
            v = mp.matrix([Vt[9, j] for j in range(10)])
            return v

        u_plus = nullvec(rho)
        u_minus = nullvec(inv_rho)
        # Ensure future-pointing orientation consistent with delta10 (i.e. <x, delta10> < 0)
        delta_mp = mp.matrix(delta10.tolist())
        if (u_plus.T * C10_mp * delta_mp)[0, 0] > 0:
            u_plus = -u_plus
        if (u_minus.T * C10_mp * delta_mp)[0, 0] > 0:
            u_minus = -u_minus

        res_p = mp.norm(T_mp * u_plus - rho * u_plus)
        res_m = mp.norm(T_mp * u_minus - inv_rho * u_minus)
        n2_p = (u_plus.T * C10_mp * u_plus)[0, 0]
        n2_m = (u_minus.T * C10_mp * u_minus)[0, 0]
        ip_pm = (u_plus.T * C10_mp * u_minus)[0, 0]
        # Scale u_minus so <u_+, u_-> = -1
        u_minus = u_minus / (-ip_pm)
        ip_pm = (u_plus.T * C10_mp * u_minus)[0, 0]

        print(f"  ||T u_+ - rho u_+|| = {mp.nstr(res_p, 6)}, ||T u_- - rho^-1 u_-|| = {mp.nstr(res_m, 6)}")
        print(f"  <u_+, u_+> = {mp.nstr(n2_p, 6)}, <u_-, u_-> = {mp.nstr(n2_m, 6)}, <u_+, u_-> = {mp.nstr(ip_pm, 6)}")

        # Pairings of u_+ and u_- with the 10 simple roots (alpha_0 .. alpha_9)
        c_plus = [(C10_mp * u_plus)[i, 0] for i in range(10)]
        c_minus = [(C10_mp * u_minus)[i, 0] for i in range(10)]
        print("  Wall pairings (<u_+, a_i>, <u_-, a_i>) and crossing s_i along gamma(s)=e^s u_+ + e^-s u_-:")
        crossings = []
        signs_equal = True
        for i in range(10):
            cp, cm = c_plus[i], c_minus[i]
            if cp * cm < 0:
                s_i = mp.mpf("0.5") * mp.log(-cm / cp)
                crossings.append((float(s_i), i))
                s_str = mp.nstr(s_i, 12)
            else:
                s_str = "NONE (same sign)"
            print(f"    i={i}: <u_+,a_i>={mp.nstr(cp, 8):>13}, <u_-,a_i>={mp.nstr(cm, 8):>13}, s_i={s_str}")

        # Check all unit-circle eigenvalues (using np.linalg.eig for the 8 complex roots, verified via P_10)
        eigs = np.linalg.eigvals(T.astype(np.float64))
        unit_mags = sorted([abs(ev) for ev in eigs])
        print(f"  All 10 |eigenvalues| sorted: {[round(m, 10) for m in unit_mags]}")

        # Check hyperbolic axis gamma(s) = e^s u_+ + e^{-s} u_- along fundamental chamber K
        # Note gamma(s) has <gamma(s), gamma(s)> = 2 <u_+, u_-> = -2 < 0 (timelike!).
        # Inside fundamental Weyl chamber K (dual positive roots: <x, alpha_i> <= 0 for all i=0..9):
        # Check max_{i} <gamma(s), alpha_i> across s in [-5, 5] and check wall intersections in [0, ln(rho)]!
        crossings.sort()
        print(f"  Sorted wall crossings s_i: {[(i, round(s, 6)) for s, i in crossings]}")
        # Find intervals where gamma(s) is inside K or inside some single chamber
        # Actually test T(gamma(s)) = gamma(s + ln(rho)): shifting s by ln(rho) MUST advance by 1 period!
        # What chambers does gamma(s) visit as s varies from -2*ln(rho) to +2*ln(rho)?
        ln_rho = float(mp.log(rho))
        print(f"  Period L = ln(rho) = {ln_rho:.8f}")
        s_test = np.linspace(-ln_rho, 2 * ln_rho, 1200)
        # Count how many of <gamma(s), a_i> are > 0 vs <= 0 at sample points, especially at s = 0, L/2
        pos_counts = set()
        min_max_ip = 1e9
        for sv in s_test:
            vals = [float(mp.exp(sv) * c_plus[i] + mp.exp(-sv) * c_minus[i]) for i in range(10)]
            max_ip = max(vals)
            if max_ip < min_max_ip:
                min_max_ip = max_ip
            pos_counts.add(sum(1 for v in vals if v > 0))
        print(f"  Along axis gamma(s): number of violated walls (<gamma,a_i> > 0) ranges over {sorted(pos_counts)}, min(max_i <gamma,a_i>) = {min_max_ip:.6f}")

        # Now fold gamma(s) into fundamental chamber K using greedy Weyl reflections!
        # For any timelike x in future lightcone (<x, delta10> < 0): while some <x, a_i> > 0, reflect x -> s_i(x).
        # Let's track the exact Weyl chamber element w(s) taking gamma(s) into K for a grid of s in [0, ln_rho]!
        def fold_to_K(vec_mp):
            v = vec_mp.copy()
            word_ref = []
            for step in range(200):
                ips = [(C10_mp * v)[i, 0] for i in range(10)]
                mx = max(ips)
                if mx <= mp.mpf("1e-30"):
                    return v, word_ref
                idx = ips.index(mx)
                # s_idx(v) = v - <v, a_idx> e_idx
                v[idx, 0] = v[idx, 0] - mx
                word_ref.append(idx)
            raise RuntimeError("did not terminate")

        print("  Folding gamma(s) into fundamental chamber K = {x : <x, a_i> <= 0}:")
        seen_words = []
        for k_pt in range(25):
            sv = (k_pt / 24.0) * ln_rho
            gv = mp.exp(sv) * u_plus + mp.exp(-sv) * u_minus
            v_folded, w_ref = fold_to_K(gv)
            if not seen_words or seen_words[-1][1] != w_ref:
                seen_words.append((sv, w_ref))
            if k_pt in (0, 6, 12, 18, 24):
                ips_f = [float((C10_mp * v_folded)[i, 0]) for i in range(10)]
                print(f"    s={sv/ln_rho:.2f}*L: chamber_word={w_ref}, max<v_K,a_i>={max(ips_f):.3e}")
        print("  Distinct chamber words traversed across [0, L]:")
        for sv, w_ref in seen_words:
            print(f"    from s={sv/ln_rho:.4f}*L: {w_ref}")


if __name__ == "__main__":
    main()
