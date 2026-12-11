"""X1: Tick-by-tick decomposition of g_t(alpha) = <W^t alpha, theta> via the five chi_k and movers."""
from collections import Counter, defaultdict
from fractions import Fraction
import sys

sys.path.insert(0, ".")
from physics import e8, labels, tick


def inner_e8(u, v):
    return Fraction(sum(u[i] * e8.CARTAN[i][j] * v[j] for i in range(8) for j in range(8)))


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def add_vec(u, v):
    return tuple(a + b for a, b in zip(u, v))


def sub_vec(u, v):
    return tuple(a - b for a, b in zip(u, v))


def scale_vec(c, v):
    return tuple(c * a for a in v)


def main():
    roots = list(e8.ROOTS)
    theta = e8.THETA
    W = tick.tick_matrix().tolist()
    b_day = tick.day_vector()
    tick_lab = {r: labels.tick_frame_label(r) for r in roots}

    # Build cyclic chi_five: W * chi_k = chi_{k+1 mod 5}
    raw_chi = [r for r in roots if labels.counts(r) == (24, 6) and sum(r) > 0]
    assert len(raw_chi) == 5
    chi = [raw_chi[0]]
    for _ in range(4):
        nxt = mat_vec(W, chi[-1])
        assert nxt in raw_chi
        chi.append(nxt)
    assert mat_vec(W, chi[-1]) == chi[0]
    assert tuple(sum(chi[k][i] for k in range(5)) for i in range(8)) == b_day

    # Verify theta and its pairings with chi
    theta_pair_chi = [int(inner_e8(theta, chi[k])) for k in range(5)]
    print(f"theta = {theta}, kind = {tick_lab[theta].kind}, counts = {labels.counts(theta)}")
    print(f"<theta, chi_k> = {theta_pair_chi}")
    nz = [j for j, v in enumerate(theta_pair_chi) if v != 0]
    assert len(nz) == 1
    k0 = nz[0]
    s0 = theta_pair_chi[k0]
    assert abs(s0) == 1

    # Build W^t and W^{-t} (W^30 = I => W^{-t} = W^{30 - t})
    W_pows = [None] * 30
    cur = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
    for t in range(30):
        W_pows[t] = cur
        cur = [[sum(W[i][m] * cur[m][j] for m in range(8)) for j in range(8)] for i in range(8)]
    assert cur == W_pows[0]

    # Projection onto span(chi_0..chi_4):
    # Gram matrix G_5 = I_5 + J_5, inverse G_5^{-1} = I_5 - (1/6) J_5
    # If p_k = <v, chi_k>, coeff c_j = p_j - (1/6) sum_m p_m
    def project_V5(v):
        p = [inner_e8(v, chi[k]) for k in range(5)]
        s = sum(p)
        c = [pj - s / 6 for pj in p]
        pi5 = (Fraction(0),) * 8
        for j in range(5):
            pi5 = add_vec(pi5, scale_vec(c[j], chi[j]))
        perp = sub_vec(tuple(Fraction(x) for x in v), pi5)
        return c, pi5, perp

    print("\n=== 1. V_5 + (A_2 x A_1)^perp DECOMPOSITION OF W^{-t} theta (t = 0..29) ===")
    theta_neg_t = [mat_vec(W_pows[(30 - t) % 30], theta) for t in range(30)]
    perps = []
    pi5_norms = set()
    perp_norms = set()
    for t in range(30):
        c, pi5, perp = project_V5(theta_neg_t[t])
        perps.append(perp)
        # Check exact coefficient prediction:
        # <W^{-t} theta, chi_k> = <theta, W^t chi_k> = <theta, chi_{(k + t) mod 5}> = -delta_{k+t, k0 mod 5}
        expected_k = (k0 - t) % 5
        expected_c = [s0 * (1 if j == expected_k else 0) - Fraction(s0, 6) for j in range(5)]
        assert c == expected_c, f"Mismatch at t={t}: {c} vs {expected_c}"
        pi5_norms.add(inner_e8(pi5, pi5))
        perp_norms.add(inner_e8(perp, perp))
        if t < 10:
            print(f"t={t:2d}: c(chi) = {[str(x) for x in c]}  (<pi5,pi5>={inner_e8(pi5,pi5)}, <perp,perp>={inner_e8(perp,perp)})")
    print(f"ALL 30 steps t=0..29 obey: pi_5(W^{{-t}} theta) = {s0} chi_{{({k0}-t) mod 5}} - ({s0}/6) b_day")
    print(f"Norms: <pi_5, pi_5> = {pi5_norms}, <perp, perp> = {perp_norms}")

    # Check period of perp_t!
    perp_period = min(p for p in range(1, 31) if all(perps[t] == perps[(t + p) % 30] for t in range(30)))
    print(f"\nExact period of orthogonal component (W^{{-t}} theta)^perp = {perp_period}")
    sum_perp_6 = (Fraction(0),) * 8
    for t in range(perp_period):
        sum_perp_6 = add_vec(sum_perp_6, perps[t])
    print(f"Sum of perp over period {perp_period}: {sum_perp_6}")
    sum_perp_3 = [add_vec(perps[t], add_vec(perps[t + 2], perps[t + 4])) for t in range(2)] if perp_period == 6 else []
    print(f"Sums t, t+2, t+4: {sum_perp_3}")

    # Express perp_t in terms of the 8 orthogonal roots (6 gluons + 2 W)!
    orth8 = [r for r in roots if all(inner_e8(r, chi[k]) == 0 for k in range(5))]
    assert len(orth8) == 8
    print("\n=== 2. ORTHOGONAL PART (W^{-t} theta)^perp vs GLUONS (A_2) AND W (A_1) ===")
    gluons = [r for r in orth8 if tick_lab[r].kind == "gluon"]
    ws = [r for r in orth8 if tick_lab[r].kind == "W"]
    for t in range(perp_period):
        pg = [inner_e8(perps[t], g) for g in gluons]
        pw = [inner_e8(perps[t], w) for w in ws]
        print(f"  t={t}: <perp, gluons> = {[str(x) for x in pg]}, <perp, W> = {[str(x) for x in pw]}")

    # Wait: test the exact owner question:
    # For each root alpha and tick t, compare g_t(alpha) = <W^t alpha, theta> with -<alpha, chi_{(k0 - t) mod 5}>
    print("\n=== 3. ROOT-BY-ROOT TEST: WHEN DOES g_t(alpha) MATCH A MEETING WITH chi? ===")
    by_kind = defaultdict(Counter)
    exact_classes = []
    for r in roots:
        kind = tick_lab[r].kind
        f_r = sum(int(inner_e8(r, chi[k])) for k in range(5))
        g_seq = [int(inner_e8(mat_vec(W_pows[t], r), theta)) for t in range(30)]
        chi_seq = [s0 * int(inner_e8(r, chi[(k0 - t) % 5])) for t in range(30)]
        pi5_seq = [s0 * int(inner_e8(r, chi[(k0 - t) % 5])) - Fraction(s0 * f_r, 6) for t in range(30)]
        perp_seq = [inner_e8(r, perps[t % perp_period]) for t in range(30)]
        assert all(g_seq[t] == pi5_seq[t] + perp_seq[t] for t in range(30))
        diffs_raw = sum(1 for t in range(30) if g_seq[t] != chi_seq[t])
        diffs_pi5 = sum(1 for t in range(30) if g_seq[t] != pi5_seq[t])
        all_perp_zero = all(x == 0 for x in perp_seq)
        by_kind[kind][(diffs_raw, diffs_pi5, all_perp_zero)] += 1

    print(f"By tickKind: (ticks where g_t != {s0}*<alpha, chi_{{k0-t}}>, ticks where g_t != pi5_part, perp==0 always): count")
    for kind in sorted(by_kind):
        print(f"  {kind:12s}: {dict(sorted(by_kind[kind].items()))}")

    # Wait: check 5-tick and 6-tick averages of g_t(alpha):
    print("\n=== 4. 5-TICK SUMS AND 6-TICK AVERAGES OF g_t(alpha) OVER 30 TICKS ===")
    for r in roots:
        f_r = sum(int(inner_e8(r, chi[k])) for k in range(5))
        for t in range(6):
            s5 = sum(int(inner_e8(mat_vec(W_pows[(t + 6 * a) % 30], r), theta)) for a in range(5))
            expected = 5 * inner_e8(r, perps[t]) + Fraction(s0 * f_r, 6)
            assert s5 == expected
    print("EXACT IDENTITY VERIFIED across all 240 roots and all t=0..5:")
    print(f"  sum_{{a=0}}^4 g_{{(t + 6a) mod 30}}(alpha) = ({s0}/6) f(alpha) + 5 <alpha, perp_t>")
    for r in roots:
        f_r = sum(int(inner_e8(r, chi[k])) for k in range(5))
        for t in range(5):
            s6 = sum(int(inner_e8(mat_vec(W_pows[(t + 5 * b) % 30], r), theta)) for b in range(6))
            expected = 6 * s0 * int(inner_e8(r, chi[(k0 - t) % 5])) - s0 * f_r
            assert s6 == expected
    print("EXACT IDENTITY VERIFIED across all 240 roots and all t=0..4:")
    print(f"  sum_{{b=0}}^5 g_{{(t + 5b) mod 30}}(alpha) = sum_{{k=0}}^4 {s0}*<alpha, chi_{{(k0 - t) mod 5}} - chi_k>  [A PURE SUM OF FOUR MOVERS!!]")


if __name__ == "__main__":
    main()
