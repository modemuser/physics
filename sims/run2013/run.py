"""Run 2013: Exact 360-storey mirror overlap atlas and tower ceilings."""
import sys
sys.dont_write_bytecode = True

import json
import math
from itertools import combinations
import sympy as sp

CLOCKS = [
    ("E1(2)", 2, 1),
    ("E3(3)", 3, 0),
    ("E4(5)", 5, 4),
    ("E5(8)", 8, 5),
    ("E6(12)", 12, 6),
    ("E7(18)", 18, 7),
    ("E8(30)", 30, 8),
]

ALL_CYCLO_RULES = [(1, 0)] + [(h, k % h) for _, h, k in CLOCKS]


def coxeter_poly(N, x):
    num = sp.expand(x**(N - 2) * (x**3 - x - 1) + (x**3 + x**2 - 1))
    q, rem = sp.div(num, x - 1, x, domain="QQ")
    assert rem == 0, f"x-1 did not divide numerator at N={N}"
    return sp.Poly(q, x, domain="QQ")


def main():
    x = sp.Symbol("x")
    L = math.lcm(*[h for _, h, _ in CLOCKS])
    assert L == 360
    print("=" * 96)
    print("RUN 2013: EXACT 360-STOREY MIRROR OVERLAP ATLAS AND TOWER CEILINGS")
    print("=" * 96)
    print(f"LCM of the 7 finite mirror periods (2, 3, 5, 8, 12, 18, 30) = {L}")

    # 1. Exact cyclotomic divisor scan d = 1..240 via mod-Phi_d congruence
    A = sp.Poly(x**3 - x - 1, x, domain="QQ")
    B = sp.Poly(-(x**3 + x**2 - 1), x, domain="QQ")
    X = sp.Poly(x, x, domain="QQ")

    cyclo_hits = {}
    for d in range(1, 241):
        phi = sp.Poly(sp.cyclotomic_poly(d, x), x, domain="QQ")
        cur = A.rem(phi)
        Brem = B.rem(phi)
        mods = []
        for r in range(d):
            if cur == Brem:
                mods.append((r + 2) % d)
            cur = (cur * X).rem(phi)
        if mods:
            cyclo_hits[d] = sorted(mods)

    print("\n1. ALL CYCLOTOMIC DIVISORS Phi_d | P_N(x) FOR ANY N >= 3 (exact scan d = 1..240):")
    for d, mods in sorted(cyclo_hits.items()):
        print(f"  Phi_{d:3d} (deg {int(sp.degree(sp.cyclotomic_poly(d, x))):2d}): N mod {d} in {mods}")

    expected_hits = {
        1: [0], 2: [1], 3: [0], 5: [4], 8: [5], 12: [6], 18: [7], 30: [8]
    }
    assert cyclo_hits == expected_hits, f"Unexpected cyclotomic hits: {cyclo_hits}"

    # Verify N=9 double root at Phi_1
    P9 = coxeter_poly(9, x)
    phi1 = sp.Poly(x - 1, x, domain="QQ")
    assert P9.rem(phi1 * phi1) == 0
    for N_test in [10, 11, 12, 39, 69, 369]:
        PN = coxeter_poly(N_test, x)
        assert PN.eval(1) == 9 - N_test
        assert PN.rem(phi1) != 0
    print("  Verified Phi_1^2 | P_9 only, and P_N(1) = 9 - N for all tested N != 9.")

    # 2. Pairwise CRT compatibility across all 21 clock pairs
    print("\n2. PAIRWISE CRT COMPATIBILITY ACROSS ALL 21 PAIRS OF THE 7 FINITE CLOCKS (N >= 9):")
    meet_count = 0
    never_count = 0
    pair_rows = []
    for (n1, h1, k1), (n2, h2, k2) in combinations(CLOCKS, 2):
        g = math.gcd(h1, h2)
        if (k1 - k2) % g != 0:
            never_count += 1
            reason = f"gcd({h1},{h2})={g}: {k1%g} != {k2%g}"
            print(f"  NEVER : {n1:6s} & {n2:6s}  ({reason})")
            pair_rows.append({"pair": [n1, n2], "meets": False, "reason": reason})
        else:
            meet_count += 1
            lcm12 = math.lcm(h1, h2)
            first = [N for N in range(9, 9 + lcm12) if N % h1 == k1 % h1 and N % h2 == k2 % h2][0]
            print(f"  MEETS : {n1:6s} & {n2:6s}  first >= 9 at E_{first:3d}, period {lcm12:3d}")
            pair_rows.append({"pair": [n1, n2], "meets": True, "first": first, "period": lcm12})
    print(f"  Total: {meet_count} compatible pairs, {never_count} mutually exclusive pairs.")

    # 3. Complete enumeration over one 360-storey super-cycle N = 9..368
    combos = {}
    for N in range(9, 9 + L):
        present = tuple((name, h, k) for name, h, k in CLOCKS if N % h == k % h)
        if len(present) >= 2:
            key = tuple(name for name, _, _ in present)
            combos.setdefault(key, []).append(N)

    print("\n3. ALL 14 MULTI-CLOCK OVERLAP COMBINATIONS IN ONE 360-STOREY SUPER-CYCLE (N = 9..368):")
    overlap_summary = []
    for names, ns in sorted(combos.items(), key=lambda kv: (-len(kv[0]), kv[1][0])):
        hs = [h for nm, h, _ in CLOCKS if nm in names]
        lcm_set = math.lcm(*hs)
        with_supersets = [N for N in range(9, 9 + L) if all(N % h == k % h for nm, h, k in CLOCKS if nm in names)]
        assert len(with_supersets) == L // lcm_set
        print(f"  {len(names)} clocks {list(names)}: first E_{ns[0]:3d}, period {lcm_set:3d}, exact_count={len(ns):2d} (incl_supersets={len(with_supersets):2d}), exact_N={ns if len(ns)<=12 else ns[:6] + ['...'] + [ns[-1]]}")
        overlap_summary.append({
            "clocks": list(names),
            "num_clocks": len(names),
            "first_N": ns[0],
            "period": lcm_set,
            "exact_count_per_360": len(ns),
            "total_with_supersets_per_360": len(with_supersets),
            "all_N_first_cycle": ns,
        })

    # Assert maximal 3/4-clock patches
    maximal = [row for row in overlap_summary if row["num_clocks"] >= 3]
    assert len(maximal) == 8
    max_firsts = sorted(row["first_N"] for row in maximal)
    assert max_firsts == [9, 21, 29, 54, 61, 69, 79, 349], max_firsts
    print(f"\n  Maximal (>=3 clocks) first appearances: {max_firsts} (last new patch: E_349 before E_368 close).")

    # 4. Verify exact P_N(x) factorizations directly at key overlap & ceiling storeys
    key_N = [9, 13, 18, 21, 25, 29, 38, 39, 54, 61, 68, 69, 79, 189, 309, 349, 368, 369]
    print("\n4. DIRECT EXACT FACTORIZATION CHECK ON P_N(x) AT KEY OVERLAP & CEILING STOREYS:")
    phi_cache = {h: sp.Poly(sp.cyclotomic_poly(h, x), x, domain="QQ") for h, _ in ALL_CYCLO_RULES}
    key_results = []
    for N in key_N:
        PN = coxeter_poly(N, x)
        assert PN.eval(1) == 9 - N
        found_d = []
        rem_poly = PN
        for d, kmod in ALL_CYCLO_RULES:
            ph = phi_cache[d]
            if rem_poly.rem(ph) == 0:
                mult = 0
                while rem_poly.rem(ph) == 0:
                    rem_poly, _ = sp.div(rem_poly, ph, x, domain="QQ")
                    rem_poly = sp.Poly(rem_poly, x, domain="QQ")
                    mult += 1
                found_d.append((d, mult))
        crt_expected = [d for d, kmod in ALL_CYCLO_RULES if (d == 1 and N == 9) or (d > 1 and N % d == kmod)]
        assert [d for d, _ in found_d] == crt_expected, f"Mismatch at N={N}: {found_d} vs {crt_expected}"
        cyclo_str = " * ".join(f"Phi_{d}" + (f"^{m}" if m > 1 else "") for d, m in found_d)
        deg_rem = sp.degree(rem_poly)
        print(f"  N = {N:3d}: P_N(1) = {9-N:4d} | cyclotomics = {cyclo_str:32s} | residual irred/non-cyclo deg = {deg_rem}")
        key_results.append({
            "N": N,
            "P_N_at_1": 9 - N,
            "cyclotomics": found_d,
            "residual_deg": int(deg_rem),
        })

    # Verify repeat of first super-cycle at N=368 (Phi_30) and N=369 (Phi_2 Phi_3 Phi_5)
    assert [d for d, _ in key_results[-2]["cyclotomics"]] == [30]
    assert [d for d, _ in key_results[-1]["cyclotomics"]] == [2, 3, 5]

    with open("sims/run2013/results.json", "w") as f:
        json.dump({
            "lcm_period": L,
            "cyclotomic_rules": cyclo_hits,
            "pairwise_compatibility": pair_rows,
            "overlap_combinations_first_cycle": overlap_summary,
            "key_storeys": key_results,
        }, f, indent=2)
    print("\nAll assertions passed. Wrote sims/run2013/results.json.")


if __name__ == "__main__":
    main()
