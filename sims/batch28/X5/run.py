"""X5: Repeat the 5-root construction from another ten-type multiplet (Q or u^c at the 5 places)."""
import itertools
from collections import Counter, defaultdict
import sys

sys.path.insert(0, ".")
from physics import e8, labels, tick


def inner_e8(u, v):
    return sum(u[i] * e8.CARTAN[i][j] * v[j] for i in range(8) for j in range(8))


def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M)))


def add_vec(u, v):
    return tuple(a + b for a, b in zip(u, v))


def main():
    roots = list(e8.ROOTS)
    W = tick.tick_matrix().tolist()
    b_day = tick.day_vector()
    tick_lab = {r: labels.tick_frame_label(r) for r in roots}

    # Build cyclic chi_0..chi_4
    raw_chi = [r for r in roots if labels.counts(r) == (24, 6) and sum(r) > 0]
    chi = [raw_chi[0]]
    for _ in range(4):
        chi.append(mat_vec(W, chi[-1]))
    assert tuple(sum(chi[k][i] for k in range(5)) for i in range(8)) == b_day

    def place_of(r):
        # Single non-zero inner product with chi (for Q, u^c, or e^c: which chi index)
        ps = [inner_e8(r, chi[k]) for k in range(5)]
        nz = [k for k, v in enumerate(ps) if v != 0]
        return nz, tuple(ps)

    for kind_name in ("e^c", "ebar", "u^c", "ubar(u)", "Q", "Qbar"):
        subset = [r for r in roots if tick_lab[r].kind == kind_name]
        print(f"\n=== KIND {kind_name} (count = {len(subset)}) ===")
        by_place = defaultdict(list)
        for r in subset:
            p = tick_lab[r].generation[1]
            by_place[p].append(r)

        print("Roots per place:", {p: len(by_place[p]) for p in sorted(by_place)})
        # Check pairwise inner products inside same place and across different places
        same_p_norms = Counter()
        diff_p_norms = Counter()
        for p1 in range(5):
            for p2 in range(p1, 5):
                for a in by_place[p1]:
                    for b in by_place[p2]:
                        if p1 == p2:
                            if a != b:
                                same_p_norms[inner_e8(a, b)] += 1
                        else:
                            diff_p_norms[inner_e8(a, b)] += 1
        print(f"Pairwise <r1, r2> (same place, distinct roots): {dict(sorted(same_p_norms.items()))}")
        print(f"Pairwise <r1, r2> (different places): {dict(sorted(diff_p_norms.items()))}")

        # Enumerate ALL 5-tuples selecting one root from each place p=0..4
        total_tuples = 1
        for p in range(5):
            total_tuples *= len(by_place[p])
        gram_patterns = Counter()
        sum_norms_for_pattern = defaultdict(Counter)
        w_fixed_count = 0
        w_kept_count = 0
        mut_pos1 = []
        mut_zero = []
        for tup in itertools.product(*(by_place[p] for p in range(5))):
            prods = tuple(sorted(inner_e8(tup[i], tup[j]) for i in range(5) for j in range(i + 1, 5)))
            s = (0,) * 8
            for r in tup:
                s = add_vec(s, r)
            sn2 = inner_e8(s, s)
            gram_patterns[prods] += 1
            sum_norms_for_pattern[prods][sn2] += 1
            if mat_vec(W, s) == s:
                w_fixed_count += 1
            if all(mat_vec(W, r) in tup for r in tup):
                w_kept_count += 1
            if all(x == 1 for x in prods):
                mut_pos1.append((tup, s, sn2))
            if all(x == 0 for x in prods):
                mut_zero.append((tup, s, sn2))

        print(f"Total 1-per-place 5-tuples tested: {total_tuples}")
        print(f"5-tuples whose sum is W-fixed: {w_fixed_count}; set kept by W: {w_kept_count}")
        print("All Gram off-diag multiset patterns (count, <sum,sum>):")
        for pat, cnt in sorted(gram_patterns.items(), key=lambda kv: -kv[1]):
            print(f"  prods={pat} -> count={cnt}, <sum,sum>={dict(sum_norms_for_pattern[pat])}")
        print(f"All-+1 5-tuples inside {kind_name}: {len(mut_pos1)}")
        print(f"All-0  5-tuples inside {kind_name}: {len(mut_zero)}")
        if mut_pos1:
            t0, s0, sn0 = mut_pos1[0]
            orth_cnt = sum(1 for r in roots if all(inner_e8(r, x) == 0 for x in t0))
            print(f"  Sample all-+1: <sum,sum>={sn0}, <sum,b_day>={inner_e8(s0, b_day)}, orth_roots={orth_cnt}")
        if mut_zero:
            t0, s0, sn0 = mut_zero[0]
            orth_cnt = sum(1 for r in roots if all(inner_e8(r, x) == 0 for x in t0))
            print(f"  Sample all-0:  <sum,sum>={sn0}, <sum,b_day>={inner_e8(s0, b_day)}, orth_roots={orth_cnt}")


if __name__ == "__main__":
    main()
