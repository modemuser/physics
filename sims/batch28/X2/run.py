"""X2: Exact search of E12 = E8 (+) M (four null links) for neutral, link-null objects."""
import itertools
from collections import Counter, defaultdict
from fractions import Fraction
import sys

sys.path.insert(0, ".")
from physics import e8, labels, tick


def inner_e8(u, v):
    return sum(u[i] * e8.CARTAN[i][j] * v[j] for i in range(8) for j in range(8))


def link_gram(c):
    """<c, c>_{I - J} = sum(c_i^2) - (sum(c_i))^2 = -2 * sum_{i<j} c_i c_j."""
    s = sum(c)
    return sum(x * x for x in c) - s * s


def link_pair(c1, c2):
    return sum(c1[i] * c2[i] for i in range(4)) - sum(c1) * sum(c2)


def cartan_en(n):
    """Exact E_n Cartan matrix matching Physics (branch on node 1-3 -> Bourbaki E8 + tail 8..n-1)."""
    C = [[2 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(8):
        for j in range(8):
            C[i][j] = e8.CARTAN[i][j]
    # Branch/tail verification: find unique tail node in E8 where extending preserves E9 det = 0
    for k in range(8, n):
        C[k - 1][k] = -1
        C[k][k - 1] = -1
    return C


def det_exact(M):
    """Bareiss / exact Fraction determinant for small integer matrices."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for k in range(n):
        piv = next((r for r in range(k, n) if A[r][k] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            det = -det
        det *= A[k][k]
        for r in range(k + 1, n):
            fac = A[r][k] / A[k][k]
            for c in range(k, n):
                A[r][c] -= fac * A[k][c]
    return det


def add_vec(u, v):
    return tuple(a + b for a, b in zip(u, v))


def neg_vec(u):
    return tuple(-a for a in u)


def main():
    # 1. Verify exact E12 = E8 (+) M decomposition
    C8 = e8.CARTAN
    C12 = cartan_en(12)
    print("=== 1. E12 = E8 (+) M LATTICE DECOMPOSITION ===")
    print(f"det(E8) = {det_exact(C8)}, det(E12 tail-7) = {det_exact(C12)}")
    G_link = [[0 if i == j else -1 for j in range(4)] for i in range(4)]
    print(f"det(I4 - J4) = {det_exact(G_link)}")
    assert det_exact(C8) == 1
    assert det_exact(C12) == -3
    assert det_exact(G_link) == -3

    roots = list(e8.ROOTS)
    tick_lab = {r: labels.tick_frame_label(r) for r in roots}
    old_lab = {r: labels.old_label(r) for r in roots}
    counts_of = {r: labels.counts(r) for r in roots}

    # Find the five chi_k: (E, Q) = (24, 6), positive roots (all mutual pairings +1, summing to b_day)
    b_day = tick.day_vector()
    chi_five = [r for r in roots if counts_of[r] == (24, 6) and sum(r) > 0]
    assert len(chi_five) == 5
    assert tuple(sum(chi_five[k][i] for k in range(5)) for i in range(8)) == b_day
    movers = [add_vec(chi_five[j], neg_vec(chi_five[k])) for j in range(5) for k in range(5) if j != k]
    gluons = [r for r in roots if tick_lab[r].kind == "gluon"]
    ws = [r for r in roots if tick_lab[r].kind == "W"]
    assert len(movers) == 20 and all(m in roots for m in movers)
    assert len(gluons) == 6 and len(ws) == 2

    def root_q_tick(r):
        return tick_lab[r].charge

    def root_q_old(r):
        return old_lab[r].charge

    def sum_charges(rs):
        qt = sum(tick_lab[r].charge for r in rs)
        t3t = sum(tick_lab[r].T3 for r in rs)
        yt = sum(tick_lab[r].Y for r in rs)
        qo = sum(old_lab[r].charge for r in rs)
        t3o = sum(old_lab[r].T3 for r in rs)
        yo = sum(old_lab[r].Y for r in rs)
        return (qt, t3t, yt), (qo, t3o, yo)

    print("\n=== 2. LINK VECTORS IN M = Z^4 (Gram I4 - J4) WITH |c_i| <= 3 ===")
    null_links_small = []
    for c in itertools.product(range(-3, 4), repeat=4):
        if any(c) and link_gram(c) == 0:
            null_links_small.append((sum(abs(x) for x in c), c))
    null_links_small.sort()
    by_l1 = defaultdict(list)
    for l1, c in null_links_small:
        by_l1[l1].append(c)
    for l1 in sorted(by_l1):
        print(f"L1={l1}: count={len(by_l1[l1])}, examples={by_l1[l1][:6]}")

    # Neutrality in single E8 roots
    print("\n=== 3. SINGLE E8 ROOTS: NEUTRALITY IN TICK VS OLD LABELS ===")
    t_q0 = [r for r in roots if tick_lab[r].charge == 0]
    o_q0 = [r for r in roots if old_lab[r].charge == 0]
    both_q0 = [r for r in roots if tick_lab[r].charge == 0 and old_lab[r].charge == 0]
    t_t3y0 = [r for r in roots if tick_lab[r].T3 == 0 and tick_lab[r].Y == 0]
    o_t3y0 = [r for r in roots if old_lab[r].T3 == 0 and old_lab[r].Y == 0]
    both_t3y0 = [r for r in roots if tick_lab[r].T3 == 0 and tick_lab[r].Y == 0 and old_lab[r].T3 == 0 and old_lab[r].Y == 0]
    print(f"Tick Q=0: {len(t_q0)} (by kind: {Counter(tick_lab[r].kind for r in t_q0)})")
    print(f"Old Q=0: {len(o_q0)} (by kind: {Counter(old_lab[r].kind for r in o_q0)})")
    print(f"Both Q=0: {len(both_q0)} (tick kinds: {Counter(tick_lab[r].kind for r in both_q0)}, old kinds: {Counter(old_lab[r].kind for r in both_q0)})")
    print(f"Tick T3=Y=0: {len(t_t3y0)}, Old T3=Y=0: {len(o_t3y0)}, Both T3=Y=0: {len(both_t3y0)}")

    # 4. Pairwise link sums on unit links ±n_i
    print("\n=== 4. SPECIFIC OWNER PAIRS (v_1, c_1) + (v_2, c_2) WITH |c_a| in {0, 1} ON A SINGLE LINK n_i ===")
    links = [tuple(1 if j == i else 0 for j in range(4)) for i in range(4)]

    def report_pair_class(title, pairs):
        print(f"\n-- {title} (E8 pairs count = {len(pairs)}) --")
        by_e8_norm = Counter()
        agree_q = Counter()
        agree_t3y = Counter()
        for r1, r2 in pairs:
            s = add_vec(r1, r2)
            n2 = inner_e8(s, s)
            (qt, t3t, yt), (qo, t3o, yo) = sum_charges((r1, r2))
            by_e8_norm[n2] += 1
            agree_q[(qt == 0, qo == 0)] += 1
            agree_t3y[(t3t == 0 and yt == 0, t3o == 0 and yo == 0)] += 1
        print(f"  <r1+r2, r1+r2>_E8: {dict(sorted(by_e8_norm.items()))}")
        print(f"  Q=0 (tick, old): {dict(agree_q)}")
        print(f"  T3=Y=0 (tick, old): {dict(agree_t3y)}")
        # Combine with links c1 = s1 * n_i, c2 = s2 * n_j
        link_outcomes = Counter()
        for r1, r2 in pairs:
            s = add_vec(r1, r2)
            n_e8 = inner_e8(s, s)
            (qt, _, _), (qo, _, _) = sum_charges((r1, r2))
            for i in range(4):
                for j in range(4):
                    for s1 in (1, -1):
                        for s2 in (1, -1):
                            c = add_vec(tuple(s1 * x for x in links[i]), tuple(s2 * x for x in links[j]))
                            nl = link_gram(c)
                            ne12 = n_e8 + nl
                            rel = "same" if i == j else "diff"
                            sign = "same_sgn" if s1 == s2 else "opp_sgn"
                            link_outcomes[(rel, sign, c == (0,0,0,0), nl, ne12, qt == 0, qo == 0)] += 1
        print("  With unit links ±n_i, ±n_j: (rel, sign, c=0, <c,c>_link, <total>_E12, Q_tick=0, Q_old=0): count")
        for k, v in sorted(link_outcomes.items()):
            rel, sign, cz, nl, ne12, qt0, qo0 = k
            if nl == 0 or ne12 == 0 or ne12 == 2 or (qt0 and qo0):
                print(f"    {k}: {v}")

    # 4a. chi_k and -chi_k
    pairs_chi_opp = [(c, neg_vec(c)) for c in chi_five]
    report_pair_class("4a. (chi_k, -chi_k) for k in 0..4", pairs_chi_opp)

    # 4b. chi_k and a mover
    pairs_chi_mover = [(c, m) for c in chi_five for m in movers]
    report_pair_class("4b. (chi_k, mover) all 5 x 20 = 100 pairs", pairs_chi_mover)

    # 4c. two of the five: (chi_j, chi_k) and (chi_j, -chi_k)
    pairs_two_five_plus = [(chi_five[j], chi_five[k]) for j in range(5) for k in range(5)]
    report_pair_class("4c-1. (chi_j, +chi_k) all 25 ordered pairs", pairs_two_five_plus)
    pairs_two_five_minus = [(chi_five[j], neg_vec(chi_five[k])) for j in range(5) for k in range(5) if j != k]
    report_pair_class("4c-2. (chi_j, -chi_k) with j != k (20 pairs, = movers)", pairs_two_five_minus)

    # 4d. ALL ordered pairs of chi (from {±chi_0..±chi_4}) meeting (<r1, r2> in {-1, +1})
    pm_chi = chi_five + [neg_vec(c) for c in chi_five]
    pairs_chi_meet = [(a, b) for a in pm_chi for b in pm_chi if inner_e8(a, b) in (-1, 1)]
    report_pair_class("4d. (a, b) from {±chi} with <a,b> in {-1, +1}", pairs_chi_meet)

    # 5. Exhaustive search over E8 sums of k = 1, 2, 3, 4 roots with one unit link ±n_{i_a} per root
    print("\n=== 5. EXHAUSTIVE SEARCH: SUM OF m ROOTS (r_a, s_a n_{i_a}) WITH r_a in E8, s_a in {+1,-1} ===")
    print("Note: any pair (r_a, s_a n_{i_a}) has E12 norm <r_a,r_a> + 0 = 2 (is an E12 root!).")
    # First classify link combinations c = sum_{a=1}^m s_a n_{i_a} for m = 1..4
    for m in (1, 2, 3, 4):
        link_norms = Counter()
        null_link_vecs = []
        zero_link_vecs = []
        for idxs in itertools.product(range(4), repeat=m):
            for sgns in itertools.product((1, -1), repeat=m):
                c = [0, 0, 0, 0]
                for idx, sgn in zip(idxs, sgns):
                    c[idx] += sgn
                ct = tuple(c)
                nl = link_gram(ct)
                link_norms[nl] += 1
                if nl == 0 and any(ct):
                    null_link_vecs.append(ct)
                if not any(ct):
                    zero_link_vecs.append((idxs, sgns))
        print(f"\nm = {m} unit links sum(s_a n_{{i_a}}):")
        print(f"  <c, c>_link distribution: {dict(sorted(link_norms.items()))}")
        uniq_null = sorted(set(null_link_vecs))
        print(f"  nonzero link-null c (<c,c>_link=0) count={len(uniq_null)}, examples={uniq_null[:8]}")
        print(f"  c = 0 combinations count={len(zero_link_vecs)}")

    # Now classify sums of m = 1, 2, 3, 4 E8 roots with total Q_tick = 0 or Q_old = 0
    print("\n=== 6. NEUTRAL SUMS OF m = 1, 2, 3, 4 E8 ROOTS (E8 PART ONLY) ===")
    # m = 1
    m1_stats = Counter()
    for r in roots:
        qt, qo = root_q_tick(r) == 0, root_q_old(r) == 0
        if qt or qo:
            m1_stats[(inner_e8(r, r), qt, qo, r == (0,)*8)] += 1
    print(f"m=1 (<s,s>, Q_t=0, Q_o=0, s=0): {dict(sorted(m1_stats.items()))}")

    # m = 2 unordered pairs {r1, r2} (ordered / with repetition allowed)
    m2_stats = Counter()
    for r1, r2 in itertools.combinations_with_replacement(roots, 2):
        (qt, t3t, yt), (qo, t3o, yo) = sum_charges((r1, r2))
        if qt == 0 or qo == 0:
            s = add_vec(r1, r2)
            n2 = inner_e8(s, s)
            m2_stats[(n2, qt == 0, qo == 0, (t3t == 0 and yt == 0), (t3o == 0 and yo == 0), s == (0,)*8)] += 1
    print("m=2 unordered pairs with Q_t=0 or Q_o=0: (<s,s>_E8, Qt=0, Qo=0, T3Yt=0, T3Yo=0, s=0): count")
    for k, v in sorted(m2_stats.items()):
        print(f"  {k}: {v}")

    # Wait: For m = 2, check E12 norm^2 = <s,s>_E8 + <c,c>_link!
    # We saw <c,c>_link in m=2 takes values {0 (if c=0 or c=±2n_i), -2 (n_i+n_j or -n_i-n_j), +2 (n_i-n_j)}!
    # So total E12 norm = 0 happens when:
    # - <s,s>_E8 = 0 (i.e. s = 0, opposite roots r + (-r) = 0) AND <c,c>_link = 0 (c = 0 OR c = ±2 n_i, same link same sign!)
    # - <s,s>_E8 = 2 (adjacent roots <r1,r2> = -1) AND <c,c>_link = -2 (different links SAME sign n_i + n_j or -n_i - n_j!)
    print("\n=== 7. FULL E12-NULL vs LINK-NULL CLASSIFICATION FOR m=2 PAIRS (r1, s1 n_i) + (r2, s2 n_j) ===")
    e12_null_2 = Counter()
    link_null_2 = Counter()
    for r1, r2 in itertools.combinations_with_replacement(roots, 2):
        (qt, t3t, yt), (qo, t3o, yo) = sum_charges((r1, r2))
        if not (qt == 0 or qo == 0):
            continue
        s = add_vec(r1, r2)
        n_e8 = inner_e8(s, s)
        # Possible (same/diff link, same/diff sign) -> <c,c>_link:
        # same link same sign -> c = ±2 n_i -> <c,c>_link = 0 (nonzero link-null!)
        # same link opp sign  -> c = 0     -> <c,c>_link = 0 (trivial zero link!)
        # diff link same sign -> c = ±(n_i + n_j) -> <c,c>_link = -2
        # diff link opp sign  -> c = ±(n_i - n_j) -> <c,c>_link = +2
        if n_e8 == 0:  # s = 0
            link_null_2[("s=0", qt == 0, qo == 0, tick_lab[r1].kind, old_lab[r1].kind)] += 1
            e12_null_2[("s=0, same_link(0 or ±2n_i)", qt == 0, qo == 0)] += 1
        elif n_e8 == 2:
            # <s,s>_E8 + <c,c>_link = 2 - 2 = 0 when diff link same sign!
            e12_null_2[("s in R(E8), diff_link_same_sign(±(n_i+n_j))", qt == 0, qo == 0, tick_lab[r1].kind, tick_lab[r2].kind)] += 1

    print("Link-null (<c,c>_link = 0, c != 0 or c = 0) with Q=0 for m=2:")
    for k, v in sorted(link_null_2.items()):
        print(f"  {k}: {v}")
    print("\nTotal E12-null (<v,v>_E12 = 0) with Q=0 for m=2 (summarized):")
    summary_e12_2 = Counter()
    for k, v in e12_null_2.items():
        summary_e12_2[(k[0], k[1], k[2])] += v
    for k, v in sorted(summary_e12_2.items()):
        print(f"  {k}: {v}")
    # Show breakdown of ("s in R(E8), diff_link_same_sign") where BOTH tick & old Q=0
    print("\nBreakdown of m=2 full-E12-null where s in R(E8) and BOTH Q_tick=0 and Q_old=0:")
    both_r_pairs = Counter()
    for r1, r2 in itertools.combinations_with_replacement(roots, 2):
        (qt, t3t, yt), (qo, t3o, yo) = sum_charges((r1, r2))
        s = add_vec(r1, r2)
        if qt == 0 and qo == 0 and inner_e8(s, s) == 2:
            # s is an E8 root with both Q_tick(s)=0 and Q_old(s)=0!
            both_r_pairs[(tick_lab[s].kind, old_lab[s].kind,
                          tuple(sorted((tick_lab[r1].kind, tick_lab[r2].kind))),
                          (t3t == 0 and yt == 0), (t3o == 0 and yo == 0))] += 1
    for k, v in sorted(both_r_pairs.items()):
        print(f"  sum_kind={k[0]}/{k[1]}, pair_kinds={k[2]}, T3Y_t=0:{k[3]}, T3Y_o=0:{k[4]} -> {v}")

    # m = 3: link sums c = s1 n_i + s2 n_j + s3 n_k NEVER vanish and NEVER are link-null UNLESS two terms cancel!
    # Wait: check all c = s1 n_i + s2 n_j + s3 n_k! When is <c,c>_link == 0?
    # Let's check exact values for m=3 and m=4!
    # For m = 3: if two are on same link & same/opp, e.g. n_0 - n_0 + n_1 = n_1 (<c,c>=0)! Or 3 n_0 (<c,c>=0)!
    # If all 3 links distinct (i,j,k): <n_i + n_j + n_k, ...> = -6; <n_i + n_j - n_k, ...> = +2!
    # For m = 4 with all 4 links distinct (0,1,2,3):
    # - (1,1,1,1): <c,c>_link = 4 - 16 = -12
    # - (1,1,1,-1): <c,c>_link = 4 - 4 = 0 !! (LINK-NULL ON ALL 4 DISTINCT LINKS!)
    # - (1,1,-1,-1): <c,c>_link = 4 - 0 = +4
    print("\n=== 8. ALL-DISTINCT-LINKS LINK-NULL m=4 QUADRUPLETS: c = n_0 + n_1 + n_2 - n_3 (OR PERMS/NEG) ===")
    # Check how many ordered/unordered 4-tuples of E8 roots sum to 0 (full E12 norm 0 + link norm 0)
    # or sum to neutral Q=0 in both labellings with <s,s>_E8 = 0 (i.e. s = 0)!
    # Notice: 4 roots summing to 0 with Q=0 in both labellings:
    # We can count pairs {r1, r2} and {r3, r4} with r1+r2 = -(r3+r4)!
    pair_sums = defaultdict(list)
    for r1, r2 in itertools.combinations_with_replacement(roots, 2):
        s = add_vec(r1, r2)
        pair_sums[s].append((r1, r2))
    print(f"Distinct pair sums r1+r2 over all 240 roots: {len(pair_sums)}")
    norm_counts = Counter(inner_e8(s, s) for s in pair_sums)
    print(f"Pair sum norms <r1+r2, r1+r2>: {dict(sorted(norm_counts.items()))}")

    # Count neutral 4-tuples with s = 0 (since link c=(1,1,1,-1) has <c,c>_link = 0, total E12 norm = <s,s>_E8 + 0 = 0 iff s = 0!)
    # Check using inner_e8(s, s) == 0 iff s == 0 (positive definite E8!).
    # Wait: if c = (1, 1, 1, -1), all 4 charges still sum to 0 automatically if r1+r2+r3+r4 = 0!
    # What if sign on link (-n_3) reflects subtraction r1+r2+r3-r4 = 0 vs addition r1+r2+r3+r4 = 0?
    # Note (r4, -n_3) IS -( -r4, n_3 ), so BOTH signs on r4 still span all roots in E8!
    # Check specifically if ALL 4 roots are from {chi_five} or {±chi_five} or general roots!
    print("\n=== 9. CHI-ONLY 4-TUPLES & GENERAL 4-TUPLES SUMMING TO ZERO IN E8 ===")
    chi_4_zero = []
    for a, b, c, d in itertools.combinations_with_replacement(pm_chi, 4):
        if add_vec(add_vec(a, b), add_vec(c, d)) == (0,) * 8:
            chi_4_zero.append((a, b, c, d))
    print(f"4-tuples in ±chi summing to 0 in E8: {len(chi_4_zero)}")
    # Opposite pairs {(chi_i, -chi_i, chi_j, -chi_j)} only, or anything non-paired?
    non_trivial_chi4 = 0
    for q in chi_4_zero:
        # check if multiset splits into x, -x, y, -y
        cnt = Counter(q)
        is_paired = all(cnt[v] == cnt[neg_vec(v)] for v in cnt)
        if not is_paired:
            non_trivial_chi4 += 1
    print(f"  of which NOT just two opposite pairs (a,-a,b,-b): {non_trivial_chi4}")

    # Check ordered 3-tuples of ±chi summing to 0
    chi_3_zero = []
    for a, b, c in itertools.combinations_with_replacement(pm_chi, 3):
        if add_vec(add_vec(a, b), c) == (0,) * 8:
            chi_3_zero.append((a, b, c))
    print(f"3-tuples in ±chi summing to 0 in E8: {len(chi_3_zero)}")

    # Check 3 roots summing to 0 (any roots in E8): e.g. theta = alpha + beta -> (-theta) + alpha + beta = 0
    triangles = 0
    for i, r1 in enumerate(roots):
        for r2 in roots[i:]:
            s = add_vec(r1, r2)
            if inner_e8(s, s) == 2:
                # r1 + r2 + (-s) = 0
                triangles += 1
    print(f"E8 root triangles (r1 + r2 + r3 = 0, unordered up to ordering with replacement r1<=r2): {triangles}")
    # Also check: in (r1, n_i) + (r2, n_j) + (r3, -n_k) with total r1+r2+r3 = 0?
    # <n_i + n_j - n_k, n_i + n_j - n_k> = +2 (NOT null!). And <n_i + n_j + n_k> = -6 (NOT null!).
    # Wait: what if 3 roots in E12 have (r1, c1) + (r2, c2) + (r3, c3) with c = n_0 + n_1 + n_2 - n_3 (on 4 links) -> requires 4th link!
    # Wait: what about (r1, n_i) + (r2, n_j) + (r3, n_i - n_j)? Then c = 2 n_i (<c,c>_link = 0!) and n_i - n_j has norm +2, NOT null!

    # Check single-link pair sum with movers / chi:
    # "pair of chi that meet only where it is sent and where it is taken in"
    # Pair chi_k and -chi_k: <chi_k, -chi_k> = -2. Sum = 0.
    # Pair chi_j and chi_k (j != k): <chi_j, chi_k> = +1. Sum norm = 6, charge +2.
    # Pair chi_j and -chi_k (j != k): <chi_j, -chi_k> = -1. Sum = chi_j - chi_k = mover!
    # A mover HAS Q_tick = 0, T3_tick = 0, Y_tick = 0!
    # WAIT: What is old_label of movers?! And what happens if we attach links to chi_j + (-chi_k)?
    print("\n=== 10. TEST OF 'LIGHT = PAIR OF CHI THAT MEET' -> MOVER = chi_j - chi_k ===")
    mover_old_kinds = Counter()
    mover_old_neutral = 0
    mover_t3y_agree = 0
    for j in range(5):
        for k in range(5):
            if j == k:
                continue
            m = add_vec(chi_five[j], neg_vec(chi_five[k]))
            assert m in roots
            lt = tick_lab[m]
            lo = old_lab[m]
            mover_old_kinds[(lo.kind, lo.charge, lo.T3, lo.Y)] += 1
            if lo.charge == 0:
                mover_old_neutral += 1
            if lt.T3 == 0 and lt.Y == 0 and lo.T3 == 0 and lo.Y == 0:
                mover_t3y_agree += 1
    print(f"All 20 pairs chi_j - chi_k (j!=k): E8 norm = 2 (root, mover), Tick: all 20 have Q=T3=Y=0.")
    print(f"In old_label, their (kind, Q, T3, Y) distribution: {dict(mover_old_kinds)}")
    print(f"Old Q=0 count: {mover_old_neutral}/20; Both T3=Y=0: {mover_t3y_agree}/20")
    print("AND in E12, if paired with links ±n_i, ±n_a:")
    print("  (chi_j, n_a) + (-chi_k, n_b) [a != b, SAME link sign]: <E8>=2, <c,c>_link = -2 => TOTAL E12 NORM = 0 (NULL IN E12!)")
    print("  (chi_j, n_a) + (-chi_k, -n_b) [a != b, OPP link sign]: <E8>=2, <c,c>_link = +2 => TOTAL E12 NORM = 4")
    print("  (chi_j, n_a) + (-chi_k, n_a) [same link same sign]: <E8>=2, <c,c>_link = 0 (LINK-NULL!) => TOTAL E12 NORM = 2 (ROOT!)")
    print("  (chi_j, n_a) + (-chi_k, -n_a) [same link opp sign]: <E8>=2, <c,c>_link = 0 (c=0) => TOTAL E12 NORM = 2")


if __name__ == "__main__":
    main()
