"""X4: Coupling weight (number of the five met)/6 vs CRY-1575 counts and fermion mass ordering."""
from collections import Counter, defaultdict
from fractions import Fraction
import sys

sys.path.insert(0, ".")
from physics import e8, labels, tick


def inner_e8(u, v):
    return sum(u[i] * e8.CARTAN[i][j] * v[j] for i in range(8) for j in range(8))


def main():
    roots = list(e8.ROOTS)
    chi = [r for r in roots if labels.counts(r) == (24, 6) and sum(r) > 0]
    assert len(chi) == 5
    b_day = tick.day_vector()
    assert tuple(sum(chi[k][i] for k in range(5)) for i in range(8)) == b_day

    tick_lab = {r: labels.tick_frame_label(r) for r in roots}

    print("=== 1. NUMBER OF FIVE MET, WEIGHT w = (# met)/6, AND |f|/6 BY TICK KIND ===")
    stats = defaultdict(set)
    counts_by_kind = Counter()
    for r in roots:
        kind = tick_lab[r].kind
        counts_by_kind[kind] += 1
        pairings = [inner_e8(r, c) for c in chi]
        num_met = sum(1 for x in pairings if x != 0)
        f_val = sum(pairings)
        w_met = Fraction(num_met, 6)
        w_f = Fraction(abs(f_val), 6)
        E, Q = labels.counts(r)
        stats[kind].add((num_met, abs(f_val), w_met, w_f, (E, Q), tuple(sorted(pairings))))

    print(f"{'kind':13s} {'N':>3s} {'(E,Q)':>9s} {'#met':>4s} {'w_met=#/6':>9s} {'|f|':>4s} {'|f|/6':>7s} {'pairings pattern'}")
    for kind in sorted(stats, key=lambda k: (min(x[2] for x in stats[k]), k)):
        for num_met, af, w_met, w_f, eq, pat in sorted(stats[kind]):
            print(f"{kind:13s} {counts_by_kind[kind]:3d} {str(eq):>9s} {num_met:4d} {str(w_met):>9s} {af:4d} {str(w_f):>7s} {pat}")

    print("\n=== 2. LEFT-RIGHT PAIR WEIGHTS (vs CRY-1575 AND MEASURED FERMION ORDERING) ===")
    # Single-hand weight w = (# met)/6
    w = {"W": Fraction(0, 6), "gluon": Fraction(0, 6), "Q": Fraction(1, 6), "d^c": Fraction(2, 6),
         "L": Fraction(3, 6), "u^c": Fraction(4, 6), "nu^c": Fraction(2, 6), "e^c": Fraction(5, 6),
         "X": Fraction(5, 6)}
    wf = {"Q": Fraction(1, 6), "d^c": Fraction(2, 6), "L": Fraction(3, 6), "u^c": Fraction(4, 6),
          "nu^c": Fraction(0, 6), "e^c": Fraction(6, 6)}

    fermions = [
        ("nu (L x mover)", "L", "nu^c", Fraction(0, 1)),  # signed |f f'|/30 = 0, CRY-1575 unsigned 4/5
        ("d  (Q x d^c)",   "Q", "d^c",  Fraction(1, 15)),
        ("u  (Q x u^c)",   "Q", "u^c",  Fraction(2, 15)),
        ("e  (L x e^c)",   "L", "e^c",  Fraction(3, 5)),
    ]
    print("Fermion         w_L    w_R(#/6)   w_L*w_R     w_L+w_R   |f|/6 prod   CRY-1575(|f f'|/30)  CRY-1575(unsigned)")
    cry_unsign = {"nu (L x mover)": "4/5 (blind)", "d  (Q x d^c)": "7/15", "u  (Q x u^c)": "2/5", "e  (L x e^c)": "3/5"}
    for name, L, R, cry_s in fermions:
        prod_m = w[L] * w[R]
        sum_m = w[L] + w[R]
        prod_f = wf[L] * wf[R]
        print(f"{name:14s}  {str(w[L]):4s}   {str(w[R]):8s}   {str(prod_m):6s}({float(prod_m):.4f})  {str(sum_m):6s}   {str(prod_f):6s}       {str(cry_s):18s}   {cry_unsign[name]}")

    print("\nMeasured mass scales (MeV, PDG guide): nu < 4.5e-7; Gen1: e=0.511 < u=2.16 < d=4.67; Gen2: mu=105.7 < s=93.4 < c=1270; Gen3: tau=1777 < b=4180 < t=172690.")
    print("Orderings from w=(#met)/6:")
    print("  - Single-root (#met)/6:      W,g (0) < Q (1/6) < d^c,mover (1/3) < L (1/2) < u^c (2/3) < X,e^c (5/6)")
    print("  - Product w_L*w_R (#met/6):  d (1/18) < u (1/9) < nu (1/6) < e (5/12)")
    print("  - Additive w_L+w_R:          d (1/2) < u (5/6) = nu (5/6) < e (4/3)")
    print("  - Product |f|/6:             nu (0) < d (1/18) < u (1/9) < e (1/2)  [matches CRY-1575's |f f'|/30 ordering, off by factor 5/6 vs 6/5]")
    print("Note: ALL combinations place e above d and u (violated in Gen1 e<u<d and Gen3 tau<b<t), give L!=R for one fermion, and are blind to generation.")


if __name__ == "__main__":
    main()
