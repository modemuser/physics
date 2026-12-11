"""A5: Amplitudes and phases on the ring of five by place (exact Q(zeta_5) and Q(sqrt(5)))."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

import math
from collections import defaultdict
import sympy as sp
from common import ROOTS, TL, OLD, DAY, PN, L0, LB0, places, sub
from physics import tick

print("=== A5: Amplitudes and phases on the ring of five by place ===")

# Exact 30-tick Fourier coefficients for k=1, 2 in the cyclotomic ring Q[z] / (1+z+z^2+z^3+z^4):
# Use exact integer 5-bin sums s_m = sum_{b=0}^5 g_{m + 5b}, m=0..4.
# C_k = (1/30) sum_{m=0}^4 s_m z^{-km}, z = exp(2 pi i / 5).
# Note: in Q(sqrt(5)), cos(2pi/5) = (sqrt(5)-1)/4, cos(4pi/5) = -(sqrt(5)+1)/4.
# And |C_k|^2 = (1/900) sum_{m, n} s_m s_n cos(2 pi k (m - n) / 5).
# So a_{5,k}^2 = 4 |C_k|^2 = (1/225) [ sum s_m^2 + 2 cos(2pi k/5) sum_{m} s_m s_{m+1} + 2 cos(4pi k/5) sum_m s_m s_{m+2} ].
# That gives exact a_{5,k}^2 in Q(sqrt(5)) with zero slow sympy trig simplification!

BITS = {r: tick.bits(r) for r in ROOTS}
s5 = sp.sqrt(5)
COS_TAB = {
    0: sp.Integer(1),
    1: (s5 - 1) / 4,
    2: -(s5 + 1) / 4,
    3: -(s5 + 1) / 4,
    4: (s5 - 1) / 4,
}
SIN_TAB = {
    0: sp.Integer(0),
    1: sp.sqrt(10 + 2 * s5) / 4,
    2: sp.sqrt(10 - 2 * s5) / 4,
    3: -sp.sqrt(10 - 2 * s5) / 4,
    4: -sp.sqrt(10 + 2 * s5) / 4,
}


def fourier_5_exact(g):
    s = [sum(g[m + 5 * b] for b in range(6)) for m in range(5)]
    res = []
    for k in (1, 2):
        # C_k = (1/30) sum_m s_m (cos(2pi k m/5) - i sin(2pi k m/5))
        re = sp.expand(sum(s[m] * COS_TAB[(k * m) % 5] for m in range(5)) / 30)
        im = sp.expand(-sum(s[m] * SIN_TAB[(k * m) % 5] for m in range(5)) / 30)
        a_sq = sp.expand(4 * (re * re + im * im))
        ang_f = math.atan2(float(im), float(re)) / math.pi if a_sq != 0 else None
        res.append((re, im, a_sq, ang_f))
    return res[0], res[1], s


# Cache by the 5-tuple s (far fewer than 240 distinct s-tuples!)
CACHE = {}
F5_DATA = {}
by_kp = defaultdict(list)

for r in ROOTS:
    s = tuple(sum(BITS[r][m + 5 * b] for b in range(6)) for m in range(5))
    if s not in CACHE:
        CACHE[s] = fourier_5_exact(BITS[r])
    f1, f2, _ = CACHE[s]
    F5_DATA[r] = (f1, f2, s)
    by_kp[(TL[r].kind, places(r))].append((r, f1, f2))

print(f"Distinct 5-bin sum tuples across 240 roots: {len(CACHE)}")
print("\n-- Exact amplitudes and phases by TL kind and place --")
for kind in ["e^c", "u^c", "d^c", "L", "Q", "nu^c/singlet", "X", "gluon", "W"]:
    pks = sorted([pk for pk in by_kp if pk[0] == kind], key=lambda x: x[1])
    print(f"\nKind {kind} ({len(pks)} place configs):")
    amps_seen = set()
    for _, pk in pks[:10]:
        items = by_kp[(kind, pk)]
        sigs = sorted(set((it[1][2], it[2][2],
                           round(it[1][3], 10) if it[1][3] is not None else None,
                           round(it[2][3], 10) if it[2][3] is not None else None) for it in items))
        amps_seen.update((it[1][2], it[2][2]) for it in items)
        print(f"  place={str(pk):12s} ({len(items):2d} roots): (a1^2, a2^2, c1/pi, c2/pi) = {sigs}")
    if len(pks) > 10:
        print(f"  ... ({len(pks) - 10} more mover configs)")
        for _, pk in pks:
            for it in by_kp[(kind, pk)]:
                amps_seen.add((it[1][2], it[2][2]))
    print(f"  Distinct (a_{{5,1}}^2, a_{{5,2}}^2) across all places of {kind}: {amps_seen}")

# Joined pairs (a_L, b_R) with a_L + b_R + h = 0
print("\n-- Phase differences and cos(c_L - c_R) for joined pairs (e, d, u) --")
ROOT_SET = set(ROOTS)
triples = []
for h in list(L0.values()) + list(LB0.values()):
    for a in ROOTS:
        b = sub((0,) * 8, tuple(x + y for x, y in zip(a, h)))
        if b not in ROOT_SET:
            continue
        ka, kb = TL[a].kind, TL[b].kind
        if ka == "L" and kb == "e^c" and TL[h].kind == "L":
            triples.append(("e", a, b, h))
        elif ka == "Q" and kb == "d^c" and TL[h].kind == "L":
            triples.append(("d", a, b, h))
        elif ka == "Q" and kb == "u^c" and TL[h].kind == "Lbar":
            triples.append(("u", a, b, h))

for ch in ("e", "d", "u"):
    sub_t = [t for t in triples if t[0] == ch]
    print(f"\nChannel {ch} ({len(sub_t)} triples):")
    seen_p = {}
    distinct_cos = set()
    for _, a, b, h in sub_t:
        f1a, f2a, _ = F5_DATA[a]
        f1b, f2b, _ = F5_DATA[b]
        # Exact cos(c_L - c_R) = (re_a*re_b + im_a*im_b) / (|C_a|*|C_b|)
        # Since |C| = sqrt(a_sq)/2, denominator = sqrt(a_sq_a * a_sq_b) / 4.
        # Compute exact in Q(sqrt(5)) using sympy.simplify!
        num1 = sp.expand(f1a[0] * f1b[0] + f1a[1] * f1b[1])
        den1 = sp.sqrt(sp.expand(f1a[2] * f1b[2])) / 4
        cos1 = sp.simplify(num1 / den1)

        num2 = sp.expand(f2a[0] * f2b[0] + f2a[1] * f2b[1])
        den2 = sp.sqrt(sp.expand(f2a[2] * f2b[2])) / 4
        cos2 = sp.simplify(num2 / den2)

        dc1 = (f1a[3] - f1b[3]) % 2.0
        if dc1 > 1.0:
            dc1 -= 2.0
        dc2 = (f2a[3] - f2b[3]) % 2.0
        if dc2 > 1.0:
            dc2 -= 2.0

        pk = (places(a), places(b), places(h))
        seen_p[pk] = (f1a[3], f1b[3], dc1, cos1, f2a[3], f2b[3], dc2, cos2)
        distinct_cos.add((cos1, cos2))

    print(f"  Distinct (cos(dc1), cos(dc2)) across ALL {len(seen_p)} place configs: {len(distinct_cos)}")
    for c1, c2 in sorted(distinct_cos, key=lambda x: (float(x[0]), float(x[1]))):
        print(f"    cos(dc1) = {c1} (~{float(c1):+.10f}),  cos(dc2) = {c2} (~{float(c2):+.10f})")
    print("  For h on {4, X} (generations 1, 2, 3):")
    for pk in sorted(seen_p.keys()):
        if pk[2] == ("4", "X"):
            v = seen_p[pk]
            print(f"    L={pk[0]} R={pk[1]}: c1_L={v[0]:+.6f}pi, c1_R={v[1]:+.6f}pi, dc1={v[2]:+.6f}pi, cos(dc1)={v[3]} | "
                  f"c2_L={v[4]:+.6f}pi, c2_R={v[5]:+.6f}pi, dc2={v[6]:+.6f}pi, cos(dc2)={v[7]}")
