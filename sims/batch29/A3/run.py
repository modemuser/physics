"""A3: The three roots of a mass term as one object (a + b + h = 0, A2 plane)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from collections import defaultdict
import numpy as np
import sympy as sp
from common import (
    ROOTS, TL, OLD, DAY, W_STD, L0, LB0,
    places, add, sub, inner_q
)
from physics import tick
from physics.e8 import CARTAN, act, inner

ROOT_SET = set(ROOTS)
W_POWS = [np.eye(8, dtype=np.int64)]
for _ in range(DAY):
    W_POWS.append(W_STD @ W_POWS[-1])

triples = []
for h in list(L0.values()) + list(LB0.values()):
    for a in ROOTS:
        b = sub((-x for x in h), a)
        if b not in ROOT_SET:
            continue
        ka, kb = TL[a].kind, TL[b].kind
        if ka == "L" and kb == "e^c" and TL[h].kind == "L":
            triples.append(("e", a, b, h))
        elif ka == "Q" and kb == "d^c" and TL[h].kind == "L":
            triples.append(("d", a, b, h))
        elif ka == "Q" and kb == "u^c" and TL[h].kind == "Lbar":
            triples.append(("u", a, b, h))

print("=== A3: The three roots of a mass term as one object (a + b + h = 0) ===")

# Compute exact Gram projection of Pi = span(a, b) under W^t:
# G_t[i, j] = <v_i, W^t v_j> with v_0 = a, v_1 = b.
# Orthonormal basis of Pi: e_1 = a / sqrt(2), e_2 = (a + 2b) / sqrt(6).
# In that orthonormal basis, projection matrix P(W^t|_Pi) = B^T G_t B where:
# B = [[1/sqrt(2), 1/sqrt(6)], [0, 2/sqrt(6)]].
# Wait: det(B) = 2/sqrt(12) = 1/sqrt(3), so det(M_t) = det(G_t) / 3 = cos(theta_1) cos(theta_2)!
# And tr(M_t) = (1/2) G_t[0,0] + (1/6)(G_t[0,0] + 2 G_t[0,1] + 2 G_t[1,0] + 4 G_t[1,1])
#             = (2/3) G_t[0,0] + (1/3)(G_t[0,1] + G_t[1,0]) + (2/3) G_t[1,1]
# Wait: since (a, b, h) are symmetric (a+b+h=0), tr(M_t) = (1/3)(<a, W^t a> + <b, W^t b> + <h, W^t h>)!
# Let's verify that exact identity and also compute eigenvalues of M_t^T M_t!

for ch in ("e", "d", "u"):
    sub_t = [t for t in triples if t[0] == ch]
    print(f"\n--- Channel {ch} ({len(sub_t)} triples) ---")
    by_inv = defaultdict(list)
    by_h4X = {}
    for _, a, b, h in sub_t:
        fa, fb, fh = tick.day_sum(a), tick.day_sum(b), tick.day_sum(h)
        assert fa + fb + fh == 0
        # Check if W maps Pi into Pi
        Wa, Wb = act(W_STD, a), act(W_STD, b)
        # Check rank of [a, b, Wa, Wb]
        M4 = sp.Matrix([list(a), list(b), list(Wa), list(Wb)])
        rk1 = M4.rank()
        # Check how many t in 0..29 return W^t(Pi) = Pi
        return_ts = [t for t in range(DAY) if sp.Matrix([list(a), list(b), list(act(W_POWS[t], a)), list(act(W_POWS[t], b))]).rank() == 2]

        dets = []
        trs = []
        antis = []
        for t in range(DAY):
            Wta = act(W_POWS[t], a)
            Wtb = act(W_POWS[t], b)
            Wth = act(W_POWS[t], h)
            g00 = inner(a, Wta)
            g01 = inner(a, Wtb)
            g10 = inner(b, Wta)
            g11 = inner(b, Wtb)
            detG = g00 * g11 - g01 * g10
            trM = Fr(inner(a, Wta) + inner(b, Wtb) + inner(h, Wth), 3)
            # Verify trM == (2*g00 + g01 + g10 + 2*g11)/3
            assert trM == Fr(2 * g00 + g01 + g10 + 2 * g11, 3)
            dets.append(Fr(detG, 3))
            trs.append(trM)
            # Signed skew part on Pi: (g01 - g10) / sqrt(3)
            antis.append(g01 - g10)

        # Principal angles at t=1 from M_1 = B^T G_1 B
        # Characteristic poly of M_1^T M_1 depends only on tr(M_1^T M_1) and det(M_1)^2
        # Let's compute exact M_1^T M_1 trace:
        G1 = [[inner(u, act(W_STD, v)) for v in (a, b)] for u in (a, b)]
        # Inverse of A2 Gram [[2,-1],[-1,2]] is [[2/3, 1/3],[1/3, 2/3]]
        invG = [[Fr(2, 3), Fr(1, 3)], [Fr(1, 3), Fr(2, 3)]]
        # tr(M_1^T M_1) = tr(invG * G1^T * invG * G1)
        P_mat = [[sum(invG[i][k] * G1[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        #Wait: in orthonormal coords M1 = B^T G1 B and B B^T = invG, so M1^T M1 has same trace as invG G1^T invG G1!
        mtm = [[sum(invG[i][k] * G1[l][k] * invG[l][m] * G1[m][j] for k in range(2) for l in range(2) for m in range(2)) for j in range(2)] for i in range(2)]
        tr_mtm = mtm[0][0] + mtm[1][1]
        det_m1 = dets[1]
        # Volume / area swept in 1 tick: sqrt(3) * sqrt(1 - det_m1^2)? Wait: area of parallelogram (a, b) is sqrt(3).
        # Area of projection vs orthogonal rejection: sin^2 + ... Let's record exact invariants:
        # (fa, fb, fh), rk1, tuple(return_ts), dets[1], trs[1], antis[1], tr_mtm, sum(dets), sum(trs), tuple(dets[:6]), tuple(trs[:6])
        sig = (
            (fa, fb, fh),
            rk1,
            tuple(return_ts),
            dets[1],
            trs[1],
            antis[1],
            tr_mtm,
            sum(dets),
            sum(trs),
            tuple(dets),
            tuple(trs),
            tuple(antis),
        )
        by_inv[sig].append((places(a), places(b), places(h), a, b, h))
        if places(h) == ("4", "X"):
            by_h4X[places(a), places(b)] = sig

    print(f"  Distinct invariant tuples across all {len(sub_t)} triples: {len(by_inv)}")
    for idx, (sig, items) in enumerate(sorted(by_inv.items(), key=lambda x: (x[0][3], x[0][4], x[0][5]))):
        p_set = sorted(set((it[0], it[1], it[2]) for it in items))
        print(f"  Class {idx+1} ({len(items)} triples, place configs={len(p_set)}): "
              f"f={sig[0]} rk={sig[1]} ret={sig[2]} det1={sig[3]} tr1={sig[4]} skew1={sig[5]} "
              f"tr(M1^T M1)={sig[6]} sum_det={sig[7]} sum_tr={sig[8]}")
        print(f"    sample places: {p_set[:4]}")

    print(f"  For h on {{4, X}} (3 generations):")
    for pk in sorted(by_h4X.keys()):
        sig = by_h4X[pk]
        print(f"    {pk}: det1={sig[3]} tr1={sig[4]} skew1={sig[5]} tr(M1^T M1)={sig[6]} sum_det={sig[7]} sum_tr={sig[8]}")
        # Exact singular values of M_1 (cos theta_1, cos theta_2) via sympy
        x = sp.Symbol("x")
        c2_sum = sp.Rational(sig[6].numerator, sig[6].denominator)
        c2_prod = sp.Rational(sig[3].numerator, sig[3].denominator) ** 2
        roots = sp.solve(x**2 - c2_sum * x + c2_prod, x)
        print(f"      cos^2(principal angles at t=1) = {roots} (~{[float(sp.N(r)) for r in roots]})")
