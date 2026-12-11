"""B5: The walk's mass (candidates from A2 as mixing angle m in CRY-088)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

import math
from fractions import Fraction as Fr
import sympy as sp
from common import ROOTS, TL, DAY, L0, LB0, places, sub, ripple_parts
from physics import tick

print("=== B5: The walk's mass ===")
ROOT_SET = set(ROOTS)
BITS = {r: tick.bits(r) for r in ROOTS}
RIP = {r: ripple_parts(r)[4] for r in ROOTS}
FSUM = {r: tick.day_sum(r) for r in ROOTS}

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
    vals = set()
    for _, a, b, h in sub_t:
        gL, gR = BITS[a], BITS[b]
        c0 = sum(gL[t] * gR[t] for t in range(DAY))
        cmax = max(sum(gL[t] * gR[(t + d) % DAY] for t in range(DAY)) for d in range(DAY))
        sL2 = sum(x * x for x in gL)
        sR2 = sum(x * x for x in gR)
        df = abs(FSUM[a] - FSUM[b])
        dr = abs(RIP[a] - RIP[b])
        Qd = sum(1 for t in range(DAY) if gL[t] - gR[t] != 0)
        vals.add((c0, cmax, sL2, sR2, df, dr, Qd))
    assert len(vals) == 1
    c0, cmax, sL2, sR2, df, dr, Qd = next(iter(vals))

    print(f"\nChannel {ch} (constant across all place triples / generations):")
    cands = [
        ("C1: sin m = |sum g_L g_R|/30", sp.Rational(abs(c0), 30), "sin"),
        ("C2: sin m = |sum g_L g_R|/sqrt(sum g_L^2 sum g_R^2)", sp.Integer(abs(c0)) / sp.sqrt(sL2 * sR2), "sin"),
        ("C3: sin m = |f_L - f_R|/30", sp.Rational(df, 30), "sin"),
        ("C4: sin m = |r_L - r_R|", sp.Rational(dr.numerator, dr.denominator), "sin"),
        ("C5: sin m = cmax/30", sp.Rational(cmax, 30), "sin"),
        ("C6: cos m = Q(a_L - b_R)/30", sp.Rational(Qd, 30), "cos"),
        ("C7: m = |sum g_L g_R|/30 rad", sp.Rational(abs(c0), 30), "rad"),
        ("C8: m = |f_L - f_R|/30 rad", sp.Rational(df, 30), "rad"),
    ]
    for name, x_val, mode in cands:
        if mode == "sin":
            tan_m = sp.simplify(x_val / sp.sqrt(1 - x_val**2))
        elif mode == "cos":
            tan_m = sp.simplify(sp.sqrt(1 - x_val**2) / x_val)
        else:
            tan_m = sp.tan(x_val)
        print(f"  {name:52s} -> {mode}={x_val}  tan(m) = {tan_m} (~{float(sp.N(tan_m)):.8f})")
