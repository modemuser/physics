"""A6: A mass from the level (drift rate, time to differ by 1 and by |f_h|, beat period)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from collections import defaultdict
from common import ROOTS, TL, OLD, DAY, L0, LB0, places, sub, load_pdg_guide
from physics import tick

print("=== A6: A mass from the level ===")
ROOT_SET = set(ROOTS)
BITS = {r: tick.bits(r) for r in ROOTS}
FSUM = {r: tick.day_sum(r) for r in ROOTS}

def level_seq(r, T_max=100):
    g = BITS[r]
    lv = [0]
    for t in range(T_max):
        lv.append(lv[-1] - g[t % DAY])
    return lv

triples = []
for h in list(L0.values()) + list(LB0.values()):
    for a in ROOTS:
        b = sub((0,)*8, tuple(x + y for x, y in zip(a, h)))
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
    print(f"\n--- Channel {ch} ({len(sub_t)} triples) ---")
    by_pk = {}
    all_sigs = set()
    for _, a, b, h in sub_t:
        fL, fR, fh = FSUM[a], FSUM[b], FSUM[h]
        df = fL - fR
        dv = Fr(df, DAY)
        t_diff_1 = Fr(DAY, abs(df))
        t_diff_h = Fr(DAY * abs(fh), abs(df))
        # Ripple difference sequence (period dividing 30)
        lvL = level_seq(a, 120)
        lvR = level_seq(b, 120)
        # Periodic part of level_L(t) - level_R(t): diff(t) + (df/30)*t
        rip_diff = [Fr(lvL[t] - lvR[t]) + dv * t for t in range(DAY)]
        # Minimal period of rip_diff mod 30
        per = next(p for p in range(1, DAY + 1) if DAY % p == 0 and all(rip_diff[t] == rip_diff[(t + p) % DAY] for t in range(DAY)))
        # Actual discrete tick t > 0 where |lvL[t] - lvR[t]| >= 1 and >= |fh|
        t1_exact = next(t for t in range(1, 121) if abs(lvL[t] - lvR[t]) >= 1)
        th_exact = next(t for t in range(1, 121) if abs(lvL[t] - lvR[t]) >= abs(fh))
        sig = (fL, fR, fh, df, dv, t_diff_1, t_diff_h, per)
        all_sigs.add(sig)
        pk = (places(a), places(b), places(h))
        by_pk[pk] = (sig, t1_exact, th_exact, min(rip_diff), max(rip_diff))
    print(f"  Exact (fL, fR, fh, df, dv, t_1, t_h, beat_period): {sorted(all_sigs)}")
    print(f"  Distinct discrete (t1_exact, th_exact) across all {len(by_pk)} place configs: "
          f"{sorted(set((v[1], v[2]) for v in by_pk.values()))}")
    for pk in sorted(by_pk.keys()):
        if pk[2] == ("4", "X"):
            v = by_pk[pk]
            print(f"    h={{4,X}} L={pk[0]} R={pk[1]}: t1_exact={v[1]}, th_exact={v[2]}, rip_diff_range=[{v[3]}, {v[4]}]")

pdg = load_pdg_guide()
print("\n-- Pattern vs PDG guide (guide, not a result) --")
print("  Drift rates |f_L - f_R|/30: d=1/30 < u=5/30 < e=9/30 (opposite to 3rd gen, matches neither 1st nor 3rd gen mass order; zero gen hierarchy)")
print("  Inverse drift time 30/|f_L - f_R|: e=10/3 < u=6 < d=30 (matches 1st gen e < u < d, but fails 2nd/3rd gen and gives 0 gen splitting)")
print("  Guide PDG 1st gen (MeV):", pdg["e"]["MeV"], pdg["u"]["MeV"], pdg["d"]["MeV"])
print("  Guide PDG 2nd gen (MeV):", pdg["mu"]["MeV"], pdg["c"]["MeV"], pdg["s"]["MeV"])
print("  Guide PDG 3rd gen (MeV):", pdg["tau"]["MeV"], pdg["t"]["MeV"], pdg["b"]["MeV"])
