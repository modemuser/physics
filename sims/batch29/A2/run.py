"""A2: Left and right of one particle (exact integers & Fractions)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from collections import defaultdict
from common import (
    ROOTS, INDEX, TL, OLD, OL, DAY, PN, IDX, L0, LB0,
    places, add, sub, inner_q, ripple_parts
)
from physics import tick

ROOT_SET = set(ROOTS)
BITS = {r: tick.bits(r) for r in ROOTS}
RIP = {r: ripple_parts(r)[4] for r in ROOTS}
FSUM = {r: tick.day_sum(r) for r in ROOTS}
CNTS = {r: tick.counts(r) for r in ROOTS}


def best_lag(g1, g2):
    corrs = [sum(g1[t] * g2[(t + d) % DAY] for t in range(DAY)) for d in range(DAY)]
    max_val = max(corrs)
    min_val = min(corrs)
    abs_val = max(abs(x) for x in corrs)
    max_lags = [d for d, v in enumerate(corrs) if v == max_val]
    min_lags = [d for d, v in enumerate(corrs) if v == min_val]
    abs_lags = [d for d, v in enumerate(corrs) if abs(v) == abs_val]
    return corrs[0], max_val, max_lags, min_val, min_lags, abs_val, abs_lags


def bits_stats(seq):
    E = sum(1 for x in seq if x == 0)
    Q = DAY - E
    f = sum(seq)
    mean_sq = Fr(sum(x * x for x in seq), DAY)
    return E, Q, f, mean_sq


print("=== A2: Left and right joined by a neutral Higgs-type root ===")
# Channels:
# Lepton e: a_L in L (charge -1), b_R in e^c (charge +1), h in L0 (a+b+h=0)
# Down d:   a_L in Q (charge -1/3), b_R in d^c (charge +1/3), h in L0
# Up u:     a_L in Q (charge +2/3), b_R in u^c (charge -2/3), h in LB0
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

print(f"Total joining triples found: e={sum(1 for x in triples if x[0]=='e')}, "
      f"d={sum(1 for x in triples if x[0]=='d')}, u={sum(1 for x in triples if x[0]=='u')}")

for ch in ("e", "d", "u"):
    sub_t = [t for t in triples if t[0] == ch]
    print(f"\n--- Channel {ch} ({len(sub_t)} triples) ---")
    by_places = defaultdict(list)
    for _, a, b, h in sub_t:
        gL, gR = BITS[a], BITS[b]
        c0, cmax, max_lags, cmin, min_lags, cabs, abs_lags = best_lag(gL, gR)
        df = FSUM[a] - FSUM[b]
        sum_b = tuple(gL[t] + gR[t] for t in range(DAY))
        dif_b = tuple(gL[t] - gR[t] for t in range(DAY))
        Es, Qs, fs, ms_s = bits_stats(sum_b)
        Ed, Qd, fd, ms_d = bits_stats(dif_b)
        dr = abs(RIP[a] - RIP[b])
        rec = {
            "a": a, "b": b, "h": h,
            "pL": places(a), "pR": places(b), "ph": places(h),
            "c0": c0, "cmax": cmax, "max_lags": tuple(max_lags),
            "cmin": cmin, "min_lags": tuple(min_lags),
            "cabs": cabs, "abs_lags": tuple(abs_lags),
            "df": df, "sum_EQ": (Es, Qs), "sum_r": RIP[sub((0,)*8, h)],
            "dif_EQ": (Ed, Qd), "dif_r": ripple_parts(sub(a, b))[4],
            "dr": dr,
            "oldL": (OLD[a].kind, OLD[a].generation),
            "oldR": (OLD[b].kind, OLD[b].generation),
            "olL": (OL[a].kind, OL[a].generation),
            "olR": (OL[b].kind, OL[b].generation),
        }
        by_places[(rec["pL"], rec["pR"], rec["ph"])].append(rec)

    # Check if colour-blind within (pL, pR, ph)
    for pk in sorted(by_places.keys()):
        recs = by_places[pk]
        sigs = set((r["c0"], r["cmax"], r["max_lags"], r["cmin"], r["min_lags"], r["df"], r["sum_EQ"], r["dif_EQ"], r["dif_r"], r["dr"]) for r in recs)
        assert len(sigs) == 1, f"Multiple signatures in {ch} {pk}: {sigs}"

    # Show dependence on place pair across all 30 triples (or 90/3)
    inv_all = set()
    by_h_4X = []
    for pk in sorted(by_places.keys()):
        r0 = by_places[pk][0]
        inv_all.add((r0["c0"], r0["cmax"], r0["cmin"], r0["df"], r0["sum_EQ"], r0["dif_EQ"], r0["dif_r"], r0["dr"]))
        if pk[2] == ("4", "X"):
            by_h_4X.append(r0)

    print(f"  Distinct (c0, cmax, cmin, df, sum_EQ, dif_EQ, dif_r, dr) across ALL place triples: {len(inv_all)}")
    for s in sorted(inv_all):
        print(f"    c0={s[0]:3d} cmax={s[1]:2d} cmin={s[2]:3d} df={s[3]:3d} sum_EQ={s[4]} dif_EQ={s[5]} dif_r={s[6]} |rL-rR|={s[7]}")

    print(f"  Table for joining root on {{4, X}} (3 generations = places 1, 2, 3):")
    for r0 in by_h_4X:
        print(f"    pL={r0['pL']} pR={r0['pR']} | c0={r0['c0']:3d} cmax={r0['cmax']}@{list(r0['max_lags'])} "
              f"cmin={r0['cmin']}@{list(r0['min_lags'])} df={r0['df']} dif_EQ={r0['dif_EQ']} dif_r={r0['dif_r']} "
              f"OLD=({r0['oldL'][0]}{r0['oldL'][1]}, {r0['oldR'][0]}{r0['oldR'][1]}) "
              f"OL=({r0['olL'][0]}{r0['olL'][1]}, {r0['olR'][0]}{r0['olR'][1]})")

print("\n-- Full table of ALL 30 place triples for e, d, u (c0, max_lag, min_lag, dif_EQ, dif_r) --")
for ch in ("e", "d", "u"):
    sub_t = [t for t in triples if t[0] == ch]
    seen_pk = {}
    for _, a, b, h in sub_t:
        pk = (places(a), places(b), places(h))
        if pk in seen_pk:
            continue
        gL, gR = BITS[a], BITS[b]
        c0, cmax, max_lags, cmin, min_lags, cabs, abs_lags = best_lag(gL, gR)
        dif_b = tuple(gL[t] - gR[t] for t in range(DAY))
        Ed, Qd, _, _ = bits_stats(dif_b)
        seen_pk[pk] = (c0, cmax, max_lags, cmin, min_lags, (Ed, Qd), ripple_parts(sub(a, b))[4])
    print(f"  [{ch}] {len(seen_pk)} place configs -> values of c0: {sorted(set(v[0] for v in seen_pk.values()))}, "
          f"dif_EQ: {sorted(set(v[5] for v in seen_pk.values()))}, dif_r: {sorted(set(v[6] for v in seen_pk.values()))}")
    for pk in sorted(seen_pk.keys()):
        v = seen_pk[pk]
        print(f"    h={pk[2]} L={pk[0]} R={pk[1]}: c0={v[0]:3d} cmax={v[1]}@{v[2]} cmin={v[3]}@{v[4]} dif_EQ={v[5]} dif_r={v[6]}")
