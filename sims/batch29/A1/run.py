"""A1: The ripple energy as a rest mass (exact Fractions)."""
import sys
import os
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))

from fractions import Fraction as Fr
from collections import defaultdict
import itertools
from common import (
    ROOTS, TL, OLD, OL, BVEC, DAY, CHI_LIST, places, add, inner_q, ripple_parts,
    load_pdg_guide
)
from physics import tick, frame

print("=== A1: The ripple energy as a rest mass (all 240 roots) ===")
rows = []
for r in ROOTS:
    E, Q = tick.counts(r)
    f = tick.day_sum(r)
    g = tick.bits(r)
    mean_g2 = Fr(sum(x * x for x in g), DAY)
    omega = Fr(Q, DAY)
    vd, r2, r3, r5, r_tot = ripple_parts(r)
    assert vd == Fr(f, DAY)
    assert mean_g2 == vd * vd + r_tot, (r, mean_g2, vd * vd + r_tot)
    rows.append({
        "root": r,
        "E": E,
        "Q": Q,
        "f": f,
        "v": vd,
        "v2": vd * vd,
        "r": r_tot,
        "r2": r2,
        "r3": r3,
        "r5": r5,
        "omega": omega,
        "diff_w": omega - vd * vd,
        "diff_w2": omega * omega - vd * vd,
        "tl_kind": TL[r].kind,
        "tl_gen": TL[r].generation,
        "old_kind": OLD[r].kind,
        "old_gen": OLD[r].generation,
        "ol_kind": OL[r].kind,
        "ol_gen": OL[r].generation,
    })

print("\n-- By tick's-frame kind (TL) --")
by_tl = defaultdict(list)
for row in rows:
    by_tl[row["tl_kind"]].append(row)

kind_summary = []
for k in sorted(by_tl.keys()):
    grp = by_tl[k]
    vals = sorted(set((x["E"], x["Q"], abs(x["f"]), x["v2"], x["r"], x["r2"], x["r3"], x["r5"], x["omega"], x["diff_w"], x["diff_w2"]) for x in grp))
    print(f"TL kind={k:14s} count={len(grp):2d} distinct_tuples={len(vals)}")
    for v_t in vals:
        E, Q, af, v2, rtot, r2, r3, r5, om, dw, dw2 = v_t
        print(f"   (E,Q)=({E:2d},{Q:2d}) |f|={af} v^2={str(v2):6s} r={str(rtot):8s} (r2={str(r2):4s}, r3={str(r3):5s}, r5={str(r5):8s}) w={str(om):5s} w-v^2={str(dw):8s} w^2-v^2={str(dw2):9s}")
    kind_summary.append((min(x["r"] for x in grp), k))

print("\n-- Order of TL kinds by r (increasing) --")
for rval, k in sorted(kind_summary):
    print(f"  {k:14s}: r = {rval} = {float(rval):.6f}, sqrt(r) = {float(rval)**0.5:.6f}")

print("\n-- Check generation/place dependence within each TL kind --")
for k in sorted(by_tl.keys()):
    grp = by_tl[k]
    by_p = defaultdict(set)
    for x in grp:
        by_p[places(x["root"])].add((x["v2"], x["r"], x["r2"], x["r3"], x["r5"], x["diff_w"]))
    distinct_across_places = set(frozenset(s) for s in by_p.values())
    print(f"  TL {k:14s}: {len(by_p)} place-keys, distinct (v^2,r,r2,r3,r5,w-v^2) sets across places = {len(distinct_across_places)}")

print("\n-- By older labels via gN (OLD) and raw old_label (OL) --")
for label_name, kkey, gkey in [("OLD (via gN)", "old_kind", "old_gen"), ("OL (raw physics.labels)", "ol_kind", "ol_gen")]:
    print(f"\n[{label_name}]")
    by_ok = defaultdict(lambda: defaultdict(set))
    for x in rows:
        by_ok[x[kkey]][x[gkey]].add((x["E"], x["Q"], x["f"], x["r"], x["r2"], x["r3"], x["r5"]))
    for ok in ["e", "nu", "u", "d", "e^c", "nu^c", "u^c", "d^c"]:
        if ok in by_ok:
            print(f"  kind={ok}:")
            for g in sorted(by_ok[ok].keys(), key=lambda z: (z is None, str(z))):
                print(f"    gen={str(g):4s}: {sorted(by_ok[ok][g])}")

print("\n-- Check omega^2 - v^2 constancy on multiplets --")
for k in sorted(by_tl.keys()):
    s = sorted(set(x["diff_w2"] for x in by_tl[k]))
    print(f"  TL {k:14s}: omega^2 - v^2 = {s}")

print("\n-- Ripple energy r for sums of m roots --")
print("1) Mutually +1 sets of chi (e^c, m = 1..5):")
for m in range(1, 6):
    vals = set()
    for comb in itertools.combinations(CHI_LIST, m):
        s = [sum(c[i] for c in comb) for i in range(8)]
        vd, r2, r3, r5, rtot = ripple_parts(s)
        g_sum = [sum(tick.bits(c)[t] for c in comb) for t in range(DAY)]
        mean_sq = Fr(sum(x * x for x in g_sum), DAY)
        assert mean_sq == vd * vd + rtot
        vals.add((inner_q(s, s), inner_q(s, BVEC), vd, r2, r3, r5, rtot))
    print(f"  m={m}: (|S|^2, f, v, r2, r3, r5, r) = {sorted(vals)}")

print("\n2) Sum of 4 frames (sum_{i=0}^3 C4^i alpha) for all 240 roots:")
C4 = tick.turn_of_four()
by_sum4 = defaultdict(set)
for r in ROOTS:
    gens = tick.generations(r)
    s = [sum(g[i] for g in gens) for i in range(8)]
    vd, r2, r3, r5, rtot = ripple_parts(s)
    by_sum4[TL[r].kind].add((inner_q(s, s), inner_q(s, BVEC), vd, r2, r3, r5, rtot))
for k in sorted(by_sum4.keys()):
    print(f"  TL {k:14s}: {len(by_sum4[k])} distinct (|S|^2, f, v, r2, r3, r5, r): {sorted(by_sum4[k])[:4]}")

pdg = load_pdg_guide()
print("\n-- PDG Guide (not a result) --")
for k in ["e", "mu", "tau", "u", "c", "t", "d", "s", "b"]:
    print(f"  {k}: {pdg[k]['MeV']} MeV ({pdg[k]['source']} {pdg[k]['pdgid']})")
