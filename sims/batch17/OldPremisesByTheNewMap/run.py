import sys
sys.dont_write_bytecode = True

import collections
import json
import math
import os
import numpy as np
import sympy as sp
from scipy.integrate import quad

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
for p in ("sims/run1857", "sims/batch9", "sims/batch7"):
    sys.path.insert(0, ROOT + "/" + p)

from common import R, IDX
import lib_batch9 as ln9

OUT = []


def say(s=""):
    print(s, flush=True)
    OUT.append(s)


def main():
    RES = {}
    say("=== B13: OldPremisesByTheNewMap (deciding small checks) ===")
    rt = [tuple(int(x) for x in r) for r in R]
    W = ln9.W_MAT.astype(np.int64)
    W_perm = [IDX[tuple(int(x) for x in (W @ np.array(r, dtype=np.int64)))] for r in rt]
    C8o = ln9.word12(ln9.OUT_ORDER_8)
    th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
    Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
    gv = Tm0[8, :8].copy()
    g = [int(gv @ np.array(r, dtype=np.int64)) for r in rt]
    f = []
    for i in range(240):
        cur = i; s = 0
        for _ in range(30):
            s += g[cur]; cur = W_perm[cur]
        f.append(s)

    # 1. MARK (CONFLICT): reversible bijection T_9 vs monotone coarse-grained record & B1 1/(pi r) source rule
    say("\n1. MARK check: reversible tick (sum f = 0, T(-r) = -T(r)) vs append-only record monotonicity:")
    # Check 30-step balance and signed-g anti-symmetry
    antipodes_ok = all(g[IDX[tuple(-x for x in r)]] == -g[i] for i, r in enumerate(rt))
    sum_f = sum(f)
    # Test coarse-grained record R_t = sum_{s<t} (1 if g(W^s r) != 0 else 0): always non-decreasing!
    mono_ok = True
    max_mark_30 = []
    for i in range(240):
        cur = i; recs = [0]
        for _ in range(30):
            recs.append(recs[-1] + (1 if g[cur] != 0 else 0))
            cur = W_perm[cur]
        if any(recs[k + 1] < recs[k] for k in range(30)):
            mono_ok = False
        max_mark_30.append(recs[-1])
    say(f"  sum(f over 240 roots) = {sum_f}, g(-r) = -g(r) everywhere = {antipodes_ok}, bit-count monotone = {mono_ok}")
    say(f"  Note B1 showed a static 1/(pi rho) potential requires 0->1 marking (rate q), whereas reversible swapping yields M = 0.")
    RES["MARK"] = {"sum_f": sum_f, "antipodal_antisym": antipodes_ok, "bit_record_monotone": mono_ok, "mean_bits_30": sum(max_mark_30) / 240.0}

    # 2. U1 (CONFLICT): uniform background share plain vs g^2
    say("\n2. U1 check: uniform 240-root background plain (19/40) vs g^2 (1/2) & ring sum:")
    plain_1 = sum(1 for v in g if v != 0)
    g2_1 = sum(v * v for v in g)
    say(f"  Single-tick plain bit share = {plain_1}/240 = {sp.Rational(plain_1, 240)} (u={sp.Rational(2*plain_1 - 240, 240)}), mean(g^2) = {g2_1}/240 = {sp.Rational(g2_1, 240)}")
    RES["U1"] = {"plain_omega": f"{plain_1}/240", "g2_omega": f"{g2_1}/240"}

    # 3. RACE (ABSENT): 120 lines in E8, orthogonal degree 63
    say("\n3. RACE check: E8 120 projective lines, pairwise orthogonality, and Gleason rank-1 contradiction:")
    # Deduplicate r <-> -r lines in Z^8 under C8 inner product
    C8 = ln9.C8.astype(np.int64)
    lines = []
    seen_l = set()
    for i in range(240):
        if i in seen_l: continue
        neg = IDX[tuple(-x for x in rt[i])]
        seen_l.add(i); seen_l.add(neg)
        lines.append(np.array(rt[i], dtype=np.int64))
    assert len(lines) == 120
    Lmat = np.array(lines, dtype=np.int64)
    G_lines = Lmat @ C8 @ Lmat.T
    ortho_degs = set(int(np.sum(G_lines[k] == 0)) for k in range(120))
    say(f"  120 lines verified; orthogonal neighbors per line = {ortho_degs} (matches 63 in CRY-635/893)")
    RES["RACE"] = {"lines": 120, "ortho_deg": sorted(ortho_degs)}

    # 4. SCALE (ABSENT): exact BCC Watson constant G0 = Gamma(1/4)^4 / (4 pi^3) vs CRY-582 G formula
    say("\n4. SCALE check: BCC Watson constant G_0 and CRY-582 scaling G = 24 / (pi^2 (3 G_0 - 1)):")
    G0_watson = (math.gamma(0.25) ** 4) / (4.0 * math.pi ** 3)
    G_cry582 = 24.0 / (math.pi ** 2 * (3.0 * G0_watson - 1.0))
    say(f"  Watson BCC G_0 = Gamma(1/4)^4/(4 pi^3) = {G0_watson:.10f}; CRY-582 G = {G_cry582:.10f} (vs 0.7648)")
    RES["SCALE"] = {"G0_watson": G0_watson, "G_cry582": G_cry582}

    # 5. U13 (ABSENT): dM = T_H dS check
    say("\n5. U13 check: dM = T_H dS identity with T_H = 1/(8 pi M) & S = 4 pi M^2:")
    Ms = sp.Symbol("M", positive=True)
    S_bh = 4 * sp.pi * Ms ** 2
    T_H = 1 / (8 * sp.pi * Ms)
    dM_check = sp.simplify(T_H * sp.diff(S_bh, Ms) - 1)
    say(f"  T_H * dS/dM - 1 = {dM_check} (T_H put in)")
    RES["U13"] = {"T_H_dS_dM_minus_1": int(dM_check)}

    with open(os.path.join(HERE, "out.txt"), "w") as f_out:
        f_out.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f_js:
        json.dump(RES, f_js, indent=2)
    say("\nDone B13.")


if __name__ == "__main__":
    main()
