"""C5 StandardModelZ6: exact Z/6 phase check for (SU(3) x SU(2) x U(1)) / Z_6 on all 248 states in Readings A & B."""
import json
import os
import sys
import time
from collections import Counter
from fractions import Fraction as F
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def log(*a):
    s = f"[{time.time() - t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

C8 = ln9.C8
R = np.array(ln9.ROOTS, dtype=np.int64)  # 240 x 8
I8 = np.eye(8, dtype=np.int64)

def analyze_z6(frame_name, six_y_vals, c2_vals, beta1, beta2, labels_list, kind_fn):
    """Test exp(2 pi i (six_y + 2 sgn * c3 + 3 c2) / 6) on all 240 roots + 8 Cartan."""
    assert ln9.ip8(beta1, beta1) == 2 and ln9.ip8(beta2, beta2) == 2 and ln9.ip8(beta1, beta2) == -1
    # Triality c3 = (<alpha, beta1> + 2 <alpha, beta2>) % 3 (in {0, 1, 2})
    c3_vals = [int((ln9.ip8(r, beta1) + 2 * ln9.ip8(r, beta2)) % 3) for r in ln9.ROOTS]

    results = {}
    for sgn_label, sgn in (("plus_2c3", +1), ("minus_2c3", -1)):
        exps = [(int(six_y_vals[i]) + sgn * 2 * c3_vals[i] + 3 * int(c2_vals[i])) % 6 for i in range(240)]
        hist_exp = dict(sorted(Counter(exps).items()))
        # Which subgroup H <= Z/6 acts trivially on all 240 roots?
        # Element m in Z/6 acts on root i by phase m * exps[i] (mod 6); trivial iff m * e == 0 (mod 6) for all e.
        trivial_m = [m for m in range(6) if all((m * e) % 6 == 0 for e in exps)]
        # Also collect (six_y % 6, c3, c2) multiset and sample kinds per triple
        triples = Counter((int(six_y_vals[i]) % 6, c3_vals[i], int(c2_vals[i])) for i in range(240))
        by_kind = {}
        for i in range(240):
            if exps[i] != 0:
                k = kind_fn(i)
                by_kind.setdefault(k, Counter())[exps[i]] += 1
        results[sgn_label] = {
            "exponent_mod6_hist_240": hist_exp,
            "vanishes_identically_on_248": (hist_exp == {0: 240}),
            "trivial_subgroup_of_Z6": trivial_m,
            "trivial_subgroup_order": len(trivial_m),
            "nonzero_by_kind": {k: dict(v) for k, v in sorted(by_kind.items())},
        }
    triples_all = Counter((int(six_y_vals[i]) % 6, c3_vals[i], int(c2_vals[i])) for i in range(240))
    # Also check exact Cartan states: all 8 Cartan states have six_y = 0, c3 = 0, c2 = 0 -> exponent 0 mod 6 trivially.
    return {
        "frame": frame_name,
        "beta1_A2": beta1.tolist(),
        "beta2_A2": beta2.tolist(),
        "triples_(sixY_mod6, c3, c2)_multiset": {str(k): v for k, v in sorted(triples_all.items())},
        "plus_2c3": results["plus_2c3"],
        "minus_2c3": results["minus_2c3"],
    }

# --- Reading A: tick's own frame ---
RA = ln9.RA
W = RA["W"]
b_A = RA["b"]
gamma_A = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
# Extract the 2 simple roots of the clock of 3's A2 (roots in im P3_30: W^10 r != r, W^15 r = r, W^6 r = r)
W10 = np.linalg.matrix_power(W, 10)
W15 = np.linalg.matrix_power(W, 15)
W6 = np.linalg.matrix_power(W, 6)
a2_A_roots = [r for r in ln9.ROOTS if (W10 @ r != r).any() and (W15 @ r == r).all() and (W6 @ r == r).all()]
assert len(a2_A_roots) == 6
# Pick a simple pair (beta1, beta2) from a2_A_roots with <beta1, beta2> = -1
# Check alignment with colour labels col in RA['labels'] (e.g. col == 'R', 'G', 'B' or c_0 - c_1, c_1 - c_2)
b1_A = np.array(a2_A_roots[0], dtype=np.int64)
b2_A = next(np.array(r, dtype=np.int64) for r in a2_A_roots if ln9.ip8(b1_A, r) == -1)
# Note: in RA['labels'], c_still[0] - c_still[1] and c_still[1] - c_still[2] give integer colour roots!
c0_m_c1 = np.array([int(RA["c_still"][0][k] - RA["c_still"][1][k]) for k in range(8)], dtype=np.int64)
c1_m_c2 = np.array([int(RA["c_still"][1][k] - RA["c_still"][2][k]) for k in range(8)], dtype=np.int64)
assert ln9.ip8(c0_m_c1, c0_m_c1) == 2 and ln9.ip8(c1_m_c2, c1_m_c2) == 2 and ln9.ip8(c0_m_c1, c1_m_c2) == -1

six_y_A = [int(RA["labels"][i]["f"]) for i in range(240)]
# Verify 6 * Y' == f
assert all(6 * RA["labels"][i]["Y"] == six_y_A[i] for i in range(240))
c2_A = [int(ln9.ip8(r, gamma_A) % 2) for r in ln9.ROOTS]
res_A = analyze_z6("A", six_y_A, c2_A, c0_m_c1, c1_m_c2, RA["labels"], lambda i: f"{RA['labels'][i]['kind']}(f={RA['labels'][i]['f']})")

# --- Reading B: hub-less turn H & CRY-213 old labels ---
RB = ln9.RB
six_y_B = [int(6 * RB["labels"][i]["Y"]) for i in range(240)]
assert all(6 * RB["labels"][i]["Y"] == six_y_B[i] for i in range(240))
al2 = I8[1]  # node 2 (weak)
al1 = I8[0]  # node 1 (colour)
al3 = I8[2]  # node 3 (colour)
c2_B = [int(ln9.ip8(r, al2) % 2) for r in ln9.ROOTS]
res_B = analyze_z6("B", six_y_B, c2_B, al1, al3, RB["labels"], lambda i: RB["labels"][i]["cls"].split("[")[0].lstrip("-"))

# Also check Reading B with h = <alpha, omega_4> in place of 6Y (note CRY-977: h == 6Y mod 6)
h_B = [int(RB["labels"][i]["h"]) for i in range(240)]
assert all((h_B[i] - six_y_B[i]) % 6 == 0 for i in range(240))
res_B_h = analyze_z6("B_hub_level_h", h_B, c2_B, al1, al3, RB["labels"], lambda i: RB["labels"][i]["cls"].split("[")[0].lstrip("-"))

out = {
    "Reading_A": res_A,
    "Reading_B_6Y": res_B,
    "Reading_B_h": res_B_h,
}

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(out, f, indent=1)

for name, res in out.items():
    log(f"=== {name} ===")
    for sgn in ("plus_2c3", "minus_2c3"):
        r = res[sgn]
        log(f"  {sgn}: vanish_all_248={r['vanishes_identically_on_248']}, trivial_Z6_sub={r['trivial_subgroup_of_Z6']}, hist={r['exponent_mod6_hist_240']}")

with open(os.path.join(HERE, "output.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
