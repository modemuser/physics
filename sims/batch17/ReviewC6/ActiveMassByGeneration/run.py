import sys; sys.dont_write_bytecode = True
"""B2: ActiveMassByGeneration (sims/batch16/ActiveMassByGeneration/run.py)

Applies every Rule (ii) active-mass candidate from B1 across fermion generations/places
in Reading A, Reading B, and the E12 ring of 9 (H_12, period 18).
"""
import json
import math
import os
import sys
from collections import defaultdict
import numpy as np

ROOT_DIR = "<local-path>"
for p in (ROOT_DIR, f"{ROOT_DIR}/sims/batch9", f"{ROOT_DIR}/sims/batch16/GenerationsAndLinksOnOneRing"):
    if p not in sys.path:
        sys.path.insert(0, p)

import lib_batch9 as ln9

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
G0_EXACT = (math.gamma(0.25) ** 4) / (4.0 * math.pi ** 3)


def j_bcc(q):
    """Exact single-site BCC marking depletion flux J(q) = q / (1 + q (G_0 - 1))."""
    return q / (1.0 + q * (G0_EXACT - 1.0))


def cart(n):
    G = np.eye(n, dtype=np.int64) * 2
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]:
        G[a - 1, b - 1] = G[b - 1, a - 1] = -1
    return G


def refl_simple(G, k1):
    M = np.eye(len(G), dtype=np.int64)
    M[k1 - 1, :] -= G[k1 - 1]
    return M


def word_mat(G, ws):
    M = np.eye(len(G), dtype=np.int64)
    for k in ws:
        M = refl_simple(G, k) @ M
    return M


def place_of_A(lbl):
    yp = lbl["yp"]
    v5 = [int(round(5 * float(x))) for x in yp]
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5):
        return ()
    for target in (5, 4, 3):
        if target in a:
            return tuple(i for i in range(5) if abs(v5[i]) == target)
    return ()


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B2: ActiveMassByGeneration ===")
    log(f"Using exact BCC depletion J_BCC(q) = q / (1 + q (G0 - 1)), G0 = {G0_EXACT:.10f}\n")

    roots = ln9.ROOTS
    r_idx = ln9.ROOT_INDEX
    W = ln9.W_MAT.astype(np.int64)
    C8 = ln9.C8.astype(np.int64)
    THETA8 = ln9.THETA8.astype(np.int64)
    g8 = ln9.RB["g8"].astype(np.int64)
    g8_inv = np.rint(np.linalg.inv(g8)).astype(np.int64)
    gamma0_H = ln9.RB["gamma0"].astype(np.int64)
    gamma0_W = g8_inv @ gamma0_H
    w_inv_theta = np.rint(np.linalg.inv(W) @ THETA8).astype(np.int64)

    # Compute W-orbits on 240 roots
    perm_W = [r_idx[tuple(int(x) for x in (W @ np.array(r, dtype=np.int64)))] for r in roots]
    omega_cry = [0.0] * 240
    omega_h8pull = [0.0] * 240
    seen = [False] * 240
    for i in range(240):
        if not seen[i]:
            orb = []
            cur = i
            while not seen[cur]:
                seen[cur] = True
                orb.append(cur)
                cur = perm_W[cur]
            nz_cry = sum(1 for j in orb if ln9.ip8(roots[j], w_inv_theta) != 0)
            nz_pull = sum(1 for j in orb if ln9.ip8(roots[j], gamma0_W) != 0)
            for j in orb:
                omega_cry[j] = nz_cry / len(orb)
                omega_h8pull[j] = nz_pull / len(orb)

    # Compute E12 H_12-orbits of each E8 root lifted into Z^12 (H_12^18 = I_12)
    C12 = cart(12)
    H12 = word_mat(C12, [2, 3, 5, 1] + list(range(6, 13)))
    assert np.array_equal(np.linalg.matrix_power(H12, 18), np.eye(12, dtype=np.int64)), "H12^18 != I"

    e12_period = [0] * 240
    e12_link_nz_share = [0.0] * 240
    e12_gH8_nz_share = [0.0] * 240
    for i in range(240):
        v0 = np.array(list(roots[i]) + [0, 0, 0, 0], dtype=np.int64)
        v = v0.copy()
        orb_vecs = []
        for t in range(18):
            orb_vecs.append(v.copy())
            v = H12 @ v
            if np.array_equal(v, v0):
                break
        per = len(orb_vecs)
        e12_period[i] = per
        # Count ticks along orbit with link != 0
        nz_link = sum(1 for vv in orb_vecs if not np.all(vv[8:] == 0))
        # Also count ticks where E8 part is non-orthogonal to gamma0_H
        nz_gh = sum(1 for vv in orb_vecs if int(vv[:8] @ C8 @ gamma0_H) != 0)
        e12_link_nz_share[i] = nz_link / per
        e12_gH8_nz_share[i] = nz_gh / per

    # 1. Reading A table by (kind, place)
    log("=== 1. Reading A (tick's frame): all fermion/gauge kinds by (kind, places) ===")
    ra_groups = defaultdict(list)
    for i, lab in enumerate(ln9.RA["labels"]):
        pl = place_of_A(lab)
        ra_groups[(lab["kind"], str(lab["Q"]), pl)].append(i)

    ra_summary = {}
    log(f"  {'Kind@place (Q)':32s} | {'N':2s} | {'om_CRY':8s} {'J_CRY':7s} | {'om_H8':7s} | {'per12':5s} {'om_E12link':10s} {'J_E12link':9s}")
    log("  " + "-" * 96)
    for (kind, Qstr, pl) in sorted(ra_groups.keys(), key=lambda x: (x[0], len(x[2]), x[2], x[1])):
        idxs = ra_groups[(kind, Qstr, pl)]
        crys = sorted({round(omega_cry[i], 6) for i in idxs})
        h8s = sorted({round(omega_h8pull[i], 6) for i in idxs})
        pers = sorted({e12_period[i] for i in idxs})
        e12l = sorted({round(e12_link_nz_share[i], 6) for i in idxs})
        key_str = f"{kind}@{pl}(Q={Qstr})"
        ra_summary[key_str] = {
            "count": len(idxs), "om_CRY": crys, "om_H8pull": h8s,
            "E12_period": pers, "om_E12_link": e12l,
            "J_CRY": [round(j_bcc(q), 6) for q in crys],
            "J_E12_link": [round(j_bcc(q), 6) for q in e12l],
        }
        if kind in ("Q", "u^c", "d^c", "L", "e^c", "nu^c/singlet", "W", "gluon", "X"):
            log(f"  {key_str:32s} | {len(idxs):2d} | {str(crys):8s} {j_bcc(crys[0]):7.4f} | {str(h8s):7s} | {str(pers):5s} {str(e12l):10s} {str([round(j_bcc(q),4) for q in e12l]):9s}")

    # 2. Reading B table by (name, copy)
    log("\n=== 2. Reading B (old labels): all fermions/bosons by (name, copy) ===")
    rb_groups = defaultdict(list)
    for i, lab in enumerate(ln9.RB["labels"]):
        nm = lab["name"] or lab["cls"]
        cp = lab["copy"]
        rb_groups[(nm, cp, str(lab["Q"]))].append(i)

    rb_summary = {}
    log(f"  {'RB name[cp](Q)':34s} | {'N':2s} | {'om_CRY':18s} | {'om_E12_link':18s}")
    log("  " + "-" * 80)
    for (nm, cp, Qstr) in sorted(rb_groups.keys(), key=lambda x: (str(x[0]), str(x[1]), x[2])):
        idxs = rb_groups[(nm, cp, Qstr)]
        crys = sorted({round(omega_cry[i], 6) for i in idxs})
        e12l = sorted({round(e12_link_nz_share[i], 6) for i in idxs})
        key_str = f"{nm}[{cp}](Q={Qstr})"
        rb_summary[key_str] = {
            "count": len(idxs), "om_CRY": crys,
            "J_CRY": [round(j_bcc(q), 6) for q in crys],
            "om_E12_link": e12l,
            "J_E12_link": [round(j_bcc(q), 6) for q in e12l],
        }
        if nm in ("u", "d", "e", "nu", "u^c", "d^c", "e^c", "nu^c", "W_boson", "gluon"):
            log(f"  {key_str:34s} | {len(idxs):2d} | {str(crys):18s} | {str(e12l):18s}")

    # 3. Check explicitly across the 3 light RA places (0, 1, 2):
    # Note: Q, u^c, e^c have 1-element places (0,), (1,), (2,), (3,), (4,), while d^c and L have pairs!
    log("\n=== 3. Place-by-place comparison on RA light generations (0, 1, 2) vs (3, 4) ===")
    for kind in ("Q", "u^c", "e^c"):
        for pl_i in range(5):
            matches = [i for i, lab in enumerate(ln9.RA["labels"]) if lab["kind"] == kind and place_of_A(lab) == (pl_i,)]
            crys = sorted({round(omega_cry[i], 6) for i in matches})
            e12s = sorted({round(e12_link_nz_share[i], 6) for i in matches})
            log(f"  {kind:4s}@({pl_i},) n={len(matches):2d}: om_CRY={crys}, om_E12_link={e12s}")

    # 4. E12 ring of 9 cyclic order eps_1..eps_9 and three 3-rings (E8 vs link objects)
    log("\n=== 4. E12 ring of 9 cyclic order (E8 eps_1..5 vs link eps_6..9) and three 3-rings ===")
    ring9 = ["E8:eps1", "E8:eps2", "E8:eps3", "E8:eps4", "E8:eps5", "L:eps6", "L:eps7", "L:eps8", "L:eps9"]
    log(f"  Cyclic ring order (H_12 steps -1 mod 9): {ring9}")
    for sub_i in range(3):
        sub = [ring9[(sub_i + 3 * k) % 9] for k in range(3)]
        n_e8 = sum(1 for x in sub if x.startswith("E8:"))
        n_lk = sum(1 for x in sub if x.startswith("L:"))
        log(f"  3-ring coset k={sub_i} mod 3: {sub} -> {n_e8} + {n_lk} (E8 + link)")
    # Link neighbors (+-1 mod 9 and +-3 mod 9) for each E8 object eps_1..eps_5:
    for a in range(5):
        adj1 = [ring9[(a - 1) % 9], ring9[(a + 1) % 9]]
        n_adj1_link = sum(1 for x in adj1 if x.startswith("L:"))
        n_adj3_link = sum(1 for k in (1, 2) if ring9[(a + 3 * k) % 9].startswith("L:"))
        log(f"  {ring9[a]:7s}: +-1 neighbors={adj1} ({n_adj1_link} link), +-3 mod 9 coset links={n_adj3_link}/2")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({"G0": G0_EXACT, "RA": ra_summary, "RB": rb_summary}, f, indent=2)
    log("\nWrote out.txt and results.json.")


if __name__ == "__main__":
    main()
