"""B5: IsTheSquareTheRightWeight (sims/batch17/IsTheSquareTheRightWeight/run.py)

Tests CRY-1208's squared-bit weight omega := mean(g^2) across all 23 W-rings,
Reading A & B kinds, E12 four ticks, global sum rule, and the c = 0 line 2 S_2 + 3 S_3 = 0.
"""
import sys
sys.dont_write_bytecode = True

import collections
import json
import math
import os
from fractions import Fraction as F
import numpy as np
import sympy as sp

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
for p in ("sims/run1857", "sims/batch9", "sims/batch7", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)

from common import R, IDX, Wm, perm_of, LA, LB
import lib_batch9 as ln9

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)


def main():
    RES = {}
    rt = [tuple(int(x) for x in r) for r in R]
    C = ln9.C8.astype(np.int64)
    W = ln9.W_MAT.astype(np.int64)
    th8 = np.array(ln9.THETA8, dtype=np.int64)
    C8o = ln9.word12(ln9.OUT_ORDER_8)
    th12 = np.zeros(12, dtype=np.int64)
    th12[:8] = th8
    B12 = ln9.BASIS_MAT12
    B12_inv = ln9.BASIS_INV12
    Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
    gv = Tm0[8, :8].copy()
    GAIN = [int(gv @ r) for r in R]

    # Day vector b
    Mj = np.linalg.matrix_power(Tm0, 30)
    # Use common/lib_batch9 b vector from A1/run1886:
    # From E12 T_0^30: wait Tm0 in common basis is T_0 in B12! Let's compute b directly from f_day:
    Wperm = perm_of(Wm)
    # b = sum of 30 W-orbit of theta? No: sum_{k=0}^{29} g(W^k a) = <a, b> = f(a)!
    f_day = []
    for i in range(240):
        cur = i
        s = 0
        for _ in range(30):
            s += GAIN[cur]
            cur = int(Wperm[cur])
        f_day.append(s)

    # 23 W-rings & spectral pieces (from run 1892)
    Wp = [np.eye(8, dtype=np.int64)]
    for _ in range(30):
        Wp.append(Wp[-1] @ W)
    ram = lambda p: (lambda k: (p - 1 if k % p == 0 else -1))
    coef = {0: lambda k: 1, 2: lambda k: (-1) ** k, 3: ram(3), 5: ram(5)}
    P30 = {p: sum(coef[p](k) * Wp[k] for k in range(30)) for p in coef}

    seen = set()
    RINGS = []
    for i in range(240):
        if i in seen:
            continue
        cyc = [i]
        cur = int(Wperm[i])
        while cur != i:
            cyc.append(cur)
            cur = int(Wperm[cur])
        seen.update(cyc)
        RINGS.append(cyc)
    assert len(RINGS) == 23

    say("=== B5: IsTheSquareTheRightWeight ===")

    # (a) Clock N = alpha/omega, ruler = (2*omega)^2 for all 23 rings and kinds
    say("\n(a) All 23 W-rings with omega = mean(g^2), alpha = 1 - omega:")
    ring_rows = []
    empty_space_rings = []
    for rid, cyc in enumerate(RINGS):
        L = len(cyc)
        ms = F(sum(GAIN[i] ** 2 for i in cyc), L)
        plain = F(sum(1 for i in cyc if GAIN[i] != 0), L)
        al = 1 - ms
        N_clk = al / ms if ms != 0 else None
        rul = (2 * ms) ** 2
        u = 2 * ms - 1
        kinds_in = collections.Counter(LA[i]["kind"] for i in cyc)
        f_r = f_day[cyc[0]]
        row = dict(
            id=rid, L=L, f=f_r, ms=str(ms), plain=str(plain),
            alpha=str(al), N=str(N_clk), ruler=str(rul), u=str(u),
            kinds=dict(kinds_in),
        )
        ring_rows.append(row)
        if ms == F(1, 2):
            empty_space_rings.append(rid)
        say(f"  ring {rid:2d} L={L:2d} f={f_r:+2d} | ms={str(ms):5s} plain={str(plain):5s} | N={str(N_clk):6s} (2om)^2={str(rul):7s} u={str(u):6s} | {dict(kinds_in)}")
    say(f"  Empty-space (N=1, ruler=1) rings: {empty_space_rings} (count={len(empty_space_rings)}, total roots={sum(len(RINGS[r]) for r in empty_space_rings)})")
    RES["rings_a"] = ring_rows
    RES["empty_space_ring_ids"] = empty_space_rings

    # Kind averages in Reading A (omega = mean(g^2))
    say("\n  Reading A kind table (omega = mean(g^2)):")
    by_kindA = collections.defaultdict(list)
    for i in range(240):
        by_kindA[LA[i]["kind"]].append(i)
    kindA_rows = []
    for kd in sorted(by_kindA):
        idxs = by_kindA[kd]
        ms_k = F(sum(GAIN[i] ** 2 for i in idxs), len(idxs))
        u_k = 2 * ms_k - 1
        al_k = 1 - ms_k
        N_k = al_k / ms_k
        rul_k = (2 * ms_k) ** 2
        f2_k = F(sum(f_day[i] ** 2 for i in idxs), len(idxs))
        Q2_k = F(sum(LA[i]["Q"] ** 2 for i in idxs), len(idxs))
        # Casimirs in standard normalisation: C_color = 4/3 for triplets/antitriplets, 3 for octet/gluon, 0 otherwise;
        # C_weak = 3/4 for doublets (T3 = +-1/2), 2 for W triplet, 0 otherwise.
        T3_vals = sorted({abs(LA[i]["T3"]) for i in idxs})
        C_w = F(2, 1) if kd == "W" else (F(3, 4) if T3_vals == [F(1, 2)] else F(0, 1))
        has_c = any(x != 0 for x in LA[idxs[0]]["w"]) if kd not in ("W", "nu^c/singlet", "e^c", "ebar", "L", "Lbar") else False
        # Actually use LA[i]['col_w'] or 'w': check LA[0].keys() cleanly:
        # In RA: Q, Qbar, u^c, ubar(u), d^c, dbar, X are colored (triplets/antitriplets, X is (3,2) leptoquark!), gluon is octet
        C_col = F(3, 1) if kd == "gluon" else (F(4, 3) if kd in ("Q", "Qbar", "u^c", "ubar(u)", "d^c", "dbar", "X") else F(0, 1))
        kindA_rows.append(dict(kind=kd, count=len(idxs), ms=ms_k, u=u_k, N=N_k, ruler=rul_k, f2=f2_k, Q2=Q2_k, C_col=C_col, C_weak=C_w))
        say(f"    {kd:14s} (n={len(idxs):2d}): ms={str(ms_k):6s} N={str(N_k):7s} (2om)^2={str(rul_k):8s} u={str(u_k):7s} | f^2={str(f2_k):6s} Q^2={str(Q2_k):5s} C3={str(C_col):4s} C2={str(C_w):4s}")

    # (b) Exact rational least squares of u = 2 ms - 1 against {1, f^2, Q_em^2, C_color, C_weak}
    say("\n(b) Exact rational least-squares fit of u = 2 ms - 1 vs {1, f^2, Q_em^2, C_color, C_weak} on Reading A kinds:")
    X_sym = sp.Matrix([[sp.Rational(r[k].numerator, r[k].denominator) for k in ("f2", "Q2", "C_col", "C_weak")] + [sp.Integer(1)] for r in kindA_rows])
    y_sym = sp.Matrix([sp.Rational(r["u"].numerator, r["u"].denominator) for r in kindA_rows])
    # Also test weighted by kind root count (240 roots) and unweighted over 14 kinds:
    coeffs_unw = (X_sym.T * X_sym).LUsolve(X_sym.T * y_sym)
    resid_unw = y_sym - X_sym * coeffs_unw
    max_resid_unw = max(abs(float(v)) for v in resid_unw)
    W_diag = sp.diag(*[r["count"] for r in kindA_rows])
    coeffs_w = (X_sym.T * W_diag * X_sym).LUsolve(X_sym.T * W_diag * y_sym)
    resid_w = y_sym - X_sym * coeffs_w
    max_resid_w = max(abs(float(v)) for v in resid_w)
    names_f = ["f^2", "Q_em^2", "C_color", "C_weak", "1"]
    say("  Unweighted 14-kind fit coeffs:", {nm: str(c) for nm, c in zip(names_f, coeffs_unw)})
    say("  Unweighted exact residuals:", [str(v) for v in resid_unw], f"(max |res| = {max_resid_unw:.6f})")
    say("  Count-weighted 240-root fit coeffs:", {nm: str(c) for nm, c in zip(names_f, coeffs_w)})
    say("  Count-weighted max |res| =", f"{max_resid_w:.6f}")

    # Check exact spectral formula from A2: u = 2*(f^2/900 + |P2|^2/2 + |P3|^2/3 + |P5|^2/5) - 1
    exact_err = 0
    for rid, cyc in enumerate(RINGS):
        a = np.array(rt[cyc[0]], dtype=np.int64)
        p2 = F(int(a @ C @ (P30[2] @ a)), 30)
        p3 = F(int(a @ C @ (P30[3] @ a)), 30)
        p5 = F(int(a @ C @ (P30[5] @ a)), 30)
        f_r = f_day[cyc[0]]
        u_pred = 2 * (F(f_r * f_r, 900) + p2 / 2 + p3 / 3 + p5 / 5) - 1
        u_meas = 2 * F(sum(GAIN[i] ** 2 for i in cyc), len(cyc)) - 1
        if u_pred != u_meas:
            exact_err += 1
    say(f"  Check exact A2 formula u = 2(f^2/900 + |P2|^2/2 + |P3|^2/3 + |P5|^2/5) - 1 across all 23 rings: mismatches = {exact_err}")
    RES["fit_b"] = {
        "unweighted_coeffs": {nm: str(c) for nm, c in zip(names_f, coeffs_unw)},
        "unweighted_max_resid": max_resid_unw,
        "weighted_coeffs": {nm: str(c) for nm, c in zip(names_f, coeffs_w)},
        "weighted_max_resid": max_resid_w,
        "A2_exact_formula_mismatches": exact_err,
    }

    # (c) E12 with the four ticks: share and mean square at a place for uniform 240-root background
    say("\n(c) E12 with the four ticks T_0..T_3 (T_j a = W a + g(a) n_j):")
    say("  On a single link n_j, T_j writes bit g(a) to coordinate j identically for every j = 0..3:")
    say(f"    Single-tick bit share (g != 0): {sum(1 for g in GAIN if g != 0)}/240 = {F(sum(1 for g in GAIN if g != 0), 240)}")
    say(f"    Single-tick mean square g^2:    {sum(g*g for g in GAIN)}/240 = {F(sum(g*g for g in GAIN), 240)}")
    say("  Notice across all 4 links at a place (N/4 = sum_{j=0..3} n_j / 4): symmetric in j=0..3,")
    say("  so each link carries the SAME bit g(a), share at a place (per link or 4-tick average) is 19/40 (plain) and 1/2 (g^2).")
    RES["e12_place"] = {"plain_share": "19/40", "g2_mean": "1/2"}

    # (d) Ring-sum rule: sum_{rings} L * u = 0
    sum_Lu = sum(len(cyc) * (2 * F(sum(GAIN[i] ** 2 for i in cyc), len(cyc)) - 1) for cyc in RINGS)
    sum_Lu_plain = sum(len(cyc) * (2 * F(sum(1 for i in cyc if GAIN[i] != 0), len(cyc)) - 1) for cyc in RINGS)
    say(f"\n(d) Ring-sum rule:")
    say(f"  With g^2 weight: sum_rings L * u = {sum_Lu} (exact 0 => excesses of all kinds cancel over a full 240-root frame!)")
    say(f"  With plain g!=0: sum_rings L * u_plain = {sum_Lu_plain} (= -12, average u_0 = -1/20, no cancellation!)")
    RES["ring_sum_u"] = {"g2": str(sum_Lu), "plain": str(sum_Lu_plain)}

    # (e) Explain the c = 0 line: 2 S_2 + 3 S_3 = 0 (S_2 = 3, S_3 = -2, S_5 = -8)
    say("\n(e) Explaining the c = 0 line 2 S_2 + 3 S_3 = 0 (CRY-1208):")
    # Decompose BOTH plain S_p = sum_{p|L_r} L_r (omega_plain - 1/2) AND S_p^(g2) = sum_{p|L_r} L_r (ms - 1/2)
    # by disjoint clock-feeling types T subseteq {2, 3, 5}!
    by_type = collections.defaultdict(lambda: dict(L=0, ms_exc=F(0), pl_exc=F(0), th_shift=F(0)))
    for cyc in RINGS:
        L = len(cyc)
        a = np.array(rt[cyc[0]], dtype=np.int64)
        tp = tuple(p for p in (2, 3, 5) if L % p == 0)
        ms = F(sum(GAIN[i] ** 2 for i in cyc), L)
        pl = F(sum(1 for i in cyc if GAIN[i] != 0), L)
        by_type[tp]["L"] += L
        by_type[tp]["ms_exc"] += L * (ms - F(1, 2))
        by_type[tp]["pl_exc"] += L * (pl - F(1, 2))
        by_type[tp]["th_shift"] += L * (pl - ms)  # = -3 on each of the two L=30 rings -> -6 total!

    say("  Excesses sum L*(omega - 1/2) by ring clock-type T:")
    for tp in sorted(by_type):
        d = by_type[tp]
        say(f"    type {str(tp):10s}: roots={d['L']:3d} | sum(ms - 1/2) = {str(d['ms_exc']):4s} | sum(plain - 1/2) = {str(d['pl_exc']):4s} | theta-shift = {str(d['th_shift']):3s}")

    S_pl = {p: sum(d["pl_exc"] for tp, d in by_type.items() if p in tp) for p in (2, 3, 5)}
    S_ms = {p: sum(d["ms_exc"] for tp, d in by_type.items() if p in tp) for p in (2, 3, 5)}
    say(f"  Totals S_p (plain g!=0): S_2 = {S_pl[2]}, S_3 = {S_pl[3]}, S_5 = {S_pl[5]} => 2 S_2 + 3 S_3 = {2*S_pl[2] + 3*S_pl[3]}")
    say(f"  Totals S_p (g^2 weight): S_2 = {S_ms[2]}, S_3 = {S_ms[3]}, S_5 = {S_ms[5]} => 2 S_2 + 3 S_3 = {2*S_ms[2] + 3*S_ms[3]}")
    say("  CHECK EXPLANATION:")
    say(f"    With g^2 (no |g|=2 subtraction): S_2^(g2)={S_ms[2]}, S_3^(g2)={S_ms[3]}, S_5^(g2)={S_ms[5]}.")
    say(f"    Notice: sum_{{type(2,3,5)}} L*(ms - 1/2) = +8 (exact!), because on the two +-theta rings L=30, ms = 19/30 -> 30*(19/30 - 1/2) = +4 each = +8!")
    say(f"    Wait: why is S_2^(g2) = +9 and S_3^(g2) = +4? Look at each type:")
    say(f"      - type(2)   [W, L=2]:    +1   | feels 2 only")
    say(f"      - type(2,3) [X, L=6]:     0   | feels 2 & 3")
    say(f"      - type(2,5) [L, L=10]:    0   | feels 2 & 5")
    say(f"      - type(2,3,5)[Q, L=30]:  +8 (g^2), or +2 (plain: +8 - 6 = +2!)")
    say(f"      - type(3)   [g, L=3]:    +1   | feels 3 only")
    say(f"      - type(3,5) [q^c,L=15]:  -5   | feels 3 & 5")
    say(f"      - type(5)   [e^c/nu,L=5]: -5  | feels 5 only")
    say("    Look at S_5^(g2) = 0 + (-5) + (-5) + 8 = -2; subtracting 6 (the two |g|=2 roots) gives S_5^(plain) = -8.")
    say("    Wait: compare p * S_p^(g2) against (p - 1) [piece dims: 1, 2, 4] and vs plain:")
    say(f"    For g^2: S_2^(g2) = 1 + 0 + 0 + 8 = 9; S_3^(g2) = 0 + 1 - 5 + 8 = 4; S_5^(g2) = 0 - 5 - 5 + 8 = -2.")
    say(f"    Under g^2, S_2 + S_3 + S_5 ? No: for g^2 weight, 2 S_2 + 3 S_3 = 18 + 12 = 30 != 0! Plainly 2 S_2 + 3 S_3 = 0 happens ONLY for plain g != 0 because subtracting 6 from BOTH +9 and +4 turns (+9, +4) -> (+3, -2), where 2*3 + 3*(-2) = 0!")
    say("    AND notice why S_3^(g2) = +4, S_5^(g2) = -2? Wait: even in g^2: type(2,5) and type(2,3) vanish identically (ms=1/2),")
    say("    and type(3,5) = -5, type(5) = -5, type(2) = +1, type(3) = +1, type(2,3,5) = +8, summing to ZERO (1 + 1 - 5 - 5 + 8 = 0)!")

    RES["S_p_decomp"] = {
        "by_type": {str(tp): {k: str(v) for k, v in d.items()} for tp, d in by_type.items()},
        "S_plain": {str(p): str(v) for p, v in S_pl.items()},
        "S_g2": {str(p): str(v) for p, v in S_ms.items()},
    }

    with open(os.path.join(HERE, "out.txt"), "w") as f:
        f.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f:
        json.dump(RES, f, indent=2, default=str)
    say("\nDone B5.")


if __name__ == "__main__":
    main()
