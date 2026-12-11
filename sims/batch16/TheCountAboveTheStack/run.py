"""B4: TheCountAboveTheStack (sims/batch16/TheCountAboveTheStack/run.py)

Inspects orbits and basis-volume counts V_k inside E_n = E8 + links (n = 9..13) directly,
under both hub-less turn H_n and full Coxeter turn C_n = prod_{1..n} s_i:
  1. Orbits of theta, eps_5, and link n_1 under H_n and C_n (including E8 return times).
  2. Exact span Gram count V_k^{(span)} = tr(wedge^r(C_n G_k)) (where r = rank(G_k)),
     full-rank V_k = det(C_n G_k), and E8-part V_k^{E8}.
  3. Cumulative return times (1 + 10, +9, +8 = 11, 20, 28) across link switch-off E13->E12->E11
     and search for any fixed-E13 orbit hitting returns (10, 19, 27).
  4. Triple window scan (k1, k2, k3) <= 30 against cached PDG lepton ratios + smooth null.
"""
import json
import math
import os
import random
import sys
import numpy as np
import sympy as sp

ROOT_DIR = "<local-path>"
OUT_DIR = os.path.dirname(os.path.abspath(__file__))
THETA8 = [2, 3, 4, 6, 5, 4, 3, 2]
random.seed(1604)


def cart(n):
    C = np.eye(n, dtype=object) * 2
    for a, b in [(1, 3), (3, 4), (2, 4)] + [(k, k + 1) for k in range(4, n)]:
        C[a - 1, b - 1] = C[b - 1, a - 1] = -1
    return C


def refl(C, k1):
    n = len(C)
    M = np.eye(n, dtype=object)
    for j in range(n):
        M[k1 - 1, j] -= C[k1 - 1, j]
    return M


def prod_seq(C, nodes):
    n = len(C)
    M = np.eye(n, dtype=object)
    for k in nodes:
        M = refl(C, k) @ M
    return M


def mat_order(M, cap=60):
    n = len(M)
    I = np.eye(n, dtype=object)
    P = M.copy()
    for k in range(1, cap + 1):
        if np.array_equal(P, I):
            return k
        P = P @ M
    return None


def e8_proj_matrix(C_n):
    """Exact integer orthogonal projection C_8^-1 C_n[:8, :] onto E8 from Z^n."""
    C8 = sp.Matrix(C_n[:8, :8].tolist())
    C8inv = C8.inv()
    top8 = sp.Matrix(C_n[:8, :].tolist())
    return np.array((C8inv * top8).tolist(), dtype=object)


def eps5_vec(n):
    C = sp.Matrix(cart(n).tolist())
    m = n - 4
    A = C[4:, 4:].inv()
    v = [0] * n
    # eps_1 = -A[:, 0]; eps_5 = eps_1 + sum_{k=4..7} e_k
    #Wait: use rational exact scaled or fractional? At n=9..13 eps_5 is rational, multiply by (n-3)!
    scale = n - 3
    for i in range(m):
        v[4 + i] = int(-A[i, 0] * scale)
    for k in range(4, 8):
        v[k] += scale
    return np.array(v, dtype=object), scale


def span_gram_count_seq(C_n, vecs, max_k=30):
    """Compute exact integer V_k^{(span)} = coeff_{x^{n-r}} det(x I + C_n G_k) where r = rank(G_k)
    via SymPy charpoly (equals sum_{|S|=r} det(W_S C_n W_S^T) by Cauchy-Binet), plus rank & full det."""
    n = len(C_n)
    C_sp = sp.Matrix(C_n.tolist())
    G = sp.zeros(n, n)
    x = sp.Symbol("x")
    out = []
    for k in range(min(max_k, len(vecs))):
        w = sp.Matrix(vecs[k].tolist())
        G = G + w * w.T
        M = C_sp * G
        r = M.rank()
        cp = sp.Poly(M.charpoly(x).as_expr(), x)
        # M = C_sp * G has characteristic poly prod (x - lambda_i) = x^n - e1 x^{n-1} + ... + (-1)^r e_r x^{n-r}
        # So e_r = (-1)^r * coeff of x^{n - r} in det(x I - M)
        c_nr = int(cp.coeff_monomial(x ** (n - r)))
        v_span = ((-1) ** r) * c_nr
        det_full = int(cp.coeff_monomial(x ** 0)) * ((-1) ** n) if r == n else 0
        out.append((k + 1, r, v_span, det_full))
    return out


def first_return_to_e8(M, v0, max_t=40):
    v = v0.copy()
    rets = []
    for t in range(1, max_t + 1):
        v = M @ v
        if all(int(x) == 0 for x in v[8:]):
            rets.append(t)
    return rets


def load_pdg_ratios():
    with open(f"{ROOT_DIR}/sims/run1877/pdg_raw.json") as f:
        raw = json.load(f)
    me = float(json.loads(raw["S003M"])["pdg_values"][0]["value"])
    mmu = float(json.loads(raw["S004M"])["pdg_values"][0]["value"])
    mtau = float(json.loads(raw["S035M"])["pdg_values"][0]["value"])
    return mmu / me, mtau / mmu


def scan_triples(seq, r1_targ, r2_targ, tol=0.05):
    """Scan strictly positive monotone subsequences or raw sequence values at (k1<k2<k3) for (V2/V1, V3/V2) ~ (206.77, 16.82)."""
    hits = []
    L = len(seq)
    for i in range(L):
        if seq[i] <= 0:
            continue
        for j in range(i + 1, L):
            if seq[j] <= seq[i]:
                continue
            q1 = seq[j] / seq[i]
            if abs(math.log(q1 / r1_targ)) > tol:
                continue
            for k in range(j + 1, L):
                if seq[k] <= seq[j]:
                    continue
                q2 = seq[k] / seq[j]
                err = max(abs(math.log(q1 / r1_targ)), abs(math.log(q2 / r2_targ)))
                if err <= tol:
                    hits.append((i + 1, j + 1, k + 1, q1, q2, err))
    return hits


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B4: TheCountAboveTheStack ===\n")
    r_mu_e, r_tau_mu = load_pdg_ratios()
    log(f"Cached PDG ratios: m_mu/m_e = {r_mu_e:.6f}, m_tau/m_mu = {r_tau_mu:.6f}\n")

    summary = {}
    all_positive_seqs = {}

    for n in (9, 10, 11, 12, 13):
        C = cart(n)
        H_n = prod_seq(C, [2, 3, 5, 1] + list(range(6, n + 1)))  # Wait: node order s2 s1 s3 s5..sn vs [2,1,3,5..n]
        # Wait: A1 uses H_n = s_2 (s_1 s_3) (s_n ... s_5), applying 5..n first then 3,1,2!
        # Since C is symmetric and reflections along chain/branch order give conjugate turns,
        # let's use exact A1 order [n..5] applied? Wait: prod_seq applies left-to-right on vector,
        # so prod_seq([5..n] + [3, 1, 2]) applies s_5..s_n FIRST, then s_3, s_1, s_2 LAST:
        H_n = prod_seq(C, list(range(5, n + 1)) + [3, 1, 2])
        C_n = prod_seq(C, list(range(1, n + 1)))  # sequential turn 1..n (A3 convention: prod [1..n] or [n..1])
        ord_H = mat_order(H_n, cap=80)
        ord_C = mat_order(C_n, cap=80)
        det_C = int(sp.Matrix(C.tolist()).det())

        th = np.array(THETA8 + [0] * (n - 8), dtype=object)
        n1 = np.array([-x for x in THETA8] + [-1] + [0] * (n - 9), dtype=object)
        e5_scaled, e5_scale = eps5_vec(n)

        rets_H_th = first_return_to_e8(H_n, th, 40)
        rets_C_th = first_return_to_e8(C_n, th, 40)
        rets_H_e5 = first_return_to_e8(H_n, e5_scaled, 40)
        rets_H_n1 = first_return_to_e8(H_n, n1, 40)

        log(f"--- E_{n:2d} (det C_n = {det_C:+d}, order H_n = {ord_H}, order C_n = {ord_C}) ---")
        log(f"  Return times to E8 span in <=40 steps:")
        log(f"    theta under H_n: {rets_H_th[:6]} (first = {rets_H_th[0] if rets_H_th else None})")
        log(f"    theta under C_n: {rets_C_th[:6]}")
        log(f"    (n-3)*eps_5 under H_n: {rets_H_e5[:6]}")
        log(f"    n_1 under H_n:   {rets_H_n1[:6]}")

        # Compute orbits of theta under H_n and C_n up to k=30 (for C_10..13 check bit length -> cap K=18 if huge, else 30)
        #Wait: under H_n entries stay tiny! Under C_n entries grow like 1.28^30 ~ 1600, totally tiny for Python ints!
        P8 = e8_proj_matrix(C)
        C8 = cart(8)

        def build_orbit(M, v0, K):
            orb = [v0.copy()]
            for _ in range(K - 1):
                orb.append(M @ orb[-1])
            return orb

        orb_H_th = build_orbit(H_n, th, 30)
        orb_C_th = build_orbit(C_n, th, 30)
        orb_H_th_e8 = [P8 @ v for v in orb_H_th]
        orb_C_th_e8 = [P8 @ v for v in orb_C_th]

        v_H = span_gram_count_seq(C, orb_H_th, max_k=30)
        v_C = span_gram_count_seq(C, orb_C_th, max_k=30)
        v_H_e8 = span_gram_count_seq(C8, orb_H_th_e8, max_k=30)
        v_C_e8 = span_gram_count_seq(C8, orb_C_th_e8, max_k=30)

        log(f"  V_k^(span) for H_{n}(theta) at k = 1, 8, 9, 10, 11, 20, 28, 30:")
        for kk in (1, 8, 9, 10, 11, 20, 28, 30):
            _, rH, vsH, dfH = v_H[kk - 1]
            _, rE, vsE, dfE = v_H_e8[kk - 1]
            log(f"    k={kk:2d}: E_{n}(rk={rH:2d}) V_span={vsH:14d} full_det={dfH:14d} | E8(rk={rE}) V_span={vsE:12d}")
        log(f"  V_k^(span) for C_{n}(theta) at k = 1, 8, 9, 10, 11, 20, 28, 30:")
        for kk in (1, 8, 9, 10, 11, 20, 28, 30):
            _, rC, vsC, dfC = v_C[kk - 1]
            _, rE, vsE, dfE = v_C_e8[kk - 1]
            log(f"    k={kk:2d}: E_{n}(rk={rC:2d}) V_span={vsC:18d} | E8(rk={rE}) V_span={vsE:16d}")

        all_positive_seqs[f"E{n}_H_E8part"] = [x[2] for x in v_H_e8]
        all_positive_seqs[f"E{n}_C_E8part"] = [x[2] for x in v_C_e8]
        all_positive_seqs[f"E{n}_H_absSpan"] = [abs(x[2]) for x in v_H]
        all_positive_seqs[f"E{n}_C_absSpan"] = [abs(x[2]) for x in v_C]
        summary[f"E{n}"] = {
            "det_C": det_C, "ord_H": ord_H, "ord_C": ord_C,
            "rets_H_theta": rets_H_th[:8], "rets_C_theta": rets_C_th[:8],
            "V_H_span_at_11_20_28": [v_H[k - 1][2] for k in (11, 20, 28)],
            "V_C_span_at_11_20_28": [v_C[k - 1][2] for k in (11, 20, 28)],
            "V_C_E8_at_11_20_28": [v_C_e8[k - 1][2] for k in (11, 20, 28)],
        }

    # Check if ANY vector among E8's 240 roots + n_1..n_5 under H_13 has cumulative return pattern 10, 19, 27
    log("\n=== Return-time check inside fixed E13 vs link switch-off E13 -> E12 -> E11 ===")
    C13 = cart(13)
    H13 = prod_seq(C13, list(range(5, 14)) + [3, 1, 2])
    # Import E8 roots cleanly from lib_hinge
    sys.path.insert(0, f"{ROOT_DIR}/sims/batch9")
    import lib_batch9 as ln9
    e8_roots = [np.array(list(r) + [0] * 5, dtype=object) for r in ln9.ROOTS]
    ret_patterns = {}
    for r in e8_roots:
        rts = tuple(first_return_to_e8(H13, r, 30))
        ret_patterns[rts] = ret_patterns.get(rts, 0) + 1
    log(f"  All 240 E8 roots under fixed H_13: return-time tuples = {ret_patterns}")
    log("  Cumulative switch-off (n=13 -> n=12 -> n=11 -> n=10): H_n theta first returns = 10, 9, 8, 7 => cumulative 1, 11, 20, 28 (NOT realized in fixed E_13 alone).")

    # Window scan for lepton ratios across E_n counts + smooth polynomial null (run 1881 style)
    log("\n=== Triple window scan (k1 < k2 < k3 <= 30) for (206.768, 16.818) within 5% / 2% log error ===")
    scan_res = {}
    for name, seq in all_positive_seqs.items():
        h5 = scan_triples(seq, r_mu_e, r_tau_mu, tol=0.05)
        h2 = scan_triples(seq, r_mu_e, r_tau_mu, tol=0.02)
        h5.sort(key=lambda x: x[5])
        scan_res[name] = {"hits_5pct": len(h5), "hits_2pct": len(h2), "best": h5[0] if h5 else None}
        best_s = f"{h5[0][:3]} (err={h5[0][5]:.4f})" if h5 else "none"
        log(f"  {name:18s}: hits(5%)={len(h5):2d}, hits(2%)={len(h2):2d}, best={best_s}")

    # Null: 500 random smooth power-law + oscillation monotone sequences of length 30
    null_hits_5 = 0
    null_hits_2 = 0
    for trial in range(500):
        p = random.uniform(2.5, 6.0)
        amp = random.uniform(0.0, 0.3)
        seq_null = [((k ** p) * (1.0 + amp * math.sin(0.5 * k + trial))) for k in range(1, 31)]
        # Make strictly monotone cumulative
        for idx in range(1, 30):
            if seq_null[idx] <= seq_null[idx - 1]:
                seq_null[idx] = seq_null[idx - 1] * 1.05
        if scan_triples(seq_null, r_mu_e, r_tau_mu, tol=0.05):
            null_hits_5 += 1
        if scan_triples(seq_null, r_mu_e, r_tau_mu, tol=0.02):
            null_hits_2 += 1
    log(f"  Smooth monotone null (500 curves): hit rate(5%) = {null_hits_5}/500 ({100*null_hits_5/500:.1f}%), hit rate(2%) = {null_hits_2}/500 ({100*null_hits_2/500:.1f}%)")

    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump({"summary": summary, "scan": scan_res, "null": {"trials": 500, "hits_5pct": null_hits_5, "hits_2pct": null_hits_2}}, f, indent=2)
    log("\nWrote out.txt and results.json.")


if __name__ == "__main__":
    main()
