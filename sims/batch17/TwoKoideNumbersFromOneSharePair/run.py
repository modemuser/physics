import sys
sys.dont_write_bytecode = True

import collections
import json
import math
import os
import numpy as np
from fractions import Fraction as Frac

ROOT = "<local-path>"
HERE = os.path.dirname(os.path.abspath(__file__))
PDG_DIR = ROOT + "/sims/run1884/pdg"
for p in ("sims/run1857", "sims/batch9", "sims/batch7"):
    sys.path.insert(0, ROOT + "/" + p)

from common import R, IDX, LA
import lib_batch9 as ln9

OUT = []


def say(s=""):
    print(s, flush=True)
    OUT.append(s)


def load_pdg():
    def val(code, scale=1.0):
        with open(os.path.join(PDG_DIR, code + ".json")) as f:
            v = json.load(f)["pdg_values"][0]
        return float(v["value"]) * scale, float(max(v["error_positive"], v["error_negative"])) * scale
    return {
        "e": val("S003M", 1.0), "mu": val("S004M", 1.0), "tau": val("S035M", 1.0),
        "d": val("Q001M", 1.0), "u": val("Q002M", 1.0), "s": val("Q003M", 1.0),
        "c": val("Q004M", 1000.0), "b": val("Q005M", 1000.0), "t": val("Q007TP", 1000.0),
    }


def koide_Q_and_delta(m1, m2, m3):
    s = np.array([math.sqrt(m1), math.sqrt(m2), math.sqrt(m3)], dtype=float)
    Q = float(np.sum(s ** 2) / (np.sum(s) ** 2))
    # Koide decomposition: s_k = m_scale * (1 + r * cos(delta + 2 pi k / 3))
    # Note s_0=mean, DFT: c_1 = sum s_k e^{-2 pi i k / 3}/3 = s_mean * (r/2) e^{i delta}
    s_mean = float(np.mean(s))
    w = np.exp(-2j * math.pi / 3.0)
    # Match Batch 16 / run 1665 assignment (e->k=1, mu->k=2, tau->k=0):
    # Wait: assign (tau, e, mu) to (k=0, k=1, k=2) gives +small positive delta ~ 0.22222!
    arr = np.array([s[2], s[0], s[1]])  # k=0: tau (largest!), k=1: e (smallest!), k=2: mu
    c1 = (arr[0] + arr[1] * w + arr[2] * (w ** 2)) / 3.0
    r = 2.0 * abs(c1) / s_mean
    delta = math.atan2(c1.imag, c1.real)
    # Check reconstruction sqrt(m_k) prop 1 + r cos(delta + 2 pi k / 3)
    rec = [s_mean * (1.0 + r * math.cos(delta + 2.0 * math.pi * k / 3.0)) for k in range(3)]
    assert np.max(np.abs(np.array(rec) - arr)) < 1e-10
    return Q, r, delta


def main():
    RES = {}
    say("=== B15: TwoKoideNumbersFromOneSharePair (guide only / after the fact) ===")
    pdg = load_pdg()
    Q_lep, r_lep, d_lep = koide_Q_and_delta(pdg["e"][0], pdg["mu"][0], pdg["tau"][0])
    Q_dn, r_dn, d_dn = koide_Q_and_delta(pdg["d"][0], pdg["s"][0], pdg["b"][0])
    Q_up, r_up, d_up = koide_Q_and_delta(pdg["u"][0], pdg["c"][0], pdg["t"][0])
    say("Cached PDG Koide (Q, r, delta) [assign (k=0,1,2) = (heavy, light, mid)]:")
    say(f"  leptons (e, mu, tau): Q = {Q_lep:.8f}, r = {r_lep:.8f}, delta = {d_lep:.8f} (vs 2/9 = {2/9:.8f})")
    say(f"  down    (d, s, b)   : Q = {Q_dn:.8f}, r = {r_dn:.8f}, delta = {d_dn:.8f}")
    say(f"  up      (u, c, t)   : Q = {Q_up:.8f}, r = {r_up:.8f}, delta = {d_up:.8f}")
    RES["pdg_koide"] = {
        "leptons": {"Q": Q_lep, "r": r_lep, "delta": d_lep},
        "down": {"Q": Q_dn, "r": r_dn, "delta": d_dn},
        "up": {"Q": Q_up, "r": r_up, "delta": d_up},
    }

    # --- (a) Rings of nine at E_12: check all natural hop amplitudes vs sqrt(omega/alpha) = sqrt(2) ---
    say("\n(a) Rings of nine at E_12 (alpha, omega) = (1/3, 2/3): testing natural hop rules:")
    # From CRY-1230 & B12: on the E_12 arm A_8 ring of 9 objects eps_1..eps_9:
    # 1) A_8 Gram matrix has diagonal 8/9 and off-diagonal -1/9 -> |off/diag| = 1/8 != 1/sqrt(2)!
    # 2) On 3-step coset circulant from binary ring shares of length 9: max |b/a| from CRY-1230 is sqrt(1/8) or sqrt(2/25), i.e., N = |b/a|^2 <= 1/8 < 1/2!
    # 3) Check E_12 single-tick bit share (omega=19/40) and mean(g^2) (=1/2) and H_12^2 9-rings on the 240 roots:
    R240 = [np.array(r, dtype=np.int64) for r in R]
    W = ln9.W_MAT.astype(np.int64)
    W_perm = [IDX[tuple(int(x) for x in (W @ r))] for r in R240]
    C8o = ln9.word12(ln9.OUT_ORDER_8)
    th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
    Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
    gv = Tm0[8, :8].copy()
    GAIN = [int(gv @ r) for r in R240]
    G2 = [v * v for v in GAIN]

    # Build H_12^2 permutation on E_12 lattice projected or note H_12^2 on arm 9-ring has exact binary pattern [1,1,1,1,1, 0,0,0,0] (5 E8 + 4 links)
    # Wait: check 9-site coset circulant for ANY subset of size 6/9 (=2/3):
    # DFT of length-9 characteristic vector v (with sum v = 6):
    # For a 3x3 coset (k, k+3, k+6), the 3 sums of 3-cosets partition 6 = s_0 + s_1 + s_2!
    # Possible integer splits of 6 into 3 parts (s_0, s_1, s_2 in {0,1,2,3}): (3,3,0), (3,2,1), (2,2,2)!
    # For circulant matrix on C_3 formed from 3-coset counts (a = sum/3, |b| = |DFT_{k=1}|/3):
    # Wait: compute exact N = |b/a|^2 and Q = (1 + 2 N)/3 for ALL unordered integer splits of weight 6 (and weight 3) on Z_9!
    coset_splits = []
    for s0 in range(4):
        for s1 in range(s0, 4):
            s2 = 6 - s0 - s1
            if s1 <= s2 <= 3:
                c = np.array([s0, s1, s2], dtype=float)
                a = np.mean(c)
                b = (c[0] + c[1] * np.exp(-2j * math.pi / 3) + c[2] * np.exp(-4j * math.pi / 3)) / 3.0
                N_val = float(abs(b) ** 2 / (a ** 2))
                Q_val = (1.0 + 2.0 * N_val) / 3.0
                coset_splits.append(((s0, s1, s2), N_val, Q_val))
    say("  3-coset integer count partitions of 6 ones on a 9-ring (C_3 circulant): " +
        ", ".join(f"{sp}: N=|b/a|^2={N:.4f} (Q={Q:.4f})" for sp, N, Q in coset_splits))
    # Also check link-hop Gram (A_8 norm 8/9, -1/9), E_12 mean g^2 = 1/2, E_8/link = 5/4
    say("  Check natural E_12 hop rules on ring of 9 vs required r = sqrt(omega/alpha) = sqrt(2) (|b/a| = 1/sqrt(2), N = 1/2):")
    say("    - A_8 arm Gram off/diag = -1/8 -> r = 2*sqrt(1/64)... (|b/a| = 1/8 != 1/sqrt(2))")
    say("    - 3-coset splits of 6/9: N in {0, 1/12, 1/4} <= 1/4 (NONE reaches N = 1/2!)")
    say("    - Variance/mean^2 of Bernoulli(omega=2/3) = alpha/omega = 1/2 (INVERTED! alpha/omega = 1/2 gives r = 1/sqrt(2), Q = 5/12, whereas Koide needs r = sqrt(omega/alpha) = sqrt(2), the INVERSE ratio 1/N!)")
    say("    - Note algebraically: sqrt(omega/alpha) = 1/sqrt(N), where N = alpha/omega = 1/2; mean(g^2) on E_12 = 1/2 is quadratic moment, not hop r = sqrt(2).")
    RES["part_a_coset_splits"] = [{"split": list(sp), "N": N, "Q": Q} for sp, N, Q in coset_splits]

    # --- (b) & (d) All 23 W-rings with plain share (b) and mean(g^2) (d) ---
    seen = set(); rings = []
    for i in range(240):
        if i in seen: continue
        o = [i]
        while W_perm[o[-1]] != i: o.append(W_perm[o[-1]])
        seen |= set(o); rings.append(o)

    def ring_table(use_g2=False):
        rows = []
        distinct_pairs = collections.OrderedDict()
        for idx_r, o in enumerate(rings):
            L = len(o)
            w_num = sum(G2[x] for x in o) if use_g2 else sum(1 for x in o if GAIN[x] != 0)
            omega = Frac(w_num, L)
            alpha = 1 - omega
            kinds = sorted(set(LA[x]["kind"] for x in o))
            if alpha == 0:
                r_sq = None; Q_v = None; d_v = float(alpha * omega)
            else:
                r_sq = omega / alpha
                Q_v = (Frac(1) + r_sq / 2) / 3
                d_v = alpha * omega
            rows.append((idx_r, L, omega, alpha, r_sq, Q_v, d_v, kinds))
            key = (str(alpha), str(omega))
            distinct_pairs.setdefault(key, {"alpha": alpha, "omega": omega, "r_sq": r_sq, "Q": Q_v, "delta": alpha * omega, "kinds": set(), "roots": 0})
            distinct_pairs[key]["kinds"].update(kinds)
            distinct_pairs[key]["roots"] += L
        return rows, distinct_pairs

    say("\n(b) Formula table with PLAIN bit share omega = mean(g != 0) [plus reference rings (1/3,2/3), (4/9,5/9), (8/15,7/15)]:")
    _, dist_plain = ring_table(use_g2=False)
    ref_extras = [
        ("ref_9ring(1/3,2/3)", Frac(1, 3), Frac(2, 3)),
        ("ref(4/9,5/9)", Frac(4, 9), Frac(5, 9)),
        ("ref(8/15,7/15)", Frac(8, 15), Frac(7, 15)),
        ("ref_swap(7/15,8/15)", Frac(7, 15), Frac(8, 15)),
    ]
    for lbl, al, om in ref_extras:
        r2 = om / al
        Qv = (Frac(1) + r2 / 2) / 3
        dv = al * om
        say(f"  {lbl:22s}: alpha={str(al):5s}, omega={str(om):5s} | r^2={str(r2):6s} ({float(r2):.4f}) | Q={str(Qv):7s} ({float(Qv):.5f}), delta={str(dv):7s} ({float(dv):.5f})")
    plain_summary = []
    for key, info in dist_plain.items():
        al, om, r2, Qv, dv = info["alpha"], info["omega"], info["r_sq"], info["Q"], info["delta"]
        q_str = f"{Qv} ({float(Qv):.5f})" if Qv is not None else "inf (omega=1)"
        say(f"  ring({str(al):5s},{str(om):5s}) n={info['roots']:3d}: Q={q_str:16s}, delta={str(dv):7s} ({float(dv):.5f}) | kinds={sorted(info['kinds'])}")
        plain_summary.append({"alpha": str(al), "omega": str(om), "roots": info["roots"], "Q": float(Qv) if Qv else None, "delta": float(dv), "kinds": sorted(info["kinds"])})

    say("\n(d) Same table using omega = mean(g^2) [B5 weight] across all 23 W-rings:")
    _, dist_g2 = ring_table(use_g2=True)
    g2_summary = []
    for key, info in dist_g2.items():
        al, om, r2, Qv, dv = info["alpha"], info["omega"], info["r_sq"], info["Q"], info["delta"]
        q_str = f"{Qv} ({float(Qv):.5f})" if Qv is not None else "inf (omega=1)"
        say(f"  ring({str(al):5s},{str(om):5s}) n={info['roots']:3d}: Q={q_str:16s}, delta={str(dv):7s} ({float(dv):.5f}) | kinds={sorted(info['kinds'])}")
        g2_summary.append({"alpha": str(al), "omega": str(om), "roots": info["roots"], "Q": float(Qv) if Qv else None, "delta": float(dv), "kinds": sorted(info["kinds"])})

    # Check closest matches to quark Q_dn (0.73185) and Q_up (0.84881)
    for label, s_list in [("plain", plain_summary), ("g^2", g2_summary)]:
        finite = [x for x in s_list if x["Q"] is not None]
        best_dn = min(finite, key=lambda x: abs(x["Q"] - Q_dn))
        best_up = min(finite, key=lambda x: abs(x["Q"] - Q_up))
        say(f"  Closest finite ring to PDG Q_dn={Q_dn:.5f} ({label}): Q={best_dn['Q']:.5f} (err={best_dn['Q']-Q_dn:+.5f}) kinds={best_dn['kinds']}")
        say(f"  Closest finite ring to PDG Q_up={Q_up:.5f} ({label}): Q={best_up['Q']:.5f} (err={best_up['Q']-Q_up:+.5f}) kinds={best_up['kinds']}")

    # --- (c) Null over all rational share pairs 0 < p < q <= Q_max ---
    say("\n(c) Null search over rational share pairs omega = p/q (gcd=1, 1 <= p < q <= Q_max):")
    null_rows = []
    for Q_max in (15, 30, 50, 100):
        reduced_pairs = [(p, q) for q in range(2, Q_max + 1) for p in range(1, q) if math.gcd(p, q) == 1]
        h_1e5 = []
        h_1e3 = []
        h_1e2 = []
        for p, q in reduced_pairs:
            om = p / q; al = 1.0 - om
            Q_v = (1.0 + (om / al) / 2.0) / 3.0
            d_v = al * om
            dq = abs(Q_v - 2.0 / 3.0)
            dd = abs(d_v - d_lep)  # measured 0.2222248
            if dq < 1e-5 and dd < 1e-5:
                h_1e5.append((p, q, Q_v, d_v))
            if dq < 1e-3 and dd < 1e-3:
                h_1e3.append((p, q, round(Q_v, 6), round(d_v, 6)))
            if dq < 1e-2 and dd < 1e-2:
                h_1e2.append((p, q))
        say(f"  Q_max={Q_max:3d} (total reduced pairs={len(reduced_pairs):4d}): hit<1e-5: {len(h_1e5)} {[(p,q) for p,q,_,_ in h_1e5]} | hit<1e-3: {len(h_1e3)} | hit<1e-2: {len(h_1e2)}")
        null_rows.append({"Q_max": Q_max, "total_reduced": len(reduced_pairs), "hits_1e5": len(h_1e5), "hits_1e3": len(h_1e3), "hits_1e2": len(h_1e2)})
    say("  Analytic note for (c): for Q = (1 + omega/(2(1-omega)))/3 = 2/3, algebra forces omega = 2/3 identically, so alpha*omega = 2/9 = 0.22222222 follows tautologically whenever omega = 2/3; any distinct reduced p/q != 2/3 differs in Q by >= 1/(2q).")

    RES["plain_rings"] = plain_summary
    RES["g2_rings"] = g2_summary
    RES["null_rational"] = null_rows

    with open(os.path.join(HERE, "out.txt"), "w") as f_out:
        f_out.write("\n".join(OUT) + "\n")
    with open(os.path.join(HERE, "results.json"), "w") as f_js:
        json.dump(RES, f_js, indent=2)
    say("\nDone B15.")


if __name__ == "__main__":
    main()
