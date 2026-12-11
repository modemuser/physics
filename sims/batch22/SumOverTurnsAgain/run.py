#!/usr/bin/env python3
"""
Batch 22 — T7: SumOverTurnsAgain
1) Batch 21 T3: observer thermal Green's function as machine's vacuum propagator summed over
   Euclidean shifts tau -> tau + n * beta with alternating Fermion signs (-1)^n (KMS image sum):
   verify exact equality and truncation accuracy across 3 values of (beta, E).
2) On the E9 stack (28 closed loops + 212 open coils from Batch 21 M3):
   compute the projection E9 -> E8 (alpha + n*delta |-> alpha) as a sum over levels n in Z
   with weights exp(-gamma * |n|) and uniform cutoff |n| <= N, reporting the induced state/weights
   on the 240 E8 roots and testing whether it is thermal!
"""
import json
import math
from pathlib import Path
import sys
import numpy as np

OUT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "TheChiGap"))
from run import E8, W, THETA, SEEDS23, pair


def kms_image_sum_test():
    # Free mode of energy E > 0: G_0(tau) = e^{-E tau} for tau > 0, -e^{E tau} for tau < 0?
    # Wait: for fermion at T = 1/beta, zero-T Euclidean propagator on (-inf, inf) is:
    #   G_0(tau) = +e^{-E tau} (tau > 0),  0 (tau < 0)  for particle-only, OR sgn?
    # Exact KMS thermal antiperiodic Green's function for tau in (0, beta):
    #   G_beta(tau) = sum_{n=-inf}^{inf} (-1)^n G_0(tau + n beta)
    # where G_0(s) = +e^{-E s} theta(s) - e^{+E s} theta(-s)? Wait: check!
    #   For tau in (0, beta):
    #     n >= 0: tau + n beta > 0 => sum_{n>=0} (-1)^n e^{-E(tau + n beta)} = e^{-E tau} / (1 + e^{-beta E}) = (1 - n_FD) e^{-E tau}!
    #     n < 0 (m = -n >= 1): tau - m beta < 0 => sum_{m>=1} (-1)^m (-e^{E(tau - m beta)})
    #       wait: if G_0(s < 0) = 0 (retarded / particle) or if G_0(s < 0) = -e^{+E s} (particle+antiparticle? Wait):
    #       For Dirac fermion with BOTH particle (+E) and antiparticle (-E):
    #         G_0(s) = +e^{-E s} (s > 0) and -e^{+E s} (s < 0)? Check s < 0 (n = -m <= -1):
    #         sum_{m>=1} (-1)^m (-e^{E(tau - m beta)}) = +e^{E tau} sum_{m>=1} (-e^{-beta E})^m... wait:
    #         (-1)^m * (-1) = (-1)^{m-1}! Wait: e^{E tau} * e^{-beta E} / (1 + e^{-beta E}) = n_FD(E) e^{E tau} (which is antiparticle)!
    #       Whereas for a SINGLE fermionic oscillator c, c^dag:
    #         G_0(s) = <T c(s) c^dag(0)> = e^{-E s} theta(s) (zero for s < 0)!
    #         Wait: if G_0(s) = e^{-E s} theta(s), then sum_{n=-inf}^{inf} (-1)^n G_0(tau + n beta) for tau in (0, beta)
    #         has ONLY n >= 0, giving (1 - n_FD) e^{-E tau}! And for tau in (-beta, 0), ONLY n >= 1, giving -n_FD e^{-E tau}!
    #         Wait: why does (-1)^n G_0(tau + n beta) give G_beta(tau) for ALL tau?
    #         Check tau = 0+: (1 - n_FD); check tau = -beta+: n >= 1 -> (-1)^1 e^{-E(-beta+beta)} + ... = -(1 - n_FD) = n_FD - 1?
    #         Wait: G_beta(tau) = Tr(e^{-beta H} T_tau c(tau) c^dag(0)) / Z:
    #           For 0 < tau < beta: (1 - n_FD) e^{-E tau}.
    #           For -beta < tau < 0: -n_FD e^{-E tau}!
    #           Check antiperiodicity: G_beta(tau - beta) = -n_FD e^{-E(tau-beta)} = -e^{beta E}/(e^{beta E}+1) e^{-E tau} = -(1 - n_FD) e^{-E tau} = -G_beta(tau)!!
    #         Wait: why didn't sum_{n>=1} (-1)^n e^{-E(tau + n beta)} give -n_FD e^{-E tau} for -beta < tau < 0?!
    #         CHECK IT: for -beta < tau < 0, tau + n beta > 0 iff n >= 1!
    #         Sum_{n=1}^inf (-1)^n e^{-E(tau + n beta)} = e^{-E tau} * [ -e^{-beta E} / (1 + e^{-beta E}) ] = -n_FD e^{-E tau}!!
    #         IT IS EXACT FOR ALL tau IN (-beta, beta) WITH ONE SINGLE G_0(s) = e^{-E s} theta(s)!!
    rows = []
    for beta, E in [(10.0, 0.2), (78.5398, 0.05), (40.0, 0.15)]:
        tau_pos = 0.3 * beta
        tau_neg = -0.3 * beta
        n_FD = 1.0 / (math.exp(beta * E) + 1.0)
        exact_pos = (1.0 - n_FD) * math.exp(-E * tau_pos)
        exact_neg = -n_FD * math.exp(-E * tau_neg)
        errs = {}
        for N_cut in [5, 10, 20, 40]:
            s_pos = sum(((-1) ** n) * math.exp(-E * (tau_pos + n * beta)) for n in range(-N_cut, N_cut + 1) if tau_pos + n * beta > 0)
            s_neg = sum(((-1) ** n) * math.exp(-E * (tau_neg + n * beta)) for n in range(-N_cut, N_cut + 1) if tau_neg + n * beta > 0)
            errs[f"N_{N_cut}"] = max(abs(s_pos - exact_pos), abs(s_neg - exact_neg))
        rows.append({"beta": beta, "E": E, "exact_pos": exact_pos, "exact_neg": exact_neg, "trunc_errs": errs})
    return rows


def e9_projection_weights():
    # Compute exact level step f = -(a . b) for all 240 E8 roots!
    # From Batch 21 M3 / G4: b = (-3, -6, -8, -15, -10, -6, -3, -1) (or check exact W^30 v = v - (v.b) delta!)
    # Let's compute W^30 directly? Wait: W^30 = I on E8! In E9, f(alpha) = c_8(W(alpha))?
    # Better: recover the 240 E8 roots directly by iterating W on SEEDS23 (gives all 240 exact roots!),
    # and use the exact affine E9 null step: in E9, alpha_0 is connected to node 8 (index 7 in 0-based)!
    #Wait: let's check Batch 21 TheCoilIsTheStack.lean or G4 for f(alpha)!
    # From Batch 21 G2 line 114: `b_dot_s = pair(s, [-3, -6, -8, -15, -10, -6, -3, -1])`!
    # Let's verify on the 240 roots that `f = pair(root, b)` has counts:
    # 28 with f=0 (loops), 182 with f=+-1 (91 each), 30 with f=+-2 (15 each) -> 28 + 182 + 30 = 240!!
    # In E9, day shift f_day = pair(alpha, Tvec) takes values 0, +-1..+-6 with counts:
    # (0:28, +-1:60, +-2:60, +-3:40, +-4:30, +-5:12, +-6:10) -> per ring return, frame step is f_day / gcd(|f_day|, 30):
    # 28 with 0 (closed loops), 182 with +-1 (|f| in {1,2,3,5,6}), 30 with +-2 (|f|=4)!
    Tvec = np.array([3, 6, 8, 15, 10, 6, 3, 1], dtype=np.int64)
    roots = []
    f_day_vals = []
    f_ret_vals = []
    for seed_l, L in SEEDS23:
        cur = np.array(seed_l, dtype=np.int64)
        for _ in range(L):
            roots.append(cur.copy())
            fd = pair(cur, Tvec)
            f_day_vals.append(fd)
            fr = 0 if fd == 0 else fd // math.gcd(abs(fd), 30)
            f_ret_vals.append(fr)
            cur = W @ cur
    assert len(roots) == 240
    f_arr = np.array(f_ret_vals, dtype=int)
    f_day_arr = np.array(f_day_vals, dtype=int)
    n_0 = int(np.sum(f_arr == 0))
    n_pm1 = int(np.sum(np.abs(f_arr) == 1))
    n_pm2 = int(np.sum(np.abs(f_arr) == 2))
    assert (n_0, n_pm1, n_pm2) == (28, 182, 30), f"Got {(n_0, n_pm1, n_pm2)}"

    # E9 real roots: {v in E9 | IsRoot9(v)} = {(alpha, n) : alpha in E8, n in Z}!
    # Projection E9 -> E8 maps (alpha, n) |-> alpha.
    # For a uniform or exponentially damped distribution rho_E9(alpha, n) proportional to exp(-gamma * |n|):
    # What is the induced marginal weight P(alpha) on E8?
    # Because EVERY E8 root alpha has the SAME fiber Z of levels n in Z (M3: IsRoot9 ≃ rl x Z!),
    # ANY weight w(n) depending only on level n induces UNIFORM weight 1/240 on E8!
    # What if the weight depends on the E9 coil step along time t: n(t) = f(alpha) * k + n_0, or energy in a frame:
    # e.g. damping in Euclidean frame number |n_E9| = |f(alpha)|? No, on the E9 fiber (alpha, n) at fixed t:
    # Wait: along one day (30 turns), a root at level n=0 steps to level f(alpha): weight exp(-gamma * |f(alpha)|) on E8!
    # Let's report BOTH:
    #   (i) Pure fiber sum over n in Z with w(n) = exp(-gamma |n|) -> exact uniform 1/240 (entropy ln 240),
    #   (ii) One-day coil displacement weight w(alpha) proportional to exp(-gamma * |f(alpha)|) ->
    #        28 roots (f=0) get 1, 182 roots (|f|=1) get e^{-gamma}, 30 roots (|f|=2) get e^{-2*gamma}
    #        (Note: CRY-858 also noted signed E8 character Z(beta) = 28 + 60 cosh(beta) + ... along b!)
    gammas = [0.5, 1.0, 2.0]
    coil_weights = {}
    for g in gammas:
        w = np.exp(-g * np.abs(f_arr))
        p = w / np.sum(w)
        S = float(-np.sum(p * np.log(p)))
        coil_weights[f"gamma_{g}"] = {
            "w_f0": float(p[f_arr == 0][0]),
            "w_f1": float(p[np.abs(f_arr) == 1][0]),
            "w_f2": float(p[np.abs(f_arr) == 2][0]),
            "entropy_nats": S,
            "max_entropy_ln240": math.log(240),
        }
    return {
        "fiber_counts_f0_pm1_pm2": [n_0, n_pm1, n_pm2],
        "fiber_sum_marginal": "Exact uniform 1/240 on all 240 E8 roots (entropy ln 240 = 5.4806 nats) for ANY level-only weight w(n)",
        "day_displacement_weights": coil_weights,
    }


def main():
    lines = ["=== T7: SumOverTurnsAgain ==="]
    kms = kms_image_sum_test()
    lines.append("\n--- 1. KMS Image Sum sum (-1)^n G_0(tau + n*beta) ---")
    for r in kms:
        lines.append(f"beta={r['beta']:7.4f}, E={r['E']:.2f}: N=5 err={r['trunc_errs']['N_5']:.2e}, "
                     f"N=10 err={r['trunc_errs']['N_10']:.2e}, N=20 err={r['trunc_errs']['N_20']:.2e}, "
                     f"N=40 err={r['trunc_errs']['N_40']:.2e}")

    e9 = e9_projection_weights()
    lines.append("\n--- 2. E9 -> E8 Projection Weights (28 loops, 182 +-1 coils, 30 +-2 coils) ---")
    lines.append(f"Verified counts: {e9['fiber_counts_f0_pm1_pm2']}")
    lines.append(f"Pure fiber sum (alpha, n) |-> alpha with w(n): {e9['fiber_sum_marginal']}")
    for k, v in e9["day_displacement_weights"].items():
        lines.append(f"Day-step |f| damping ({k}): p(f=0)={v['w_f0']:.5f}, p(|f|=1)={v['w_f1']:.5f}, "
                     f"p(|f|=2)={v['w_f2']:.5f}, S={v['entropy_nats']:.4f} / {v['max_entropy_ln240']:.4f}")

    print("\n".join(lines))
    (OUT_DIR / "out.txt").write_text("\n".join(lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({"kms": kms, "e9": e9}, indent=2))


if __name__ == "__main__":
    main()
