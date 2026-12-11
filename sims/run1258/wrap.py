"""Run 1258: what could wrap a count onto a circle with the radius as the one.

Exploration only. Exact arithmetic with fractions where the step allows it; mpmath (50 digits)
only to read off an angle. Writes results.json next to this file.
"""
import json
from fractions import Fraction as F
from pathlib import Path

import mpmath as mp
import sympy as sp

mp.mp.dps = 50
out = {}
D = F(2, 9)


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def mat_pow(A, n):
    R = [[F(1), F(0)], [F(0), F(1)]]
    for _ in range(n):
        R = mat_mul(R, A)
    return R


def angle_of(M):
    # angle of the image of (1, 0), and its size squared, exact size, mp angle
    x, y = M[0][0], M[1][0]
    return mp.atan2(mp.mpf(y.numerator) / y.denominator, mp.mpf(x.numerator) / x.denominator), x * x + y * y


# ---------- M1: many small exchanges ----------
m1 = []
for n in [1, 2, 3, 9, 27, 81, 243]:
    e = D / n
    plain = [[F(1), -e], [e, F(1)]]                       # simultaneous exchange
    t = D / (2 * n)
    cay = [[(1 - t * t) / (1 + t * t), -2 * t / (1 + t * t)],
           [2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)]]  # Cayley: exact turn, fraction entries
    mins = [[F(1), -e], [e, 1 - e * e]]                    # one after the other (x, then y with new x)
    row = {"n": n}
    for name, A in [("plain", plain), ("cayley", cay), ("sequential", mins)]:
        M = mat_pow(A, n)
        th, s2 = angle_of(M)
        det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        row[name] = {"angle": float(th), "angle_minus_delta": float(th - mp.mpf(2) / 9),
                     "size_sq_of_(1,0)": str(s2) if s2.denominator < 10**12 else float(s2),
                     "det_step": str(det)}
    # sequential step keeps x^2 + y^2 - e x y exactly
    x, y = F(1), F(0)
    for _ in range(n):
        x = x - e * y
        y = y + e * x
    row["sequential"]["kept_form_x2+y2-exy"] = str(x * x + y * y - e * x * y)
    # its turn is read from the trace (the image of (1,0) is not on a circle): cos = 1 - e^2/2
    eig = n * mp.acos(1 - (mp.mpf(e.numerator) / e.denominator) ** 2 / 2)
    row["sequential"]["turn_from_trace_total"] = float(eig)
    row["sequential"]["turn_from_trace_minus_delta"] = float(eig - mp.mpf(2) / 9)
    # predicted shortfalls
    row["pred_plain_short"] = float(-(mp.mpf(2) / 9) ** 3 / (3 * n * n))
    row["pred_cayley_short"] = float(-(mp.mpf(2) / 9) ** 3 / (12 * n * n))
    row["pred_sequential_over"] = float((mp.mpf(2) / 9) ** 3 / (24 * n * n))
    m1.append(row)
out["M1_exchanges"] = m1
# sequential step angle per step: cos th = 1 - e^2/2  => chord 2 sin(th/2) = e exactly
q = sp.Rational(2, 9)
th = sp.acos(1 - q**2 / 2)
out["M1_sequential_chord_identity"] = {
    "e": "2/9", "cos_theta": str(1 - q**2 / 2), "2sin(theta/2)": str(sp.nsimplify(sp.simplify(2 * sp.sin(th / 2)))),
    "note": "trace 2 - e^2, det 1: the share exchanged is exactly the chord of the step's turn"}
# whole-number sequential steps that close
closes = {}
for e in [1, 2]:
    A = [[F(1), F(-e)], [F(e), F(1 - e * e)]]
    for k in range(1, 13):
        if mat_pow(A, k) == [[1, 0], [0, 1]]:
            closes[str(e)] = k
            break
out["M1_whole_sequential_closes_after"] = closes
# Cayley: rational half-tangents of thirds
cay_thirds = {}
for t in [F(1, 3), F(1, 9), F(2, 9), F(1, 2)]:
    c, s = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
    cay_thirds[str(t)] = {"cos": str(c), "sin": str(s), "angle": float(2 * mp.atan(mp.mpf(t.numerator) / t.denominator))}
out["M1_cayley_turns"] = cay_thirds
# a rational step whose exchange share is exactly 2/9 AND keeps size: sin = 2/9 needs cos = sqrt(77)/9
out["M1_exact_size_with_sin_2_9"] = {"cos": str(sp.sqrt(1 - q**2)), "rational": bool(sp.sqrt(1 - q**2).is_rational),
                                     "cayley_t_for_sin_2_9": [str(r) for r in sp.solve(sp.Symbol('t')**2 * q - 2 * sp.Symbol('t') + q, sp.Symbol('t'))]}

# ---------- M2: closing versus accumulating ----------
out["M2"] = {
    "bounce_body_n_for_angle_2_9_per_tick": float(9 * mp.pi / 4),
    "full_turn_steps_for_2_9": float(9 * mp.pi),
    "niven_rational_turns": "cos and sin both fractions and angle a fraction of a turn only at 0, 1/4, 1/2, 3/4 turn",
    "integer_matrices_closing": "a permutation of N wires closes in N steps, eigen-phases 2πk/N: whole counts close only in turns",
}
# off-uniform projector on a ring of N: is it one cosine?
proj = {}
for N in range(2, 7):
    w = [F(1 if j == 0 else 0) - F(1, N) for j in range(N)]  # row of I - J/N
    single = all(abs(float(w[j]) - float(w[0]) * mp.cos(2 * mp.pi * j / N)) < 1e-30 for j in range(N))
    proj[N] = {"row": [str(v) for v in w], "row_over_N": [str(v / N) for v in w], "single_cosine": bool(single)}
out["M2_ring_projector"] = proj

# ---------- M3: counting along the radius ----------
nets = {"square (4 links)": 4, "triangular (6 links)": 6, "king (8 links)": 8}
out["M3_flat_nets"] = {k: {"ring_at_depth_d": f"{v}d", "net_pi": v / 2, "2/9_net_radians_as_turn": str(D / v)} for k, v in nets.items()}
seqs = {"doubling": [2**k for k in range(12)], "run1257_carried": [1, 1, 2, 3, 4, 6, 9, 14, 21]}
m3 = {}
for name, s in seqs.items():
    ratios = [s[i + 1] / s[i] for i in range(len(s) - 1)]
    lam = ratios[-1]
    width_over_depth = [s[d] / d for d in range(1, len(s))]
    m3[name] = {"last_ratio": lam, "curvature_radius_layers_1_over_ln_lambda": float(1 / mp.log(lam)),
                "width_over_depth": [round(x, 3) for x in width_over_depth]}
m3["ln2_is_2_atanh_1_3"] = float(mp.log(2) - 2 * mp.atanh(mp.mpf(1) / 3))
out["M3_growth"] = m3

# ---------- M4: hyperbolic and circular functions of thirds ----------
u = F(1, 3)
a, w = (1 - u) / 2, (1 + u) / 2
out["M4_speed_1_3"] = {
    "alpha": str(a), "omega": str(w), "alpha_omega": str(a * w), "1-u^2": str(1 - u * u), "4aw": str(4 * a * w),
    "rapidity": float(mp.atanh(mp.mpf(1) / 3)), "half_ln2": float(mp.log(2) / 2),
    "proper_time_per_tick": "sqrt(8/9) = 2*sqrt(2/9)", "bondi_factor": "sqrt(2)", "gamma": "3/(2*sqrt(2))",
}
cands = []
fr = sorted({F(p, qq) for qq in range(1, 10) for p in range(1, qq * 3) if F(p, qq) <= 3})
fns = {"atan": mp.atan, "asin": lambda x: mp.asin(x) if x <= 1 else None, "atanh": lambda x: mp.atanh(x) if x < 1 else None,
       "asinh": mp.asinh, "ln": mp.log, "acos": lambda x: mp.acos(x) if x <= 1 else None,
       "2atan": lambda x: 2 * mp.atan(x), "2asin": lambda x: 2 * mp.asin(x) if x <= 1 else None}
for x in fr:
    for rootname, val in [("q", mp.mpf(x.numerator) / x.denominator), ("sqrt q", mp.sqrt(mp.mpf(x.numerator) / x.denominator))]:
        for fname, f in fns.items():
            v = f(val)
            if v is None or v <= 0:
                continue
            for mult_name, mult in [("", 1), ("/pi", 1 / mp.pi), ("*pi", mp.pi)]:
                vv = v * mult
                rel = (vv - mp.mpf(2) / 9) / (mp.mpf(2) / 9)
                if abs(rel) < 0.01:
                    cands.append({"form": f"{fname}({rootname}={x}){mult_name}", "value": float(vv), "rel_off": float(rel)})
cands.sort(key=lambda r: abs(r["rel_off"]))
out["M4_near_2_9_within_1pct"] = cands[:25]
out["M4_count_near"] = len(cands)
out["M4_exact"] = ("none can be exact: for algebraic x != 0, sin, cos, tan, e^x are transcendental (Lindemann-Weierstrass), "
                   "so no circular or hyperbolic angle of an algebraic share is a nonzero fraction such as 2/9")

# ---------- M5: the wheel (guide only, from a fit in the tower) ----------
d = sp.Symbol('d', real=True)
c = [sp.cos(d + 2 * sp.pi * k / 3) for k in range(3)]
r = [1 + sp.sqrt(2) * ck for ck in c]
x = [ri**2 for ri in r]
def simp(e):
    return sp.simplify(sp.expand_trig(sp.expand(sp.trigsimp(e))))
e1 = sp.simplify(sum(r))
e2r = sp.simplify(sum(ri**2 for ri in r))
e3 = sp.simplify(sp.trigsimp(sp.expand(r[0] * r[1] * r[2])))
sx2 = sp.simplify(sp.trigsimp(sp.expand(sum(xi**2 for xi in x))))
m5 = {"sum_roots": str(e1), "sum_x": str(e2r), "sum_x_over_(sum_roots)^2": str(sp.simplify(e2r / e1**2)),
      "product_roots": str(e3), "sum_x_squared": str(sx2)}
# check numerically the closed forms claimed by hand
for dv in [mp.mpf(2) / 9, mp.pi / 12, mp.mpf(0)]:
    pr = 1
    for k in range(3):
        pr *= 1 + mp.sqrt(2) * mp.cos(dv + 2 * mp.pi * k / 3)
    m5[f"product_roots_at_{float(dv):.6f}"] = float(pr)
    m5[f"hand_form_-1/2+sqrt2/2cos3d_at_{float(dv):.6f}"] = float(-mp.mpf(1) / 2 + mp.sqrt(2) / 2 * mp.cos(3 * dv))
vals = [float((1 + mp.sqrt(2) * mp.cos(mp.mpf(2) / 9 + 2 * mp.pi * k / 3))**2) for k in range(3)]
m5["x_at_2_9"] = vals
m5["ratios_to_largest"] = [v / max(vals) for v in vals]
m5["cos_3delta_at_2_9"] = float(mp.cos(mp.mpf(2) / 3))
m5["special_points"] = {"one root zero: cos3d = 1/sqrt2": float(mp.pi / 12), "cos3d = 0": float(mp.pi / 6)}
# coefficient forced by sum_x/(sum r)^2 = 2/3
aa = sp.Symbol('a', positive=True)
ra = [1 + aa * ck for ck in c]
ratio = sp.simplify(sp.trigsimp(sp.expand(sum(ri**2 for ri in ra))) / 9)
m5["sum_x_over_9_general_a"] = str(ratio)
m5["a_for_ratio_2_3"] = [str(s) for s in sp.solve(sp.Eq(ratio, sp.Rational(2, 3)), aa)]
# scan: how special is 2/9? fraction-closeness of ratios across delta
scan = []
for i in range(0, 61):
    dv = mp.mpf(i) / 180
    vv = sorted([(1 + mp.sqrt(2) * mp.cos(dv + 2 * mp.pi * k / 3))**2 for k in range(3)])
    best = None
    for num, den in [(vv[1], vv[2]), (vv[0], vv[2]), (vv[0], vv[1])]:
        rr = num / den
        fq = F(float(rr)).limit_denominator(30)
        err = abs(rr - mp.mpf(fq.numerator) / fq.denominator)
        best = err if best is None or err < best else best
    scan.append({"delta": float(dv), "best_ratio_dist_to_fraction_den<=30": float(best)})
out["M5_wheel"] = m5
out["M5_scan"] = scan

# ---------- M6: square roots ----------
al = F(1, 3)
theta_amp = mp.atan(mp.sqrt(mp.mpf(al.numerator) / al.denominator / (1 - mp.mpf(1) / 3)))
out["M6"] = {
    "shares_to_amplitudes": "alpha + omega = 1 (segment) -> sqrt(alpha)^2 + sqrt(omega)^2 = 1 (quarter circle radius one)",
    "angle_of_thirds_on_amplitude_circle": float(theta_amp),
    "twice_it_acos_1_3": float(mp.acos(mp.mpf(1) / 3)),
    "arc_per_share_step_1_over_2sqrt(aw)_at_thirds": float(1 / (2 * mp.sqrt(mp.mpf(2) / 9))),
    "gamma_at_u_1_3": float(3 / (2 * mp.sqrt(2))),
    "sin(acos(u))/2 squared = aw": str(sp.simplify((sp.sin(sp.acos(sp.Rational(1, 3))) / 2) ** 2)),
    "bhattacharyya_angle_(1/3,2/3)_vs_(2/3,1/3)": float(mp.acos(2 * mp.sqrt(mp.mpf(2) / 9))),
    "sequential_step_chord_2_3_versine": str(F(2, 3) ** 2 / 2),
    "sequential_step_chord_2_3_angle": float(2 * mp.asin(mp.mpf(1) / 3)),
}

Path(__file__).with_name("results.json").write_text(json.dumps(out, indent=1, default=str))
print(json.dumps(out, indent=1, default=str)[:12000])
