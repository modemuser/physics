"""Run 1259: take the wrap of 2/9 radian a tick as given and see where it leads.
Exploration only. Exact fractions and whole numbers where possible; mpmath (60 digits) only to read
off real numbers. Writes results.json next to this file."""
import json, math, os
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 60
PI = mp.pi
OUT = {}
HERE = os.path.dirname(os.path.abspath(__file__))


def cf(x, n=25):
    """Continued fraction of a real (mpmath) x, n terms."""
    a = []
    for _ in range(n):
        q = int(mp.floor(x)); a.append(q)
        r = x - q
        if r < mp.mpf(10) ** -45: break
        x = 1 / r
    return a


def convergents(a):
    p0, q0, p1, q1 = 1, 0, a[0], 1
    out = [(p1, q1)]
    for t in a[1:]:
        p0, q0, p1, q1 = p1, q1, t * p1 + p0, t * q1 + q0
        out.append((p1, q1))
    return out


def gaps(rho, N):
    """Distinct gap lengths (in turns) of the points {k*rho mod 1}, k = 0..N-1."""
    import numpy as np
    r = float(rho)   # double precision is ample for N <= 1e5 (error about N*1e-16)
    pts = np.sort(np.mod(np.arange(N) * r, 1.0))
    g = np.diff(np.concatenate([pts, [pts[0] + 1.0]]))
    vals = sorted(set(np.round(g, 10).tolist()))
    return vals, float(g.max())

# ---------------------------------------------------------------- E1
eps = 1 / (9 * PI)          # 2/9 radian in turns
rho = mp.mpf(1) / 3 + eps   # turns a tick: a third (the ring) plus the wrap
e1 = {"wrap_in_turns": float(eps), "rho_turns_per_tick": float(rho),
      "cf_eps": cf(eps, 14), "cf_rho": cf(rho, 14)}
e1["convergents_rho"] = convergents(e1["cf_rho"])[:10]
e1["convergents_eps"] = convergents(e1["cf_eps"])[:10]
rows = []
for N in [3, 6, 9, 12, 20, 28, 30, 50, 84, 100, 200, 500, 1000, 2000, 5000]:
    vals, gmax = gaps(rho, N)
    rows.append({"N": N, "n_gap_sizes": len(vals), "gaps": vals[:3], "max_gap": gmax,
                 "N_times_max_gap": gmax * N})
e1["gaps_rho"] = rows
# the three arms: for small N, how far do the readings stay near 0, 1/3, 2/3?
arms = []
for N in [3, 6, 9, 15, 21, 27, 30]:
    d = max(float(min(abs(mp.frac(k * rho) - c) for c in (0, mp.mpf(1) / 3, mp.mpf(2) / 3, 1)))
            for k in range(N))
    arms.append({"N": N, "farthest_from_the_three_positions_turns": d})
e1["three_arms"] = arms
# ticks needed for every gap to be below a grain g (turns)
need = {}
for g in [F(1, 10), F(1, 100), F(1, 1000), F(1, 10000)]:
    N = 3
    while True:
        _, gmax = gaps(rho, N)
        if gmax < float(g): break
        N = int(N * 1.15) + 1
    # refine downward
    lo = max(3, int(N / 1.2))
    for M in range(lo, N + 1):
        if gaps(rho, M)[1] < float(g): N = M; break
    need[str(g)] = N
e1["ticks_until_all_gaps_below_grain"] = need
# compare: wraps by a fraction of a turn
comp = {}
for name, w in [("1/27 turn", F(1, 27)), ("1/28 turn", F(1, 28)), ("1/(9*3) is 1/27; nearest to 2/9 rad with den<=100", None)]:
    if w is None:
        best = min((F(p, q) for q in range(1, 101) for p in range(0, q + 1)),
                   key=lambda f: abs(float(f) - float(eps)))
        w = best; name = "nearest fraction to 2/9 rad with denominator <= 100: " + str(best)
    r = F(1, 3) + w
    comp[name] = {"turns_a_tick": str(r), "period_ticks": r.denominator,
                  "distinct_readings": r.denominator,
                  "ticks_to_tell_from_2/9_rad_at_grain_1/1000": float(F(1, 1000) / abs(float(w) - float(eps))) if float(w) != float(eps) else None}
e1["fraction_wraps"] = comp
# how long can a fraction p/q of a turn pass for 2/9 rad at grain g? T*|w - eps| < g
e1["indistinguishable_rule"] = ("A wrap by p/q of a turn drifts from 2/9 rad by T*|p/q - 1/(9 pi)| "
                                "turns after T ticks; below a grain g for T < g/|p/q - 1/(9 pi)|.")
OUT["E1"] = e1

# ---------------------------------------------------------------- E2
# whole-number 2x2 steps of det 1 and their order (trace t): finite order only for |t| < 2 or t = +-2 with a = I
e2 = {}
orders = {}
for t in range(-3, 4):
    # companion matrix [[0,-1],[1,t]] has char poly x^2 - t x + 1
    M = [[0, -1], [1, t]]
    P = [[1, 0], [0, 1]]; order = None
    for k in range(1, 25):
        P = [[P[0][0] * M[0][0] + P[0][1] * M[1][0], P[0][0] * M[0][1] + P[0][1] * M[1][1]],
             [P[1][0] * M[0][0] + P[1][1] * M[1][0], P[1][0] * M[0][1] + P[1][1] * M[1][1]]]
        if P == [[1, 0], [0, 1]]: order = k; break
    orders[t] = order
e2["det1_whole_trace_to_order"] = orders
# Niven: rational multiples of a turn with rational cosine (check numerically for denominators <= 60)
niv = []
for q in range(1, 61):
    for p in range(0, q):
        if math.gcd(p, q) != 1: continue
        c = mp.cos(2 * PI * p / q)
        fr = F(float(c)).limit_denominator(1000)
        if abs(c - mp.mpf(fr.numerator) / fr.denominator) < mp.mpf(10) ** -40:
            niv.append((f"{p}/{q}", str(fr)))
e2["turns_with_rational_cosine_den_le_60"] = niv
# NEW guess: wrap a tick = alpha*omega radians. Closes (rational turn) only if alpha*omega = 0.
e2["wrap_alpha_omega_examples"] = {f"alpha={a}": {"alpha_omega": str(a * (1 - a)),
                                   "turns_a_tick": f"{a*(1-a)}/(2 pi)"} for a in [F(0), F(1, 3), F(1, 2), F(1)]}
# boosts with fraction entries: doubling e^phi = 2
e2["boost_doubling"] = {"cosh_ln2": str(F(5, 4)), "sinh_ln2": str(F(3, 4)), "speed": str(F(3, 5)),
                        "check": float(mp.cosh(mp.log(2))), }
e2["boost_thirds"] = {"rapidity": "ln2/2", "cosh": "3/(2 sqrt2)", "sinh": "1/(2 sqrt2)", "speed": "1/3",
                      "check_cosh": float(mp.cosh(mp.log(2) / 2)), "3/(2sqrt2)": float(3 / (2 * mp.sqrt(2)))}
OUT["E2"] = e2

# ---------------------------------------------------------------- E3
x = 9 * PI
a = cf(x, 20)
conv = convergents(a)
e3 = {"9pi": float(x), "cf_9pi": a, "convergents_T_over_W": conv[:12]}
rows = []
for T, W in conv[:12]:
    mis = mp.mpf(2) / 9 * T - 2 * PI * W                  # radians
    rows.append({"T": T, "W": W, "pi_as_T_over_9W": float(mp.mpf(T) / (9 * W)),
                 "misclosure_rad": float(mis), "misclosure_turns": float(mis / (2 * PI)),
                 "T_mod_3": T % 3, "log2_T": float(mp.log(T, 2)), "log_3/2_T": float(mp.log(T) / mp.log(1.5))})
e3["closings"] = rows
# with the ring of three: closing needs T = 0 mod 3 too: T*(1/3+eps) whole
best3 = []
bestd = 1
for T in range(3, 3 * 10 ** 6, 3):
    d = abs(mp.frac(T * eps + mp.mpf(1) / 2) - mp.mpf(1) / 2) if T < 3000 else None
    if d is None: break
    if d < bestd: bestd = d; best3.append({"T": T, "dist_turns": float(d)})
e3["best_closings_with_ring_T_multiple_of_3_up_to_3000"] = best3
# (b) misclosure against the last layer's grain: lambda^-T of a turn (one gate of the last layer)
for lam_name, lam in [("2", mp.mpf(2)), ("3/2", mp.mpf(3) / 2)]:
    ok = []
    for T in range(1, 4001):
        d = abs(mp.frac(T * eps + mp.mpf(1) / 2) - mp.mpf(1) / 2)
        if d < lam ** (-T): ok.append(T)
    e3[f"T_with_misclosure_below_one_gate_lambda_{lam_name}_T_le_4000"] = ok
# (c) 500 doublings: grain and best closing over T <= 500 (layers as ticks)
best = min(range(1, 501), key=lambda T: abs(mp.frac(T * eps + mp.mpf(1) / 2) - mp.mpf(1) / 2))
e3["T_le_500_best"] = {"T": best, "dist_turns": float(abs(mp.frac(best * eps + mp.mpf(1) / 2) - mp.mpf(1) / 2)),
                       "grain_2^-500_turns": float(mp.mpf(2) ** -500),
                       "500_mod_3": 500 % 3,
                       "misclosure_at_T=500_turns": float(abs(mp.frac(500 * eps + mp.mpf(1) / 2) - mp.mpf(1) / 2))}
# convergent denominators near powers of 2 or of 3/2 (within 5% in the count)
near = []
for T, W in conv[:14]:
    for base, nm in [(2, "2"), (1.5, "3/2")]:
        k = round(math.log(T) / math.log(base)) if T > 1 else 0
        if k > 0 and abs(base ** k / T - 1) < 0.05:
            near.append({"T": T, "W": W, "power": f"{nm}^{k}", "value": base ** k})
e3["convergents_near_powers"] = near
OUT["E3"] = e3

# ---------------------------------------------------------------- E4
e4 = {}
for nm, lam in [("2", mp.mpf(2)), ("3/2", mp.mpf(3) / 2)]:
    R = 1 / mp.log(lam)
    e4[f"lambda_{nm}"] = {"curvature_radius_layers": float(R),
                          "circ_over_radius_at_r=R": float(2 * PI * mp.sinh(1)),
                          "circ_over_radius_at_r=1_layer": float(2 * PI * R * mp.sinh(1 / R)),
                          "width_for_gate_to_subtend_2/9_rad": float(9 * PI)}
# BOT-121 sequences and doubling: any width equal to 28 or 29 (9 pi = 28.27)?
seqs = {"carried": [1, 1, 2, 3, 4, 6, 9, 14, 21], "fed": [1, 2, 3, 5, 8, 12, 18, 27, 41],
        "doubling": [2 ** k for k in range(12)]}
e4["widths_28_or_29"] = {k: [w for w in v if w in (28, 29)] for k, v in seqs.items()}
e4["fed_has_27"] = 27 in seqs["fed"]
# regular tilings {p,q}: hyperbolic if (p-2)(q-2) > 4. Corner 2pi/q, tile area (p-2)pi - p*2pi/q (R=1)
til = []
for p in range(3, 13):
    for q in range(3, 13):
        if (p - 2) * (q - 2) <= 4: continue
        area = F(p - 2) - F(2 * p, q)          # in units of pi
        til.append({"p": p, "q": q, "corner_turns": str(F(1, q)), "area_over_pi": str(area)})
e4["tilings_with_9_or_area_in_thirds"] = [t for t in til if t["p"] == 9 or t["q"] == 9 or F(t["area_over_pi"]).denominator in (3, 9)][:20]


# vertex-layer growth of {p,q} by breadth-first search in the Poincare disc
def tiling_layers(p, q, depth):
    # vertex at 0 with q edges; edge length from cosh(l/2)... use hyperbolic trig:
    # half edge a: cosh a = cos(pi/p)/sin(pi/q)
    a = mp.acosh(mp.cos(PI / p) / mp.sin(PI / q))
    # half-turn about the midpoint m of the edge from 0 along the real axis
    m = mp.tanh(a / 2)                        # disc radius of the edge midpoint (distance a)
    def half_turn(z):                          # Mobius: map m->0, rotate by pi, map back
        w = (z - m) / (1 - m * z)
        w = -w
        return (w + m) / (1 + m * w)
    def rot(z, k):
        return z * mp.expj(2 * PI * k / q)
    # group elements as functions are awkward; store vertices with a 'frame' (image of 0 and of a
    # direction point) and apply by composition through Mobius matrices instead
    def mat_rot(k):
        e = mp.expj(PI * k / q)
        return (e, 0, 0, 1 / e)
    def mat_half():
        # z -> -(z-m)/(1-mz) then (w+m)/(1+mw)
        A = (-1, m, -m, 1)   # w = (-z + m)/( -m z + 1)  i.e. -(z-m)/(1-mz)
        B = (1, m, m, 1)
        return mul(B, A)
    def mul(X, Y):
        a1, b1, c1, d1 = X; a2, b2, c2, d2 = Y
        return (a1 * a2 + b1 * c2, a1 * b2 + b1 * d2, c1 * a2 + d1 * c2, c1 * b2 + d1 * d2)
    def app(X, z):
        a_, b_, c_, d_ = X
        return (a_ * z + b_) / (c_ * z + d_)
    H = mat_half()
    key = lambda z: (round(float(z.real), 9), round(float(z.imag), 9))
    start = (1, 0, 0, 1)
    seen = {key(mp.mpc(0)): 0}
    frontier = [start]; counts = [1]
    for d in range(1, depth + 1):
        new = []
        for g in frontier:
            for k in range(q):
                h = mul(g, mul(mat_rot(k), H))
                z = app(h, mp.mpc(0))
                kz = key(z)
                if kz not in seen:
                    seen[kz] = d; new.append(h)
        counts.append(len(new)); frontier = new
        if len(new) > 6000: break
    return counts

mp.mp.dps = 40
lay = {}
for p, q in [(3, 7), (7, 3), (4, 5), (5, 4), (3, 8), (3, 9), (9, 3), (4, 6), (6, 4), (5, 5), (3, 12)]:
    try:
        c = tiling_layers(p, q, 9)
        ratios = [c[i + 1] / c[i] for i in range(1, len(c) - 1)]
        lay[f"{{{p},{q}}}"] = {"vertex_layers": c, "last_ratio": ratios[-1] if ratios else None}
    except Exception as ex:
        lay[f"{{{p},{q}}}"] = str(ex)
e4["vertex_layer_counts"] = lay
OUT["E4"] = e4
mp.mp.dps = 60

# ---------------------------------------------------------------- E6
l2 = mp.log(2)
e6 = {"exact": {
    "ln2 = 2 atanh(1/3)": float(l2 - 2 * mp.atanh(mp.mpf(1) / 3)),
    "e^(2 phi) at thirds = omega/alpha": 2,
    "clock ratio e^(-2 phi) = alpha/omega": "1/2",
    "alpha*omega = (1-u^2)/4 at u=1/3": str((1 - F(1, 9)) / 4),
    "proper time a tick sqrt(1-u^2) = 2 sqrt(2/9)": float(mp.sqrt(mp.mpf(8) / 9) - 2 * mp.sqrt(mp.mpf(2) / 9)),
    "Bondi factor e^phi": "sqrt 2",
    "doubling boost cosh, sinh, speed": "5/4, 3/4, 3/5"}}
near = []
cands = {"ln2/pi": l2 / PI, "ln2": l2, "ln2/2": l2 / 2, "sqrt(2/9)": mp.sqrt(mp.mpf(2) / 9),
         "1/(9pi)*2pi": mp.mpf(2) / 9, "pi/ln2 /9*2": 2 * PI / (9 * l2), "2^9/e^(2pi)": mp.mpf(512) / mp.exp(2 * PI),
         "2pi/(9 ln2)": 2 * PI / (9 * l2), "(9/2)ln2/pi": 9 * l2 / (2 * PI),
         "sqrt2/(2pi)": mp.sqrt(2) / (2 * PI), "atanh(1/3)": mp.atanh(mp.mpf(1) / 3),
         "1/(2pi)": 1 / (2 * PI)}
targets = {"2/9": mp.mpf(2) / 9, "1": mp.mpf(1), "1/3": mp.mpf(1) / 3, "2/9 rad": mp.mpf(2) / 9,
           "sqrt(2/9)": mp.sqrt(mp.mpf(2) / 9), "1/9": mp.mpf(1) / 9}
for cn, cv in cands.items():
    for tn, tv in targets.items():
        rel = abs(cv / tv - 1)
        if 0 < rel < 0.02:
            near.append({"value": cn, "near": tn, "relative_miss": float(rel)})
e6["near_misses_within_2pct"] = near
# angle a layer if the layer's growth is the inverse clock ratio (2): rapidity ln2 a layer; wrapped 2/9 rad a tick
e6["ratio_rapidity_to_wrap_a_layer"] = float(l2 / (mp.mpf(2) / 9))   # 9 ln2 / 2
e6["compare_pi"] = float(PI)
OUT["E6"] = e6

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(OUT, f, indent=1, default=str)
print(json.dumps(OUT, indent=1, default=str)[:20000])
