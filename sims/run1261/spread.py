"""Run 1261: the spread of a place's stream. Exact fractions and sympy only.
R1 fixed repeating streams against independent draws; R2 mirrors; R3 the product and the root;
R4 the charged body's two tables; R5 what the spread reading gives back.
Labels: a tick is 0, a bit is 1 (P1). alpha = share of ticks (zeros), omega = share of bits (ones)."""
import json
from fractions import Fraction as F
from math import comb, log
import sympy as sp

out = {}

# ---------------- R1 ----------------
def stats(word):
    p = len(word); x = [int(c) for c in word]
    k = sum(x); om = F(k, p); al = 1 - om
    spread = sum((F(v) - om) ** 2 for v in x) / p
    pairs = F(sum(x[i] != x[j] for i in range(p) for j in range(p)), p * p)
    neigh = F(sum(x[i] != x[(i + 1) % p] for i in range(p)), p)
    lags = F(sum(x[n] != x[(n + d) % p] for d in range(p) for n in range(p)), p * p)
    # gaps: bits between consecutive ticks, cyclically
    ticks = [i for i in range(p) if x[i] == 0]
    gaps = [((ticks[(j + 1) % len(ticks)] - ticks[j] - 1) % p) for j in range(len(ticks))] if ticks else []
    if len(ticks) == 1: gaps = [p - 1]
    mean_gap = F(sum(gaps), len(gaps)) if gaps else None
    var_gap = (F(sum(g * g for g in gaps), len(gaps)) - mean_gap ** 2) if gaps else None
    # largest stray of the count of ones in any window of t ticks from t*omega, over t up to 60
    stray = max(abs(sum(x[(s + i) % p] for i in range(t)) - t * om) for t in range(1, 61) for s in range(p))
    # block entropy per tick for words of length L (in nats), L = 12: distinct words <= p
    L = 12
    words = {}
    for s in range(p):
        w = tuple(x[(s + i) % p] for i in range(L)); words[w] = words.get(w, 0) + 1
    Hblock = -sum((c / p) * log(c / p) for c in words.values()) / L
    return dict(word=word, period=p, omega=str(om), alpha=str(al), spread=str(spread), alpha_omega=str(al * om),
                pairs_differ=str(pairs), two_alpha_omega=str(2 * al * om), neighbours_differ=str(neigh),
                lags_differ=str(lags), mean_bits_between_ticks=str(mean_gap) if mean_gap is not None else None,
                omega_over_alpha=str(om / al) if al else None, gap_spread=str(var_gap) if var_gap is not None else None,
                largest_count_stray_t_le_60=str(stray), block_entropy_per_tick_L12_nats=round(Hblock, 4))

R1 = [stats(w) for w in ["011", "101", "110", "011011", "001111", "010111", "000111111", "01", "0011", "1", "0"]]
# independent draws, same shares, exact laws
def iid(al):
    al = F(al); om = 1 - al
    return dict(alpha=str(al), neighbours_differ=str(2 * al * om), mean_bits_between_ticks=str(om / al),
                gap_spread=str(om / al ** 2), count_spread_after_t="t*" + str(al * om),
                entropy_per_tick_nats=round(-(float(al) * log(float(al)) + float(om) * log(float(om))), 4))
out["R1_fixed_streams"] = R1
out["R1_independent"] = [iid(F(1, 3)), iid(F(1, 2))]

# ---------------- R2 ----------------
out["R2"] = {
    "place_round_a_body": "alpha=1/3 ticks, omega=2/3 bits, field u = omega - alpha = 1/3, U = 2/3 (STA-020): stream '011'",
    "swap_alpha_omega": "u -> -u: alpha=2/3, omega=1/3: U = -2/3, a body of negative strength; same spread 2/9",
    "WAL088_mirror_of_u_1_3": {"u_mirror": "3", "alpha": str(F(1 - 3, 2)), "omega": str(F(1 + 3, 2)),
                               "note": "field 1/u: shares not in [0,1]; not the swap"},
    "relabel_0_1_is_swap": "NOR(a,b) = not NAND(not a, not b): relabelling 0<->1 swaps alpha and omega; spread blind to it",
}

# ---------------- R3 ----------------
al, om, u, phi, th = sp.symbols('alpha omega u phi theta', positive=True)
s_ = al * om
sig = sp.sqrt(al * om)
tau = 2 * sig
# rapidity: u = tanh phi, alpha=(1-u)/2, omega=(1+u)/2
uphi = sp.tanh(phi)
du_dphi = sp.simplify(sp.diff(uphi, phi) - (1 - uphi ** 2))
s_phi = ((1 - uphi) / 2) * ((1 + uphi) / 2)
# circle: sqrt(alpha)=cos th, sqrt(omega)=sin th
a_th = sp.cos(th) ** 2; w_th = sp.sin(th) ** 2
dadth = sp.simplify(sp.diff(a_th, th) + 2 * sp.sqrt(a_th * w_th))  # with 0<th<pi/2: -2 sin cos
dudth = sp.simplify(sp.diff(w_th - a_th, th) - 4 * sp.sin(th) * sp.cos(th))
# d theta / d phi = (du/dphi)/(du/dtheta) = 4 s / (4 sigma) = sigma
rows = []
for (A, W, name) in [(F(1, 2), F(1, 2), "far"), (F(1, 3), F(2, 3), "thirds"), (F(1, 100), F(99, 100), "near all bits (1/100 ticks)")]:
    S = A * W; SIG = sp.sqrt(sp.Rational(S.numerator, S.denominator)); TAU = 2 * SIG
    rows.append(dict(place=name, alpha=str(A), omega=str(W), spread=str(S), sd=str(SIG), proper_time_a_tick=str(TAU),
                     du_dphi_4s=str(4 * S), dalpha_dtheta=str(-TAU), dtheta_dphi=str(SIG),
                     spread_over_proper_time=str(sp.nsimplify(sp.Rational(S.numerator, S.denominator) / TAU)),
                     pm1_spread=str(1 - (W - A) ** 2), pm1_sd=str(sp.sqrt(sp.Rational((1 - (W - A) ** 2).numerator, (1 - (W - A) ** 2).denominator)))))
out["R3"] = dict(check_du_dphi_is_1_minus_u2=str(du_dphi), check_dalpha_dtheta_plus_2sd=str(dadth),
                 check_du_dtheta_minus_4sincos=str(dudth), places=rows)
# BOT-128 walk: phase along path per tick vs m * sd of the +-1 step stream with mean v
import mpmath as mp
mp.mp.dps = 30
walk = []
for M, K in [(1, 1), (1, 2), (2, 1)]:
    for sc in ['0.1', '0.05', '0.025']:
        m, k = M * mp.mpf(sc), K * mp.mpf(sc)
        E = mp.acos(mp.cos(m) * mp.cos(k)); v = mp.cos(m) * mp.sin(k) / mp.sin(E)
        A_, W_ = (1 - v) / 2, (1 + v) / 2
        pm_sd = 2 * mp.sqrt(A_ * W_)
        walk.append(dict(M=M, K=K, s=sc, v=float(v), rel_miss_sd=float((E - k * v) / (m * pm_sd) - 1),
                         rel_miss_spread=float((E - k * v) / (m * 4 * A_ * W_) - 1)))
out["R3_walk"] = walk

# ---------------- R4 ----------------
M, Q, r = sp.symbols('M Q r', positive=True)
up = (M + Q) / (2 * r); um = (M - Q) / (2 * r)
ap, wp, am, wm = (1 - up) / 2, (1 + up) / 2, (1 - um) / 2, (1 + um) / 2
cross = sp.simplify(2 * (ap * wm + am * wp))
abar, wbar = (ap + am) / 2, (wp + wm) / 2
meanprod = sp.factor(sp.simplify(abar * wbar))
rh = sp.sqrt(M ** 2 - Q ** 2) / 2
R4 = dict(cross=str(cross), cross_is_1_minus_upum=str(sp.simplify(cross - (1 - up * um))),
          mean_product=str(meanprod),
          alpha_plus_zero_at=str(sp.solve(sp.Eq(ap, 0), r)), alpha_minus_zero_at=str(sp.solve(sp.Eq(am, 0), r)),
          alpha_mean_zero_at=str(sp.solve(sp.Eq(abar, 0), r)), cross_zero_at=str(sp.solve(sp.Eq(cross, 0), r)),
          horizon=str(rh),
          per_table_spreads=[str(sp.factor(ap * wp)), str(sp.factor(am * wm))])
# order of radii for 0 < Q < M: rh < M/2 < (M+Q)/2
ex = []
for (Mv, Qv) in [(1, F(1, 2)), (1, F(1, 10)), (1, F(9, 10)), (1, F(-1, 2))]:
    Mv = sp.Rational(Mv); Qv = sp.Rational(Qv.numerator, Qv.denominator)
    sub = {M: Mv, Q: Qv}
    rh_v = rh.subs(sub)
    bands = {}
    def band(expr):
        roots = [rt for rt in sp.solve(sp.Eq(expr.subs(sub), 0), r) if rt.is_real and rt > 0]
        return [str(sp.nsimplify(x)) for x in roots]
    # sample radii just outside the horizon
    samples = []
    for t in [F(101, 100), F(11, 10), F(5, 4), F(3, 2), F(2), F(4)]:
        rv = rh_v * sp.Rational(t.numerator, t.denominator)
        vals = {nm: sp.nsimplify(e.subs(sub).subs(r, rv)) for nm, e in
                [("alpha_plus", ap), ("alpha_minus", am), ("alpha_mean", abar), ("cross", cross), ("mean_product", abar * wbar),
                 ("spread_plus", ap * wp), ("spread_minus", am * wm)]}
        samples.append({"r_over_horizon": str(t), **{k: float(v) for k, v in vals.items()}})
    ex.append(dict(M=str(Mv), Q=str(Qv), horizon=str(rh_v), horizon_float=float(rh_v),
                   alpha_plus_zero=band(ap), alpha_minus_zero=band(am), alpha_mean_zero=band(abar), samples=samples))
R4["examples"] = ex
# at the horizon, exact (wall_tables): alpha_minus = -alpha_plus/u_plus
R4["at_horizon_alpha_minus_plus_alpha_plus_over_uplus"] = str(sp.simplify((am + ap / up).subs(r, rh)))
out["R4"] = R4

# ---------------- R5 ----------------
e = sp.symbols('epsilon')
H = -(sp.Rational(1, 2) - e) * sp.log(sp.Rational(1, 2) - e) - (sp.Rational(1, 2) + e) * sp.log(sp.Rational(1, 2) + e)
ser = sp.series(H, e, 0, 7).removeO()
w = sp.symbols('w', positive=True)
Hw = -(1 - w) * sp.log(1 - w) - w * sp.log(w)
H2 = sp.simplify(sp.diff(Hw, w, 2) + 1 / (w * (1 - w)))
n_, m_ = sp.symbols('n m', positive=True)
cost = (n_ + 1) / ((m_ + 1) * (n_ - m_ + 1))
p_ = n_ + 2; k_ = m_ + 1
sL = k_ * (p_ - k_) / p_ ** 2
out["R5"] = dict(entropy_series_round_half=str(sp.expand(ser)),
                 entropy_minus_ln2_plus_2_quarter_minus_spread_order=str(sp.expand(ser - sp.log(2) + 2 * e ** 2)),
                 entropy_second_slope_plus_one_over_spread=str(H2),
                 light_cost_times_laplace_spread=str(sp.simplify(cost * sL)),
                 light_cost_check=str(sp.simplify(cost - ((n_ + 1) / p_ ** 2) / sL)),
                 boltzmann_log_ways_second_difference_n12=[
                     dict(m=mm, exact=str(F(comb(12, mm + 1) * comb(12, mm - 1), comb(12, mm) ** 2)),
                          one_minus_cost=str(1 - F(13, (mm + 1) * (12 - mm + 1)))) for mm in range(1, 12)])
json.dump(out, open('<local-path>', 'w'), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))

# ---------------- R1 addendum: the carry rule (WAL-134) at the place's share ----------------
def carry(a, n):
    a = F(a); ones = [ (k * a).__floor__() for k in range(n + 1)]
    return "".join(str(ones[k + 1] - ones[k]) for k in range(n))
out["R1_carry"] = {str(a): carry(a, 12) for a in [F(2, 3), F(1, 3), F(1, 2), F(4, 6)]}
json.dump(out, open('<local-path>', 'w'), indent=1, default=str)
print("R1_carry", out["R1_carry"])
