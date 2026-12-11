"""run2232: the Bell experiment on the machine with the day law (CRY-2056/2057): does the departure cancel in S?

Source: a link-0 firing meeting; roots (rho_A, rho_B) uniform over firing pairs, after it u = s_theta rho.
Flight: W^l u, nobody met. Setting: (i) amplitude only, root untouched; (ii) root permuted by g in W(E8).
Detector: first meeting with a fresh uniform partner, read iff it fires: gate [r in S112] * 56/240.
Marks: (M1) the modem's (1 - xy a.b)/4 given both readings (run 2220); (M2) CRY-2046's index-range joint rule on the
hidden pair (r_A, r_B) in X_f x Y_f (X_f = fibre cap S112), several orders inside a fibre.
Sorkin: three paths, three gate readings.
Exact integers / Fractions except where marked; everything 240 x 240, one process, small memory.
Usage: .venv/bin/python sims/run2232/run.py > sims/run2232/out.txt
"""
from __future__ import annotations

import contextlib
import io
import json
import math
import runpy
import time
from collections import Counter
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np
import sympy as sp

HERE = Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    G = runpy.run_path(str(HERE.parent / "run2229" / "run.py"), run_name="run2229_lib")
N, BIT, STH, WPERM, WPOW, CID, CLS, NC, PEQ, C4P, PROD, R, IDX, TH, SIG, FSUM = (
    G[k] for k in ("N", "BIT", "STH", "WPERM", "WPOW", "CID", "CLS", "NC", "PEQ", "C4P", "PROD", "R", "IDX", "TH",
                   "SIG", "FSUM"))
e8, tick = G["e8"], G["tick"]
T0 = time.time()
OUT = {}


def say(k, v):
    OUT[k] = v
    print(f"{k}: {json.dumps(v, default=str)}", flush=True)


def hdr(s):
    print(f"\n=== {s}   [{time.time() - T0:.1f}s]", flush=True)


S112 = np.nonzero(np.abs(BIT) == 1)[0]
INS = np.abs(BIT) == 1
WINV = [np.argsort(WPOW[t]) for t in range(30)]          # WINV[t][v] = W^-t v
BACK = np.array([BIT[WINV[t]] for t in range(30)])        # BACK[t, v] = <W^-t v, theta>
ID = np.arange(N)
s2 = math.sqrt(2)


def law(lA, lB):
    """joint law (integer counts, total 6272) of the two wings' roots after the source firing and flights lA, lB."""
    return (np.outer(BACK[lA % 30], BACK[lB % 30]) == -1).astype(np.int64)


assert law(0, 0).sum() == 2 * 56 * 56
LBAR = sum(law(a, b) for a in range(30) for b in range(30))          # day average, independent flights (x 900)
NPM = np.array([[(BACK[:, v] == s).sum() for v in range(N)] for s in (1, -1)])
assert (LBAR == np.outer(NPM[0], NPM[1]) + np.outer(NPM[1], NPM[0])).all()

# ------------------------------------------------------------------ check: run 2231's day law from this law
hdr("0. Check: the single wing's departure against P_eq reproduces run 2231 (CRY-2056)")
CLSW = Counter(int(c) for c in CID)
NPLUS, NMIN, NX = G["NPLUS"], G["NMIN"], G["NX"]
PEQF = [[Fr(int(NPLUS[X] * NMIN[Y] + NMIN[X] * NPLUS[Y]), int(NX[X] * NX[Y])) for Y in range(NC)] for X in range(NC)]
PGIV = [sum(Fr(CLSW[Y], N) * PEQF[int(CID[r])][Y] for Y in CLSW) for r in range(N)]
FGIV = [Fr(56, N) if INS[r] else Fr(0) for r in range(N)]
eps_l, rate_l = {}, {}
for l in range(1, 31):
    m = law(l, 0).sum(1)                      # A's marginal (counts)
    ef = sum(Fr(int(m[r])) * FGIV[r] for r in range(N) if m[r])
    ep = sum(Fr(int(m[r])) * PGIV[r] for r in range(N) if m[r])
    eps_l[l] = (ef - ep) / ep
    rate_l[l] = Fr(int(m[S112].sum()), int(m.sum())) / Fr(112, 240)     # raw single-wing reading rate / unconditioned
by_g = {}
for l in range(1, 31):
    by_g.setdefault(math.gcd(l, 30), set()).add((str(eps_l[l]), str(rate_l[l] - 1)))
say("0_eps_vs_Peq_by_gcd(l,30)", {g: sorted(v) for g, v in sorted(by_g.items())})
day_eps = (sum(Fr(int(law(l, 0).sum(1)[r])) * FGIV[r] for l in range(1, 31) for r in S112)
           / sum(Fr(int(law(l, 0).sum(1)[r])) * PGIV[r] for l in range(1, 31) for r in range(N))) - 1
say("0_day_mean_eps_vs_Peq (CRY-2056: 16/2623)", str(day_eps))
RBAR = sum(rate_l.values()) / 30
say("0_raw_single_wing_rate_factor_day_mean (reading rate / unconditioned 112/240)", [str(RBAR), float(RBAR)])
say("0_raw_rate_factor_by_l", {l: str(rate_l[l]) for l in range(1, 31)})

# ------------------------------------------------------------------ settings: permutations of roots
hdr("1. Settings as root permutations")
REFL = np.array([[IDX[tuple(int(v) for v in R[r] - PROD[r, a] * R[a])] for r in range(N)] for a in range(N)])


def compose(*ps):
    """permutation of applying ps[-1] first ... ps[0] last."""
    out = ID.copy()
    for p in reversed(ps):
        out = p[out]
    return out


# theta-fixing, reading-keeping normaliser elements (run 2225 A2's construction)
r0 = None
for a in range(N):
    B = np.array([R[WPOW[j][a]] for j in range(8)]).T
    if round(abs(np.linalg.det(B))) != 0:
        r0, B0 = a, B
        break
B0inv = [[Fr(x) for x in row] for row in e8.exact_inverse(B0.tolist())]
CW = np.array(e8.CARTAN, dtype=np.int64)
Wm = tick.tick_matrix()
NORMTH = []
for k in [k for k in range(1, 30) if math.gcd(k, 30) == 1]:
    for s in range(N):
        img = np.array([R[WPOW[(k * j) % 30][s]] for j in range(8)]).T
        M = [[sum(Fr(int(img[i][l])) * B0inv[l][j] for l in range(8)) for j in range(8)] for i in range(8)]
        if any(x.denominator != 1 for row in M for x in row):
            continue
        Mi = np.array([[int(x) for x in row] for row in M], dtype=np.int64)
        if not (Mi.T @ CW @ Mi == CW).all() or not (Mi @ Wm == np.linalg.matrix_power(Wm, k) @ Mi).all():
            continue
        perm = np.array([IDX[tuple(int(v) for v in Mi @ R[i])] for i in range(N)])
        if perm[TH] == TH and (SIG[perm] == SIG).all() and (FSUM[perm] == FSUM).all():
            NORMTH.append((k, perm))
say("1_theta_fixing_reading_keeping_normaliser_elements_(k)", [k for k, _ in NORMTH])
rng = np.random.default_rng(2232)


def random_weyl(nref=40):
    return compose(*[REFL[a] for a in rng.integers(0, N, nref)])


C4POW = [ID, C4P, C4P[C4P], C4P[C4P[C4P]]]
say("1_C4_order_4_and_in_W(E8)", bool((C4POW[3][C4P] == ID).all()))

# ------------------------------------------------------------------ the CHSH quadruple and the joint rule (M2)
CA = {("a", "b"): -1 / s2, ("a", "b'"): -1 / s2, ("a'", "b"): -1 / s2, ("a'", "b'"): +1 / s2}
SIGN = {("a", "b"): 1, ("a", "b'"): 1, ("a'", "b"): 1, ("a'", "b'"): -1}
PAIRS = list(CA)
FIBS = {X: S112[CID[S112] == X] for X in range(NC)}
FIBS = {X: f for X, f in FIBS.items() if len(f)}
say("2_readable_fibre_sizes_|X_f|", sorted((CLS[X], len(f)) for X, f in FIBS.items()))
CIDS = CID[S112]
NXF = np.array([len(FIBS.get(int(c), [])) for c in range(NC)])


def rule_cells(order_pos, c):
    """x, y (+-1) on S112 x S112 for the index-range rule at a.b = c, given positions inside fibres (array over N)."""
    nA = NXF[CIDS][:, None]
    nB = NXF[CIDS][None, :]
    Nl = nA * nB
    idx = order_pos[S112][:, None] * nB + order_pos[S112][None, :]
    h = Nl // 2
    k = np.clip(np.rint(Nl * (1 - c) / 4).astype(np.int64), 0, h)
    x = np.where(idx < h, 1, -1)
    y = np.where(idx < k, 1, np.where(idx < h, -1, np.where(idx < h + (h - k), 1, -1)))
    return x, y


def positions(kind, tilt=None):
    pos = np.zeros(N, np.int64)
    for X, f in FIBS.items():
        if kind == "natural":
            o = f
        elif kind == "random":
            o = rng.permutation(f)
        elif kind == "aligned_desc":
            o = f[np.argsort(-tilt[f], kind="stable")]
        elif kind == "aligned_asc":
            o = f[np.argsort(tilt[f], kind="stable")]
        pos[o] = np.arange(len(o))
    return pos


CELLS_CACHE = {}


def cells(pos_key, pos, c):
    key = (pos_key, c)
    if key not in CELLS_CACHE:
        CELLS_CACHE[key] = rule_cells(pos, c)
    return CELLS_CACHE[key]


def bell(Lw, gs, pos=None, pos_key=None, exact=False):
    """Lw: pre-turn joint law (240 x 240 counts); gs: dict setting -> permutation. Returns per setting pair the
    coincidence count, singles, and for M2 (if pos) E, P(x=+), P(y=+); and S."""
    res = {}
    for (sa, sb) in PAIRS:
        ia, ib = np.argsort(gs[sa]), np.argsort(gs[sb])          # turned root r <- pre-turn v = g^-1 r
        w = Lw[np.ix_(ia, ib)]                                   # law of the turned roots
        wD = w[np.ix_(S112, S112)]
        tot = int(w.sum())
        r = {"coinc": int(wD.sum()), "singlesA": int(w[S112, :].sum()), "singlesB": int(w[:, S112].sum()), "tot": tot}
        if pos is not None:
            x, y = cells(pos_key, pos, CA[(sa, sb)])
            Wt = int(wD.sum())
            if exact:
                r["E"] = Fr(int((wD * x * y).sum()), Wt)
                r["Px"] = Fr(int((wD * (x == 1)).sum()), Wt)
                r["Py"] = Fr(int((wD * (y == 1)).sum()), Wt)
            else:
                r["E"] = float((wD * x * y).sum()) / Wt
                r["Px"] = float((wD * (x == 1)).sum()) / Wt
                r["Py"] = float((wD * (y == 1)).sum()) / Wt
        res[(sa, sb)] = r
    if pos is not None:
        res["S"] = sum(SIGN[p] * res[p]["E"] for p in PAIRS)
        res["sigB_at_b"] = res[("a", "b")]["Py"] - res[("a'", "b")]["Py"]
        res["sigB_at_b'"] = res[("a", "b'")]["Py"] - res[("a'", "b'")]["Py"]
        res["sigA_at_a"] = res[("a", "b")]["Px"] - res[("a", "b'")]["Px"]
        res["sigA_at_a'"] = res[("a'", "b")]["Px"] - res[("a'", "b'")]["Px"]
    return res


UNIF = np.ones((N, N), np.int64)                 # equal weight (unconditioned source: Liouville)
GI = {s: ID for s in ("a", "a'", "b", "b'")}

# ------------------------------------------------------------------ M1: the modem's marks
hdr("3. M1: marks from the amplitude (run 2220), the hidden part gates the reading")
c = sp.symbols("c")
x_, y_ = sp.symbols("x y")
Cs = sp.symbols("C0:900", positive=True)
# pooled over flights with any gate C_l(a,b) >= 0: E = sum_l C_l sum_xy xy (1 - xy c)/4 / sum_l C_l sum_xy (1 - xy c)/4
num = sum(Cs[i] * sum(xx * yy * (1 - xx * yy * c) / 4 for xx in (1, -1) for yy in (1, -1)) for i in range(3))
den = sum(Cs[i] * sum((1 - xx * yy * c) / 4 for xx in (1, -1) for yy in (1, -1)) for i in range(3))
say("3_M1_E_pooled_with_any_gates (symbolic, 3 flights)", str(sp.simplify(num / den)))
margx = sum(Cs[i] * sum((1 - 1 * yy * c) / 4 for yy in (1, -1)) for i in range(3)) / den
say("3_M1_P(x=+|a,b)_pooled", str(sp.simplify(margx)))
a_, ap_, b_, bp_ = [sp.Matrix(v) for v in ((0, 1 / sp.sqrt(2), 1 / sp.sqrt(2)), (0, 1 / sp.sqrt(2), -1 / sp.sqrt(2)),
                                          (0, -1, 0), (0, 0, -1))]
S_M1 = sp.nsimplify(-(a_.dot(b_)) - a_.dot(bp_) - ap_.dot(b_) + ap_.dot(bp_))
say("3_M1_S_at_run2220_optimum (any gates, any reading of the turn)", str(S_M1))


def rates(Lw, gs):
    r = bell(Lw, gs)
    return {f"{p[0]},{p[1]}": [str(Fr(r[p]["coinc"], r[p]["tot"]) / Fr(112 * 112, 240 * 240)),
                               str(Fr(r[p]["singlesA"], r[p]["tot"]) / Fr(112, 240)),
                               str(Fr(r[p]["singlesB"], r[p]["tot"]) / Fr(112, 240))] for p in PAIRS}


def rate_spread(Lw, gs):
    r = bell(Lw, gs)
    co = [r[p]["coinc"] / r[p]["tot"] / (112 * 112 / 240 ** 2) for p in PAIRS]
    sA = {p[0]: r[p]["singlesA"] / r[p]["tot"] / (112 / 240) for p in PAIRS}
    sB = {p[1]: r[p]["singlesB"] / r[p]["tot"] / (112 / 240) for p in PAIRS}
    # far-setting dependence of singles (must be 0: the gate is local)
    farA = max(abs(r[("a", "b")]["singlesA"] / r[("a", "b")]["tot"] - r[("a", "b'")]["singlesA"] / r[("a", "b'")]["tot"]),
               abs(r[("a'", "b")]["singlesA"] / r[("a'", "b")]["tot"] - r[("a'", "b'")]["singlesA"] / r[("a'", "b'")]["tot"]))
    return {"coinc_factor_by_pair": [round(v, 6) for v in co], "coinc_spread_over_pairs": round(max(co) - min(co), 6),
            "singlesA_factor": {k: round(v, 6) for k, v in sA.items()},
            "singlesB_factor": {k: round(v, 6) for k, v in sB.items()}, "singlesA_far_setting_dependence": farA}


say("3_M1(i)_day_mean_rate_factors (coinc, singlesA, singlesB) per pair, exact", rates(LBAR, GI))
# per fixed flights under (i): coincidence factor depends on (lA, lB) only
co_l = {}
for la in range(30):
    for lb in range(30):
        L = law(la, lb)
        co_l[(la, lb)] = Fr(int(L[np.ix_(S112, S112)].sum()), int(L.sum())) / Fr(112 * 112, 240 * 240)
vals = sorted(set(co_l.values()))
say("3_M1(i)_coinc_factor_at_fixed_flights: distinct values (min, max), count", [str(vals[0]), str(vals[-1]), len(vals)])
say("3_M1(i)_coinc_factor_by_(gcd lA, gcd lB) (exact)",
    sorted({(math.gcd(la, 30), math.gcd(lb, 30)): str(v) for (la, lb), v in co_l.items()}.items())[:40])
pool = sum(co_l.values()) / 900
say("3_M1(i)_coinc_factor_day_mean (independent flights)", [str(pool), float(pool)])
fixd = {d: sum(co_l[(l, (l + d) % 30)] for l in range(30)) / 30 for d in range(30)}
say("3_M1(i)_coinc_factor_day_mean_with_fixed_lB-lA = d (min, max over d)",
    [float(min(fixd.values())), float(max(fixd.values())), {d: round(float(v), 5) for d, v in fixd.items()}])

# (ii) turns permute roots
hdr("3b. M1 rates under (ii): settings permute roots")
res_ii = {}
# (ii-c) centraliser W^j: 50 random assignments, day mean; and per-flight check of the shift
diffs = []
for _ in range(50):
    js = rng.integers(0, 30, 4)
    gs = dict(zip(("a", "a'", "b", "b'"), [WPOW[j] for j in js]))
    rs = rate_spread(LBAR, gs)
    diffs.append(rs["coinc_spread_over_pairs"])
say("3b_(ii-c)_centraliser_W^j: max coinc spread over setting pairs, day mean, 50 assignments", max(diffs))
# per fixed flights: a W^j setting = a shift of A's flight by j
Lt = law(7, 11)
gs = {"a": WPOW[3], "a'": WPOW[0], "b": WPOW[0], "b'": WPOW[5]}
r = bell(Lt, gs)
say("3b_(ii-c)_fixed_flights_(7,11): coinc factor by pair (equals flights shifted by j)",
    [round(r[p]["coinc"] / r[p]["tot"] / (112 * 112 / 240 ** 2), 6) for p in PAIRS] +
    [float(co_l[(10, 11)]), float(co_l[(10, 16)]), float(co_l[(7, 11)]), float(co_l[(7, 16)])])
# (ii-n) theta-fixing normaliser elements, all 8^4 assignments
mx = 0.0
for ka in NORMTH:
    for kap in NORMTH:
        for kb in NORMTH:
            for kbp in NORMTH:
                gs = {"a": ka[1], "a'": kap[1], "b": kb[1], "b'": kbp[1]}
                mx = max(mx, rate_spread(LBAR, gs)["coinc_spread_over_pairs"])
say("3b_(ii-n)_theta-fixing_normaliser: max coinc spread over setting pairs, day mean, all 8^4", mx)
# (ii-4) C4 powers, all 4^4 assignments
c4 = []
for ja in range(4):
    for jap in range(4):
        for jb in range(4):
            for jbp in range(4):
                gs = {"a": C4POW[ja], "a'": C4POW[jap], "b": C4POW[jb], "b'": C4POW[jbp]}
                rs = rate_spread(LBAR, gs)
                c4.append((rs["coinc_spread_over_pairs"], (ja, jap, jb, jbp), rs))
c4.sort(key=lambda t: -t[0])
say("3b_(ii-4)_C4: singles factor of a wing turned by C4^j, day mean, j = 0..3",
    [rate_spread(LBAR, {"a": C4POW[j], "a'": ID, "b": ID, "b'": ID})["singlesA_factor"]["a"] for j in range(4)])
say("3b_(ii-4)_C4: max coinc spread over setting pairs (256 assignments)", [c4[0][0], c4[0][1]])
say("3b_(ii-4)_C4: the 45-degree map (a, a', b, b') = (C4, C4^3, 1, C4^2)",
    rate_spread(LBAR, {"a": C4POW[1], "a'": C4POW[3], "b": ID, "b'": C4POW[2]}))
# (ii-g) random W(E8) elements
rg = []
for _ in range(40):
    gs = {s: random_weyl() for s in ("a", "a'", "b", "b'")}
    rg.append(rate_spread(LBAR, gs))
sing = [v for x in rg for v in list(x["singlesA_factor"].values()) + list(x["singlesB_factor"].values())]
say("3b_(ii-g)_random_W(E8): singles factor range, coinc spread over pairs (median, max), far-setting dependence of singles",
    [round(min(sing), 5), round(max(sing), 5), float(np.median([x["coinc_spread_over_pairs"] for x in rg])),
     max(x["coinc_spread_over_pairs"] for x in rg), max(x["singlesA_far_setting_dependence"] for x in rg)])
say("3b_identity_singles_factor (i): day mean", rate_spread(LBAR, GI)["singlesA_factor"])

# ------------------------------------------------------------------ M2: CRY-2046's joint rule on the ripples
hdr("4. M2: the index-range joint rule on the hidden pair, tilted by the day law")
# tilt inside fibres: TV of the day law from equal weight within each class pair, given both readings
wD = LBAR[np.ix_(S112, S112)].astype(float)
tv = 0.0
tv_cls = 0.0
uni_cls = Counter()
for X in FIBS:
    for Y in FIBS:
        sa, sb = np.isin(S112, FIBS[X]), np.isin(S112, FIBS[Y])
        blk = wD[np.ix_(sa, sb)]
        m = blk.sum()
        if m == 0:
            continue
        tv += 0.5 * np.abs(blk / m - 1 / blk.size).sum() * m
        uni_cls[(X, Y)] = blk.size
tv /= wD.sum()
say("4_day_law_TV_inside_class_pairs_(given both readings)", round(tv, 6))
# class-pair weights against equal weight
Wcls = Counter()
for i, X in enumerate(CIDS):
    pass
cl_day = {}
for X in FIBS:
    for Y in FIBS:
        sa, sb = np.isin(S112, FIBS[X]), np.isin(S112, FIBS[Y])
        cl_day[(X, Y)] = (wD[np.ix_(sa, sb)].sum() / wD.sum(), sa.sum() * sb.sum() / 112 ** 2)
say("4_class_pair_weight_TV_(day vs equal)", round(0.5 * sum(abs(a - b) for a, b in cl_day.values()), 6))
tiltA = LBAR[:, S112].sum(1).astype(float)         # A's marginal day weight on each root (for the aligned orders)
# per fixed flights, the TV inside class pairs
tvl = []
for (la, lb) in ((1, 1), (2, 3), (5, 7), (30, 30), (6, 10), (1, 2)):
    w_ = law(la, lb)[np.ix_(S112, S112)].astype(float)
    t_ = 0.0
    for X in FIBS:
        for Y in FIBS:
            sa, sb = np.isin(S112, FIBS[X]), np.isin(S112, FIBS[Y])
            blk = w_[np.ix_(sa, sb)]
            m = blk.sum()
            if m:
                t_ += 0.5 * np.abs(blk / m - 1 / blk.size).sum() * m
    tvl.append(((la, lb), round(t_ / w_.sum(), 4)))
say("4_TV_inside_class_pairs_at_fixed_flights", tvl)

M2 = {}
for kind in ("natural", "aligned_desc", "aligned_asc"):
    pos = positions(kind, tiltA)
    eq = bell(UNIF, GI, pos, kind, exact=True)
    dy = bell(LBAR, GI, pos, kind, exact=True)
    dS = dy["S"] - eq["S"]
    M2[kind] = {"S_eq": float(eq["S"]), "S_day": float(dy["S"]), "dS": float(dS), "dS_exact": str(dS),
                "E_eq": [float(eq[p]["E"]) for p in PAIRS], "E_day": [float(dy[p]["E"]) for p in PAIRS],
                "sig_eq": [float(eq[k]) for k in ("sigB_at_b", "sigB_at_b'", "sigA_at_a", "sigA_at_a'")],
                "sig_day": [float(dy[k]) for k in ("sigB_at_b", "sigB_at_b'", "sigA_at_a", "sigA_at_a'")],
                "PxPy_day_(a,b)": [float(dy[("a", "b")]["Px"]), float(dy[("a", "b")]["Py"])]}
    say(f"4_M2(i)_{kind}", M2[kind])
# class-pair reweighting only (uniform inside each class pair, class weights of the day law): the rounding part
pos = positions("natural")
Lcls = np.zeros((N, N))
for X in FIBS:
    for Y in FIBS:
        sa, sb = FIBS[X], FIBS[Y]
        m = LBAR[np.ix_(sa, sb)].sum()
        Lcls[np.ix_(sa, sb)] = m / (len(sa) * len(sb))
r_cls = bell(Lcls, GI, pos, "natural")
say("4_M2(i)_class_reweighting_only: dS (finite-fibre rounding part)", r_cls["S"] - M2["natural"]["S_eq"])
# random orders
dSs, sigs = [], []
for i in range(200):
    pos = positions("random")
    eq = bell(UNIF, GI, pos, f"rand{i}")
    dy = bell(LBAR, GI, pos, f"rand{i}")
    dSs.append(dy["S"] - eq["S"])
    sigs.append(max(abs(dy[k]) for k in ("sigB_at_b", "sigB_at_b'", "sigA_at_a", "sigA_at_a'")))
    CELLS_CACHE.clear()
dSs = np.array(dSs)
say("4_M2(i)_random_orders_dS: mean, sd, min, max, mean|dS|", [float(dSs.mean()), float(dSs.std()), float(dSs.min()),
                                                               float(dSs.max()), float(np.abs(dSs).mean())])
say("4_M2(i)_random_orders_max_signalling: mean, max", [float(np.mean(sigs)), float(np.max(sigs))])
# fixed flights, natural order (a timed source)
pos = positions("natural")
eqS = M2["natural"]["S_eq"]
dS_l = np.zeros((30, 30))
for la in range(30):
    for lb in range(30):
        dS_l[la, lb] = bell(law(la, lb), GI, pos, "natural")["S"] - eqS
say("4_M2(i)_natural_fixed_flights_dS: min, max, mean over 900 (= pooled? no: pooled weights by coincidences)",
    [float(dS_l.min()), float(dS_l.max()), float(dS_l.mean())])
say("4_M2(i)_natural_fixed_flights_dS_at_(30,30),(1,1),(2,2),(6,6),(5,3)",
    [round(dS_l[0, 0], 5), round(dS_l[1, 1], 5), round(dS_l[2, 2], 5), round(dS_l[6, 6], 5), round(dS_l[5, 3], 5)])
fixd2 = []
for d in range(30):
    Ld = sum(law(l, l + d) for l in range(30))
    fixd2.append(bell(Ld, GI, pos, "natural")["S"] - eqS)
say("4_M2(i)_natural_fixed_lB-lA=d_dS: min, max", [float(min(fixd2)), float(max(fixd2))])

# M2 under (ii)
hdr("4b. M2 under (ii)")
pos = positions("natural")
out_ii = {}
gsets = {"(ii-c) W^(3,7,0,11)": {"a": WPOW[3], "a'": WPOW[7], "b": WPOW[0], "b'": WPOW[11]},
         "(ii-4) C4 45-degree map": {"a": C4POW[1], "a'": C4POW[3], "b": ID, "b'": C4POW[2]}}
for k_, (kk, pp_) in enumerate(NORMTH[:3]):
    gsets[f"(ii-n) k={kk} on a only"] = {"a": pp_, "a'": ID, "b": ID, "b'": ID}
for i in range(6):
    gsets[f"(ii-g) random {i}"] = {s: random_weyl() for s in ("a", "a'", "b", "b'")}
for name, gs in gsets.items():
    eq = bell(UNIF, gs, pos, "natural")
    dy = bell(LBAR, gs, pos, "natural")
    out_ii[name] = {"S_eq": round(eq["S"], 6), "S_day": round(dy["S"], 6), "dS": round(dy["S"] - eq["S"], 6),
                    "max_sig_day": round(max(abs(dy[k]) for k in ("sigB_at_b", "sigB_at_b'", "sigA_at_a", "sigA_at_a'")), 6),
                    "max_sig_eq": round(max(abs(eq[k]) for k in ("sigB_at_b", "sigB_at_b'", "sigA_at_a", "sigA_at_a'")), 6)}
    say(f"4b_M2_{name}", out_ii[name])

# ------------------------------------------------------------------ Sorkin
hdr("5. Sorkin: three paths with flight times l + d_s")
Rl = [rate_l[l if l else 30] for l in range(30)]          # raw single-wing reading-rate factor at flight l (mod 30)


def sorkin(gate, d, phases=(0, 0, 0)):
    """kappa per l for the three gate readings; amplitudes e^{i phi}/sqrt3 (floats for S2, exact for S1/S3 at phase 0)."""
    psi = [complex(math.cos(p), math.sin(p)) / math.sqrt(3) for p in phases]
    subsets = [(0,), (1,), (2,), (0, 1), (1, 2), (0, 2), (0, 1, 2)]
    out = []
    for l in range(30):
        P = {}
        for Sb in subsets:
            g = [float(Rl[(l + d[s]) % 30]) for s in Sb]
            if gate == "S1":
                P[Sb] = float(Rl[l]) * abs(sum(psi[s] for s in Sb)) ** 2
            elif gate == "S2":
                P[Sb] = abs(sum(math.sqrt(g[j]) * psi[s] for j, s in enumerate(Sb))) ** 2
            else:
                P[Sb] = np.mean(g) * abs(sum(psi[s] for s in Sb)) ** 2
        out.append(P)
    return out


def kappa(Ps):
    def I3(P):
        return P[(0, 1, 2)] - P[(0, 1)] - P[(1, 2)] - P[(0, 2)] + P[(0,)] + P[(1,)] + P[(2,)]

    def I2(P, a, b):
        return P[(min(a, b), max(a, b))] - P[(a,)] - P[(b,)]
    i3 = I3(Ps)
    dlt = abs(I2(Ps, 0, 1)) + abs(I2(Ps, 1, 2)) + abs(I2(Ps, 0, 2))
    return i3 / dlt


for d in ((0, 1, 2), (0, 7, 13), (0, 3, 5)):
    for gate in ("S1", "S2", "S3"):
        per = sorkin(gate, d, (0, 0.7, 1.9))
        ks = [kappa(P) for P in per]
        pooled = {Sb: np.mean([P[Sb] for P in per]) for Sb in per[0]}
        say(f"5_Sorkin_{gate}_offsets{d}: kappa per l (min, max), kappa of the day-pooled counts",
            [float(min(ks)), float(max(ks)), float(kappa(pooled))])

say("runtime_s", round(time.time() - T0, 1))
(HERE / "results.json").write_text(json.dumps(OUT, default=str))
print("done", flush=True)
