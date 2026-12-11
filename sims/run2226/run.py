"""run2226: the settings-freedom check. Are the observer's settings independent of the pair's hidden ripples?

The machine (re-coded from run 2149, not imported): 240 roots of E8, the tick W; a chronon is (root, pixel) on an
L x L torus; one tick = hop by g = <W a, theta> along link t mod 4 (layout (ii) of run 2139), a -> W a; then any
EXACTLY two chronons on one pixel whose current bits are opposite and +-1 are both reflected in theta
('passing the bit', run 2145's rule: a PUT-IN).  Frame of tick 0: a0 = W^(-t) a.  sigma = <a0, u2>, f = <a0, b>.
Hidden ripples (CRY-1829): g_t = f/30 + (sigma/2)(-1)^t + p3(t mod 3) + p5(t mod 5); here 30 p3(k) = 3 sum_{t=k mod 3} g - f
and 30 p5(k) = 5 sum_{t=k mod 5} g - f, integers.

Ensemble = one visible start (classes, pixels) and EVERY hidden root of every chronon (equal weight: the assumption
that run 2225 tests).  The joint law at t = 0 is an exact product.  Influence sets: which starting chronons can have
acted on a chronon (a contact = two or more on one pixel on one tick; a non-firing contact counts, since the
outcome 'did not fire' depends on both, and a third chronon blocks a firing).

Legs:
 (A) the shared tick alone: exact I(current root X; current root Y) and I(present bit X; present bit Y), t uniform.
 (C) thresholds: Hall's overlap bound (by hand, checked here on random models) and the least mutual information for
     a local deterministic model with CHSH S (rate-distortion, Blahut-Arimoto over the 16 strategies).
 (B) closed tori: I(settings; pair's hidden part) with time, Hall's M, the best local rule's CHSH, a shuffle null.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from collections import Counter

import numpy as np

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from physics import e8, tick  # noqa: E402

T0 = time.time()
RES: dict = {}


def say(name, obj):
    print(f"[{time.time() - T0:7.1f}s] {name}: {json.dumps(obj, default=str)}", flush=True)


# ------------------------------------------------------------------------------------------- tables (as run 2149)
R = np.array(e8.ROOTS, dtype=np.int64)
C = np.array(e8.CARTAN, dtype=np.int64)
N = 240
IDX = e8.INDEX
W = tick.tick_matrix()
WPERM = np.array([IDX[tuple(int(v) for v in W @ R[i])] for i in range(N)])
WPOW = np.zeros((30, N), dtype=np.int64)
WPOW[0] = np.arange(N)
for t in range(1, 30):
    WPOW[t] = WPERM[WPOW[t - 1]]
assert (WPERM[WPOW[29]] == np.arange(N)).all()
PROD = R @ C @ R.T
TH = IDX[tuple(e8.THETA)]
STH = np.array([IDX[tuple(int(v) for v in R[a] - PROD[a, TH] * R[TH])] for a in range(N)])
BIT = PROD[:, TH]
IU2 = IDX[(1, 2, 2, 3, 2, 2, 1, 1)]
SIG = PROD[:, IU2]
FSUM = R @ C @ np.array(tick.day_vector(), dtype=np.int64)
HOPG = BIT[WPERM]
LAYOUT_II = np.array([[1, 0], [-1, 0], [0, 1], [0, -1]], dtype=np.int64)
G = np.array([BIT[WPOW[t]] for t in range(30)]).T           # G[a, t] = g_t(a), a named in the frame of tick 0
assert Counter(SIG.tolist()) == {0: 126, 1: 56, -1: 56, 2: 1, -2: 1}
# the parts: check the decomposition is exact (remainder 0) for all 240 roots
P3 = np.array([[3 * G[a, k::3].sum() - FSUM[a] for k in range(3)] for a in range(N)])   # 30 p3(k)
P5 = np.array([[5 * G[a, k::5].sum() - FSUM[a] for k in range(5)] for a in range(N)])   # 30 p5(k)
for a in range(N):
    for t in range(30):
        assert 30 * G[a, t] == FSUM[a] + 15 * SIG[a] * (-1) ** t + P3[a, t % 3] + P5[a, t % 5]
HIDKEYS = sorted({tuple(P3[a]) + tuple(P5[a]) for a in range(N)})
HID = np.array([HIDKEYS.index(tuple(P3[a]) + tuple(P5[a])) for a in range(N)])        # id of (p3, p5)
CLS = sorted({(int(SIG[a]), int(FSUM[a])) for a in range(N)})
CID = np.array([CLS.index((int(SIG[a]), int(FSUM[a]))) for a in range(N)])
FIB = {c: [a for a in range(N) if (int(SIG[a]), int(FSUM[a])) == c] for c in CLS}
# within a fibre, (p3, p5) tells the roots apart:
assert all(len({HID[a] for a in FIB[c]}) == len(FIB[c]) for c in CLS)
say("tables", dict(classes=len(CLS), distinct_hidden_ripples=len(HIDKEYS), decomposition_exact=True,
                   ripples_tell_roots_apart_within_each_fibre=True))


def H(keys):
    _, c = np.unique(keys, return_counts=True)
    p = c / c.sum()
    return float(-(p * np.log2(p)).sum())


def compact(*cols):
    """One compact int64 id per row of several integer columns."""
    key = np.zeros(len(cols[0]), dtype=np.int64)
    for c in cols:
        _, inv = np.unique(c, return_inverse=True)
        n = int(inv.max()) + 1
        key = key * n + inv
        _, key = np.unique(key, return_inverse=True)
    return key.astype(np.int64)


def MI(x, y):
    return H(x) + H(y) - H(compact(x, y))


# ============================================================================== (A) the shared tick alone
def shared_tick():
    """Roots uniform on fibres, no contact.  Current root at tick t is W^t a0.  t uniform over T ticks.
    Counts N[x, y] = sum_t n_t(x) n_t(y) are integers; MI computed from them."""
    rows = {}
    vals_root, vals_bit, vals_root_day, vals_hid = Counter(), Counter(), Counter(), Counter()
    for X in CLS:
        for Y in CLS:
            fx, fy = np.array(FIB[X]), np.array(FIB[Y])
            out = {}
            for name, ticks in (("t uniform over 60", range(60)), ("whole days only", range(0, 60, 30))):
                Jr, Jb, Jh = Counter(), Counter(), Counter()
                for t in ticks:
                    hx = Counter((P3[fx, t % 3] + P5[fx, t % 5]).tolist())       # present hidden value p3 + p5 (x 30)
                    hy = Counter((P3[fy, t % 3] + P5[fy, t % 5]).tolist())
                    for x, nx in hx.items():
                        for y, ny in hy.items():
                            Jh[(x, y)] += nx * ny
                    cx, cy = Counter(WPOW[t % 30][fx].tolist()), Counter(WPOW[t % 30][fy].tolist())
                    bx, by = Counter(BIT[WPOW[t % 30][fx]].tolist()), Counter(BIT[WPOW[t % 30][fy]].tolist())
                    for x, nx in cx.items():
                        for y, ny in cy.items():
                            Jr[(x, y)] += nx * ny
                    for x, nx in bx.items():
                        for y, ny in by.items():
                            Jb[(x, y)] += nx * ny

                def mi(J):
                    tot = sum(J.values())
                    px, py = Counter(), Counter()
                    for (x, y), n in J.items():
                        px[x] += n
                        py[y] += n
                    return sum(n / tot * math.log2(n * tot / (px[x] * py[y])) for (x, y), n in J.items())
                out[name] = (round(mi(Jr), 12), round(mi(Jb), 12), round(mi(Jh), 12))
            rows[(X, Y)] = out
            vals_root[out["t uniform over 60"][0]] += 1
            vals_bit[out["t uniform over 60"][1]] += 1
            vals_root_day[out["whole days only"]] += 1
            vals_hid[out["t uniform over 60"][2]] += 1
    # which class pairs carry 1 bit through the raw roots
    one_bit = [(X, Y) for (X, Y), o in rows.items() if abs(o["t uniform over 60"][0] - 1) < 1e-9]
    both_sigma = [(X, Y) for X in CLS for Y in CLS if X[0] != 0 and Y[0] != 0]
    res = dict(class_pairs=len(rows),
               I_raw_current_roots_t_uniform=dict(sorted(Counter({k: v for k, v in vals_root.items()}).items())),
               I_raw_current_roots_is_1_bit_exactly_when_both_sigma_nonzero=sorted(one_bit) == sorted(both_sigma),
               I_present_bits_t_uniform_values=dict(sorted(vals_bit.items())),
               I_whole_days_only_root_and_bit=dict(Counter(str(k) for k in vals_root_day.elements())),
               largest_I_present_bits=max(vals_bit),
               I_present_hidden_ripples_p3_plus_p5_t_uniform_values=dict(sorted(vals_hid.items())),
               I_present_bits_nonzero_exactly_when_both_sigma_nonzero=sorted(
                   (X, Y) for (X, Y), o in rows.items() if o["t uniform over 60"][1] > 1e-12) == sorted(both_sigma), with_t_known="0 exactly: for fixed t the law is the product of two "
               "laws (no contact); a function of a product is a product")
    worst_bit = sorted(((o["t uniform over 60"][1], X, Y) for (X, Y), o in rows.items()), reverse=True)[:6]
    res["largest_present_bit_pairs"] = [(round(v, 6), X, Y) for v, X, Y in worst_bit]
    return res


RES["A_shared_tick"] = shared_tick()
say("A shared tick", RES["A_shared_tick"])

# ============================================================================== (C) thresholds
STRATS = np.array([[A0, A1, B0, B1] for A0 in (1, -1) for A1 in (1, -1) for B0 in (1, -1) for B1 in (1, -1)])
AB = [(0, 0), (0, 1), (1, 0), (1, 1)]
SIGNS = [np.array([1, 1, 1, -1]), np.array([1, 1, -1, 1]), np.array([1, -1, 1, 1]), np.array([-1, 1, 1, 1])]
PROD_AB = np.array([[s[a] * s[2 + b] for (a, b) in AB] for s in STRATS])      # (16, 4): A_a B_b


def blahut(beta, signs, q0, iters=2000):
    """Blahut-Arimoto: min I(ab; lambda) - beta * E[c], p(ab) = 1/4, c(ab, l) = s_ab A_a B_b (so S = 4 E[c]).
    Convex in the channel p(l | ab); the symmetric start is a saddle, so random starts are used as well."""
    c = PROD_AB * signs[None, :]               # (16, 4)
    q = q0.copy()
    for _ in range(iters):
        w = q[:, None] * np.exp(beta * c)
        pl = w / w.sum(0, keepdims=True)
        q = pl.mean(1)
    S = 4 * (pl * c).sum(0).mean()
    ratio = np.divide(pl, q[:, None], out=np.ones_like(pl), where=pl > 0)
    Iab = float((0.25 * pl * np.log2(ratio)).sum())
    return Iab, float(S)


_rng_ba = np.random.default_rng(7)
_pts = [(0.0, 2.0)]
for beta in np.concatenate([np.linspace(0.05, 3, 60), np.linspace(3.2, 14, 28)]):
    starts = [np.full(16, 1 / 16)] + [_rng_ba.dirichlet(np.full(16, 0.5)) for _ in range(12)]
    _pts += [blahut(beta, SIGNS[0], q0) for q0 in starts]
_pts.sort()
# upper concave envelope of (I, S): S_max(I) is concave (time-sharing)
hull = []
for p in _pts:
    while len(hull) >= 2 and (hull[-1][0] - hull[-2][0]) * (p[1] - hull[-2][1]) - (hull[-1][1] - hull[-2][1]) * (p[0] - hull[-2][0]) >= 0:
        hull.pop()
    hull.append(p)
hull = [h for i, h in enumerate(hull) if i == 0 or h[1] > hull[i - 1][1] + 1e-12]
curve_I = np.array([h[0] for h in hull])
curve_S = np.array([h[1] for h in hull])


def S_max_given_I(I):
    """Largest CHSH a local deterministic model reaches with I(ab; lambda) <= I (uniform settings)."""
    return float(np.interp(max(I, 0.0), curve_I, curve_S))


def I_needed(S):
    return float(np.interp(S, curve_S, curve_I))


# Hall's overlap bound by hand: p(l|ab) = m(l) + r_ab(l), m = min_ab p(l|ab), O = sum m:
#   S = sum_l m(l) [CHSH of l's strategy <= 2] + sum_ab s_ab sum_l r_ab(l) A B <= 2 O + 4 (1 - O) = 2 + 2 (1 - O).
# Check on random measurement-dependent models (random p(l|ab) over the 16 strategies; the best rule per l):
rng = np.random.default_rng(2226)
viol = 0
tight = 0.0
for _ in range(20000):
    P = rng.dirichlet(np.full(16, rng.uniform(0.05, 3)), size=4)            # p(lambda | ab), rows ab
    S_b = float(((PROD_AB * SIGNS[0][None, :]) @ P).max(0).sum())
    O = float(P.min(0).sum())
    if S_b > 2 + 2 * (1 - O) + 1e-12:
        viol += 1
    tight = max(tight, S_b - 2 * (1 - O))
RES["C_thresholds"] = dict(
    hall_overlap_bound="|S| <= 2 + 2 M_overlap, M_overlap = 1 - sum_l min_ab p(l|ab) (by hand; tight)",
    overlap_bound_violations_in_20000_random_models=viol, largest_S_minus_2Moverlap=round(tight, 6),
    M_overlap_needed_for_2sqrt2=round(math.sqrt(2) - 1, 6),
    least_I_bits_for_S_2sqrt2=round(I_needed(2 * math.sqrt(2)), 5),
    least_I_bits_for_S_2_5=round(I_needed(2.5), 5), least_I_bits_for_S_3=round(I_needed(3.0), 5),
    least_I_bits_for_S_3_9=round(I_needed(3.9), 4),
    hand_value_8_best_strategies=0.0463,
    curve_points=[(round(a, 5), round(b, 4)) for a, b in hull[::max(1, len(hull) // 25)]],
    S_max_at_I=[(round(i, 4), round(S_max_given_I(i), 4)) for i in (0.001, 0.005, 0.01, 0.02, 0.0463, 0.1, 0.5, 1.0)])
say("C thresholds", RES["C_thresholds"])


# ============================================================================== (B) closed tori
def best_local_chsh(ab, lam):
    """Best local deterministic rule given the measured joint law of (a, b) and lambda: outcomes A(a, l), B(b, l)
    chosen per lambda; returns max over the four placements of the minus sign.  Also I(ab; l), M_overlap, M_TV."""
    nl = int(lam.max()) + 1
    cnt = np.bincount(ab * nl + lam, minlength=4 * nl).reshape(4, nl).astype(np.float64)
    nab = cnt.sum(1)
    if (nab == 0).any():
        return None
    P = cnt / nab[:, None]                                       # p(l | ab), columns l
    Sb = max(float((PROD_AB * s[None, :] @ P).max(0).sum()) for s in SIGNS)
    Mo = 1 - float(P.min(0).sum())
    Mtv = max(0.5 * float(np.abs(P[i] - P[j]).sum()) for i in range(4) for j in range(i + 1, 4))
    return dict(S_best=round(Sb, 5), M_overlap=round(Mo, 5), M_TV=round(Mtv, 5), I_ab_lambda=round(MI(ab, lam), 6),
                p_ab=[round(float(x) / len(ab), 4) for x in nab])


def run_system(name, classes, pix0, roles, L, ticks, n_rand=6, seed=0):
    n = len(classes)
    mems = [np.array(FIB[c]) for c in classes]
    E = int(np.prod([len(m) for m in mems]))
    grids = np.meshgrid(*mems, indexing="ij")
    root = np.stack([g.ravel() for g in grids], 1).astype(np.int64)            # (E, n), current roots
    px = np.tile(np.array(pix0, dtype=np.int64)[None], (E, 1, 1))
    infl = np.tile((1 << np.arange(n)).astype(np.int64)[None], (E, 1))
    iA, iB = roles["A"], roles["B"]
    iP = roles["pair"]
    pairmask = sum(1 << i for i in iP)
    rngs = np.random.default_rng(seed)
    tabs = [(rngs.integers(0, 2, (N, L * L)), rngs.integers(0, 2, (N, L * L))) for _ in range(n_rand)]
    perm = rngs.permutation(E)
    srctab = [rngs.integers(0, 2, (N, L * L)) for _ in range(n)]
    early = set(range(0, 121)) | set(range(0, ticks + 1, 30))
    detail = {0, 1, 2, 4, 8, 15, 30, 45, 60, 90, 120} | set(range(0, ticks + 1, 90))
    rows = []
    first_contact = None
    nfire = np.zeros(E, dtype=np.int64)
    for t in range(ticks + 1):
        if t > 0:
            px = (px + HOPG[root][:, :, None] * LAYOUT_II[(t - 1) % 4][None, None, :]) % L
            root = WPERM[root]
            pid = px[:, :, 0] * L + px[:, :, 1]
            eq = pid[:, :, None] == pid[:, None, :]                              # (E, n, n), diagonal true
            occ = eq.sum(2)
            # influence: one pass with the old sets (co-located groups are cliques)
            new = infl.copy()
            for i in range(n):
                for j in range(n):
                    if i != j:
                        new[:, i] |= np.where(eq[:, i, j], infl[:, j], 0)
            infl = new
            for i in range(n):
                for j in range(i + 1, n):
                    m = eq[:, i, j] & (occ[:, i] == 2)
                    if not m.any():
                        continue
                    ri, rj = root[:, i], root[:, j]
                    f = m & (BIT[ri] + BIT[rj] == 0) & (np.abs(BIT[ri]) == 1)
                    if f.any():
                        root[f, i], root[f, j] = STH[ri[f]], STH[rj[f]]
                        nfire += f
            del eq, occ, pid
        if t not in early:
            continue
        r0 = WPOW[(-t) % 30][root]                                                 # frame of tick 0
        pidn = px[:, :, 0] * L + px[:, :, 1]
        setmask = (1 << iA) | (1 << iB)
        touched = ((infl[:, iA] | infl[:, iB]) & (infl[:, iP[0]] | infl[:, iP[1]])) != 0
        share = float(touched.mean())
        if share > 0 and first_contact is None:
            first_contact = t
        O_AB = compact(r0[:, iA], pidn[:, iA], r0[:, iB], pidn[:, iB])
        lam_hid = compact(HID[r0[:, iP[0]]], HID[r0[:, iP[1]]])
        lam_root = compact(r0[:, iP[0]], r0[:, iP[1]])
        lam_full = compact(r0[:, iP[0]], r0[:, iP[1]], pidn[:, iP[0]], pidn[:, iP[1]])
        # the present values of the hidden ripples, 30 (p3 + p5)(t): what decides the next meeting (CRY-1829); few cells
        lam_now = compact(P3[r0[:, iP[0]], t % 3] + P5[r0[:, iP[0]], t % 5], P3[r0[:, iP[1]], t % 3] + P5[r0[:, iP[1]], t % 5])
        row = dict(t=t, influence_share=round(share, 6),
                   I_OAB_hid=round(MI(O_AB, lam_hid), 6), I_OAB_root=round(MI(O_AB, lam_root), 6),
                   I_OAB_full=round(MI(O_AB, lam_full), 6), I_OAB_now=round(MI(O_AB, lam_now), 6),
                   cells_hid=int(lam_hid.max()) + 1, cells_now=int(lam_now.max()) + 1,
                   I_OA_hid=round(MI(compact(r0[:, iA], pidn[:, iA]), lam_hid), 6),
                   fired_share=round(float((nfire > 0).mean()), 4))
        if t in detail:
            setting_sets = {}
            for k, (ta, tb) in enumerate(tabs):
                a = ta[r0[:, iA], pidn[:, iA]]
                b = tb[r0[:, iB], pidn[:, iB]]
                setting_sets[f"random{k}"] = 2 * a + b
            setting_sets["present_bit_sign"] = 2 * (BIT[root[:, iA]] > 0) + (BIT[root[:, iB]] > 0)
            if "srcA" in roles:
                xa = np.zeros(E, dtype=np.int64)
                xb = np.zeros(E, dtype=np.int64)
                for i in roles["srcA"]:
                    xa ^= srctab[i][r0[:, i], pidn[:, i]]
                for i in roles["srcB"]:
                    xb ^= srctab[i][r0[:, i], pidn[:, i]]
                setting_sets["source_xor"] = 2 * xa + xb
            setting_sets["ripple_p3_now"] = 2 * (P3[r0[:, iA], t % 3] > 0) + (P3[r0[:, iB], t % 3] > 0)
            st = {}
            for sname, abv in setting_sets.items():
                abv = abv.astype(np.int64)
                o = {}
                for lname, lam in (("hid", lam_hid), ("full", lam_full), ("now", lam_now)):
                    r = best_local_chsh(abv, lam)
                    rn = best_local_chsh(abv, lam[perm])
                    o[lname] = r
                    o[lname + "_shuffle_null"] = rn
                st[sname] = o
            row["settings"] = st
            row["S_max_any_setting_rule_from_I_OAB_full"] = round(S_max_given_I(row["I_OAB_full"]), 4)
            row["S_max_any_setting_rule_from_I_OAB_hid"] = round(S_max_given_I(row["I_OAB_hid"]), 4)
        rows.append(row)
        if t in detail:
            brief = {k: v for k, v in row.items() if k != "settings"}
            rnd = [row["settings"][f"random{k}"] for k in range(n_rand)]

            def agg(key, lname):
                v = [x[lname][key] for x in rnd if x[lname]]
                return (round(min(v), 4), round(float(np.median(v)), 4), round(max(v), 4)) if v else None
            brief["random_settings_hid(min,med,max)"] = {k: agg(k, "hid") for k in ("I_ab_lambda", "M_overlap", "S_best")}
            brief["random_settings_hid_null"] = {k: agg(k, "hid_shuffle_null") for k in ("I_ab_lambda", "M_overlap", "S_best")}
            brief["random_settings_full(min,med,max)"] = {k: agg(k, "full") for k in ("I_ab_lambda", "M_overlap", "S_best")}
            brief["random_settings_full_null"] = {k: agg(k, "full_shuffle_null") for k in ("I_ab_lambda", "M_overlap", "S_best")}
            for nm in ("present_bit_sign", "source_xor"):
                if nm in row["settings"]:
                    brief[nm] = {k: (row["settings"][nm][k] or {}) for k in ("hid", "hid_shuffle_null", "full")}
            say(f"{name} t={t}", brief)
    # exactness check: before the first contact every I is 0 (to float rounding) and S_best = 2
    pre = [r for r in rows if first_contact is None or r["t"] < first_contact]
    pre_ok = all(abs(r["I_OAB_full"]) < 1e-9 and abs(r["I_OAB_hid"]) < 1e-9 and abs(r["I_OAB_now"]) < 1e-9 for r in pre)
    pre_S = [x[l]["S_best"] for r in pre if "settings" in r for x in r["settings"].values() for l in ("hid", "full") if x[l]]
    post_zero = [r["t"] for r in rows if first_contact is not None and r["t"] >= first_contact and abs(r["I_OAB_full"]) < 1e-9]
    return dict(name=name, classes=classes, pixels=pix0, roles=roles, torus=L, members=E, ticks=ticks,
                hidden_bits_settings=round(math.log2(np.prod([len(FIB[classes[i]]) for i in (iA, iB)])), 3),
                hidden_bits_pair=round(math.log2(np.prod([len(FIB[classes[i]]) for i in iP])), 3),
                first_tick_with_contact_in_any_member=first_contact,
                all_I_zero_before_first_contact=pre_ok, S_best_before_contact=(min(pre_S), max(pre_S)) if pre_S else None,
                ticks_after_contact_with_I_still_zero=post_zero[:20], rows=rows)


SYSTEMS = [
    dict(name="S1: pair + two setting chronons, torus 6",
         classes=[(0, 2), (0, -2), (1, 1), (-1, -1)], pix0=[[0, 0], [0, 0], [2, 3], [4, 1]],
         roles=dict(pair=[0, 1], A=2, B=3), L=6, ticks=1200),
    dict(name="S2: pair + two setting chronons + two environment, torus 6",
         classes=[(0, 2), (0, -2), (1, 5), (-1, -5), (0, 6), (0, -6)],
         pix0=[[0, 0], [0, 0], [2, 3], [4, 1], [1, 5], [5, 4]], roles=dict(pair=[0, 1], A=2, B=3, srcA=[2, 4], srcB=[3, 5]), L=6, ticks=1200),
    dict(name="S3: as S1 on torus 12 (later contact)",
         classes=[(0, 2), (0, -2), (1, 1), (-1, -1)], pix0=[[0, 0], [0, 0], [5, 7], [8, 3]],
         roles=dict(pair=[0, 1], A=2, B=3), L=12, ticks=1200),
    dict(name="S4: pair + two setting chronons + six environment, torus 6",
         classes=[(0, 4), (0, -4), (1, 5), (-1, -5), (1, 5), (-1, -5), (1, -5), (-1, 5), (2, 0), (-2, 0)],
         pix0=[[0, 0], [0, 0], [2, 3], [4, 1], [1, 5], [5, 4], [3, 2], [2, 0], [4, 4], [0, 3]],
         roles=dict(pair=[0, 1], A=2, B=3, srcA=[2, 4, 5, 8], srcB=[3, 6, 7, 9]), L=6, ticks=1200),
]
only = sys.argv[1:] and [int(x) for x in sys.argv[1:]]
RES["B_systems"] = []
for k, s in enumerate(SYSTEMS):
    if only and k not in only:
        continue
    o = run_system(s["name"], s["classes"], s["pix0"], s["roles"], s["L"], int(os.environ.get("TICKS", s["ticks"])), seed=2226 + k)
    say(s["name"] + " summary", {kk: v for kk, v in o.items() if kk != "rows"})
    RES["B_systems"].append(o)
    json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
say("done", dict(seconds=round(time.time() - T0, 1)))
json.dump(RES, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
