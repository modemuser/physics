"""run2229: do readings in a crowded plate mix back to equal weight over the hidden parts?

Born's Z0 holds exactly when the weight over a meeting's hidden pairs is equal (run 2225, CRY-2045). Run 2228
(CRY-2049): the one start gives equal weight at tick 0 and for one chronon at every tick, but later meetings in free
motion select the hidden parts. Not modelled there: the firings and the plate of many pixels. This run does both.

Machine A (run 2227/2228's): a chronon carries four current roots r_i (rendering i, started at C4^i alpha) and four
link counts c in Z^4 (or Z^4 mod L on a torus). At tick t: meetings = equal c; a firing acts on a pixel holding
exactly two (run 2145's 'passing the bit', a put-in); then c_i += <r_i, theta>, r_i <- W r_i.
  arm "none": no firing (reproduces run 2228);
  arm "L"   : each link its own stack: on link i, opposite bits +-1 of the two rendering-i roots -> both s_theta;
  arm "O"   : one root a chronon: test on rendering 0, reflect r_0, renderings follow as W^t C4^i W^-t r_0.
Machine B (the hop plate, CRY-1812 / run 2225, unchanged): one root a chronon on a 2-torus, hop on link 1 + t mod 4
(layout (ii)), tick, firing.

Readings: at each meeting of exactly two, the class pair (X, Y) of the current roots (rendering 0) and the hidden pair
(x, y), against equal weight (uniform on X x Y): pooled chi-square / degrees of freedom (expectation exactly 1 for
independent uniform draws), event-weighted TV minus its sampling floor, fires against P_eq(X, Y) (CRY-1829).
Floats only in statistics; the machine is exact integers.
Usage: .venv/bin/python sims/run2229/run.py > sims/run2229/out.txt
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
sys.dont_write_bytecode = True
from physics import e8, tick  # noqa: E402

T0 = time.time()
OUT = {}


def say(key, val):
    OUT[key] = val
    print(f"{key}: {json.dumps(val, default=str)}", flush=True)


def hdr(s):
    print(f"\n=== {s}   [{time.time() - T0:.1f}s]", flush=True)


# ------------------------------------------------------------------ tables (as runs 2225 and 2228)
R = np.array(e8.ROOTS, dtype=np.int64)
C = np.array(e8.CARTAN, dtype=np.int64)
N = 240
IDX = e8.INDEX
W = tick.tick_matrix()
WPERM = np.array([IDX[tuple(int(v) for v in W @ R[i])] for i in range(N)])
WINV = np.argsort(WPERM)
WPOW = np.zeros((30, N), dtype=np.int64)
WPOW[0] = np.arange(N)
for t in range(1, 30):
    WPOW[t] = WPERM[WPOW[t - 1]]
PROD = R @ C @ R.T
TH = IDX[tuple(e8.THETA)]
BIT = PROD[:, TH]                                            # <r, theta>
STH = np.array([IDX[tuple(int(v) for v in R[a] - PROD[a, TH] * R[TH])] for a in range(N)])
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
SIG = R @ C @ U2
DAYV = np.array(tick.day_vector(), dtype=np.int64)
FSUM = R @ C @ DAYV
CLS = sorted({(int(SIG[a]), int(FSUM[a])) for a in range(N)})
NC = len(CLS)
CID = np.array([CLS.index((int(SIG[a]), int(FSUM[a]))) for a in range(N)])
FIB = [np.nonzero(CID == X)[0] for X in range(NC)]
NX = np.array([len(f) for f in FIB])
NPLUS = np.array([int((BIT[FIB[X]] == 1).sum()) for X in range(NC)])
NMIN = np.array([int((BIT[FIB[X]] == -1).sum()) for X in range(NC)])
PEQ = (np.outer(NPLUS, NMIN) + np.outer(NMIN, NPLUS)) / np.outer(NX, NX)   # snapshot law on current classes
C4 = np.array(tick.turn_of_four(), dtype=np.int64)
C4P = np.array([IDX[tuple(int(v) for v in C4 @ R[i])] for i in range(N)])
C4POW = [np.arange(N)]
for i in range(3):
    C4POW.append(C4P[C4POW[-1]])
# arm O: rendering i of a chronon whose rendering 0 is r at tick t is W^t C4^i W^-t r
CONJ = np.zeros((30, 4, N), dtype=np.int64)
for t in range(30):
    winv_t = np.argsort(WPOW[t])
    for i in range(4):
        CONJ[t, i] = WPOW[t][C4POW[i][winv_t]]
assert all((CONJ[t % 30, i][WPOW[t % 30]] == WPOW[t % 30][C4POW[i]]).all() for t in range(30) for i in range(4))

# the (0, 0) fibre: A2 (6 roots) and A4 (20 roots), components of the Gram graph
X00 = CLS.index((0, 0))
F00 = FIB[X00]
COMP = np.zeros(N, dtype=np.int64)          # 0 = not in (0,0); 1 = A2; 2 = A4
adj = PROD[np.ix_(F00, F00)] != 0
seen, comps = set(), []
for s0 in range(len(F00)):
    if s0 in seen:
        continue
    st, cc = [s0], []
    seen.add(s0)
    while st:
        u = st.pop()
        cc.append(u)
        for v in np.nonzero(adj[u])[0]:
            if int(v) not in seen:
                seen.add(int(v))
                st.append(int(v))
    comps.append(F00[cc])
for cc in comps:
    COMP[cc] = 1 if len(cc) == 6 else 2
say("0_(0,0)_components_sizes", sorted(len(c) for c in comps))
say("0_theta_class_(sigma,f)", CLS[CID[TH]])
fire_moves = Counter()
for a in range(N):
    if abs(BIT[a]) == 1:
        fire_moves[(CLS[CID[a]], int(BIT[a]), CLS[CID[STH[a]]])] += 1
say("0_firing_moves_class_(sigma,f)->(sigma-b,f-b)_for_all_firable_roots",
    all(c2 == (c1[0] - b, c1[1] - b) for (c1, b, c2) in fire_moves))
say("0_(0,0)_roots_that_can_fire_(A2,A4)", (int(((COMP == 1) & (np.abs(BIT) == 1)).sum()),
                                           int(((COMP == 2) & (np.abs(BIT) == 1)).sum())))
say("0_tick_keeps_A2_and_A4", bool((COMP[WPERM] == COMP).all()))

WINDOWS = [(0, 30), (30, 90), (90, 300), (300, 900), (900, 3000), (3000, 10000), (10000, 30000), (30000, 10 ** 9)]
KINDS = ["same_first", "same_repeat", "cross_first", "cross_repeat", "comoving"]
_tvnull_cache = {}
RNG_NULL = np.random.default_rng(2229)


def tv_null(n, m):
    """expected TV of n uniform draws on m cells from uniform (Monte Carlo, 24 draws, cached)."""
    key = (n, m)
    if key not in _tvnull_cache:
        d = RNG_NULL.multinomial(n, np.full(m, 1.0 / m), size=24)
        _tvnull_cache[key] = float(np.mean(np.abs(d / n - 1.0 / m).sum(1) / 2))
    return _tvnull_cache[key]


class Tally:
    """hidden-law statistics at exactly-two meetings, by window and kind."""

    def __init__(self):
        self.cells = np.zeros((len(WINDOWS), len(KINDS), N, N), dtype=np.int32)
        self.fo = np.zeros((len(WINDOWS), len(KINDS)))
        self.fe = np.zeros((len(WINDOWS), len(KINDS)))
        self.fv = np.zeros((len(WINDOWS), len(KINDS)))
        self.links = np.zeros((len(WINDOWS), 3))          # pooled four links: obs, eq, var
        self.rng = np.random.default_rng(7)

    def add(self, t, ra, rb, kind_idx):
        w = next(k for k, (lo, hi) in enumerate(WINDOWS) if lo <= t < hi)
        # orientation: lower class first; within one class a fixed coin (the null is symmetric)
        X, Y = CID[ra], CID[rb]
        swap = (X > Y) | ((X == Y) & (self.rng.random(len(ra)) < 0.5))
        x = np.where(swap, rb, ra)
        y = np.where(swap, ra, rb)
        f = ((BIT[ra] == -BIT[rb]) & (np.abs(BIT[ra]) == 1)).astype(float)
        p = PEQ[CID[ra], CID[rb]]
        for k in np.unique(kind_idx):
            sel = kind_idx == k
            np.add.at(self.cells[w, k], (x[sel], y[sel]), 1)
            self.fo[w, k] += f[sel].sum()
            self.fe[w, k] += p[sel].sum()
            self.fv[w, k] += (p[sel] * (1 - p[sel])).sum()

    def add_links(self, t, RA, RB):
        w = next(k for k, (lo, hi) in enumerate(WINDOWS) if lo <= t < hi)
        f = ((BIT[RA] == -BIT[RB]) & (np.abs(BIT[RA]) == 1)).astype(float)
        p = PEQ[CID[RA], CID[RB]]
        self.links[w] += (f.sum(), p.sum(), (p * (1 - p)).sum())

    @staticmethod
    def stats(cells, fo, fe, fv):
        n_ev = int(cells.sum())
        if n_ev == 0:
            return None
        chi2 = dof = 0.0
        tvw = tvn = 0.0
        pairs_seen = pairs_unif = 0
        for X in range(NC):
            for Y in range(X, NC):
                blk = cells[np.ix_(FIB[X], FIB[Y])].astype(float)
                n = blk.sum()
                if n == 0:
                    continue
                m = blk.size
                e = n / m
                chi2 += ((blk - e) ** 2).sum() / e
                dof += m - 1
                tv = np.abs(blk / n - 1.0 / m).sum() / 2
                tvw += tv * n
                tvn += tv_null(int(n), m) * n
                pairs_seen += 1
        dep = (fo - fe) / fe if fe > 0 else float("nan")
        z = (fo - fe) / math.sqrt(fv) if fv > 0 else float("nan")
        return {"events": n_ev, "class_pairs": pairs_seen, "chi2/dof": round(chi2 / dof, 3) if dof else None,
                "TV": round(tvw / n_ev, 4), "TV_floor": round(tvn / n_ev, 4), "TV_excess": round((tvw - tvn) / n_ev, 4),
                "fires": int(fo), "fires_eq": round(fe, 2), "departure": round(dep, 4), "z": round(z, 2)}

    def report(self, label, tmax):
        res = {}
        for w, (lo, hi) in enumerate(WINDOWS):
            if lo >= tmax:
                break
            row = {}
            for k, kn in enumerate(KINDS):
                s = self.stats(self.cells[w, k], self.fo[w, k], self.fe[w, k], self.fv[w, k])
                if s:
                    row[kn] = s
            o, e, v = self.links[w]
            if e > 0:
                row["four_links_pooled_fires"] = {"fires": int(o), "fires_eq": round(e, 2),
                                                  "departure": round((o - e) / e, 4), "z": round((o - e) / math.sqrt(v), 2)}
            res[f"[{lo},{min(hi, tmax)})"] = row
        # whole history, non-co-moving kinds and all kinds pooled
        allc = self.cells.sum(0)
        res["all_ticks"] = {kn: self.stats(allc[k], self.fo[:, k].sum(), self.fe[:, k].sum(), self.fv[:, k].sum())
                            for k, kn in enumerate(KINDS) if allc[k].sum()}
        res["all_ticks"]["every_meeting"] = self.stats(allc.sum(0), self.fo.sum(), self.fe.sum(), self.fv.sum())
        say(label, res)
        return res


def exactly_two(pid):
    """indices (ia, ib) of chronons that are exactly two on their pixel."""
    o = np.argsort(pid, kind="stable")
    sp = pid[o]
    same = sp[1:] == sp[:-1]
    first = same.copy()
    first[1:] &= ~same[:-1]
    first[:-1] &= ~same[1:]
    i = np.nonzero(first)[0]
    return o[i], o[i + 1]


def marginal_stats(roots):
    """single-chronon law per fibre against uniform on the fibre: chi2/dof and count-weighted TV."""
    cnt = np.bincount(roots.ravel(), minlength=N).astype(float)
    chi2 = dof = tv = 0.0
    tot = cnt.sum()
    for X in range(NC):
        c = cnt[FIB[X]]
        n = c.sum()
        if n == 0 or len(c) == 1:
            continue
        e = n / len(c)
        chi2 += ((c - e) ** 2).sum() / e
        dof += len(c) - 1
        tv += np.abs(c / n - 1 / len(c)).sum() / 2 * n
    return round(chi2 / dof, 3), round(tv / tot, 4)


def comp_stats(r0):
    """(0,0) occupants: number in A2, in A4; share of A2 (equal weight: 6/26 = 0.2308)."""
    a2, a4 = int((COMP[r0] == 1).sum()), int((COMP[r0] == 2).sum())
    return a2, a4, round(a2 / (a2 + a4), 4) if a2 + a4 else None


# ================================================================== machine A
def run_A(label, arm, ticks, L=None, sites=None, phases=None, record_pairs=True, check_2228=False, alpha0=None):
    """the one start at each site (K pixels); positions in Z^4 (L None) or Z^4 mod L."""
    sites = np.zeros((1, 4), dtype=np.int64) if sites is None else np.asarray(sites, dtype=np.int64)
    K = len(sites)
    n = N * K
    origin = np.repeat(np.arange(K), N)
    alpha = np.tile(np.arange(N), K) if alpha0 is None else np.asarray(alpha0)   # alpha0: control start (run_c.py)
    roots = np.stack([C4POW[i][alpha] for i in range(4)], axis=1)       # (n, 4) renderings at tick 0
    if phases is not None:                                              # each pixel at its own phase of the day
        ph = np.repeat(np.asarray(phases), N)
        roots = np.stack([WPOW[ph % 30, roots[:, i]] for i in range(4)], 1)
    pos = sites[origin].copy()
    if L:
        pos %= L
    tally = Tally()
    met = np.zeros(n * n // 8 + 1, dtype=np.uint8)     # bitset of pairs met (exactly two) so far
    visited = np.zeros(n, dtype=np.int64)          # bitmask of (0,0) parts visited by rendering 0: 1 = A2, 2 = A4
    traj = []
    nfire = 0
    if check_2228:
        vday0 = np.stack([FSUM[roots[:, i]] for i in range(4)], 1)
        later_noncomoving = 0
        two_later = 0
    for t in range(ticks):
        if L:
            pid = ((pos[:, 0] * L + pos[:, 1]) * L + pos[:, 2]) * L + pos[:, 3]
        else:
            q = pos + 4096
            pid = ((q[:, 0] * 8192 + q[:, 1]) * 8192 + q[:, 2]) * 8192 + q[:, 3]
        ia, ib = exactly_two(pid)
        if check_2228 and 0 < t < 90:
            _, inv, cnts = np.unique(pid, return_inverse=True, return_counts=True)
            for g in np.nonzero(cnts >= 2)[0]:
                mem = np.nonzero(inv == g)[0]
                for u in range(len(mem)):
                    for v in range(u + 1, len(mem)):
                        if not (vday0[mem[u]] == vday0[mem[v]]).all():
                            later_noncomoving += 1
            if len(ia):
                comv = (vday0[ia] == vday0[ib]).all(1)
                two_later += int((~comv).sum()) + (int(comv.sum()) if t <= 30 else 0)
        if len(ia) and t > 0:
            ra, rb = roots[ia, 0], roots[ib, 0]
            com = (FSUM[roots[ia]] == FSUM[roots[ib]]).all(1)
            same = origin[ia] == origin[ib]
            if record_pairs:
                keys = np.minimum(ia, ib) * n + np.maximum(ia, ib)
                rep = ((met[keys >> 3] >> (keys & 7)) & 1).astype(bool)
                np.bitwise_or.at(met, keys >> 3, (1 << (keys & 7)).astype(np.uint8))
            else:
                rep = np.zeros(len(ia), dtype=bool)
            kind = np.where(com, 4, np.where(same, 0, 2) + rep.astype(np.int64))
            tally.add(t, ra, rb, kind)
            tally.add_links(t, roots[ia].ravel(), roots[ib].ravel())
            # the firing
            if arm == "L":
                RA, RB = roots[ia], roots[ib]
                f = (BIT[RA] == -BIT[RB]) & (np.abs(BIT[RA]) == 1)
                RA = np.where(f, STH[RA], RA)
                RB = np.where(f, STH[RB], RB)
                roots[ia], roots[ib] = RA, RB
                nfire += int(f.sum())
            elif arm == "O":
                f = (BIT[ra] == -BIT[rb]) & (np.abs(BIT[ra]) == 1)
                for idx, r in ((ia[f], ra[f]), (ib[f], rb[f])):
                    r1 = STH[r]
                    roots[idx] = np.stack([CONJ[t % 30, i][r1] for i in range(4)], 1)
                nfire += int(f.sum())
        visited |= np.where(COMP[roots[:, 0]] == 1, 1, np.where(COMP[roots[:, 0]] == 2, 2, 0))
        if t in (0, 29, 89, 299, 899, 2999, 9999, 29999) or t == ticks - 1:
            m0 = marginal_stats(roots[:, 0])
            m4 = marginal_stats(roots)
            traj.append({"t": t, "fires_so_far": nfire, "marginal_link0_(chi2/dof,TV)": m0,
                         "marginal_4links_(chi2/dof,TV)": m4, "(0,0)_link0_(A2,A4,shareA2)": comp_stats(roots[:, 0]),
                         "(0,0)_4links_(A2,A4,shareA2)": comp_stats(roots.ravel()),
                         "chronons_that_visited_both_A2_and_A4": int((visited == 3).sum())})
        # hop and tick
        pos = pos + BIT[roots]
        if L:
            pos %= L
        roots = WPERM[roots]
    if check_2228:
        say(f"{label}_check_run2228_later_noncomoving_pairs_ticks1to89_(17167)_and_exactly_two_meetings_(853)",
            (later_noncomoving, two_later))
    res = tally.report(label, ticks)
    say(f"{label}_trajectory", traj)
    say(f"{label}_total_firings_(link_events)", nfire)
    return res, traj


def run_period(label, arm, L, cap):
    """first return of the whole state (one E8 on the torus side L) within cap ticks; no tallies."""
    pos = np.zeros((N, 4), dtype=np.int64)
    roots = np.stack([C4POW[i] for i in range(4)], axis=1)
    pos0, roots0 = pos.copy(), roots.copy()
    for t in range(cap):
        pid = ((pos[:, 0] * L + pos[:, 1]) * L + pos[:, 2]) * L + pos[:, 3]
        ia, ib = exactly_two(pid)
        if len(ia):
            if arm == "L":
                RA, RB = roots[ia], roots[ib]
                f = (BIT[RA] == -BIT[RB]) & (np.abs(BIT[RA]) == 1)
                roots[ia], roots[ib] = np.where(f, STH[RA], RA), np.where(f, STH[RB], RB)
            elif arm == "O":
                ra, rb = roots[ia, 0], roots[ib, 0]
                f = (BIT[ra] == -BIT[rb]) & (np.abs(BIT[ra]) == 1)
                for idx, r in ((ia[f], ra[f]), (ib[f], rb[f])):
                    roots[idx] = np.stack([CONJ[t % 30, i][STH[r]] for i in range(4)], 1)
        pos = (pos + BIT[roots]) % L
        roots = WPERM[roots]
        if (t + 1) % 30 == 0 and (roots == roots0).all() and (pos == pos0).all():
            return t + 1
    return None


# ================================================================== machine B: the hop plate (run 2225's step)
LAYOUT_II = np.array([[1, 0], [-1, 0], [0, 1], [0, -1]], dtype=np.int64)
HOPG = BIT[WPERM]


def run_B(label, ticks, L, sites, root0=None):
    sites = np.asarray(sites, dtype=np.int64)
    K = len(sites)
    n = N * K
    origin = np.repeat(np.arange(K), N)
    root = np.tile(np.arange(N), K) if root0 is None else np.asarray(root0).copy()   # root0: control start
    px = sites[origin] % L
    tally = Tally()
    met = np.zeros(n * n // 8 + 1, dtype=np.uint8)     # bitset of pairs met (exactly two) so far
    nfire = 0
    traj = []
    visited = np.zeros(n, dtype=np.int64)
    for t in range(ticks):
        px = (px + HOPG[root][:, None] * LAYOUT_II[t % 4][None, :]) % L
        root = WPERM[root]
        tc = t + 1
        ia, ib = exactly_two(px[:, 0] * L + px[:, 1])
        if len(ia):
            ra, rb = root[ia], root[ib]
            same = origin[ia] == origin[ib]
            keys = np.minimum(ia, ib) * n + np.maximum(ia, ib)
            rep = ((met[keys >> 3] >> (keys & 7)) & 1).astype(bool)
            np.bitwise_or.at(met, keys >> 3, (1 << (keys & 7)).astype(np.uint8))
            kind = np.where(same, 0, 2) + rep.astype(np.int64)
            tally.add(tc, ra, rb, kind)
            f = (BIT[ra] + BIT[rb] == 0) & (np.abs(BIT[ra]) == 1)
            root[ia[f]], root[ib[f]] = STH[ra[f]], STH[rb[f]]
            nfire += int(f.sum())
        visited |= np.where(COMP[root] == 1, 1, np.where(COMP[root] == 2, 2, 0))
        if tc in (30, 90, 300, 900, 3000, 10000) or tc == ticks:
            traj.append({"t": tc, "fires_so_far": nfire, "marginal_(chi2/dof,TV)": marginal_stats(root),
                         "(0,0)_(A2,A4,shareA2)": comp_stats(root),
                         "chronons_that_visited_both_A2_and_A4": int((visited == 3).sum())})
    res = tally.report(label, ticks + 1)
    say(f"{label}_trajectory", traj)
    say(f"{label}_total_firings", nfire)
    return res, traj


def random_sites(rng, K, L, dim):
    flat = rng.choice(L ** dim, size=K, replace=False)
    out = np.zeros((K, dim), dtype=np.int64)
    for d in range(dim - 1, -1, -1):
        out[:, d] = flat % L
        flat //= L
    return out


def summary_line(res, kinds=("same_first", "same_repeat", "cross_first", "cross_repeat", "comoving", "every_meeting")):
    a = res["all_ticks"]
    return {k: (a[k]["events"], a[k]["chi2/dof"], a[k]["TV_excess"], a[k]["departure"], a[k]["z"]) for k in kinds if
            k in a and a[k]}


if __name__ == "__main__":
    TICKS = 3000
    # ------------------------------------------------------------------ (1) one E8, unbounded
    hdr("(1) One E8, the one start, unbounded Z^4: free motion (check against run 2228) and firings")
    S1 = {}
    for arm in ("none", "L", "O"):
        res, traj = run_A(f"1_{arm}", arm, TICKS, check_2228=(arm == "none"))
        S1[arm] = summary_line(res)
    say("1_summary_(kind:(events,chi2/dof,TV_excess,fire_departure,z))", S1)

    # ------------------------------------------------------------------ (2a) regular raster = one E8 on quotient torus
    hdr("(2a) Regular raster: check that it is one E8 on the quotient torus; scan the quotient side s")
    s = 4
    raster = np.array([[a, b, c, d] for a in (0, s) for b in (0, s) for c in (0, s) for d in (0, s)])
    rr, _ = run_A("2a_raster_16_pixels_spacing4_torus8_armL_300", "L", 300, L=8, sites=raster, record_pairs=False)
    r1, _ = run_A("2a_one_E8_torus4_armL_300", "L", 300, L=4, record_pairs=False)
    ev_r = rr["all_ticks"]["every_meeting"]
    ev_1 = r1["all_ticks"]["every_meeting"]
    say("2a_raster_equals_16_copies_of_the_quotient_(events,fires)",
        {"raster": (ev_r["events"], ev_r["fires"]), "16 x quotient": (16 * ev_1["events"], 16 * ev_1["fires"]),
         "equal": ev_r["events"] == 16 * ev_1["events"] and ev_r["fires"] == 16 * ev_1["fires"]})
    S2a = {}
    for sq in (2, 3, 4, 5, 6, 8, 12):
        for arm in ("L", "O"):
            res, traj = run_A(f"2a_one_E8_torus{sq}_arm{arm}", arm, TICKS, L=sq)
            S2a[f"s={sq},{arm}"] = summary_line(res)
    say("2a_summary_(kind:(events,chi2/dof,TV_excess,fire_departure,z))", S2a)
    hdr("(2a') Period of the whole state, one E8 on small tori (first return to the start)")
    for sq in (2, 3, 4):
        for arm in ("none", "L", "O"):
            say(f"2a_period_torus{sq}_arm{arm}_(cap_60000)", run_period(f"p{sq}{arm}", arm, sq, 60000))

    # ------------------------------------------------------------------ (2b) disordered plate: random sites
    hdr("(2b) Plate with disorder: K one-start pixels at random sites of a 4-torus, arm L; scan K")
    S2b = {}
    for L in (8, 12):
        for K in (1, 2, 4, 8, 16, 32) if L == 8 else (4, 16, 48):
            for seed in range(3 if K <= 16 else 2):
                rng = np.random.default_rng(1000 * L + 10 * K + seed)
                st = random_sites(rng, K, L, 4)
                res, traj = run_A(f"2b_L{L}_K{K}_seed{seed}", "L", TICKS, L=L, sites=st)
                S2b[f"L={L},K={K},seed={seed}"] = summary_line(res)
    say("2b_summary_(kind:(events,chi2/dof,TV_excess,fire_departure,z))", S2b)
    hdr("(2b') Same with each pixel at its own random phase of the day")
    for K in (4, 16):
        rng = np.random.default_rng(77 + K)
        st = random_sites(rng, K, 8, 4)
        ph = rng.integers(0, 30, K)
        res, traj = run_A(f"2b_phases_L8_K{K}", "L", TICKS, L=8, sites=st, phases=ph)
        S2b[f"phases,L=8,K={K}"] = summary_line(res)
    say("2b_summary_with_phases", {k: v for k, v in S2b.items() if k.startswith("phases")})

    # ------------------------------------------------------------------ (2c) the hop plate
    hdr("(2c) The hop plate (run 2225's step) with K one-start pixels at random sites; scan K")
    S2c = {}
    for L, Ks in ((24, (1, 4, 16, 64)), (48, (4, 16, 64))):
        for K in Ks:
            rng = np.random.default_rng(5000 + 10 * L + K)
            st = random_sites(rng, K, L, 2)
            res, traj = run_B(f"2c_hop_plate_L{L}_K{K}", TICKS, L, st)
            S2c[f"L={L},K={K}"] = summary_line(res, kinds=("same_first", "same_repeat", "cross_first",
                                                             "cross_repeat", "every_meeting"))
    say("2c_summary_(kind:(events,chi2/dof,TV_excess,fire_departure,z))", S2c)
    say("runtime_s", round(time.time() - T0, 1))
    (HERE / "results.json").write_text(json.dumps(OUT, indent=1, default=str))
