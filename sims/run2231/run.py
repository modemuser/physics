"""run2231: the history-conditioned departure of run 2229 (CRY-2055): how it scales, what a reading is, and whether a
modem quantity sets its size.

Machine A of run 2229 (imported unchanged from sims/run2229/run.py): K one-start E8 pixels at random sites of the
4-torus of side L; a chronon carries four renderings (roots) and four link counts (its pixel); at a pixel holding exactly
two, the reading is rendering 0's pair of roots and the firing ("passing the bit", arm L) acts link by link; then the
counts move by the bits and the roots tick.

New here: bookkeeping of each pair's history (a ring of each chronon's last H meetings, a bitset of all pairs met), so
that every reading after the burn-in is binned by
  repeat meetings: lag since the pair's last meeting, meetings of the two in between (m), firings of the two in between
                   (phi, any link), whether the last meeting fired on link 0, lag mod 30;
  first meetings:  k = meetings of a side since its own last link-0 firing (the 'source'), counted for both sides.
Departure eps = (sum f - sum P_eq) / sum P_eq, P_eq the snapshot law on the current classes (CRY-1829).
Usage: .venv/bin/python sims/run2231/run.py [part] > sims/run2231/out_<part>.txt
"""
from __future__ import annotations

import contextlib
import io
import json
import math
import runpy
import sys
import time
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):          # run2229's table set-up prints its checks; keep them quiet
    G = runpy.run_path(str(HERE.parent / "run2229" / "run.py"), run_name="run2229_lib")
N, BIT, STH, WPERM, CID, PEQ, FSUM, C4POW = (G[k] for k in ("N", "BIT", "STH", "WPERM", "CID", "PEQ", "FSUM", "C4POW"))
exactly_two, random_sites = G["exactly_two"], G["random_sites"]

T0 = time.time()

LAG_EDGES = [1, 2, 3, 4, 5, 6, 8, 11, 16, 23, 31, 46, 61, 91, 121, 181, 301, 601, 1201, 10 ** 9]   # bin j: [e_j, e_j+1)
M_EDGES = [0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 10 ** 9]
PHI_EDGES = [0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128, 256, 10 ** 9]
K_EDGES = list(range(0, 16)) + [16, 20, 24, 32, 48, 64, 128, 10 ** 9]    # meetings since own last link-0 firing (0: the next one)
NLAG, NM, NPHI, NK = len(LAG_EDGES) - 1, len(M_EDGES) - 1, len(PHI_EDGES) - 1, len(K_EDGES) - 1


def binof(x, edges):
    return np.clip(np.searchsorted(edges, x, side="right") - 1, 0, len(edges) - 2)


class Acc:
    """per-bin sums: count, fires, sum P_eq, sum P_eq (1 - P_eq)."""

    def __init__(self, *shape):
        self.a = np.zeros(shape + (4,))

    def add(self, idx, f, p):
        np.add.at(self.a, idx + (0,), 1.0)
        np.add.at(self.a, idx + (1,), f)
        np.add.at(self.a, idx + (2,), p)
        np.add.at(self.a, idx + (3,), p * (1 - p))


def dep(a):
    """(events, departure, its binomial sigma) from an accumulator row."""
    n, f, e, v = a
    if e <= 0:
        return (int(n), None, None)
    return (int(n), (f - e) / e, math.sqrt(v) / e)


def run(L, K, seed, T=3000, burn=900, H=256, log=False):
    rng = np.random.default_rng(1000 * L + 10 * K + seed)
    sites = random_sites(rng, K, L, 4)
    n = N * K
    origin = np.repeat(np.arange(K), N)
    alpha = np.tile(np.arange(N), K)
    roots = np.stack([C4POW[i][alpha] for i in range(4)], axis=1)
    pos = sites[origin] % L
    M = np.zeros(n, np.int32)                       # meetings so far
    F = np.zeros(n, np.int32)                       # link firings so far (any link)
    lastf0 = np.full(n, -1, np.int32)               # M at own last link-0 firing (-1: never)
    lastf0t = np.full(n, -1, np.int32)              # tick of own last link-0 firing (-1: never)
    LOG = []                                         # per tick (ia, ib, f0, p) after the burn-in, if log
    rp = np.full((n, H), -1, np.int32)              # ring: partner
    rt = np.zeros((n, H), np.int32)                 # ring: tick
    rm = np.zeros((n, H), np.int32)                 # ring: own M at that meeting
    rf = np.zeros((n, H), np.int32)                 # ring: own F after that meeting
    rfire = np.zeros((n, H), np.bool_)              # ring: that meeting fired on link 0
    met = np.zeros(n * n // 8 + 1, np.uint8)
    # accumulators
    acc = {k: Acc() for k in ("pooled", "noncomoving", "comoving", "first", "repeat", "repeat_found", "repeat_far")}
    lag_a, m_a, phi_a = Acc(NLAG), Acc(NM), Acc(NPHI)
    lagphi = Acc(NLAG, NPHI)
    lagfired = Acc(NLAG, 2)
    mod30 = Acc(30)                                  # lag mod 30, lags 1..300
    phi0_lag = Acc(NLAG)                             # repeats with phi = 0 by lag
    first_k = Acc(NK + 1)                            # last bin: never fired
    first_k_fresh2 = Acc(NK + 1)                     # first meetings where the OTHER side has k >= 16 or never (a 'quiet' crowd chronon)
    first_l = Acc(62)                                # first meetings by ticks l since own last link-0 firing (0 never, 61 > 60)
    all_l = Acc(62)                                  # every non-co-moving meeting, the same
    win = Acc(len(range(burn, T, 300)))              # pooled by 300-tick windows (equilibrium check)
    nrep_lt30 = 0
    for t in range(T):
        pid = ((pos[:, 0] * L + pos[:, 1]) * L + pos[:, 2]) * L + pos[:, 3]
        ia, ib = exactly_two(pid)
        if len(ia) and t > 0:
            RA, RB = roots[ia], roots[ib]
            ra, rb = RA[:, 0], RB[:, 0]
            f0 = ((BIT[ra] == -BIT[rb]) & (np.abs(BIT[ra]) == 1))
            fall = (BIT[RA] == -BIT[RB]) & (np.abs(BIT[RA]) == 1)          # (m, 4) link firings
            if t >= burn:
                f = f0.astype(float)
                p = PEQ[CID[ra], CID[rb]]
                com = (FSUM[RA] == FSUM[RB]).all(1)
                keys = np.minimum(ia, ib).astype(np.int64) * n + np.maximum(ia, ib)
                rep = ((met[keys >> 3] >> (keys & 7)) & 1).astype(bool)
                for name, sel in (("pooled", np.ones(len(ia), bool)), ("comoving", com), ("noncomoving", ~com),
                                  ("first", ~com & ~rep), ("repeat", ~com & rep)):
                    a = acc[name].a
                    a += np.array([sel.sum(), f[sel].sum(), p[sel].sum(), (p[sel] * (1 - p[sel])).sum()])
                w = (t - burn) // 300
                win.a[w] += np.array([len(f), f.sum(), p.sum(), (p * (1 - p)).sum()])
                # repeats: look up the pair's last meeting in both rings
                sel = np.nonzero(~com & rep)[0]
                if len(sel):
                    a_, b_ = ia[sel], ib[sel]
                    hA = rp[a_] == b_[:, None]
                    hB = rp[b_] == a_[:, None]
                    tA = np.where(hA, rt[a_], -1)
                    tB = np.where(hB, rt[b_], -1)
                    cA, cB = tA.argmax(1), tB.argmax(1)
                    lastA, lastB = tA.max(1), tB.max(1)
                    ok = (lastA >= 0) & (lastB >= 0) & (lastA == lastB)
                    fs, ps = f[sel], p[sel]
                    for name, s2 in (("repeat_found", ok), ("repeat_far", ~ok)):
                        acc[name].a += np.array([s2.sum(), fs[s2].sum(), ps[s2].sum(), (ps[s2] * (1 - ps[s2])).sum()])
                    if ok.any():
                        o = np.nonzero(ok)[0]
                        r = np.arange(len(sel))[o]
                        lag = t - lastA[o]
                        mint = (M[a_[o]] - rm[a_[o], cA[o]] - 1) + (M[b_[o]] - rm[b_[o], cB[o]] - 1)
                        phi = (F[a_[o]] - rf[a_[o], cA[o]]) + (F[b_[o]] - rf[b_[o], cB[o]])
                        lastfired = rfire[a_[o], cA[o]].astype(np.int64)
                        lb, mb, pb = binof(lag, LAG_EDGES), binof(mint, M_EDGES), binof(phi, PHI_EDGES)
                        fo, po = fs[o], ps[o]
                        lag_a.add((lb,), fo, po)
                        m_a.add((mb,), fo, po)
                        phi_a.add((pb,), fo, po)
                        lagphi.add((lb, pb), fo, po)
                        lagfired.add((lb, lastfired), fo, po)
                        q = lag <= 300
                        mod30.add((lag[q] % 30,), fo[q], po[q])
                        z = phi == 0
                        phi0_lag.add((lb[z],), fo[z], po[z])
                        nrep_lt30 += int((lag < 30).sum())
                if log:
                    LOG.append((t, ia.astype(np.int32), ib.astype(np.int32), f0.copy(), p.astype(np.float32), rep & ~com))
                # by ticks since own last link-0 firing, both sides
                nc = np.nonzero(~com)[0]
                for side in (ia[nc], ib[nc]):
                    lt = lastf0t[side]
                    lb = np.where(lt < 0, 0, np.minimum(t - lt, 61))
                    all_l.add((lb,), f[nc], p[nc])
                    fsel = ~rep[nc]
                    first_l.add((lb[fsel],), f[nc][fsel], p[nc][fsel])
                # first meetings: k since own last link-0 firing, both sides
                sel = np.nonzero(~com & ~rep)[0]
                if len(sel):
                    fs, ps = f[sel], p[sel]
                    ks = []
                    for side in (ia[sel], ib[sel]):
                        k = np.where(lastf0[side] >= 0, M[side] - lastf0[side], 10 ** 6)
                        kb = np.where(k >= 10 ** 6, NK, binof(k, K_EDGES))
                        ks.append((k, kb))
                    for (k, kb), (ko, _) in ((ks[0], ks[1]), (ks[1], ks[0])):
                        first_k.add((kb,), fs, ps)
                        quiet = ko >= 16
                        first_k_fresh2.add((kb[quiet],), fs[quiet], ps[quiet])
            # record the meeting in the history (before the firing changes the roots; tick t)
            keys = np.minimum(ia, ib).astype(np.int64) * n + np.maximum(ia, ib)
            np.bitwise_or.at(met, keys >> 3, (1 << (keys & 7)).astype(np.uint8))
            # the firing (arm L)
            roots[ia] = np.where(fall, STH[RA], RA)
            roots[ib] = np.where(fall, STH[RB], RB)
            nf = fall.sum(1).astype(np.int32)
            F[ia] += nf
            F[ib] += nf
            fi = np.nonzero(f0)[0]
            lastf0[ia[fi]] = M[ia[fi]] + 1
            lastf0[ib[fi]] = M[ib[fi]] + 1
            lastf0t[ia[fi]] = t
            lastf0t[ib[fi]] = t
            for s, o in ((ia, ib), (ib, ia)):
                c = M[s] % H
                rp[s, c] = o
                rt[s, c] = t
                rm[s, c] = M[s]
                rf[s, c] = F[s]
                rfire[s, c] = f0
            M[ia] += 1
            M[ib] += 1
        pos = (pos + BIT[roots]) % L
        roots = WPERM[roots]
    res = {"L": L, "K": K, "seed": seed, "n": n, "rho": n / L ** 4, "T": T, "burn": burn, "H": H,
           "meetings_per_chronon": float(M.mean()), "link_firings_per_chronon": float(F.mean()),
           "summary": {k: dep(v.a) for k, v in acc.items()},
           "windows": [dep(r) for r in win.a],
           "lag": [dep(r) for r in lag_a.a], "m": [dep(r) for r in m_a.a], "phi": [dep(r) for r in phi_a.a],
           "lag_phi": [[dep(r) for r in row] for row in lagphi.a],
           "lag_lastfired": [[dep(r) for r in row] for row in lagfired.a],
           "lag_mod30": [dep(r) for r in mod30.a], "phi0_lag": [dep(r) for r in phi0_lag.a],
           "first_k": [dep(r) for r in first_k.a], "first_k_otherquiet": [dep(r) for r in first_k_fresh2.a],
           "first_l": [dep(r) for r in first_l.a], "all_l": [dep(r) for r in all_l.a],
           "repeats_lag_lt30": nrep_lt30, "runtime_s": round(time.time() - T0, 1)}
    if log:
        res["B_reading"] = b_reading(LOG, n)
    return res


# ================================================================== exact enumeration at the product measure (dilute limit)
WPOW = G["WPOW"]


def exact_single(S=60):
    """A chronon whose link-0 root fired at its source (bit b -> -b), travels l ticks meeting nobody, then meets a fresh
    partner whose root is uniform (the equilibrium marginal). Departure of that reading, exactly, for l = 1..S, by
    source outcome. Check: an unconditioned source gives 0 for every l."""
    out = {}
    for name in ("fired_b+1", "fired_b-1", "fired_any", "not_fired", "unconditioned"):
        # distribution of the link-0 root just after the source meeting, partner at the source uniform
        w = np.zeros(N)
        for ra in range(N):
            rb = np.arange(N)
            fire = (BIT[ra] == -BIT[rb]) & (abs(BIT[ra]) == 1)
            if name.startswith("fired"):
                sel = fire & ((BIT[ra] == 1) if name == "fired_b+1" else (BIT[ra] == -1) if name == "fired_b-1" else True)
                w[STH[ra]] += sel.sum()
            elif name == "not_fired":
                w[ra] += (~fire).sum()
            else:
                w[STH[ra]] += fire.sum()
                w[ra] += (~fire).sum()
        w /= w.sum()
        row = []
        for l in range(1, S + 1):
            r = WPOW[l % 30]                        # root after l ticks, indexed by root at the source
            wr = np.zeros(N)
            np.add.at(wr, r, w)                     # law of a's root now
            fmat = ((BIT[:, None] == -BIT[None, :]) & (np.abs(BIT[:, None]) == 1)).astype(float)
            pmat = PEQ[CID[:, None], CID[None, :]]
            ef = wr @ fmat.mean(1)
            ep = wr @ pmat.mean(1)
            row.append((ef - ep) / ep)
        out[name] = row
    return out


def exact_single_day_fraction(per_l=False):
    """the fired source's departure summed over one day (l = 1..30, flight time uniform mod 30), as an exact fraction:
    (sum_l E f_l - sum_l E P_eq,l) / sum_l E P_eq,l, with P_eq in exact rationals."""
    from fractions import Fraction as Fr
    NPLUS, NMIN, NX = G["NPLUS"], G["NMIN"], G["NX"]
    peq = [[Fr(int(NPLUS[X] * NMIN[Y] + NMIN[X] * NPLUS[Y]), int(NX[X] * NX[Y])) for Y in range(len(NX))]
           for X in range(len(NX))]
    clsw = Counter(int(c) for c in CID)                      # partner uniform over 240 roots: class weights
    fire_given = {}                                          # E_c f(r, c) for each root r, exact
    for r in range(N):
        fire_given[r] = Fr(int(((BIT[r] == -BIT) & (abs(BIT[r]) == 1)).sum()), N)
    p_given = {r: sum(Fr(clsw[Y], N) * peq[int(CID[r])][Y] for Y in clsw) for r in range(N)}
    out = {}
    for name in ("fired", "not_fired"):
        w = Counter()
        for ra in range(N):
            fire = (BIT[ra] == -BIT) & (abs(BIT[ra]) == 1)
            if name == "fired":
                if fire.sum():
                    w[int(STH[ra])] += int(fire.sum())
            else:
                w[ra] += int((~fire).sum())
        tot = sum(w.values())
        sf = sp = Fr(0)
        each = {}
        for l in range(1, 31):
            lf = lp = Fr(0)
            for r0, c in w.items():
                r = int(WPOW[l % 30][r0])
                lf += Fr(c, tot) * fire_given[r]
                lp += Fr(c, tot) * p_given[r]
            each[l] = str((lf - lp) / lp)
            sf += lf
            sp += lp
        out[name] = (str((sf - sp) / sp), float((sf - sp) / sp))
        if per_l:
            out[name + "_by_l"] = each
    return out


def link_states(S):
    """all 240 x 240 pair states of one link at the source (uniform), after the link's firing; per state: the mask of
    ticks s = 1..S at which the pair's displacement on this link is equal, and (for link 0) the fire indicator and P_eq
    at each s."""
    ra = np.repeat(np.arange(N), N)
    rb = np.tile(np.arange(N), N)
    fire0 = (BIT[ra] == -BIT[rb]) & (np.abs(BIT[ra]) == 1)
    a = np.where(fire0, STH[ra], ra)
    b = np.where(fire0, STH[rb], rb)
    D = np.zeros(len(a), np.int64)
    mask = np.zeros(len(a), np.uint64)
    fs = np.zeros((S + 1, len(a)), np.bool_)
    ps = np.zeros((S + 1, len(a)))
    ca, cb = a.copy(), b.copy()
    for s in range(1, S + 1):
        D += BIT[ca] - BIT[cb]                # the move at tick s-1 uses the current roots, then they tick
        ca, cb = WPERM[ca], WPERM[cb]
        mask |= (D == 0).astype(np.uint64) << np.uint64(s - 1)
        fs[s] = (BIT[ca] == -BIT[cb]) & (np.abs(BIT[ca]) == 1)
        ps[s] = PEQ[CID[ca], CID[cb]]
    return mask, fs, ps, fire0


def exact_repeat(S=60):
    """A pair met (exactly two) at its source with roots uniform and independent on each of the four links (the product
    measure), fired link by link, then moved freely with nobody else; it meets again first at lag l when the
    displacements agree on all four links at tick l and on not all four at any earlier tick. Exact departure of the
    re-meeting's link-0 reading, for l = 1..S, overall and by whether link 0 fired at the source."""
    mask, fs, ps, fire0 = link_states(S)
    u, cnt = np.unique(mask, return_counts=True)
    q1 = cnt / cnt.sum()
    # distribution of the AND of three independent links' masks (links 1..3)
    def and_conv(ua, wa, ub, wb, chunk=500):
        """distribution of the AND of two independent masks; chunked so that memory stays below ~100 MB."""
        ru, rw = np.zeros(0, np.uint64), np.zeros(0)
        for j in range(0, len(ua), chunk):
            m = np.bitwise_and.outer(ua[j:j + chunk], ub).ravel()
            w = np.outer(wa[j:j + chunk], wb).ravel()
            uu, inv = np.unique(np.concatenate([ru, m]), return_inverse=True)
            rw = np.bincount(inv, weights=np.concatenate([rw, w]), minlength=len(uu))
            ru = uu
        return ru, rw
    u2, w2 = and_conv(u, q1, u, q1)
    u3, w3 = and_conv(u2, w2, u, q1)
    # for each link-0 mask: probability that the first common zero is at l (lowest set bit of mask0 & AND3, plus one)
    u0, inv0 = np.unique(mask, return_inverse=True)
    first = np.zeros((len(u0), S + 2))
    for j in range(len(u0)):
        m = u0[j] & u3
        low = np.full(len(m), S + 1, np.int64)
        for k in range(S - 1, -1, -1):                                 # lowest set bit wins (scan from the top)
            low[((m >> np.uint64(k)) & np.uint64(1)).astype(bool)] = k + 1
        first[j] = np.bincount(low, weights=w3, minlength=S + 2)
    pl = first[inv0]                                                      # (57600, S+1) prob of first return at l
    res = {"P(first return at l)": [], "departure": [], "departure_link0_fired_at_source": [],
           "departure_link0_not_fired": []}
    for l in range(1, S + 1):
        wl = pl[:, l]
        res["P(first return at l)"].append(float(wl.sum() / len(wl)))
        for key, sel in (("departure", np.ones(len(wl), bool)), ("departure_link0_fired_at_source", fire0),
                         ("departure_link0_not_fired", ~fire0)):
            ef = (wl[sel] * fs[l][sel]).sum()
            ep = (wl[sel] * ps[l][sel]).sum()
            res[key].append(float((ef - ep) / ep) if ep > 0 else None)
    tot_f = sum((pl[:, l] * fs[l]).sum() for l in range(1, S + 1))
    tot_p = sum((pl[:, l] * ps[l]).sum() for l in range(1, S + 1))
    res["departure_all_lags_1..S"] = float((tot_f - tot_p) / tot_p)
    res["n_link_masks"] = int(len(u)), int(len(u3))
    return res


def b_reading(LOG, n, Bs=(1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128)):
    """a reading that counts fires over the B meetings that follow a chronon's link-0 firing (its 'source'):
    eps_B = sum_{j=1..B} (f_j - p_j) / sum_{j=1..B} p_j, over every source whose B following meetings were seen; also the
    same with the source taken at a meeting that did NOT fire, and with no condition (every meeting a 'source')."""
    t = np.concatenate([np.full(2 * len(x[1]), x[0], np.int32) for x in LOG])
    who = np.concatenate([np.concatenate([x[1], x[2]]) for x in LOG])
    f = np.concatenate([np.concatenate([x[3], x[3]]) for x in LOG]).astype(float)
    p = np.concatenate([np.concatenate([x[4], x[4]]) for x in LOG]).astype(float)
    o = np.lexsort((t, who))
    who, f, p = who[o], f[o], p[o]
    cd = np.concatenate([[0.0], np.cumsum(f - p)])
    cp = np.concatenate([[0.0], np.cumsum(p)])
    cv = np.concatenate([[0.0], np.cumsum(p * (1 - p))])
    end = np.searchsorted(who, who, side="right")           # one past the chronon's last entry
    out = {}
    for name, src in (("after_firing", f > 0), ("after_non_firing", f == 0), ("unconditioned", np.ones(len(f), bool))):
        i = np.nonzero(src)[0]
        row = []
        for B in Bs:
            ok = i + B < end[i]
            j = i[ok]
            d = (cd[j + B + 1] - cd[j + 1]).sum()
            e = (cp[j + B + 1] - cp[j + 1]).sum()
            v = (cv[j + B + 1] - cv[j + 1]).sum()
            row.append((int(ok.sum()), float(d / e), float(math.sqrt(v * B) / e)))   # sigma inflated by sqrt(B): overlapping windows
        out[name] = dict(zip(map(str, Bs), row))
    return out


def fmt(d):
    n, e, s = d
    return f"{n:>9} ev  {'   n/a' if e is None else f'{100 * e:+7.2f} +- {100 * s:5.2f} %'}"


def show(r):
    print(f"\n=== L={r['L']} K={r['K']} seed={r['seed']} n={r['n']} rho={r['rho']:.3f}  meetings/chronon "
          f"{r['meetings_per_chronon']:.0f}, link firings/chronon {r['link_firings_per_chronon']:.0f}  "
          f"[{time.time() - T0:.0f}s]", flush=True)
    for k, v in r["summary"].items():
        print(f"  {k:<14} {fmt(v)}")
    print("  windows (300 ticks): " + "  ".join("n/a" if d[1] is None else f"{100 * d[1]:+.2f}" for d in r["windows"]))


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "probe"
    out = []
    if part == "exactfr":                     # the day law as exact fractions, l = 1..30
        print(json.dumps(exact_single_day_fraction(per_l=True)))
        sys.exit()
    if part == "exact":
        e1 = exact_single()
        for k, v in e1.items():
            print(f"single {k:<14} l=1..30: " + " ".join(f"{100 * x:+.1f}" for x in v[:30]))
            print(f"   day mean (l = 1..30): {100 * np.mean(v[:30]):+.3f} %   periodic in l with 30: {np.allclose(v[:30], v[30:60])}")
        print("single, day-summed departure (exact fraction, float):", exact_single_day_fraction(), flush=True)
        e2 = exact_repeat()
        print("repeat P(first return at l):", " ".join(f"{x:.4f}" for x in e2["P(first return at l)"][:40]))
        for k in ("departure", "departure_link0_fired_at_source", "departure_link0_not_fired"):
            print(f"repeat {k}: " + " ".join("n/a" if x is None else f"{100 * x:+.1f}" for x in e2[k][:40]))
        print("repeat departure over lags 1..60:", e2["departure_all_lags_1..S"], "masks", e2["n_link_masks"])
        (HERE / "results_exact.json").write_text(json.dumps({"single": e1, "repeat": e2}))
        print("done exact", flush=True)
        sys.exit()
    if part == "probe":
        plan = [(8, 16, 0, 1200, 600)]
    elif part == "B":                          # the B reading (meeting logs), two densities
        plan = [(8, 16, 0, 3000, 900, True), (12, 16, 0, 3000, 900, True), (8, 64, 0, 3000, 900, True)]
    elif part == "fixedL":                     # K at L = 8 (density grows with K)
        plan = [(8, K, s, 3000, 900) for K in (2, 4, 8, 16, 32, 64, 128) for s in ((0, 1) if K <= 64 else (0,))]
    elif part == "fixedrho":                   # K at rho ~ 0.94 (K / L^4 = 1/256)
        plan = [(L, K, s, 3000, 900) for (L, K) in ((6, 5), (8, 16), (10, 39), (12, 81), (14, 150))
                for s in ((0, 1) if K <= 39 else (0,))]
    elif part == "rho":                        # density at fixed K
        plan = [(L, K, 0, 3000, 900) for K, Ls in ((16, (6, 7, 10, 12, 14)), (64, (10, 12, 14))) for L in Ls]
    for pl in plan:
        L, K, s, T, burn = pl[:5]
        r = run(L, K, s, T=T, burn=burn, log=len(pl) > 5)
        show(r)
        out.append(r)
        (HERE / f"results_{part}.json").write_text(json.dumps(out))
    print(f"done {part} [{time.time() - T0:.0f}s]", flush=True)
