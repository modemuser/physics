"""run2233: does something the framework prescribes, and run 2231 left out, take the day's departure away?

Exact enumeration over roots (integer weights, exact fractions). Machine A of runs 2227 to 2231 (tables imported
unchanged from sims/run2229/run.py, as run 2231 did). A chronon has four renderings (link roots); on link i a meeting
fires iff the two rendering-i roots have opposite bits +-1 (bit = <r, theta>), both then reflected by s_theta; every
tick r -> W r. The reading on link i with partner root r' is the fire indicator f(r, r'); equal weight is
P_eq(X, Y) on the classes (sigma, f). Departure eps = (sum f - sum P_eq) / sum P_eq.

Usage: .venv/bin/python sims/run2233/run.py > sims/run2233/out.txt     (seconds, < 200 MB)
"""
from __future__ import annotations

import contextlib
import io
import json
import math
import runpy
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
with contextlib.redirect_stdout(io.StringIO()):
    G = runpy.run_path(str(HERE.parent / "run2229" / "run.py"), run_name="run2229_lib")
N, BIT, STH, WPERM, WPOW, CID, NX, SIG, FSUM, C4P, C4POW, R, IDX, PROD, TH = (
    G[k] for k in "N BIT STH WPERM WPOW CID NX SIG FSUM C4P C4POW R IDX PROD TH".split())
NC = len(NX)
OUT = {}


def say(k, v):
    OUT[k] = v
    print(f"{k}: {v}", flush=True)


def frs(x):
    return f"{x} ({float(x):+.5f})" if isinstance(x, Fr) else str(x)


# ------------------------------------------------------------------ structure
NEG = np.array([IDX[tuple(-R[i])] for i in range(N)])
say("C4 commutes with W", bool((C4P[WPERM] == WPERM[C4P]).all()))
say("sigma(W r) = -sigma(r)", bool((SIG[WPERM] == -SIG).all()))
say("f(W r) = f(r)", bool((FSUM[WPERM] == FSUM).all()))
say("-1 commutes with W and s_theta, negates the bit",
    bool((WPERM[NEG] == NEG[WPERM]).all() and (STH[NEG] == NEG[STH]).all() and (BIT[NEG] == -BIT).all()))


def group_orbits(gens):
    seen, sizes = set(), []
    for r in range(N):
        if r in seen:
            continue
        st, s = [r], {r}
        while st:
            u = st.pop()
            for g in gens:
                v = int(g[u])
                if v not in s:
                    s.add(v)
                    st.append(v)
        seen |= s
        sizes.append(len(s))
    return sizes


say("orbit sizes of <W, C4> on the 240 roots", group_orbits([WPERM, C4P]))
say("orbit sizes of <W>", sorted(group_orbits([WPERM])))


# ------------------------------------------------------------------ readers: F (fire), Pnum = D * P_eq, exact integers
class Reader:
    """reading with root beta: bit_beta = <r, beta>; P_eq on the classes (sigma, f) with bits against beta."""

    def __init__(self, beta):
        self.beta = beta
        b = PROD[:, beta]
        self.bit = b
        self.F = ((b[:, None] == -b[None, :]) & (np.abs(b)[:, None] == 1)).astype(np.int64)
        npl = np.array([int((b[CID == X] == 1).sum()) for X in range(NC)])
        nmi = np.array([int((b[CID == X] == -1).sum()) for X in range(NC)])
        num = np.outer(npl, nmi) + np.outer(nmi, npl)
        den = np.outer(NX, NX)
        self.D = int(np.lcm.reduce(den.ravel()))
        Pc = num * (self.D // den)                                 # class matrix, scaled by D
        self.P = Pc[CID][:, CID]                                    # (240, 240)
        self.M = self.D * self.F - self.P                           # numerator kernel, int64 (entries <= D)
        one = np.ones(N, np.int64)
        self.g = self.M @ one                                       # numerator vector against a uniform partner
        self.h = self.P @ one

    def nd(self, La, Lc=None):
        """(numerator, denominator) as exact Python ints; Lc None = uniform partner. Inner products in int64 where
        they are safely below 9e18 (weights < 2e11, entries <= D ~ 1.5e5), the outer dot in Python ints."""
        La = np.asarray(La, np.int64)
        if Lc is None:
            return pyd(La, self.g), pyd(La, self.h)
        Lc = np.asarray(Lc, np.int64)
        return pyd(La @ self.M, Lc), pyd(La @ self.P, Lc)


def pyd(a, b):
    return sum(int(x) * int(y) for x, y in zip(a, b))


def dep(nd):
    n, d = nd
    return Fr(n, d) if d else None


def addnd(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))


RD = Reader(TH)
U = np.ones(N, np.int64)
say("uniform x uniform numerator (must be 0)", RD.nd(U)[0])


def push(L, perm):
    """law of perm(r) when r has law L."""
    out = np.zeros(N, np.int64)
    np.add.at(out, perm, L)
    return out


def tick(L, l):
    return push(L, WPOW[l % 30])


FIRE = RD.F.astype(bool)                                            # fire on theta for (ra, rb)
RA = np.repeat(np.arange(N), N)
RB = np.tile(np.arange(N), N)


def source_law(cond, partner=None):
    """product model, one link: a's root after a meeting with b; a uniform, b uniform (or law `partner`)."""
    wb = np.ones(N, np.int64) if partner is None else np.asarray(partner, np.int64)
    w = wb[RB]
    fire = FIRE[RA, RB]
    post = np.where(fire, STH[RA], RA)
    sel = {"fired": fire, "not_fired": ~fire, "any": np.ones_like(fire),
           "fired_b+1": fire & (BIT[RA] == 1), "fired_b-1": fire & (BIT[RA] == -1)}[cond]
    L = np.zeros(N, np.int64)
    np.add.at(L, post[sel], w[sel])
    return L


# ================================================================== 0: reproduce run 2231
print("\n=== 0. run 2231 reproduced (product model, link 0, fresh uniform partner)")
LAW = {c: source_law(c) for c in ("fired", "not_fired", "any", "fired_b+1", "fired_b-1")}
DAYTAB = {}
for c, L in LAW.items():
    row = [RD.nd(tick(L, l)) for l in range(1, 31)]
    DAYTAB[c] = row
    print(f"  {c:<10} l=1..30: " + " ".join(str(dep(x)) for x in row[:6]) + " ... l=30: " + str(dep(row[29])))
    say(f"0 day mean {c}", frs(dep(addnd(*row))))
say("0 gcd table fired (gcd 1,2,3,6,30)", [str(dep(DAYTAB["fired"][l - 1])) for l in (1, 2, 3, 6, 30)])

# ================================================================== B: the source's two outcomes
print("\n=== B. the source's two outcomes, weighted by their probabilities")
nf = int(FIRE.sum())
say("B P(fire) at a uniform meeting", frs(Fr(nf, N * N)))
for l in (1, 2, 3, 6, 30):
    a, b, u = DAYTAB["fired"][l - 1], DAYTAB["not_fired"][l - 1], DAYTAB["any"][l - 1]
    print(f"  l={l:>2}: numerators fired {a[0]:>14} + not fired {b[0]:>14} = {a[0] + b[0]:>3}; any {u[0]}")
say("B mixture of both outcomes = unconditioned, every l = 1..30, numerator zero",
    all(DAYTAB["fired"][i][0] + DAYTAB["not_fired"][i][0] == 0 for i in range(30)))
say("B fired b=+1 and b=-1 same departure at every l",
    all(dep(DAYTAB["fired_b+1"][i]) == dep(DAYTAB["fired_b-1"][i]) for i in range(30)))
say("B day mean fired b=+1 / b=-1", [frs(dep(addnd(*DAYTAB["fired_b+1"]))), frs(dep(addnd(*DAYTAB["fired_b-1"])))])

# ================================================================== A: the frame
print("\n=== A1/A2. product model, reading pooled over the four links")
# A1: fired on link 0, links 1..3 unconditioned (uniform): pooled numerator = link 0's; denominator adds 3 uniform links
HU1 = Fr(RD.nd(U)[1], N)                    # sum P_eq of a uniform law of total weight 1 against a uniform partner
nf = int(FIRE.sum())                        # fired source pairs (the fired law's total weight)
A1 = [(Fr(a[0]), a[1] + 3 * nf * HU1) for a in DAYTAB["fired"]]
say("A1 pooled over four links, fired on link 0: gcd 1,2,3,6,30",
    [frs(A1[l - 1][0] / A1[l - 1][1]) for l in (1, 2, 3, 6, 30)])
say("A1 day mean", frs(sum(x[0] for x in A1) / sum(x[1] for x in A1)))
# A2: condition 'fired on at least one link' (links independent): per link a mixture of fired / not fired
pf = Fr(nf, N * N)
qf = pf / (1 - (1 - pf) ** 4)               # P(link i fired | any fired)
A2 = []
for l in range(1, 31):
    a, b = DAYTAB["fired"][l - 1], DAYTAB["not_fired"][l - 1]
    # per link: q * (a / P(fired)) + (1 - q) * (b / P(not fired)), as fractions (laws normalised to 1)
    num = qf * Fr(a[0], nf) + (1 - qf) * Fr(b[0], N * N - nf)
    den = qf * Fr(a[1], nf) + (1 - qf) * Fr(b[1], N * N - nf)
    A2.append((num, den))
say("A2 'fired on any link', pooled (same per link): gcd 1,2,3,6,30",
    [frs(A2[l - 1][0] / A2[l - 1][1]) for l in (1, 2, 3, 6, 30)])
say("A2 day mean", frs(sum(x[0] for x in A2) / sum(x[1] for x in A2)))
say("A2 'fired on link i, read on link i', pooled: identical to link 0 by construction", "unchanged")

print("\n=== A3. one start: renderings W^t0 C4^i alpha, source at tick t0, fired on link 0")
ALPHA_A = np.repeat(np.arange(N), N)        # alpha of a
ALPHA_B = np.tile(np.arange(N), N)          # alpha of b


def one_start_post(t0, cond_link=0, cond="fired"):
    """per link i: a's root law right after the source at tick t0 (integer weights), one start for a and b."""
    Ra = [WPOW[t0 % 30][C4POW[i][ALPHA_A]] for i in range(4)]
    Rb = [WPOW[t0 % 30][C4POW[i][ALPHA_B]] for i in range(4)]
    fires = [FIRE[Ra[i], Rb[i]] for i in range(4)]
    sel = {"fired": fires[cond_link], "not_fired": ~fires[cond_link], "any": np.ones(N * N, bool),
           "fired_any_link": fires[0] | fires[1] | fires[2] | fires[3],
           "fired_all_links": fires[0] & fires[1] & fires[2] & fires[3]}[cond]
    laws = []
    for i in range(4):
        post = np.where(fires[i], STH[Ra[i]], Ra[i])
        L = np.zeros(N, np.int64)
        np.add.at(L, post[sel], 1)
        laws.append(L)
    return laws


A3 = {}
for cond in ("fired", "fired_any_link", "any"):
    link0 = np.empty((30, 30), object)
    pooled = np.empty((30, 30), object)
    per_link = np.empty((4, 30, 30), object)
    for t0 in range(30):
        laws = one_start_post(t0, 0, cond)
        for l in range(1, 31):
            nds = [RD.nd(tick(laws[i], l)) for i in range(4)]
            for i in range(4):
                per_link[i, t0, l - 1] = nds[i]
            link0[t0, l - 1] = nds[0]
            pooled[t0, l - 1] = addnd(*nds)
    A3[cond] = (link0, pooled, per_link)
    ph_l0 = [dep(addnd(*link0[:, l - 1])) for l in range(1, 31)]
    ph_po = [dep(addnd(*pooled[:, l - 1])) for l in range(1, 31)]
    say(f"A3[{cond}] link 0, averaged over t0: l=1,2,3,6,30", [frs(ph_l0[l - 1]) for l in (1, 2, 3, 6, 30)])
    say(f"A3[{cond}] pooled four links, averaged over t0: l=1,2,3,6,30", [frs(ph_po[l - 1]) for l in (1, 2, 3, 6, 30)])
    say(f"A3[{cond}] link 0, over t0 and the day", frs(dep(addnd(*link0.ravel()))))
    say(f"A3[{cond}] pooled, over t0 and the day", frs(dep(addnd(*pooled.ravel()))))
    for i in range(4):
        say(f"A3[{cond}] link {i} alone, over t0 and the day", frs(dep(addnd(*per_link[i].ravel()))))
    zero_cells = sum(1 for x in pooled.ravel() if x[0] == 0)
    say(f"A3[{cond}] pooled cells (t0, l) with departure exactly 0, of 900", zero_cells)
    dl = [float(dep(x)) for x in pooled.ravel()]
    say(f"A3[{cond}] pooled departure range over (t0, l)", (round(min(dl), 5), round(max(dl), 5)))
# A3 per-t0 dependence (fired): is the link-0 departure independent of t0?
l0 = A3["fired"][0]
say("A3[fired] link-0 departure independent of t0 (every l)",
    all(dep(l0[t0, l]) == dep(l0[0, l]) for t0 in range(30) for l in range(30)))

print("\n=== A4. the link turning with the tick (link t mod 4), one start, period 60")
cells = []
for t0 in range(60):
    laws = one_start_post(t0, t0 % 4, "fired")
    for l in range(1, 61):
        cells.append((t0, l, RD.nd(tick(laws[(t0 + l) % 4], l))))
tot = addnd(*[c[2] for c in cells])
say("A4 over t0 = 0..59 and l = 1..60", frs(dep(tot)))
same = addnd(*[c[2] for c in cells if c[1] % 4 == 0])
other = addnd(*[c[2] for c in cells if c[1] % 4 != 0])
say("A4 reading on the source's own link (4 | l)", frs(dep(same)))
say("A4 reading on another link (4 does not divide l)", frs(dep(other)))
# the same in the product model: other links unconditioned
prodA4 = [(Fr(DAYTAB["fired"][(l - 1) % 30][0]), Fr(DAYTAB["fired"][(l - 1) % 30][1])) if l % 4 == 0
          else (Fr(0), nf * HU1) for l in range(1, 61)]
say("A4 product model, l = 1..60", frs(sum(x[0] for x in prodA4) / sum(x[1] for x in prodA4)))

print("\n=== A5. the reading's root carried round the frame by the turn of four")
Lf = LAW["fired"]
A5a, A5b = [], []
for l in range(1, 31):
    A5a.append(addnd(*[RD.nd(tick(push(Lf, C4POW[i]), l)) for i in range(4)]))        # W^l C4^i s r
    A5b.append(addnd(*[RD.nd(push(tick(Lf, l), C4POW[i])) for i in range(4)]))        # C4^i W^l s r
say("A5 W^l C4^i: l=1,2,3,6,30", [frs(dep(A5a[l - 1])) for l in (1, 2, 3, 6, 30)])
say("A5 W^l C4^i over the frame (120)", frs(dep(addnd(*A5a))))
say("A5 C4^i W^l: l=1,2,3,6,30", [frs(dep(A5b[l - 1])) for l in (1, 2, 3, 6, 30)])
say("A5 C4^i W^l over the frame (120)", frs(dep(addnd(*A5b))))
# a law averaged over the group <W, C4> would be uniform (transitive): check that its pushforward closure is uniform
Lfl = Lf / Lf.sum()
for _ in range(400):
    Lfl = (Lfl + np.bincount(WPERM, Lfl, N) + np.bincount(C4P, Lfl, N)) / 3
say("A5 law spread by <W, C4> (400 rounds): max |240 p - 1|", float(np.abs(240 * Lfl - 1).max()))

# ================================================================== C: the partner is not fresh
print("\n=== C. both sides conditioned on their own last firing (product model, free flight)")
LF = [tick(LAW["fired"], l) for l in range(30)]          # index l mod 30 (0 = l = 30)
LN = [tick(LAW["not_fired"], l) for l in range(30)]
CT = np.empty((30, 30), object)
for l1 in range(30):
    for l2 in range(30):
        CT[l1, l2] = RD.nd(LF[l1], LF[l2])
say("C both fired, l1 = l2 = 1, 2, 3, 6, 30", [frs(dep(CT[l % 30, l % 30])) for l in (1, 2, 3, 6, 30)])
say("C both fired, day x day", frs(dep(addnd(*CT.ravel()))))
negs = sum(1 for x in CT.ravel() if x[0] < 0)
say("C both fired: cells with negative / zero departure, of 900", (negs, sum(1 for x in CT.ravel() if x[0] == 0)))
fx = addnd(*[RD.nd(LF[l1], LN[l2]) for l1 in range(30) for l2 in range(30)])
say("C reader fired, partner not fired, day x day", frs(dep(fx)))
# lag distribution of the crowd (run 2231, L = 8, K = 16, first meetings by ticks since own last link-0 firing)
rs = json.loads((HERE.parent / "run2231" / "results_fixedrho.json").read_text())
cnt = np.zeros(61, np.int64)
for r in rs:
    if r["L"] == 8 and r["K"] == 16:
        cnt += np.array([x[0] for x in r["first_l"][:61]], np.int64)
cnt[0] = 0
say("C crowd lag weights l = 1..6 (of l = 1..60)", [int(x) for x in cnt[1:7]] + [int(cnt[1:].sum())])
PL = np.zeros(N, np.int64)
for l in range(1, 61):
    PL += int(cnt[l]) * LF[l % 30]
say("C reader day mean, partner fired at crowd lags (l2 = 1..60)",
    frs(dep(addnd(*[RD.nd(LF[l1], PL) for l1 in range(30)]))))
say("C reader at crowd lags, partner at crowd lags", frs(dep(RD.nd(PL, PL))))
say("C reader at crowd lags, fresh partner", frs(dep(RD.nd(PL))))
# a stationary partner: its law averaged over all histories is uniform, and the numerator is linear in it
say("C partner averaged to the stationary (uniform) law: = the fresh-partner day mean",
    frs(dep(addnd(*[RD.nd(LF[l1], U) for l1 in range(30)]))))

# ================================================================== D: what 2231 fixed by hand
print("\n=== D1. the firing link: product model, every link the same machine (unchanged by construction)")
say("D1 one start, fired on link 0, read on link 0, over t0 and the day", frs(dep(addnd(*A3["fired"][0].ravel()))))
D1 = {}
for i in range(1, 4):
    acc = []
    for t0 in range(30):
        laws = one_start_post(t0, i, "fired")
        acc += [RD.nd(tick(laws[i], l)) for l in range(1, 31)]
    D1[i] = dep(addnd(*acc))
    say(f"D1 one start, fired on link {i}, read on link {i}, over t0 and the day", frs(D1[i]))

print("\n=== D2. the reader's root beta (the source still fires on theta)")
Lf_day = [tick(LAW["fired"], l) for l in range(1, 31)]
per_beta = []
tot_all = (0, 0)
for beta in range(N):
    rd = Reader(beta)
    nds = [rd.nd(L) for L in Lf_day]
    dm = addnd(*nds)
    per_beta.append((beta, dep(dm)))
    tot_all = addnd(tot_all, dm)
say("D2 reader beta = theta, day mean (check)", frs(dict(per_beta)[TH]))
say("D2 averaged over all 240 reader roots, day mean", frs(dep(tot_all)))
zeros = [b for b, d in per_beta if d == 0]
say("D2 reader roots with day mean exactly 0", len(zeros))
orbit = [int(WPOW[k][TH]) for k in range(30)]
RDS = {b: Reader(b) for b in orbit}
say("D2 reader over the W-orbit of theta (the day of theta), day mean",
    frs(dep(addnd(*[RDS[b].nd(L) for b in orbit for L in Lf_day]))))
say("D2 reader over the W-orbit of theta at fixed l = 1, 2, 3", [
    frs(dep(addnd(*[RDS[b].nd(Lf_day[l - 1]) for b in orbit]))) for l in (1, 2, 3)])
vals = sorted(float(d) for _, d in per_beta if d is not None)
say("D2 range of per-beta day means", (round(vals[0], 5), round(vals[-1], 5)))

print("\n=== D3. the reading's phase relative to the day")
say("D3 product model: the departure depends on the source's tick phase? (no: W permutes the uniform partner)",
    "no; only on l")
say("D3 one start: link-0 departure independent of t0", OUT["A3[fired] link-0 departure independent of t0 (every l)"])

print("\n=== D4. the source's partner not at equal weight (itself fired l2 ago)")
d4 = []
for l2 in range(30):
    La = source_law("fired", partner=LF[l2])
    d4 += [RD.nd(tick(La, l)) for l in range(1, 31)]
say("D4 source partner fired l2 ago, day x day", frs(dep(addnd(*d4))))
La = source_law("fired", partner=PL)
say("D4 source partner at crowd lags, day mean", frs(dep(addnd(*[RD.nd(tick(La, l)) for l in range(1, 31)]))))

print("\n=== D2'. the reader averaged over all 240 roots, per l; why; the two roots with day mean 0")
gsum = np.zeros(N, np.int64)
for b in range(N):
    gsum += Reader(b).g                                             # one reader at a time (memory)
say("D2' sum over all 240 readers of the numerator vector is 0 for every root (any law, any l)",
    all(int(x) == 0 for x in gsum))
say("D2' #{beta: |<r, beta>| = 1} for every r", sorted(set(int((np.abs(PROD[r]) == 1).sum()) for r in range(N))))
for b, d in per_beta:
    if d == 0:
        rd = Reader(b)
        say(f"D2' zero-mean reader root {b}: W-orbit size, (sigma, f), per-l departures l=1..6",
            (len(set(int(WPOW[k][b]) for k in range(30))), (int(SIG[b]), int(FSUM[b])),
             [str(dep(rd.nd(L))) for L in Lf_day[:6]]))

print("\n=== E (side). both wings of one source: the coincidence of two fresh-partner readings (integers, per cell)")
# per source pair (ra, rb), wing roots after the source; readings at lags lA, lB with independent fresh partners.
# E_c f(r, c) = 56 [|bit r| = 1] / 240; E_c P_eq = RD.h[r] / (240 D). Scaled: fI = 56 [..] * D, pI = RD.h (common 240 D).
FI = FIRE[RA, RB]
pa = np.where(FI, STH[RA], RA)
pb = np.where(FI, STH[RB], RB)
fI = ((np.abs(BIT) == 1).astype(np.int64) * 56 * RD.D)
pI = np.array([int(x) for x in RD.h], np.int64)
for cond, sel in (("any", np.ones(N * N, bool)), ("fired", FI), ("not_fired", ~FI)):
    cells = np.empty((30, 30), object)
    for lA in range(30):
        xa = WPOW[lA][pa[sel]]
        for lB in range(30):
            xb = WPOW[lB][pb[sel]]
            C = np.bincount(xa * N + xb, minlength=N * N).reshape(N, N)
            cf, cp = C @ fI, C @ pI                            # < 2e12: int64 safe; the outer dot in Python ints
            ef = sum(int(a) * int(b) for a, b in zip(fI, cf))
            ep = sum(int(a) * int(b) for a, b in zip(pI, cp))
            cells[lA, lB] = (ef - ep, ep)
    tot = addnd(*cells.ravel())
    say(f"E coincidence, source {cond}: cells (lA, lB) exactly 0, of 900", sum(1 for x in cells.ravel() if x[0] == 0))
    say(f"E coincidence, source {cond}: lA = lB = 1, 2, 3, 6, 30", [frs(dep(cells[l % 30, l % 30])) for l in (1, 2, 3, 6, 30)])
    say(f"E coincidence, source {cond}: day x day", frs(dep(tot)))

(HERE / "results.json").write_text(json.dumps(OUT, default=str, indent=1))
print("\ndone")
