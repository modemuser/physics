# Run 1784: does anything E10 adds fix the small complex amounts on the Higgs-shaped roots?

Exploration (the working rules, "Exploring"). Everything here is a lead or a question, never a result.
Folder checked free with `ls` before creating it. No network; no registry edits.

## Searched first

- `registry.py find E10 Coxeter Lehmer` (1 record at half the words: CRY-292, Lehmer's polynomial and the E10 day in Lean);
  `find level frame exchange` (0); `find billiard` (34: CRY-080, 265, 297, 302, 306, 313, 317, 320, 325, 327, 330, 331, 333, 337,
  340, 341, 361, 364, 365, 371, 375, 377 and older); `find tenth reflection level` (0); `find level one roots meet stack` (0);
  `find unit circle eigenvalues Coxeter` (0); `find Higgs side amounts E10 level` (0).
- `seen.py E10 Coxeter Lehmer` (only CRY-292); `seen.py level frame exchange billiard`, `seen.py Higgs amounts E10`,
  `seen.py Lehmer eigenvalues resolvent`, `seen.py tenth mirror frames a day`, `seen.py level frame symmetric amount`: nothing.
- Read in full: run 1783 (lab notes, `lib83.py`, `candidates.py`, `pinned.py`, `chance.py`, `stackslope.py` and outputs,
  `needed_summary.txt`), run 1781 (lab notes, `stack.py`), run 1780 `base.py` (the hub order, the nine-mirror tick), run 1782
  (lab notes head, `lib.py`), run 1779 `common.py` (E8, `Tvec`, the Higgs roots); spine `e10-billiard.md`, `frames-stack.md`,
  `coxeter-above-e8.md`; records CRY-847, 846, 845, 035, 044, 241, 552, 559, 830, 831, 835, 836, 265, 781, 306;
  `notes/literature/pdg-ckm-2026.md`.
- Known and used, not re-derived: E10's lattice $II_{9,1}$, vectors $(x,L,f)$, $\langle v,v\rangle = x\cdot x-2Lf$; the tenth
  reflection $s_{10}:(x,L,f)\mapsto(x,f,L)$, its root $(0,1,-1)$ (CRY-035, 241); a stack root $(\alpha,0,n)$ meets the level-one
  root (place) $(x,1,\tfrac12x\cdot x-1)$ iff $\alpha\cdot x = n-1$ (from $\langle(\alpha,0,n),(x,1,f)\rangle=\alpha\cdot x-n$, CRY-831);
  the day on the web $(x,L,f)\mapsto(x+LT,L,f+x\cdot T+15L)$ (CRY-836); $T_{10}$ satisfies Lehmer's polynomial, a boost of
  rapidity $\log\lambda_{10}$ times rotations on a positive 8-plane (CRY-265, 781); the billiard's wall rates (CRY-306: they track
  E9's marks, with the tenth wall's rate 1.5 to 3.5 per cent depending on the bounce rule).
- Not found anywhere: any amount, count or matrix element on the Higgs-shaped roots computed at E10; any use of the unit-circle
  eigenvalues of $T_{10}$.

## Measured values used

- Quark masses as run 1783 (PDG service, in `../run1783/pdg/`): mixed-scale ratios $m_u/m_t = 1.2514\times10^{-5}$,
  $m_c/m_t = 7.375\times10^{-3}$, $m_d/m_b = 1.1228\times10^{-3}$, $m_s/m_b = 2.2193\times10^{-2}$; log tolerances 0.2, 0.05, 0.1, 0.08.
- Mixing from `notes/literature/pdg-ckm-2026.md` (PDG 2026 review, read at source): $|V_{us}| = 0.22517(68)$,
  $|V_{cb}| = 0.04189(^{+81}_{-69})$, $|V_{ub}| = 0.003763(^{+88}_{-83})$, $J = 3.16(^{+13}_{-11})\times10^{-5}$, $\delta = 1.154(25)$.
- Two scorings: **W** (wide; run 1782's tolerances, log: $|V_{us}|$ 0.005, $|V_{cb}|$ 0.03, $|V_{ub}|$ 0.05, $J$ 0.05; new central
  values; 8 residuals) and **P** (the review's own errors, asymmetric, as log tolerances; masses as before; plus $\delta$ with 0.025;
  9 residuals). $|J|$ and $|\delta|$ are the targets (the sign is the convention of the day, CRY-845). A hit: every residual within 2.
- Charged leptons as run 1783 (electron on its Koide branch, $(S_e,R_e) = (1.4999901, 0.2778487)$).

## Predictions (written BEFORE computing)

- PR (re-score): under W the islands move by about their own width (the centres moved by 0.4 to 1.5 per cent in the angles, J by
  2.6 per cent); under P with its tolerances 1.5 to 2 times tighter the islands shrink to a quarter or less and may vanish for one
  of the two; the five best candidates of run 1783 stay at $\chi^2 \gtrsim 100$ under W and several hundred under P.
- P3a (exact, by hand, written now): the meeting count of the stack root $(h,0,F)$ with the level $\pm1$ roots at frame nought
  (the 240 places $x$ a root, at levels $+1$ and $-1$) is $N(F) = C(F-1)+C(F+1)$ with $C(k) = \#\{x : h\cdot x = k\}$
  $= 1, 56, 126, 56, 1$ for $k = 2,\dots,-2$. So $N(F) = 127, 112, 127, 56, 1$ at $F = -1, 0, 1, 2, 3$: **even in $F$ (a fold at
  $F = 0$), the same for every root (only $F$ enters), real, and of order-one size**: no hit.
- P2 ($T_{10}$ spectrum): the shares of a frame-nought root in the four rotation planes differ by order one between roots and are
  not a function of $F$ alone; the positive-frequency sums have phases of order one radian (the angles $\theta_k$ spread over
  $(0,\pi)$); with the root at its frame $F$ (or level $F$) the shares are quadratic in $F$ (through $\Pi_k\delta$), so a fold, but
  of order-one size. No hit; amounts 30 per cent or more from equal.
- P1 (balance on E10's roots in a cut-off box): the meetings at E10 (inner product $-1$) are blind to the frame, so the count
  mixes all frames of the box; with the frame momentum on the source the amounts depend on the cutoff and do not converge for
  $K \le 3$; within one cutoff the amounts on the six roots are a function of $F$ only up to the tick's breaking; no hit.
- Overall: **(c) nothing of the right kind at E10**: E10 gives evenness (from the level-frame exchange and the $\pm$ level
  symmetry) but at order-one size, and its genuinely complex numbers (the unit-circle eigenvalues of $T_{10}$) come with order-one
  phases. My chance of a hit on the pinned values: one in thirty. Chance that E10 gives an even, fold-like dependence on $F$ of
  ANY size: about 0.7 (P3a says yes for counts); of the needed size (5 per cent): 0.1.
- The coordinator's prediction, to be scored: "E10 supplies the fold (an even dependence on F, through the exchange of level and
  frame number) with probability about one half; a hit on the pinned values with probability one in ten to one in twenty."

## The candidate list (written BEFORE any score; the look-elsewhere count)

Each candidate gives six complex amounts on the six Higgs-shaped roots (up sides (12),(13),(23): $F = 1,0,-1$; down sides:
$F = 3,2,1$); each quark sector keeps its $(A,\delta)$ (masses held exactly, then polished), scored under W and P.

1. **Balance on E10's roots in a box** $|L|+|f| \le K$, $K = 1, 2, 3$ (5522, 6482, about 34300 roots). Meeting spread $A$:
   mean over the roots of the box with inner product $-1$ (E10's own meeting, $W(E10)$-invariant up to the cut). Ticks:
   (t1) the stack's day then the tenth reflection, $s_{10}\circ T_9^{30}$; (t2) one turn of the ten reflections
   $T_{10} = s_{10}T_9$ (hub order of the nine, then $s_{10}$). A count carried out of the box is lost. Rules: (ii-a)
   $c = A\,\mathcal T c + s$, (ii-b) $c = \mathcal T A c + s$. Sources (run 1781's S3, the matter of copies 1 to 3, mean-free):
   (s1) $\sigma(\alpha)z^n$ on the stack roots $(\alpha,0,n)$ of the box; (s2) the same plus its image under $s_{10}$,
   $\sigma(\alpha)z^n$ on $(\alpha,n,0)$. $z = e^{2i/3}$ (CRY-677's frame momentum, the only one on the map: put in, as in run 1781).
   Reading: the count at $(h,0,0)$; complex, modulus, real. $2\times2\times2\times3 = 24$ tables per cutoff, 72 in all.
2. **The spectrum of $T_n$** ($n = 10, 11, 12$; hub order of the nine, then $s_{10}, s_{11}, s_{12}$): $\Pi_k$ the projection
   (orthogonal for the form) onto the real plane of the pair $e^{\pm i\theta_k}$, $\theta_k\in(0,\pi)$ (eigenvalue $-1$ at
   E11 with weight one half), $q_k(v) = \langle \Pi_k v, \Pi_k v\rangle$. Amounts (a) $\sum_k e^{i\theta_k}q_k(v)$, the
   positive-frequency part of $\langle v, T v\rangle$; (b) $\sum_k q_k(v)/(1-e^{i\theta_k})$, the count carried by the turning
   part (the Cesàro sum of $\sum_t T^t$). Vectors $v$: (frame 0) $(h,0,0)$; (frame F) $(h,0,F)$, the root after one day;
   (level F) $(h,F,0)$, its image under the tenth reflection. $2\times3 = 6$ per storey, 18 in all.
3. **Meeting counts at E10** of $(h,0,F)$ with level-$\pm1$ roots: (a) at frame nought (480); (b) with $|f|\le1$ (the 480,
   the two $(0,\pm1,\mp1)$, the $2\times2160$ of square four); (c) as (b), each partner weighted by $z^{f}$ (complex). 3 tables.
4. **The billiard**: no observable that gives a number to a root without a chosen function (the wall rates are a 10-vector,
   and the tenth wall's rate depends on the bounce rule, CRY-306). Not defined, not scored.
5. Nothing else found in the records that is a function of a root's frames a day and not linear in it, beyond 1 to 3.

Total scored: 72 + 18 + 3 = 93 tables (counted as 93 candidates for the look-elsewhere).

## Results

Scripts (this folder, `.venv/bin/python`): `lib84.py` (scoring W and P on top of run 1783's `lib83.py`, imported unchanged;
$\delta$ of the standard parametrisation, checked on the PDG matrix: 1.15400 and $J = 3.1594\times10^{-5}$), `rescore.py`,
`chance84.py`, `c1scan.py` and `cscanW.py` (the linear class on a 0.002 grid), `e10.py` (E10 to E12 in simple-root
coordinates; checks: form $x\cdot x-2Lf$, $s_{10}$ swaps level and frame, the hub day sends $(h,0,0)$ to $(h,0,\langle h,T\rangle)$,
$T_n$ keeps the form; all passed), `evalc.py` (one candidate: both scorings, electron, invariants, shape), `spectral.py`
(candidates 2 and 3), `box.py` (candidate 1, `box.py K`), `summary.py`, outputs `*_output.txt`, `*.json`.
Every number numeric (double precision, full diagonalisation) unless marked exact.

### 0. The change of targets (numeric)

| candidate (run 1783) | old $\chi^2$ | W: $\chi^2$ (8) | P: $\chi^2$ (9, with $\delta$) | $\lvert V_{us}\rvert, \lvert V_{cb}\rvert, \lvert V_{ub}\rvert$ (W) | $\delta$ (W) |
|---|---|---|---|---|---|
| $1+\tfrac i4F$ | 106.7 | 112.3 | 2078 | 0.2243, 0.0407, 0.00617 | 2.44 |
| $1+(e^{i\kappa/3}-1)F$ | 109.1 | 130.7 | 980 | 0.2251, 0.0305, 0.00429 | 1.79 |
| $1+\tfrac{2i}9F$ | 118.5 | 139.4 | 1833 | 0.2251, 0.0313, 0.00509 | 2.15 |
| $1+i\sin(2/9)F$ | 126.8 | 149.5 | 1541 | 0.2251, 0.0307, 0.00504 | 2.13 |
| $1+\tfrac{2\pi i}{30}F$ | 211.2 | 242.2 | 1548 | 0.2252, 0.0274, 0.00476 | 2.03 |
| island $c_1 = -0.0110+0.2525i$ | 2.45 | 4.02 (max 1.42: still a hit) | 982 ($\delta$ $+24\sigma$) | 0.2252, 0.0414, 0.00404 | 2.19 |
| island $c_2 = +0.0298+0.2843i$ | 1.10 | 1.29 (max 0.93) | **2.27** (max 0.93) | 0.2251, 0.0413, 0.00376 | **1.173** |

Re-located (least squares over $c$ with $(A,\delta)$ per sector): under W $c_1 \to -0.01167+0.25374i$ ($\chi^2$ 3.42),
$c_2\to+0.03037+0.28784i$ ($\chi^2$ 0.41). Under P: **island $c_1$ is gone** (grid $\mathrm{Re}\,c\in[-0.06,0.06]$,
$\mathrm{Im}\,c\in[0.22,0.32]$, step 0.002: the best point within 0.02 of $c_1$ has $\chi^2 = 624$, $\delta = 1.63$); **island $c_2$
survives** at $c = 0.03022+0.28733i$ ($\chi^2 = 0.59$, $\delta = 1.159$), width below 0.001 in $\mathrm{Re}\,c$ and $\pm0.0025$ in
$\mathrm{Im}\,c$. Grid hits: 15 under W, 3 under P (all in island $c_2$). Seen, not predicted: the two islands are the two
branches of $\delta$ ($\sin\delta$ alike, $\cos\delta$ of opposite sign): with $\delta$ not a target (W) island $c_2$ gives
$\delta = 1.17$, 0.7 standard deviations from the review's 1.154, and island $c_1$ gives 2.18. The measured $\delta$ picks $c_2$.
($c$ is fitted; this is a consistency of the linear class, not a prediction.)

Chance level (numeric, `chance84.py`, run 1783's random near-equal tables): **W: 4 hits in 10000 ($4\times10^{-4}$, best $\chi^2$ 3.4);
P: 0 in 10000** (best $\chi^2$ 44.8; 95 per cent bound $3\times10^{-4}$; from the island ratio 3/15, about $8\times10^{-5}$).

### 3. Meeting counts at E10 (exact)

A stack root $(h,0,F)$ meets a root at level $+1$, $(x,1,f)$, iff $h\cdot x = F-1$, and one at level $-1$, $(x,-1,f)$, iff
$h\cdot x = -F-1$. With $C(k)=\#\{x\in\text{240}: h\cdot x=k\}$ (1, 56, 126, 56, 1 for $k = 2..-2$):
$$N_a(F) = C(F-1)+C(F+1) = 127,\ 112,\ 127,\ 56,\ 1 \quad (F = -1,0,1,2,3),$$
the same for all 240 roots at each $F$ (checked over all 240, exact): **even in $F$ exactly, a function of $F$ alone, a fold at
$F=0$ (a minimum, $N(\pm1)/N(0) = 1.134$) and zero for $|F|\ge4$.** With the partners of square up to four ($|f|\le1$):
$N_b = 1010, 1264, 1010, 632, 127$ (now a maximum at $F=0$, ratio 0.799). Weighted by $z^{f}$: $N_c(\pm1) = 820.94\pm388.95i$,
$N_c(0) = 1017.34$, $N_c(2) = 508.67+356.18i$, $N_c(3) = 100.02+77.91i$ (phases 0.44 to 0.66 rad). Where the evenness comes from:
the two levels $\pm1$ enter alike ($x\to-x$ is in $W(E8)$ and exchanges the two conditions); the tenth reflection is what turns the
stack's frame $F$ into a level, $s_{10}(h,0,F) = (h,F,0)$. Scores: W $\chi^2$ 18510 to 30693, P 72480 to 93167: far.
Real counts (a), (b) are excluded for the electron anyway (CRY-846).

### 2. The spectrum of $T_n$ (numeric; the integer matrices exact)

Turning angles $\theta_k/\pi$: E10 0.34897, 0.59443, 0.76255, 0.89230 (Lehmer's unimodular roots; $\lambda = 1.176281$);
E11 0.30885, 0.53187, 0.72041, 0.82234 and $-1$; E12 0.27654, 0.47985, $\tfrac23$, 0.78238, 0.91058 ($\lambda$ 1.230391, 1.261231).
Plane shares $q_k(v)$ of a frame-nought Higgs root are of order one and differ between roots by order one (e.g. E10: 0.09 to 1.77);
with the root at frame $F$ or level $F$ they grow quadratically in $F$ (through $\Pi_k\delta$): at $F = 3$ the share in the first plane is
6.35 (E10), 12.3 (E11), 16.3 (E12).

| candidate | spread (mod, phase rad) | W $\chi^2$ | P $\chi^2$ | best $\lvert V\rvert$ (W) |
|---|---|---|---|---|
| E10 frame 0 (b) $\sum q_k/(1-e^{i\theta_k})$ (best of the 18) | 0.10, 0.25 | 3228 | 14247 | 0.210, 0.058, 0.034 |
| E12 frame 0 (b) | 0.15, 0.22 | 3739 | 10228 | 0.219, 0.053, 0.023 |
| E10 level F (a) $\sum e^{i\theta_k}q_k$ | 0.48, 0.37 | 5694 | 28149 | 0.221, 0.140, 0.082 |
| the other 15 | up to 0.99, 0.88 | 5967 to 28339 | 20972 to 103971 | |

Amounts relative to the root at rest are 0.69 to 18 in size, phases 0.2 to 1.6 rad. **One exact coincidence explained:** at frame
nought the up side (12) and the down side (23) (both $F=1$) get identical shares at E10, E11 and E12 because one tick carries the one
root to the other: $T_{10}(r^+_{12},0,0) = (r^-_{14},0,0)$ (exact, integer; it is the nine-mirror tick with frame step nought, which
$s_{10}$ fixes). The shares are constant on $T_n$-orbits and even under $v\to-v$; they are not a function of $F$ (at E10, 8 distinct
share vectors at $F=\pm1$, 7 at $F=0$).

### 1. The balance on E10's roots in a box (numeric; residuals below $10^{-13}$)

Box sizes: $K=1$: 1200 roots (degree in the box 280 to 295); $K=2$: 6482 (480 to 1656); $K=3$: 34322 (1275 to 13920; 62.6 million
ordered meeting pairs). The tick keeps in the box: $s_{10}\circ$day 264, 670, 1140 roots; $T_{10}$ 716, 2858, 11346.
The counts on the Higgs roots sit near the source's value $-0.2$ (the mean-free S3 at a non-matter root) and **converge, as the cut
grows, to equal amounts**: the largest departure from the sector mean, complex reading:

| construction | $K=1$ (mod, phase) | $K=2$ | $K=3$ | W $\chi^2$ at $K=1,2,3$ |
|---|---|---|---|---|
| $s_{10}\circ$day, ii-a, s1 (= s2) | 0.0095, 0.0088 | 0.0034, 0.0011 | 0.0010, 0.0008 | 2942, 14359, 17210 |
| $s_{10}\circ$day, ii-b, s1 | 0.086, 0 | 0.029, 0 | 0.012, 0 | 4521, 5914, 14626 |
| $s_{10}\circ$day, ii-b, s2 | 0.097, 0.0086 | 0.022, 0.015 | 0.015, 0.003 | 1047, 3690, 13587 |
| $T_{10}$, ii-a, s1 | 0.166, 0.0085 | 0.026, 0.0047 | 0.0033, 0.0011 | 20608, 16124, 16447 |
| $T_{10}$, ii-a, s2 | 0.134, 0.022 | 0.024, 0.0069 | 0.0027, 0.0022 | 1599, 3005, 18321 |
| $T_{10}$, ii-b, s1 | 0.132, 0.0009 | 0.031, 0.0009 | 0.0051, 0.0003 | 1480, 14233, 16126 |
| $T_{10}$, ii-b, s2 | 0.102, 0.0027 | 0.025, 0.0064 | 0.0038, 0.0014 | 9638, 12442, 17734 |

The departures fall by a factor 3 to 8 per step of the cut, roughly as the inverse of the meeting degree: E10's meetings (inner product
$-1$) are blind to the frame, so each root averages over a set that grows without bound and the count tends to its own source plus a
uniform mean. **Even in $F$? No**: on the up triangle the odd part $|\varphi(1)|-|\varphi(-1)|$ exceeds the even part in most
constructions (e.g. $K=3$, $s_{10}\circ$day ii-a: $|\varphi(-1)|,|\varphi(1)| = 1.0014, 0.9996$; $T_{10}$ ii-a s1: 1.0051, 1.0002).
Fold (second difference at $F=0$, modulus): $-0.010, +0.002, +0.001$ (day, ii-a, $K=1,2,3$); $+0.318, +0.042, +0.005$ ($T_{10}$, ii-a);
it shrinks with the cut. Phases: below 0.022 rad, shrinking with the cut. With the tick $T_{10}$ the amounts are not one function of $F$
($|\varphi_u(12)-\varphi_d(23)|$ up to 0.58 at $K=1$); with $s_{10}\circ$day they nearly are (0.02, 0.005, $3\times10^{-5}$).
Best of the 72: W $\chi^2 = 1027$ ($K=1$, $s_{10}\circ$day, ii-b, s2, real reading), P $\chi^2 = 1302$ (same, complex). No hit.

### All 93 together (`summary_output.txt`, `best_output.txt`)

**Hits: 0 under W, 0 under P.** Best per kind (W / P): C1 1027 / 1302; C2 3228 / 10228; C3 18510 / 72480. The electron (size from the
root at rest) is held by none: run 1783's conditions $\tfrac12\sum|\varphi_d|^2 = S_e$, $R=R_e$ miss by $\Delta S$ from $-1.05$ to $+207$
($-0.37$ for the best C1); with the size free (Koide's $Q$ held) the near-equal C1 tables leave the electron's ratios within 1 to 50 per
cent, not within $10^{-4}$.

The shape beside the needed one (amounts relative to the root at rest; needed: run 1783's medians):

| $F$ | $-1$ | $0$ | $1$ | $2$ | $3$ | phases |
|---|---|---|---|---|---|---|
| needed $\lvert\varphi\rvert$ (median) | 0.998 | 1 | 0.973 | 0.988 | 1.038 | 0.02 to 0.05 |
| needed fold table (quadratic class, $p$ free) | 1.041 | 1 | 1.015 | 1.085 | 1.210 | $-0.047$ to 0.021 |
| C3 (a) meeting count, frame 0 (exact) | 1.134 | 1 | 1.134 | 0.500 | 0.009 | 0 |
| C3 (b) meeting count, $\lvert f\rvert\le1$ (exact) | 0.799 | 1 | 0.799 | 0.500 | 0.100 | 0 |
| C3 (c) weighted by $z^f$ | 0.893 | 1 | 0.893 | 0.610 | 0.125 | $\pm0.44$ to 0.66 |
| C1 $K=2$, $s_{10}\circ$day, ii-b, s2 | 0.990 | 1 | 0.989 | 0.986 | 0.955 | $\le 0.016$ |
| C1 $K=3$, same | 0.999 | 1 | 0.999 | 1.000 | 1.021 | $\le 0.006$ |
| C2 E10 frame 0 (b) (per root; not a function of $F$) | 1.222 | 1 | 1.145 | 1.004 | 1.145 | 0.25 to 0.52 |

## Predictions scored

- PR held: the five best of run 1783 stay above 100 under W (112 to 242) and at 980 to 2078 under P; the islands move by about their
  width under W; under P one island vanishes (c1) and the other (c2) shrinks (grid hits 15 to 3). Not predicted: the two islands are
  the two branches of $\delta$, and the measured $\delta$ selects $c_2$.
- P3a held, exact (127, 112, 127, 56, 1; only $F$ enters; even).
- P2 held: order-one shares and phases (0.2 to 1.6 rad), not a function of $F$; quadratic growth with $F$ at frame or level $F$. Not
  predicted: the up (12) and down (23) roots are one tick apart, so they share all spectral data.
- **P1 failed in its letter:** the box amounts do converge as the cut grows, but to equal amounts (the departures fall as about the
  inverse meeting degree), not to a shape; within each cut they are not even in $F$.
- Overall (c) held: no hit (0 of 93 under both scorings), as I gave 29 to 1.
- **The coordinator's prediction:** "E10 supplies the fold with probability about one half": **in the sense needed (an even dependence
  of a few per cent near $F=0$) it did not.** E10 does supply an exactly even function of $F$, the meeting count with the places at
  levels $\pm1$, through the tenth reflection's exchange; but it is of order one (13 per cent at $F=\pm1$), real, and collapses at
  $F = 2, 3$ (0.5, 0.009) where the needed table is near 1. The balance is not even and fades with the cut. "A hit with probability one
  in ten to one in twenty": no hit, which that prediction itself made the likelier outcome.

## The count and the verdict

Candidates tried: 93 (72 balances, 18 spectral, 3 counts); all were listed before any score; none added after. Expected chance hits,
taking every table as a random near-equal one (an over-estimate: the C2 and C3 tables are far from equal): $93\times4\times10^{-4}
= 0.04$ (W) and $93\times8\times10^{-5}\approx0.007$ (P). Found: 0 and 0.

**Verdict: (c), nothing of the right kind at E10.** What E10's own numbers look like instead:
1. **Counts** of meetings between a stack root and the places at levels $\pm1$ are exact integers, even in $F$ and a function of $F$
   alone, $N(F) = C(F-1)+C(F+1)$: the right symmetry, at the wrong size (order one, not 5 per cent) and the wrong shape at $F\ge2$
   (they fall to nought where the needed amounts rise). Real, so excluded for the electron by CRY-846 in any case.
2. **The unit-circle part of $T_{10}$** gives the genuinely complex parameter-free numbers above E9, but its phases are fractions of a
   turn (0.35 to 0.89 of $\pi$) and its shares differ by order one between roots: amounts 15 to 1700 per cent from equal, phases of
   tenths of a radian, constant on $T_{10}$-orbits, not functions of $F$.
3. **A balance** carried by E10's ticks, with E10's own (frame-blind) meetings, washes out: in a growing box the count on every root
   tends to its source plus a common mean; the small phases it has (0.01 to 0.02 rad at $K=1$) are the source's $z^n$ diluted, as on
   the stack, and they shrink with the cut. Any size of "a few per cent" here is a choice of cutoff, not forced.

Which property failed, and could E11 or E12 change it: the size (all three kinds) and the small phase (kind 2). At E11 and E12 the
spectral pieces computed here keep order-one angles and order-one shares (the new finite-order pieces, $-1$ at E11 and
$e^{\pm2\pi i/3}$ at E12, are whole fractions of a turn); the counts above E10 gain more levels and stay integer counts with order-one
ratios. A phase of a few hundredths with an amount of a few per cent looks, from here, like a small number times a small number (as
the stack's $z^{-f}$ acting on a few-per-cent count in run 1781, there linear in $F$), not like anything E10 adds by itself. A lead,
not a result.

## Slips

- `box.py` first called a real sparse LU on a complex source (type error); fixed by solving real and imaginary parts, before any number.
- `rescore.py`'s re-location of island $c_1$ under P walked away (from $\chi^2$ 982 to 4409); replaced by the grid of `c1scan.py`.
- My K = 1 box size in the plan (5522) was for $|L|,|f|\le1$; the box used, $|L|+|f|\le K$, has 1200 roots at $K=1$ (the counts listed
  in the candidate list for $K = 2, 3$ were right).
- `rescore.py` matched run 1783's "best five" by $\chi^2$ value; the first is listed under its other name in `candidates.json`
  ($\sqrt{1+F^2/16}\,e^{i\arctan F/4}$, which equals $1+iF/4$).

## Limits

- One order of the reflections (the hub order of the nine, then $s_{10}, s_{11}, s_{12}$); for frame-nought vectors the place of $s_{10}$
  does not matter, for frame $F$ it is the same as moving to level $F$ (both done).
- The balance uses E10's meeting (inner product $-1$), the mean over meetings inside the box, and loses counts carried out; run 1781's
  frame-local meeting is not E10-invariant and was not extended. Cuts up to $K=3$.
- $z = e^{2i/3}$ is CRY-677's frame momentum (put in, as in run 1781). The source is run 1781's S3, mean-free.
- The billiard (candidate 4) was not scored: no root-valued observable without a chosen function.
- Masses as squares of eigenvalues, left rotations, hop weighting (runs 1778 to 1783); mass ratios at mixed scales; no running;
  names (u, d, e, copies as generations) put in (CRY-013). Neutrinos and lepton mixing not touched (no hit to carry over).
