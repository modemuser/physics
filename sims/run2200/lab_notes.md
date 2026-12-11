# run2200: put-ins out of run 2194's magic numbers (the ratio, the surface, the size)

Written 9 Dec 2026 (a sub-agent to a brief). Folder `sims/run2200/` (checked free with `ls -d`, created at once).
Nothing outside the folder written; run 2194's `run.py` (and through it 2191's, 2187's, 2185's and 1933's code) imported
read-only; 2194's result files read for comparison. No commit, nothing in `registry/`, no paper touched.

Files: `predictions.md` (before any computation), `run.py` (`exact`, `scan`, `analyse`), `match_fold.py` (the fold whose
best logistic is the share of 2194), `exact_out.txt`, `match_fold_out.txt`, `batchA.sh` to `batchC.sh` (+ `chain*.sh`),
`outA.txt` to `outC.txt` (batch stdout), `err*.txt` (/usr/bin/time), `res_*.json` (every level of every run),
`out.txt` (everything re-read by `run.py analyse`, plus the exact part).

## 1. Searched first

- `registry.py find`: "Woods-Saxon share alpha", "modem share nucleus well", "spin-orbit alpha omega", "scalar vector
  ratio" (nothing); "Woods-Saxon" (CRY-493 parked, CRY-1993, CRY-1994), "magic numbers" (CRY-158, CRY-491, CRY-1868,
  CRY-1977, CRY-1981, CRY-1992, CRY-1994), "Yukawa" (old parked targets only), "fish-eye" (CRY-1999), "mass angle phase per
  tick", "nuclear surface" (nothing). `seen.py`: "Woods-Saxon" (CRY-1993/1994 and their lines), "scalar vector nucleus"
  (nothing), "magic" (H-104, H-105).
- Read: run 2194 (lab_notes, out.txt, run.py), records CRY-1993 (with the hostile-read open note), CRY-1994, CRY-1978,
  CRY-1868, CRY-1999, diamond H-104, `notes/hostile-read-2026-12-09-night.md` (magic-number section).
- Nothing on file reads the nuclear well as the modem's share or asks what fixes g_v/g_s, a/R or R. NEW relative to
  CRY-1993: (1) five candidate ratios from the modem tested on the same well; (2) the surface: the share against a folded
  Yukawa, exactly, and the hostile read's "fold clears only 2, 8, 28" traced; (3) each closure in its own well of size
  R ~ A^(1/3) (2194 read all closures in one fixed well).

## 2. Model (unchanged from 2194) and what was tested

    H = P [ (w(q) - m) - g_s f X + g_v f ] P ,   g_v = r_v g_s ,   (g_s - g_v) f(0) = D ,   m = pi/4, M = tan m = 1,

control B (run 2185's four-component step) on the positive-energy spin-1/2 bands, momentum space, cut qc; net units
(cube side 2). The spin-orbit split is not added: it comes out of the step (2187, 2194). B was used throughout because
the walk A4 reproduced B to 1.5 per cent in 2194 and A4 at 2194's size needs 1.5 GB (limit here 1 GB); one A4 check at a
small well (batch C).

Modem shares: alpha = (1 - tanh phi)/2, omega = (1 + tanh phi)/2, u = omega - alpha = tanh phi = sin theta,
cos theta = sech phi = 2 sqrt(alpha omega).

## 3. Results

### 3.1 The share and the well (sympy, exact; `exact_out.txt`)

    1/(1 + e^{(r - R)/a}) = alpha(phi),  phi = (r - R)/(2a)                 (the Woods-Saxon profile is the share)
    d alpha/d phi = -2 alpha omega,  4 alpha omega = sech^2 phi = cos^2 theta,  d alpha/dr = -(alpha omega)/a

so the spin-orbit's (1/r) dV/dr is (V0/(a r)) alpha omega. In the eigenbasis of the mass operator X the binding is
a pair of phases per tick: Sigma = V + S = -(g_s - g_v) f on X = +1 (the central binding), Delta = V - S = (g_s + g_v) f
on X = -1 (what drives the spin-orbit); the window r_v in [0.8, 0.85] is exactly Delta/|Sigma| in [9, 37/3].
(Proven by hand and checked in sympy.)

### 3.2 Test 1: candidate ratios from the modem (computed exactly; closures computed in digits)

Values at the 2/9 point (alpha = 1/3, omega = 2/3) are a GUIDE: nothing here puts the binding at that point.

| candidate | reading | r_v at 2/9 | in 0.8-0.85 | closures over 1.5 x mean (gap/mean) on 2194's well (R 24, a 2.4, D 0.10, L 96) |
|---|---|---|---|---|
| K1 | \|Sigma\| : Delta = alpha : omega, i.e. g_s = c(alpha + omega) = c, g_v = c(omega - alpha): r_v = u | 1/3 | no | 2 (2.7), 8 (3.1), 20 (2.3), 40 (2.0); 28 at 0.29, 50 at 0.44 |
| K2 | scalar ~ cos theta, vector ~ sin theta: r_v = tan theta | sqrt2/4 = 0.354 | no | 2, 8, 20, 40 (1.9); 28 at 0.30, 50 at 0.46 |
| K5 | r_v = omega | 2/3 | no | 2, 8, 20 (2.0); 82 at 1.45, 40 1.3, 50 1.1, 28 0.72 |
| K4 | r_v = 4 alpha omega = cos^2 theta | 8/9 = 0.889 | no | 2 (2.3), 8 (1.9), 28 (2.0); 20 at 0.83; 50 is the last bound count (1g9/2 below 2p1/2), its gap not measured |
| K3 | r_v = cos theta = 2 sqrt(alpha omega) | 2 sqrt2/3 = 0.943 | no | 2 (1.9), 14 (1.7); 28 at 1.2, 8 at 1.0; the 1f7/2 below the 2s and 1d3/2 (20 not a boundary) |
| K6 | one field, two densities, one coupling (Walecka pair, equal strengths) | V/\|S\| = rho_B/rho_s > 1 | no | no binding (by hand, not run) |

Splits Delta_f/hw: 0.083 (1/3), 0.215 (2/3), 0.710 (8/9); Delta_d/hw 0.806 at 0.943. None of the candidates, at the
2/9 point, lands in the window: so the ratio stays PUT IN. K1 is the one with a structural reading (the scalar is the
One, alpha + omega; the vector is the difference of the shares; on the two X-halves the binding phases stand as
alpha : omega). It would land in the window only at u in [0.8, 0.85], i.e. alpha in [3/40, 1/10], e^(2 phi) in
[9, 37/3]; the left edge u = 4/5 is phi = ln 3 (cos theta = 3/5, the 3-4-5 point). That is a GUIDE (a number that
fits), not a result: nothing here puts the binding at phi = ln 3.

### 3.3 Test 2: the surface; folded Yukawa against the share (exact where stated)

Planar limit (R >> range), exact (sympy):
- a sharp edge folded with the normalised Yukawa mu^2 e^{-mu r}/(4 pi r) is the Laplace profile 1 - e^{mu x}/2 (x < 0),
  e^{-mu x}/2 (x > 0) (the Yukawa's 1D projection is (mu/2) e^{-mu |x|}, sympy);
- the share alpha(x/2a) is a sharp edge folded with the 1D kernel alpha omega / a = sech^2(x/2a)/(4a), whose 3D parent is
      G(r) = -(1/2 pi r) d/dr [alpha omega / a] = (1/(2 pi a^2 r)) sum_n (-1)^(n+1) n^2 e^{-n r/a}
  (closed form q(1 - q)/(1 + q)^3, q = e^{-r/a}, sympy), finite at r = 0 (G(0) = 1/(16 pi a^3)): a tower of Yukawas at
  masses n/a with weights (-1)^(n+1) 2 n^2, of which the first is the Yukawa of mass 1/a with weight 2.
  So the share's surface is NOT a single folded Yukawa; it is a regularised one (no 1/r core).
- The best single a for a Yukawa of mass mu (a mu =): slope at the surface 1/2; 10-90 thickness ln5/ln9 = 0.7325;
  surface width sigma sqrt6/pi = 0.7797; least squares 0.6974; tail 1. The smallest max |difference| is 0.025 (least
  squares; at the sigma match 0.042). Computed in digits.
Sphere (exact profile; continuity of value and slope and (Lap - mu^2) f = -mu^2 inside, 0 outside checked in sympy):
- 2194's fold (range 2.4, sphere 24): best logistic R_h = 23.62, a = 1.71 (0.71/mu), max |diff| 0.032; its surface is
  30 per cent sharper and its half-point 0.4 further in than the Woods-Saxon d = 2.4 it was compared with.
- The fold whose best logistic is exactly R_h = 24, a = 2.4: mu = 0.2989 (range 3.346 = 1.394 a), sphere 24.698
  (`match_fold_out.txt`); it differs from the share by at most 0.035 (at r = 23.3).

On the walk's control (B, L 96, D 0.10; gap/mean | gap/hw at 2, 8, 20, 28, 50):

| well | r_v | 2 | 8 | 20 | 28 | 50 |
|---|---|---|---|---|---|---|
| share (WS) 24, 2.4 (2194) | 0.8 | 2.67 \| 0.79 | 2.66 \| 0.79 | 1.65 \| 0.49 | 1.29 \| 0.38 | 1.89 \| 0.56 |
| matched fold | 0.8 | 2.72 \| 0.81 | 2.64 \| 0.78 | 1.77 \| 0.53 | 1.27 \| 0.38 | 1.86 \| 0.55 |
| 2194's fold | 0.8 | 2.53 \| 0.76 | 2.56 \| 0.77 | 1.54 \| 0.46 | 1.30 \| 0.39 | 1.99 \| 0.60 |
| share (WS) (2194) | 0.85 | 2.47 \| 0.81 | 2.30 \| 0.76 | 1.26 \| 0.41 | 1.61 \| 0.53 | 2.02 \| 0.66 |
| matched fold | 0.85 | 2.50 \| 0.83 | 2.27 \| 0.75 | 1.35 \| 0.45 | 1.59 \| 0.52 | 2.06 \| 0.68 |
| 2194's fold (rerun, k 140) | 0.85 | 2.22 \| 0.79 | 2.09 \| 0.74 | 1.08 \| 0.38 | 1.57 \| 0.56 | last bound |

The matched fold gives the share's closures to 0.1 of a mean spacing (same list over 1.5 x mean at 0.8 and at 0.85;
Delta_f/hw 0.380 against 0.387, 0.528 against 0.534; at r_v = 0 the same 2, 8, 20, 40). 2194's fold at 0.85, rerun with
k = 140, still binds nothing above the count 50 at D = 0.10 (its 1g9/2 sits below its 2p1/2, and the next levels are at
E > 0): 50 is the last bound count, 0.0143 = 2.1 mean spacings below threshold, which the gap convention does not count.
So the hostile read's "a folded Yukawa at 0.85 clears only 2, 8, 28" is the sharper, smaller surface of the fold that was
run plus the convention at the last bound level, not a failure of the mechanism.

Is a/R forced? NO. Exact reading: the share's diffuseness is the range of the binding's quantum, a = 1/mu_1 for the
first member of the tower above, or a = 0.70 to 0.78 / mu if the binding is one Yukawa of mass mu; R is set by the
density. Two independent scales; their ratio is still put in.

### 3.4 Test 3: each closure in its own well, R_N = r0 (2N)^(1/3) (computed in digits)

r0 = 24/100^(1/3) = 5.170 (R_50 = 24, 2194's well), a = 2.4, D = 0.10 kept. R = 13.03, 17.68, 19.78, 24.00, 28.30 for
N = 8, 20, 28, 50, 82; L = 64, qc = 1.1 for the first three, L = 96, qc = 0.8 for the last two. gap/mean, rank, gap/hw
(* = over 1.5 x mean):

| r_v | N = 8 (R 13.0) | N = 20 (R 17.7) | N = 28 (R 19.8) | N = 50 (R 24) | N = 82 (R 28.3) |
|---|---|---|---|---|---|
| 0 | *2.32 r2 0.95 | *2.69 r3 0.78 | 0.17 r9 0.05 | 0.20 r13 0.05 | 0.22 r16 0.06 |
| 0.5 | *2.03 r2 0.85 | *1.86 r3 0.69 | 0.56 r8 0.17 | 0.68 r11 0.18 | 0.76 r12 0.20 |
| 0.7 | *1.68 r2 0.72 | *1.64 r3 0.59 | 0.95 r5 0.31 | 1.19 r6 0.36 | 1.48 r5 0.39 |
| 0.75 | *1.53 r2 0.67 | 1.49 r3 0.53 | 1.11 r4 0.38 | 1.46 r4 0.44 | *1.77 r4 0.49 |
| 0.8 | 1.16 r2 0.54 | 1.05 r3 0.45 | 1.35 r3 0.48 | *1.89 r3 0.56 | *2.04 r3 0.54 |
| 0.85 | 0.93 r2 0.41 | 0.78 r4 0.33 | 1.43 r3 0.53 | *2.02 r3 0.66 | *2.13 r4 0.62 |
| 0.9 | 0.50 r3 0.19 | 0.14 r6 0.05 | 28 last bound | 50 last bound | 82 last bound |

- By the stated threshold (1.5 x mean, predictions.md) there is NO common window: 8 clears at r_v <= 0.75, 20 at
  <= 0.7, 28 never (1.43 at most), 50 at 0.8 to 0.85, 82 at 0.75 to 0.85.
- In a small well the mean spacing is dominated by the 1s-1p gap (few levels bound at D = 0.10: the R = 13 well binds
  only to the 1d5/2 at r_v = 0.8), so 1.5 x mean is harsh there. Read without a threshold (both readings ADDED after the
  table was seen, so post hoc):
  - the smallest closure gap over N = 8..82, in units of the shell spacing hw, is largest at r_v = 0.8: 0.052, 0.167,
    0.315, 0.383, 0.454, 0.334 at r_v = 0, 0.5, 0.7, 0.75, 0.8, 0.85. At r_v = 0.8 every closure in its own well has a
    gap of 0.45 to 0.56 hw (8: 0.54, 20: 0.45, 28: 0.48, 50: 0.56, 82: 0.54).
  - rank test (the gap at N among the m largest, m = number of textbook counts <= N): passed by all five at r_v = 0.75
    and 0.8 only.
- So with R ~ A^(1/3) the window does not move but narrows: from 0.8-0.85 (all closures in one well, 2194) to about
  0.75-0.8 (each in its own), with r_v = 0.8 the max-min point on the grid. The small wells (8, 20) push it down (their
  spin-orbit is larger against their spacing: Delta_p/hw = 0.26 at R = 13 against 0.10 at R = 24, r_v = 0.8), the 28
  and 50 push it up.

### 3.5 The walk itself (batch C)

The walk's own 16-component step A4 (L = 64, qc = 0.8; peak memory 0.24 to 0.35 GB) in the own wells of 8, 20, 28:

| well | r_v | A4: gap/mean, rank, gap/hw | B (qc 1.1, or 0.8 where marked) |
|---|---|---|---|
| N = 8 (R 13.0) | 0.75 | 1.49 r2 0.650 | 1.53 r2 0.667 |
| | 0.8 | 1.13 r2 0.530 | 1.16 r2 0.543 |
| | 0.85 | 0.91 r2 0.400 | 0.93 r2 0.409 |
| N = 20 (R 17.7) | 0.75 | 1.44 r3 0.515 | 1.49 r3 0.534 |
| | 0.8 | 1.01 r3 0.437 | 1.05 r3 0.454 (qc 0.8: the same) |
| | 0.85 | count 20 not complete (k = 90 too small for A4's split groups) | 0.78 r4 0.334 |
| N = 28 (R 19.8) | 0.75 | 1.01 r4 0.351 | 1.11 r4 0.383 |
| | 0.8 | 0.98 r4 0.453 | 1.35 r3 0.477 |
| | 0.85 | 1.39 r3 0.515 | 1.43 r3 0.529 |

Level by level the walk is B's to 3e-4 (N = 28, r_v = 0.8: 1f7/2 -0.02002 against -0.01975; gap above 28 0.00952
against 0.01030; Delta_p 0.00780 against 0.00785 at N = 8). Its gap/mean at N = 28, 0.8 is lower (0.98 against 1.35)
because its run, with k = 120, ends at the count 34, so its mean spacing is taken over fewer groups: the 1.5 x mean
convention depends on how many levels are read, one more reason to read gap/hw. The walk confirms B's trends: 8 and 20
weaken from 0.75 to 0.85, 28 strengthens; at r_v = 0.8 the gaps are 0.53, 0.44, 0.45 hw.

## 4. Predictions scored

Test 1. "None of K1-K5 at the 2/9 point lands in 0.8-0.85": HIT (arithmetic). K1, K2: "2, 8, 20, 40; no 28, no 50":
HIT. K3: "2, 8, 14, 28; 20 under threshold": PARTLY MISSED (14 and 2 clear; 8 falls to 1.0 and 28 to 1.2; 20 is not even a
boundary: the 1f7/2 sinks below the 2s). K4: "2, 8, 28 clear; 20 under (70 per cent)": HIT; "50 at 1.2-1.6 (50 per cent)":
NOT TESTABLE (50 is the last bound count at D = 0.10). K5: "28 at about 0.9, 50 at about 1.3": MISSED low (0.72, 1.08);
not predicted: 82 at 1.45 already at r_v = 2/3. "Ratio stays put in (90 per cent)": HIT.
Test 2. Matching rules (1/2, 0.7325, 0.7797, tail 1): HIT (exact). "Max |diff| 0.02-0.06 at the sigma match": HIT
(0.042; least squares 0.025). "2194's fold is sharper, a about 1.87 by sigma": HIT in kind (sigma gives 1.92; the
logistic fit 1.71). "Sigma-matched fold gives WS's closures (70 per cent)": not run as stated; the fold matched by the
logistic fit (mu 0.2989 instead of 0.3249) was run instead: HIT. "Rerun shows a gap at 50 over 1.5 mean (55 per cent)":
MISSED as stated: no level above 50 is bound; 50 is the last bound count, 2.1 mean spacings below threshold.
Test 3. "8 clears at r_v <= 0.85 (80 per cent)": MISSED (<= 0.75). "20 clears at <= 0.8 (65 per cent)": MISSED
(<= 0.7). "28 clears from 0.8 (60 per cent)": MISSED (never, 1.43 at most). "50 as 2194": HIT. "82 at 0.8-0.85 (50
per cent)": HIT (and at 0.75). "Common window at 0.8 (50 per cent), possibly empty": MISSED by the threshold (empty);
"if non-empty within 0.75-0.85 (75 per cent)": by the post hoc readings it is 0.75-0.8.

## 5. STRUCTURE / GUIDE / READING

STRUCTURE (exact): the nuclear well is the modem's share, alpha((r - R)/2a); its surface derivative is alpha omega / a;
in the X basis the scalar and vector are the two phases Sigma, Delta, and the window is Delta/|Sigma| in [9, 37/3].
The share's surface is a sharp edge folded with G(r) = (1/(2 pi a^2 r)) sum (-1)^(n+1) n^2 e^{-n r/a}, a regular
Yukawa tower whose first member has mass 1/a; a single folded Yukawa differs from it by at least 0.025 in the profile.
STRUCTURE (computed): a fold matched to the share's logistic gives the share's closures; each closure in its own
A^(1/3) well gives gaps of 0.45 to 0.56 hw for all five of 8, 20, 28, 50, 82 at r_v = 0.8, the grid's max-min point.
GUIDE: K1's window is u = 0.8 to 0.85; u = 4/5 is phi = ln 3 and the 3-4-5 point (cos theta = 3/5); Delta/|Sigma| = 9 at
r_v = 0.8 equals 2/(alpha omega) at the 2/9 point. Numbers that fit, not results.
READING: K1 reads the scalar as the One and the vector as the shares' difference; if a later step puts the nucleon's
binding at alpha = 1/10 (omega = 9/10) the ratio would be forced. Nothing here does.

## 6. What is put in (run 2194's put-ins, now)

| put-in in 2194 | now |
|---|---|
| well shape (Woods-Saxon) | READ: it is the modem's share alpha(phi), phi = (r - R)/2a (exact identity); a single folded Yukawa is not it (exact), a fold matched to it gives the same closures (computed) |
| diffuseness a | still put in; READ as the range of the binding's quantum (a = 1/mu_1 of the share's Yukawa tower; 0.70-0.78/mu for one Yukawa) |
| size R | partly: R = r0 A^(1/3) with A the closure being filled keeps the closures (computed); r0 still put in |
| depth D | still put in (0.10) |
| ratio g_v/g_s | still put in: five modem candidates computed, none lands at the 2/9 point; window narrows to 0.75-0.8 with own wells |
| gap threshold (1.5 x mean) | replaced (post hoc) by two threshold-free readings: max-min gap/hw (best r_v = 0.8) and the rank test (0.75, 0.8) |
| no-pair projection, fixed centre, independent particles | unchanged |

## 7. Slips

- Test 2's B run used the fold matched by the logistic fit (mu = 0.2989, sphere 24.698), not the sigma-matched mu = 0.3249
  named in predictions.md: decided after `exact` showed that the logistic fit also moves the half-point (23.4 for the
  sigma match), so a like-for-like comparison needs both mu and the sphere's radius.
- The threshold-free readings of test 3 (max-min gap/hw, rank test) were added after the 1.5 x mean table was seen.
- A waiting shell loop in zsh failed on an unmatched glob (no effect on runs); a first chaining loop was replaced by a
  nohup script (`chain.sh`) to keep batch B alive; both were my own processes.
- `run.py` was edited (analysis only, and the MODEL switch) while batch A ran; each scan process had already loaded it
  or loaded the new one, both versions identical in `scan` except the model name in the file name.
- A memory watcher for batch C matched no process (its pattern missed); the A4 peaks were read from /usr/bin/time
  instead (0.24 to 0.35 GB); the watcher was removed. Largest peak of the run: 0.82 GB (B, L = 96, k = 160).

## 8. Limits

- Control B, not the walk, for tests 1, 2 and 3 at N = 50, 82; the walk A4 for N = 8, 20, 28 at 0.75 to 0.85 only
  (L = 64, qc = 0.8), level by level within 3e-4 of B.
- D = 0.10 and a = 2.4 fixed across sizes; at R = 13 few levels are bound, so the mean spacing there is coarse; at
  r_v = 0.9 the counts 28 and 50 are the last bound levels in their own wells (no gap measured).
- r_v on a grid (0, 0.5, 0.7, 0.75, 0.8, 0.85, 0.9): the max-min point is 0.8 to within the grid step.
- A = 2N (both kinds alike) is a guide, as is r0 (fixed so that R_50 = 24).
- One fixed centre, independent particles, no-pair on the free spinors (no effective-mass enhancement).
