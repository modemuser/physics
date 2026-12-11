# run2194: scalar plus vector on a SHORT-RANGE well: do the walk's shells close at 2, 8, 20, 28, 50?

Written 9 Dec 2026 (a sub-agent to a brief). One run, folder `sims/run2194/` (run219* checked: 2190 to 2193 taken,
2194 free, created at once). Nothing outside the folder written; run 2191's `run.py` (and through it 2187's, 2185's
and 1933's code and 2191's cached kernel table) imported read-only. No commit, nothing in `registry/`.

Files: `predictions.md` (before any computation), `run.py` (solver wrapper, shapes, grouping, gaps, splits),
`batch1.sh` to `batch4.sh`, `pilot_D0.08.txt` (the depth pilot), `out1.txt` to `out4.txt` (batch stdout),
`err*.txt` (/usr/bin/time), `out.txt` (every result file re-read by `run.py analyse`), `res_*.json` (every level of
every run: energy, multiplicity, parity, J^2, L^2, radius, residual).

## 1. Searched first

- `registry.py find`: "Woods-Saxon" (only CRY-493, a parked Lean target archive), "short-range well shells",
  "oscillator magic numbers", "spin-orbit scalar vector" (none), "magic", "spin-orbit", "short well" (CRY-1868 and
  CRY-1883, the closure series as counts on E8; CRY-1974, CRY-1978, CRY-1983, CRY-1984). `seen.py`: "Woods-Saxon",
  "short well magic" (nothing new), "spin-orbit shells" (HL-44 and the papers' lines on CRY-1868).
- Read: run 2191 (lab_notes, predictions, run.py, analyse.py, draft_record), run 2187 (run.py), records CRY-1974,
  CRY-1983, CRY-1984.
- Nothing on file binds the walk with a short-range well. NEW relative to CRY-1983/1984 (the net's 1/r kernel): the
  kernel is replaced by a short well; relative to CRY-1974 (which assumed a short well's order by hand): the order
  is computed, at j resolution, with the spin-orbit from the walk's own scalar and vector.

## 2. What was tested and why

    H = P [ (w(q) - m) - g_s f(r) X + g_v f(r) ] P ,   g_v = r_v g_s ,   (g_s - g_v) f(0) = D   (fixed),
    f(r) = 1 / (1 + exp((r - R)/d))   (Woods-Saxon, put in),   R = 24, d = 2.4,

2187's no-pair Hamiltonian on the positive-energy spin-1/2 bands (B: run 2185's four-component control; A4: the walk's
16-component step in its Gamma valley), cut |q| < qc, written in momentum space; the well is the exact convolution
of its values on the body-centred sites of the periodic box. r in the net's coordinate units (cube side 2, a link
sqrt 3); m = pi/4, so the walker's mass M = tan m = 1 in these units (w - m = q^2/2M + ...). In Dirac's reduction the
binding goes with V + S and the spin-orbit term with d(V - S)/dr; nuclei need the split near the shell spacing
(Mayer, Jensen). Here V + S is held at -D in the centre and the ratio r_v is scanned.

Choices (stated in predictions.md before running): R M = 24, d M = 2.4 (R/d = 10 as in nuclei; the brief's R ~ 5 to 8
would need D ~ 0.6 M and put the 1g's momentum at the cut); L = 96 (half-width 2R), qc = 0.8. Depth: a pilot at
r_v = 0.9 with D = 0.08 bound the 1g9/2 only just (E = -0.0022, `pilot_D0.08.txt`); D = 0.10 taken for the scan
(1g9/2 at -0.0087 at r_v = 0.9). After batch 1 showed that at r_v = 0.9 nothing above the count 50 is bound, a
deeper D = 0.15 was added at r_v = 0, 0.8, 0.9 (a second depth, not chosen from the gaps). r_v = 0.85 was added
between 0.8 and 0.9.

Gap measure: levels grouped into (n, l, j) of 2j + 1 states per kind (cubic and, for A4, square-prism splits
merged; A4's states counted twice, CRY-1979); gap at a count = E_min(next group) - E_max(this group); "mean" = the
mean spacing of consecutive group centroids over the bound range; a gap is listed when > 1.5 x mean; the six
largest are also given. hw = the mean of the spacings of complete major-shell centroids (N = 2(n - 1) + l).
Spin-orbit split Delta_l = E(1 l, j = l - 1/2) - E(1 l, j = l + 1/2) (positive: the nuclear order).

## 3. Results (computed in digits; Hermitian to 1e-14; residuals 1e-15 to 1e-12)

### 3.1 Control B, Woods-Saxon, L = 96, qc = 0.8

| D | r_v | g_s | E(1s) | Delta_p/hw | Delta_d/hw | Delta_f/hw | Delta_g/hw | gaps > 1.5 mean (gap/mean) | six largest |
|---|---|---|---|---|---|---|---|---|---|
| 0.10 | 0 | 0.10 | -0.0886 | 0.010 | 0.024 | 0.043 | 0.066 | 2 (2.4), 8 (2.8), 20 (2.1), 40 (1.9) | 8, 2, 20, 40, 58, 92 |
| 0.10 | 0.5 | 0.20 | -0.0874 | 0.031 | 0.072 | 0.129 | 0.197 | 2, 8, 20, 40 (1.6) | 8, 2, 20, 40, 34, 58 |
| 0.10 | 0.8 | 0.50 | -0.0841 | 0.095 | 0.221 | 0.387 | 0.568 | 2, 8, 20 (1.7), 50 (1.9) | 2, 8, 50, 20, 28 (1.3), 14 |
| 0.10 | 0.85 | 0.667 | -0.0825 | 0.135 | 0.310 | 0.534 | 0.749 | 2, 8, 28 (1.6), 50 (2.0) | 2, 8, 50, 28, 20 (1.3), 14 |
| 0.10 | 0.9 | 1.00 | -0.0796 | 0.211 | 0.475 | 0.779 | -- | 2, 8, 28 (2.2) | 2, 28, 8, 14, 20 (0.7), 6; nothing bound above 50 |
| 0.15 | 0 | 0.15 | -0.1366 | 0.011 | 0.026 | 0.046 | 0.072 | 2, 8, 20, 40, 58, 92 | 8, 2, 20, 40, 92, 58 |
| 0.15 | 0.8 | 0.75 | -0.1293 | 0.099 | 0.233 | 0.413 | 0.625 | 2, 8, 20 (1.5), 50 (2.0), 82 (2.0) | 2, 8, 50, 82, 20, 28 (1.3) |
| 0.15 | 0.9 | 1.50 | -0.1222 | 0.220 | 0.501 | 0.846 | -- | 2, 8, 14 (1.6), 28 (2.4) | 2, 28, 8, 14, 50 (1.1), 48 |

Filling order at D = 0.15, r_v = 0.8 (energies per step): 1s1/2 -0.1293 | 1p3/2 -0.1107, 1p1/2 -0.1083 | 1d5/2
-0.0900, 1d3/2 -0.0844, 2s1/2 -0.0792 | 1f7/2 -0.0681 | 1f5/2 -0.0582, 2p3/2 -0.0529, 2p1/2 -0.0492 (gap 0.0031) 1g9/2
-0.0461 | 1g7/2 -0.0311, 2d5/2 -0.0281, 1h11/2 -0.0246, 2d3/2 -0.0216, 3s1/2 -0.0213 | 2f7/2 -0.0068, 1h9/2 -0.0047.
This is Mayer and Jensen's order up to 82 (the 1h11/2 sits below the 2d3/2 and 3s1/2 instead of above; the count 82
is unchanged).

How the gaps move with r_v (D = 0.10): the gap above 1f7/2 (count 28) is 0.0005, 0.0019, 0.0069, 0.0101, 0.0163 at
r_v = 0, 0.5, 0.8, 0.85, 0.9; the gap above 1g9/2 (count 50) 0.0008, 0.0029, 0.0102, 0.0127, -- ; the gap at 40
(2p1/2 to 1g9/2) 0.0084, 0.0076, 0.0035, 0.0008, and at 0.9 the 1g9/2 is below the 2p1/2; the gap at 20 (2s to
1f7/2) 0.0095, 0.0096, 0.0089, 0.0079, 0.0052. With D = 0.15 at r_v = 0.9 the 1g9/2 falls below the 2p3/2 and the
1f5/2 (count 38): overshoot, and the gap at 50 drops to 1.1 x mean.

Growth of the split (D = 0.10): Delta_f at r_v = 0.5, 0.8, 0.85, 0.9 is 3.3, 11.7, 17.0, 27.9 times its value at 0
(Delta_p: 3.3, 12.3, 18.4, 32); (g_s + g_v)/g_s(0) = (1 + r_v)/(1 - r_v) is 3, 9, 12.3, 19. The split grows FASTER
than the strength (2191 with 1/r: 5.6 against 19), since the states move out to the surface (r(1f7/2) 17.8 -> 21.9)
where d(V - S)/dr lives. Delta_l/(2l + 1) grows with l (at 0.9: 0.0015, 0.0020, 0.0024 for p, d, f).

Box and cut (r_v = 0.9, D = 0.10): L = 80, 96, 112 at qc = 0.8 and L = 80 at qc = 1.1 give the same groups and gaps;
Delta_f = 0.01675, 0.01673, 0.01673, 0.01675; centroids agree to 3e-5 (the N = 3 centroid -0.01513 / -0.01516). Also
L = 80 against 96 at r_v = 0: identical to the digits shown. Unlike 2191, the cut does not matter: the short well has
no 1/r core.

### 3.2 The walk A4 (L = 80, qc = 0.8, D = 0.10)

| r_v | Delta_p | Delta_d | Delta_f | B's (L = 96) | gaps > 1.5 mean | six largest |
|---|---|---|---|---|---|---|
| 0 | 0.00014 | 0.00037 | 0.00066 | 0.00014, 0.00033, 0.00060 | 2, 8, 20, 40 | 8, 2, 20, 40, 34, 18 |
| 0.85 | 0.00254 | 0.00585 | 0.01005 | 0.00257, 0.00593, 0.01020 | 2, 8, 50 (1.7) | 2, 8, 50, 28 (1.3), 20, 14 |
| 0.9 | 0.00449 | 0.01011 | -- | 0.00452, 0.01020 | read to count 28 only (k = 120) | -- |

The walk's groups come in B's order with B's gaps; its splits are 1 to 1.5 per cent below B's at 0.85 and 0.9 (at
r_v = 0 the square-prism splitting inside a group, up to 5e-4, is larger than Delta_p, but the centroids agree).
Level by level the walk at r_v = 0.85 is B's to 4e-4 (1f7/2 -0.03265 against -0.03247; 1g9/2 -0.01561 against -0.01534; 2d5/2 -0.00302 against -0.00261).

### 3.3 Second shapes

- Plain Yukawa (the net's kernel screened, f = pi K(r) e^{-r/8}, coupling set so E(1s) = -0.088584, the Woods-Saxon
  value at r_v = 0; L = 80, qc = 1.1): D = 1.356 (g_s = 0.620). Only the 1s is bound (r = 3.5); the 2s (-0.0022)
  lies below the 1p3/2 (-0.0007), both at threshold. At r_v = 0.9 only the 1s (-0.034) and a threshold 2s. No shell
  test: the 1/r core again gives hydrogen's order (2s below p, CRY-1974), and the 1s matching binds nothing else.
- Folded Yukawa (added after the plain one failed as a test; not in predictions.md: a uniform sphere of radius 24
  convolved with e^{-r/2.4}/r, f(0) = 1, the standard nuclear short-range shape of Moller and Nix; recalled as a guide;
  D = 0.10, L = 96): r_v = 0: 2, 8, 20, 40, 58, 92; r_v = 0.8: 2, 8, 20 (1.5), 50 (2.0), with 28 at 1.3; r_v = 0.85:
  2, 8, 28 (1.6), the 1g9/2 already below the 2p1/2 and nothing bound above 50; r_v = 0.9: 2, 8, 28 (2.2). Splits
  within 1 to 10 per cent of Woods-Saxon's (Delta_f/hw 0.394, 0.562, 0.839). The same picture: shape-robust between the
  two short wells.

## 4. Predictions scored

1. Q1, r_v = 0: Woods-Saxon order and gaps at 2, 8, 20: HIT. "A gap at 18 and at 34 comparable to or larger than
   40": MISSED (18: 0.9 x mean; 34: 1.3 against 40's 1.9). "2, 8, 20, 40 are the four largest" (40 per cent): HIT, with
   58 and 92 next. p split under 0.05 of the spacing: HIT (0.010).
2. BINDING: 1s up by 10 to 40 per cent at 0.9: HIT at the edge (10.1 per cent at D = 0.10, 10.6 at 0.15).
3. Q3: nuclear sign for every l and r_v: HIT. Growth factor 8 to 19 at 0.9: MISSED (28 for f, 32 for p: faster
   than the strength). Delta_f/hw at 0.9 in [0.3, 1.0]: HIT (0.78; 0.85 at D = 0.15); at 0.8 about half: HIT (0.39);
   at 0.5 under 0.15: HIT (0.13). Delta_l/(2l+1) roughly constant in l: MISSED (grows 1.6 to 2 times from p to g).
   Delta_g > Delta_f > Delta_d > Delta_p: HIT.
4. Q2: a gap at 28 at 0.9 (80 per cent): HIT (2.2 and 2.4 x mean). At 0.8 (60 per cent): MISSED by the stated
   threshold (1.3 x mean, fifth or sixth largest). A gap at 50 at 0.9 (55 per cent): MISSED: at D = 0.10 nothing is bound
   above 50; at D = 0.15 the 1g9/2 overshoots into the N = 3 shell and the gap is 1.1 x mean. The 50 is there at 0.8
   and 0.85 (1.9, 2.0) instead. The 40 shrinks as the 1g9/2 comes down: HIT. 2, 8, 20 survive at every r_v (80 per
   cent): MISSED at 0.9 (20 falls to 0.7 x mean as the 1f7/2 approaches the 2s; 14 opens instead).
   Textbook 2, 8, 20, 28, 50 at the largest split: MISSED at 0.9; HIT at 0.85 as the five largest gaps (28 and 20 at
   1.6 and 1.3) and at D = 0.15, r_v = 0.8 as the six largest with 82 (20 and 28 at 1.5 and 1.3).
5. WALK vs CONTROL within 10 per cent: HIT (1 to 1.5 per cent; same order and gaps).
6. BOX and CUT: HIT, better than predicted (3e-5 and less).
7. YUKAWA: 2s at or below the 1d / toward hydrogen's order: HIT in kind (2s below the 1p), but the setting binds only
   the 1s, so its gap questions are not testable; "28 less likely at 0.9": not testable.

## 5. STRUCTURE / GUIDE / READING

STRUCTURE (computed): with a short-range well (put in) and the walk's own two ways of binding (the scalar in the
mass angle, attractive; the vector as a phase per tick, repulsive) at fixed central depth, the control and the walk
fill as follows. Without the vector (r_v = 0): 2, 8, 20, 40 (58, 92): the Woods-Saxon oscillator-like closures. As
r_v rises the nuclear-sign split grows to the shell spacing (Delta_f/hw = 0.39, 0.53, 0.78 at 0.8, 0.85, 0.9), the
1f7/2 leaves the N = 3 shell (gap at 28) and the 1g9/2 leaves N = 4 (gap at 50; at D = 0.15 also 82). The textbook
set 2, 8, 20, 28, 50 (82) are the largest gaps in a window r_v = 0.8 to 0.85, Delta_f/hw = 0.4 to 0.55. Past it
(r_v = 0.9) the split overshoots: 20 closes, 14 opens, the 1g9/2 sinks into N = 3.
GUIDE (recalled, not checked here): the relativistic mean field of nuclei has V/|S| = 350/400 to 300/380 MeV, about
0.8 to 0.88 (Serot, Walecka; NL3 and like fits), and the 1f split in calcium is about half the spacing; both fall in
the window found here. The walk's window and the nuclear ratio coincide; this is a guide, not a fit.
READING: CRY-1984's failure was the kernel, not the mechanism: once the base is a short well the walk's scalar and
vector give Mayer and Jensen's numbers. The series moves from the oscillator's (2, 8, 20, 40) at r_v = 0 toward the
spin-orbit series of CRY-1868 (2, 6, 14, 28, ...: 14 and 28 open, 8 and 20 weaken) as r_v -> 1; the measured magic
numbers sit between the two ends. A shape worth noting beside CRY-1868 and CRY-1883, which count both series on E8.

## 6. What is put in

(1) the well's shape and size (Woods-Saxon R = 24, d = 2.4; a folded Yukawa as a check), (2) the central depth D
(0.10, 0.15) and the ratio r_v (scanned, a dial: the window 0.8 to 0.85 is found, not forced), (3) how the binding
enters (scalar in the mass angle, vector as a phase per tick: 2187's two ways), (4) the no-pair projection on the free
bands (2185), (5) the cut qc (shown not to matter here), (6) one fixed centre, independent particles, 2j + 1 a level.
No fit to measurement. The gap threshold (1.5 x mean) is a reading convention; the ranked list is given beside it.

## 7. Slips

- A4 in batch 2 stopped in `report()` after writing its r_v = 0 file: the grouping divided each level's multiplicity
  by 2, but the walk's levels are split by its square-prism symmetry into singlets and doublets. Fixed by grouping
  states (2(2j + 1) per group for A4); r_v = 0 re-read from its file, r_v = 0.85 and 0.9 rerun (batch 4).
- `batch2.sh` was edited in place while it ran (A4's k from 200 to 120, same length, same inode) to keep memory in
  bounds; the edit took effect. With k = 120 the walk at r_v = 0.9 reaches only the 1f7/2 (count 28).
- Memory: the A4 run of batch 4 peaked at 1.508 GB, 8 MB above the 1.5 GB asked for; B at L = 112 at 1.485 GB;
  everything else 0.86 to 1.13 GB. One process at a time throughout.
- The plain Yukawa normalised by the 1s energy bound one level only: a poor choice of normalisation made before
  running; the folded Yukawa was added as the second short-range shape (outside predictions.md).
- The second depth (D = 0.15) and r_v = 0.85 were added after batch 1 (not in predictions.md); D = 0.15 was chosen to
  bind N = 4 at r_v = 0.9, not from the gaps.

## 8. Limits

- A fixed centre, one walker, no-pair projection on the free spinors (no effective-mass enhancement of the
  spin-orbit term); independent particles; one size (R M = 24), one mass (pi/4). A nucleus's well grows with A^(1/3);
  the counts here are the cumulative closures of one fixed well.
- The gaps are read at one depth per row; at D = 0.10 nothing above 50 is bound for r_v >= 0.85, so 82 is seen only
  at D = 0.15, r_v = 0.8. The walk A4 was run at L = 80 only, k = 120 (memory): checked at r_v = 0 and 0.85; at 0.9 to
  count 28.
- The well's shape and the ratio r_v are put in; nothing here says why the nucleon's binding is short-range or why
  r_v is near 0.8 to 0.85.
