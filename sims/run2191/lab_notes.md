# run2191: scalar and vector at once (the relativistic mean field's picture): does the spin-orbit split grow to the shell spacing, and where do the gaps fall?

Written 9 Dec 2026 (a sub-agent to a brief). One run, folder `sims/run2191/` (checked free before use). Nothing outside
the folder written; run 2187's `run.py` (and through it 2185's and 1933's code) imported read-only.
Files: `predictions.md` (before any computation), `run.py` (solver), `analyse.py` (table, splits, gaps), `batch1.sh`,
`out1.txt` (batch stdout), `out_table.txt` (analysis), `out.txt` (both), `err1.txt` (/usr/bin/time), `res_*.json`
(every level of every run), `table.json`, `kinf_cache.npz` (run 1933's own infinite-net table K, computed once by its
`kinf_table()` and cached: values unchanged), `out_B64_first.txt` (the first L = 64 scan, before the memory patch;
identical levels).

## 1. Searched first

- `registry.py find`: "spin-orbit scalar vector" (45 records at half the words; none with both at once), "magic numbers
  shell" (CRY-1868 the closure series as a count on E8, CRY-1974, CRY-1977, CRY-1981, CRY-158 parked), "scalar and
  vector nucleus" (nothing relevant). `seen.py`: "spin-orbit magic numbers" (H-104 in part via CRY-1868, CRY-1977,
  CRY-1978), "relativistic mean field scalar vector" (8 lines, none on this), "Walecka sigma omega" (0).
- Read: run 2187 (`lab_notes.md`, `predictions.md`, `run.py`, `bands.py`, `analyse.py`), CRY-1973, CRY-1974 (control B,
  run 2185), CRY-1978, CRY-1979 (the walk, run 2187), CRY-1982 (run 2190, the scalar sign in the seating).
- Nothing on file binds with S and V together. NEW relative to CRY-1978 (S alone or V alone, split a few per cent of
  the p binding): both at once with the 1s depth held fixed; the split against the shell spacing; the filling order
  through n = 3 and the 1f7/2.

## 2. What was tested and why

    H = P [ (w(q) - m) - g_s K(r) X + g_v K(r) ] P ,   g_v = r_v g_s

2187's way S (attractive, in the mass angle) plus 2187's way V with the opposite sign (repulsive phase per tick). In
Dirac's reduction the binding goes with V + S and the spin-orbit term with d(V - S)/dr; nuclei need the split as
large as the shell spacing (Mayer, Jensen). Settings: m = pi/4, cut qc = 1.1 (2187's), r_v = 0, 0.5, 0.8, 0.9 (and 0.95
for B). Depth: the 1s centroid held at its value at r_v = 0, g_s = g_0 = pi/(a tan m), a = 2 (2187's strongest
setting), in the same model, box and cut; g_s by the secant method (5 evaluations each, |dE| < 1e-8 relative).
Control B at L = 64, 96 (n = 3 needs 96); walk A4 at L = 48, 64 (memory); cut 0.8 and 1.4 at L = 96 for B.

## 3. Results (computed in digits; Hermitian to 3e-14; residuals 1e-15 to 5e-15)

Energies per step. dp = E(2p1/2) - E(2p3/2), dd = E(3d3/2) - E(3d5/2) (positive: j = l + 1/2 lower, the nuclear order).
Shell spacing Sdp = E(3d centroid) - E(2p centroid) (the n = 3 shell's centroid could not be used at r_v >= 0.9: the
3p1/2 mixes with the 1f7/2 there, cubic box).

### 3.1 Q1: the split against the shell spacing (B, L = 96, qc = 1.1)

| r_v | g_s/g_0 | (g_s+g_v)/g_0 | dp | dd | Sdp | dp/Sdp | dd/Sdp | dp/dp(0) | (1+r_v)/(1-r_v) | r(1s), r(2p3/2) |
|---|---|---|---|---|---|---|---|---|---|---|
| 0 | 1 | 1 | +0.002004 | +0.000292 | 0.01476 | 0.136 | 0.020 | 1 | 1 | 3.9, 11.1 |
| 0.5 | 2.181 | 3.27 | +0.004519 | +0.000864 | 0.01473 | 0.307 | 0.059 | 2.26 | 3 | 4.3, 11.5 |
| 0.8 | 6.721 | 12.1 | +0.008433 | +0.002372 | 0.01493 | 0.565 | 0.159 | 4.21 | 9 | 5.5, 12.8 |
| 0.9 | 16.93 | 32.2 | +0.011305 | +0.003947 | 0.01489 | 0.759 | 0.265 | 5.64 | 19 | 7.1, 15.1 |
| 0.95 | 44.60 | 87.0 | +0.013553 | +0.005507 | 0.01456 | 0.931 | 0.378 | 6.77 | 39 | 9.5, 19.0 |

The groups are clean in every run (all p3/2 states below all p1/2 states). The shell spacing barely moves (0.0146 to
0.0149); the split grows to 0.76 of it at r_v = 0.9 and 0.93 at 0.95. The split grows much more slowly than
(g_s + g_v) or (1 + r_v)/(1 - r_v): at fixed depth the bound states are pushed outward (1s radius 3.9 -> 7.1 -> 9.5),
where the spin-orbit term is weak. By hand (a guide): the free spinors of the no-pair projection give the diagonal
attraction g_s (M/E(q) - r_v), which turns repulsive above |q| where M/E = r_v: a momentum-dependent core, so the well
is no longer the 1/r shape at short range. The d split grows faster than the p split (factor 18.9 against 6.8 at 0.95).

Walk against control (L = 64, qc = 1.1), dp: A4 +0.002174, +0.004733, +0.008808, +0.012060 against B +0.002012,
+0.004550, +0.008567, +0.011768 (ratios 1.08, 1.04, 1.03, 1.025); g_s/g_0 for A4: 2.184, 6.765, 17.13 (B: 2.181, 6.720,
16.93). A4's n = 3 is not in its box (L = 64 squeezes it), so Q2 is answered on B only.

Box (B, qc = 1.1, L = 64 to 96): dp changes by 0.4, 0.7, 1.6, 4.1 per cent at r_v = 0, 0.5, 0.8, 0.9 (the states grow
with r_v); the d split at L = 64 is box-dominated (0.0012 against 0.00029 at r_v = 0): L = 64 does not hold n = 3.
A4, L = 48 to 64: 3.6, 4.8, 7.5 per cent.

Cut (B, L = 96): dp at qc = 0.8, 1.1, 1.4: r_v = 0: 0.001869, 0.002004, 0.002033; r_v = 0.8: 0.007643, 0.008433, 0.008954;
r_v = 0.9: 0.010174, 0.011305, 0.012008. The ratio dp/Sdp is nearly cut-free: 0.550, 0.565, 0.574 (r_v = 0.8);
0.741, 0.759, 0.770 (r_v = 0.9). Sign never changes.

### 3.2 Q2: where the gaps fall (B, L = 96, qc = 1.1; per kind, 2j + 1 a level; cubic box splits j = 5/2 and 7/2 into 4 + 2 and 4 + 2 + 2)

Filling order and the five largest gaps (cumulative count below the gap, gap size):

| r_v | order (lowest first) | gaps, ranked |
|---|---|---|
| 0 | 1s; 2p3/2, 2s, 2p1/2; 3d5/2, 3d3/2, 3p3/2, 3s, 3p1/2; 1f7/2 ... | 2 (0.0711), 10 (0.0133), 28 (0.0041), 6 (0.0018), 46 |
| 0.5 | same | 2 (0.0689), 10 (0.0114), 6 (0.0035), 28 (0.0035), 8 (0.0010) |
| 0.8 | 1s; 2p3/2, 2s, 2p1/2; 3d5/2, 3p3/2, 3d3/2, 3s, 3p1/2; 1f7/2 | 2 (0.0641), 10 (0.0084), 6 (0.0071), 16 (0.0023), 28 (0.0020) |
| 0.9 | 1s; 2p3/2, 2s, 2p1/2; 3d5/2, 3p3/2, 3d3/2, 3s; (3p1/2 mixed with 1f7/2) | 2 (0.0601), 6 (0.0099), 10 (0.0058), 16 (0.0038), 24 (0.0016); at 28 only 0.0006 |
| 0.95 | 1s; 2p3/2, 2s, 2p1/2; 3d5/2, 3d3/2, 3p3/2, 3s; 1f7/2 (8 states, cum 34); no clean 3p1/2 among the lowest 60 (its weight is in odd twofold levels mixed with f, L^2 9.6 to 13.5) | 2 (0.0571), 6 (0.0116), 16 (0.0052), 10 (0.0032), 34 (0.0025) |

- The kernel is 1/r, so with a small split the shells are hydrogen's: 2, 10, 28 (n^2 x 2), not the oscillator's 2, 8, 20.
- As r_v -> 1 the nuclear-order split opens sub-shell gaps at 6 (after 2p3/2) and 16 (after 3d5/2) and closes the
  hydrogen gaps at 10 and 28. 8 and 20 are never gaps: the 2s stays between 2p3/2 and 2p1/2 at every r_v (2s - 2p3/2
  = 0.0018 to 0.0116), and 20 falls inside the n = 3 group.
- The 1f7/2 does drop toward the n = 3 shell: its lowest level is at -0.00785, -0.0118, -0.0149, -0.0176 for r_v = 0,
  0.8, 0.9, 0.95; the gap at 28 shrinks 0.0041, 0.0035, 0.0020, 0.0006, 0.0004; at 0.95 all eight 1f7/2 states lie directly
  above the 3s (cum 26 -> 34), no clean 3p1/2 is left below them, and the fifth gap sits at 34. It falls into the shell instead of stopping above it: no gap at 28 from
  the spin-orbit. (1f7/2 radius 35 to 39 links in a box of half-width 48: box-limited; at L = 64 it lies 9 per cent
  higher.)

## 4. Predictions scored

1. SIGN, nuclear order everywhere: HIT (every run, B and A4, every box and cut; groups clean).
2. STRENGTH: g_s/g_0 in [2.0, 2.6], [5, 9], [10, 30]: HIT (2.18, 6.72, 16.9); the 30 per cent "depth not holdable at
   0.9" did not happen (it holds even at 0.95, g_s = 44.6 g_0).
3. Q1 SIZE: "factors near 3, 9, 19 or more": MISSED (2.26, 4.21, 5.64). "dp/spacing from about 0.13 to between 0.5
   and 3 at r_v = 0.9": HIT (0.136 -> 0.759). "d split smaller than p": HIT (0.27 of the spacing at 0.9).
   The brief's guess "grows roughly like (V - S)/(V + S)": MISSED in form (6.8 where that ratio is 39); "comparable to
   the shell spacing at 0.9": HIT (0.76; 0.93 at 0.95).
4. Q2 GAPS: "2, 10, 28 without a large split": HIT. "At 0.9 the largest gaps move to 2 and 8": MISSED: they are 2 and 6
   (the 2s stays between the two p groups); the next are 10 and 16, not 20. "4f7/2 not seen in the box": MISSED in my
   favour: the box at L = 96 holds the 1f7/2 (n = 4's lowest) and it is seen dropping; it does not make 28.
5. WALK vs CONTROL within 10 per cent: HIT (2.5 to 8 per cent).
6. BOX, n <= 2 to 1e-3 between 64 and 96: MISSED at strong r_v (4 per cent at 0.9); n = 3 "a few per cent" MISSED at
   L = 64 (box-dominated), so n = 3 is read at L = 96 only, with no second box.
7. CUT, "tens of per cent, sign fixed": PARTLY: dp moves 16 to 18 per cent between qc = 0.8 and 1.4; dp/Sdp only 4 per cent.

## 5. STRUCTURE / GUIDE / READING

STRUCTURE (computed): with the binding as an attractive scalar and a repulsive vector at fixed 1s depth, the walk's
and the control's p split keeps the nuclear order and grows from 0.14 to 0.76 (0.93) of the n = 2 to n = 3 spacing
as r_v goes 0 -> 0.9 (0.95); the ratio is nearly free of the cut. The filling gaps with the net's 1/r kernel are 2, 10,
28 at r_v = 0 and 2, 6, 10, 16 at r_v = 0.9: never 8 or 20, and the 28 closes.
GUIDE: Dirac's reduction and the relativistic mean field (Serot, Walecka) are what the signs and the S + V / V - S
split look like; recalled, not derived here.
READING: the shell numbers are set first by the shape of the well (1/r: hydrogen's n^2) and only then by the spin-orbit;
the brief's mechanism works for the size of the split, but with this kernel it does not give 8, 20, 28. Mayer and
Jensen's numbers need the oscillator-like base (2, 8, 20, 40) that CRY-1974 found only with a short well assumed.

## 6. What is put in

(1) K(r) -> 1/(pi r) as a fixed centre's well (run 1933's); (2) how it enters, as both a scalar in the mass angle
and a repulsive phase per tick, in the ratio r_v (a dial, scanned, not chosen); (3) the depth (1s at its a = 2 value);
(4) the no-pair projection on the free bands (2185's); (5) the cut qc. No fit to measurement.

## 7. Slips

- The cut run at qc = 1.4, L = 96 used 2.34 GB (dimension 81686; the completion basis of 360 vectors), above the
  1.5 GB I was asked to keep to. It finished without trouble; every other process stayed at or under 1.40 GB
  (L = 96, qc = 1.1). I estimated its size from the qc = 1.1 run and did not scale for the doubled dimension.
- The first L = 96 trial (before the patch) reached 1.98 GB: run 1933's kernel table builds a 256^3 grid in every
  process (600 MB) and 2187's completion step kept four copies of the basis. Patched: the table cached once
  (`kinf_cache.npz`, its values), the completion done in place. The levels before and after agree to 1e-16.
- A4 at L = 48, r_v = 0.9: k = 28 did not reach the 2p1/2 group (row incomplete); L = 64 has it.
- The cubic box mixes 3p1/2 with the 1f7/2's twofold piece at r_v = 0.9 (L^2 7.05, J^2 8.2): the n = 3 centroid is
  not defined there; the spacing is read from 3d and 2p instead (Sdp).

## 8. Limits

- A fixed centre, one walker, no-pair projection on the FREE spinors: the effective-mass enhancement of the relativistic
  mean field (M* < M in the spinors) is absent, which is one reason the split grows slowly.
- n = 3 and the 1f7/2 read at one box (L = 96) only, for B only; the walk A4 is checked for n <= 2 (L = 48, 64). L = 128
  was not run (memory). One mass (pi/4), one depth (a = 2).
- The kernel is 1/r: the shell base is hydrogen's. A short-range well was not tried here.
