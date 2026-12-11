# Run 2199: the atom's own field (Thomas-Fermi) gives Madelung's order; Tietz's form is run 2198's lens (9 Dec)


Aim: take the put-in lens U = -lambda R/(r (r+R)^2) out of run 2198's periodic-table result.

Files: `predictions.md` (written before computing), `run.py`, `out.txt` (23 s, 184 MB peak resident; numpy/scipy only).

## Searched first
`registry.py find`: Thomas-Fermi 0, Tietz 0, Latter 0 (word hits only), screening (CRY-365, CRY-404, CRY-506, CRY-591:
unrelated), aufbau filling order 0, exclusion Pauli 0, Fermi sea (CRY-442, a parked target archive), Poisson Laplacian
Green 0, electron cloud density 0, self-consistent field 0. `seen.py`: Thomas-Fermi 0, Tietz 0, Latter 0, Hartree
(run 1684, a side remark), screened (CRY-105 FCC12 Poisson, a top-down target; CRY-1993). No record has the
Thomas-Fermi atom, its threshold order or Tietz's form. Read: run 2198 (lab notes, records CRY-1998, CRY-1999 and its
open note, diamond H-128), CRY-1246, CRY-1984, CRY-162, CRY-426, CRY-166, QUA-102, QUA-110, MAT-007.

## The chain, link by link
1. The nucleus's 1/r: the net's own kernel, K -> 1/(pi r) on the BCC net (CRY-1246), on which the walk gives hydrogen's
   shells (CRY-1984). **From the construction** (cited, not redone); the coupling (Z times the unit charge) is free there.
2. Filling by count, two states per orbital state: **put in** (standard physics). The records hold exclusion only as
   Cl(10) CAR on hand-written operators (CRY-162, CRY-426, kept as top-down targets) and as open questions
   (QUA-102, MAT-007).
3. Screening: density from the phase-space count n = p_F^3/(3 pi^2) (local, exclusion + p^2/2m: **standard physics
   used**), field from Poisson (the Laplacian whose Green's function is link 1: **from the construction** as far as
   CRY-1246 goes; the continuum Poisson equation is used here). Mean field, no exchange: **standard physics used**
   (Thomas-Fermi). The neutral atom's chemical potential is zero: **derived** inside Thomas-Fermi (textbook).
4. Levels: continuum radial Schroedinger equation in the TF potential (**standard physics used**); Latter's tail
   V = min(-Z chi/r, -1/r) is a **put-in** fix (self-interaction), used only in section D.
5. Mercator: a **reading**.

## Tested, and results

### A. The Thomas-Fermi function (computed in digits)
chi'' = chi^(3/2)/sqrt(x), chi(0) = 1, chi(inf) = 0, solved as a BVP in s = ln x (y1 = chi, y2 = x chi';
dy2/ds = y2 + x^(3/2) chi^(3/2); end condition x chi' = -3 chi at x = 1e4 or 1e5) and by shooting (60 bisections):

$$\chi'(0) = -1.5880710\ (\text{BVP, both ends}),\quad -1.5880710268\ (\text{shooting}),$$

against -1.588071 from memory. chi(1) = 0.42401, chi(10) = 0.024314, chi(1000) x^3 = 135 (-> 144 slowly). Electrons
inside x: 30 % (x = 1), 52 % (2), 80 % (5), 93 % (10), 98 % (20). b = (1/2)(3 pi/4)^(2/3) Z^(-1/3) = 0.885341 Z^(-1/3).

### B. Tietz against Thomas-Fermi (computed in digits)
chi_T = 1/(1 + a x)^2. Tietz's own a = 0.53625 (from memory): max relative deviation 3.0 % for x <= 1, 6.7 % for
x <= 10, 26 % at x = 20, +104 % at x = 50 (tails 1/(a^2 x^2) against 144/x^3). Best a by criterion: minimax relative
on x <= 10: a = 0.52705, 4.5 %; minimax absolute: a = 0.55351, 0.018; weighted LS: a = 0.54453. The slope at 0
(a = -chi'(0)/2 = 0.794) is 50 % off. **So Tietz is Thomas-Fermi to 5 to 7 per cent where 93 % of the electrons are,
and wrong in the far tail.**

By hand (checked to 1e-16): with R = b/a, -Z chi_T(r/b)/r = -Z R^2/(r (r + R)^2): **Tietz's form is run 2198's lens
exactly**, with lambda = 2 Z R = (2 b0/a) Z^(2/3) in 2198's units (hbar^2/2m = 1).

### C. Zero-energy thresholds: the neutral atom fills what binds at E = mu = 0 (computed in digits)
In x = r/b the zero-energy radial problem is universal: -u'' + l(l+1) u/x^2 = g chi(x) u/x with g = 2 Z b = 2 b0 Z^(2/3).
Its eigenvalues g_c(n, l) (Sturmian) give Z_c = (g_c/(2 b0))^(3/2), the Z above which (n, l) is bound in the neutral
TF field. Solver: Sturm count (negative pivots of the tridiagonal pencil) with bisection, log grid; Tietz control
g_c = a k(k+1) reproduced to 1e-5 (exact degeneracy in k = n + l); TF thresholds change by < 6e-6 on a finer, longer
grid; the direct count of E < 0 levels of the bare TF potential agrees at Z = 10, 20, 50, 100.

| group k | TF thresholds Z_c (inside the group) | Tietz Z_k (degenerate) |
|---|---|---|
| 1 | 1s 0.46 | 0.47 |
| 2 | 2s 2.58 | 2.45 |
| 3 | 2p 6.62 < 3s 7.66 | 6.93 |
| 4 | 3p 14.71 < 4s 17.03 | 14.91 |
| 5 | 3d 25.97 < 4p 27.86 < 5s 31.99 | 27.39 |
| 6 | 4d 43.92 < 5p 47.34 < 6s 53.85 | 45.36 |
| 7 | 4f 66.04 < 5d 69.00 < 6p 74.46 < 7s 83.94 | 69.84 |
| 8 | 5f 97.71 < 6d 102.51 < 7p 110.53 < 8s 123.57 | 101.82 |
| 9 | 5g 134.31 < 6f 138.61 < 7d 145.73 < 8p 156.86 | |

**The order of the thresholds is Madelung's exactly: 0 inversions among the 20 subshells to 8s, and the k = 9 and
k = 10 groups follow in Madelung's order too; the n + l groups do not overlap, and inside each group the highest l
binds first, the s last ("then by n").** Filling in threshold order therefore gives Madelung's configuration at
every Z = 1..120, the noble-gas closures 2, 10, 18, 36, 54, 86, 118 included (the s of each group comes after its p;
CRY-1998's count does the rest). Tietz's degenerate group thresholds fall inside the TF group spans (k = 3..8): the
lens of 2198 is the degenerate limit, and TF's faster far tail splits each group the Madelung way (s states reach
furthest out and lose most; a reading consistent with 2198's threshold slopes).
The absolute Z are not the textbook's: first p, d, f at 6.6, 26.0, 66.0 (textbook first Z by Madelung 5, 21, 57);
s thresholds early (3s 7.7 vs 11, 5s 32 vs 37), d and f late (4f 66 vs 57). The bound count
N(Z) = sum over Z_c < Z of 2(2l+1) is 1.20 Z, 1.00 Z, 1.20 Z, 1.08 Z, 1.08 Z, 1.02 Z, 0.98 Z at Z = 10..120.
Closest margins in the order: 4f/5d 4.5 %, 5f/6d 4.9 %, 3d/4p 7 %; the grid error is 1e-6.

### D. Filling by energy at each Z in TF + Latter's tail (computed in digits)
Levels l = 0..4, eight each, for Z = 1..120 (log grid, h = 0.004; halving h moves levels by 1e-4 to 2e-3 a.u.).
- **All seven closures come out**: at Z = 2, 10, 18, 36, 54, 86, 118 every subshell is whole and Z + 1 opens the next s
  (2s, 3s, 4s, 5s, 6s, 7s, 8s). The test also lists 28, 68, 78, 100, 110 (d10 or f14 with the s empty: spurious).
- Configurations differ from Madelung's at **57 of 120** Z (from the textbook ground states at 48 of 103), all in the
  d and f rows: 4p before 3d at Sc..Fe, 5p before 4d at Y..Rh, 6p before 4f at La..Dy, 7p before 5f at Ac..Cf, then
  d10 s0 near the end of each row. Cause, seen in the levels: the 3d sits at -0.056 = -1/18 (hydrogen's n = 3 in the
  -1/r tail) through K, Ca, Sc, Cr, i.e. it has not yet collapsed into the core; the 4f stays at -1/32 to Z near 67.
  This is the same late d/f collapse as C's thresholds (3d 26, 4f 66), now with the outer levels in the -1/r tail.
- Textbook exceptions reproduced: 4 of 20 (Cu, Ag, Au as d10 s1; Lr as 7p1), the latter by the late 6d.
- Largest HOMO-LUMO gaps: He, Ne first; then Pt, Er, Kr, Zn, Hg, Fm, Cd, Ar, Be, Rn. Not the noble gases alone.
- Tietz + Latter: the same pattern (57 of 120 off Madelung; closures 7 of 7; exceptions Cu, Au, Lr).
**So: the zero-energy (mu = 0) question gives Madelung exactly; the negative-energy levels at fixed Z in Latter's
potential give the closures but not the transition rows.**

### E. Mercator (computed in digits; the modem identification a reading)
With t = ln x and u = x^(1/2) w the zero-energy equation is w'' + [g x chi(x) - (l + 1/2)^2] w = 0: the well is
r^2 2(E - V) at E = 0, i.e. 2 Z b x chi(x) (r V = -Z chi itself is monotone, not a well).
- Tietz, by hand and checked to 2e-16:

$$x\,\chi_T = \frac{x}{(1+ax)^2} = \frac{1}{4a}\,\mathrm{sech}^2\Big(\frac{\ln(ax)}{2}\Big) = \frac{\alpha\,\omega}{a},\qquad \alpha = \frac{1}{1+ax},\ \omega = \frac{ax}{1+ax},\qquad \chi_T = \alpha^2 ,$$

  the modem's 4 alpha omega = sech^2 phi with phi = (1/2) ln(a x), half of Mercator's ln x (as 2198's X5).
- Thomas-Fermi: one hump, peak at x = 2.105 (t = 0.744), height 0.4864; slopes d ln(x chi)/dt = +0.996 at t = -6
  and -1.90 at t = +6 (rises like e^t, falls toward e^(-2t)): asymmetric. Best single sech^2 (a guide only):
  A = 0.4914, t0 = 0.631 (x0 = 1.879), w = 1.848, max residual 4.6 % of the peak (rms 1.9 %). Two widths: w_near =
  2.11, w_far = 1.60, residual 1.9 %. Tietz's exact sech^2 (w = 2, x0 = 1/a = 1.865) is within 7.3 % of the peak.

## Predictions against results
- P1 held (chi'(0) = -1.5880710).
- P2 held (Tietz 6.7 % at x <= 10; tails differ; the slope a is 50 % off).
- P3: the order FAILED in the good direction: predicted 2 to 4 misses, found 0 (to 8s and beyond). First p, d, f
  at 6.6, 26, 66 against "5, 21, 58 within 30 %": d and f held, p just outside (32 %).
- P4: closures held (7 of 7 as "whole subshells, Z + 1 opens the next s"). The count FAILED: 57 differing
  configurations, not 10 to 25. My claim that one-s-electron exceptions "cannot be reproduced in principle" was WRONG
  for d10 s1: Cu, Ag, Au come out (the d drops below the s with one s electron left).
- P5: shape held (asymmetric, slopes 1 and toward 2); the misfit FAILED in the good direction (4.6 %, not 10 to 20 %).
- P6 held (N/Z between 0.98 and 1.20).

## Slips
- First solver for C and D used eigvalsh_tridiagonal on W^(-1/2) A W^(-1/2) with W = r^2 or x chi spanning 30
  decades: spurious degenerate levels (e.g. 1s = 2s thresholds, 564 "bound states" at Z = 20). Replaced by the Sturm
  count (negative pivots) with bisection; the Tietz control then matches the exact a k(k+1) to 1e-5. The broken output
  was overwritten; this note is its only record.
- The BVP with a finite-difference Jacobian peaked at 1.08 GB resident (over the 500 MB budget); an analytic Jacobian
  and a coarser start mesh bring the whole run to 184 MB, with out.txt identical apart from the node count.
- A string of orbital letters was too short for l = 8 (IndexError); lengthened.

## Limits
- From memory, not checked: chi'(0), Tietz's a = 0.53625, Latter's cut, Fermi's 0.155 (2l+1)^3, the textbook
  ground configurations and exception list, Madelung's rule, and the attribution below.
- Prior art (from memory, not opened): the n + l rule was justified from the Thomas-Fermi atom by Klechkovskii
  (1950s; "Klechkovsky's rule" in Russian texts); Fermi (1928) estimated the first appearance of p, d, f from TF;
  Latter (1955) computed levels in the TF potential. So section C is most likely a target hit of a published result,
  not new physics; what is ours is the chain from the net's kernel and the identity of Tietz's form with 2198's lens.
- Thomas-Fermi is semiclassical mean field without exchange; the continuum Schroedinger and Poisson equations are
  used, not the walk on the net. Exclusion is put in. Latter's tail is put in (section D only).
- The thresholds give the order, not the Z: openings are off by up to 30 % (s early, d and f late).
- Section D shows that fixed-Z energy filling in TF + Latter does not give the transition rows; no self-consistent
  Hartree(-Fock) improvement was tried. No energies compared with measurement.

## NEW relative to earlier records
- vs CRY-1999 (the lens put in): the lens is Tietz's closed form of the Thomas-Fermi atom (lambda = 2 Z R,
  R = b/a), to 5 to 7 % where 93 % of the electrons are; and E = 0, put in as a Sturmian choice there, is the neutral
  TF atom's chemical potential.
- vs CRY-1998 (Madelung's grading chosen to match): the order n + l, then n, is now forced by the TF field's
  zero-energy thresholds with nothing fitted (0 inversions to 8s); CRY-1998's count then gives the closures.
- vs CRY-1246, CRY-1984 (hydrogen's shells on the net's 1/r): screening of that 1/r by counted states turns hydrogen's
  grouping n into Madelung's n + l.
- vs 2198's threshold slopes (s last inside a group): reproduced by the real TF field, not only to first order in
  the lens.
