# run2187: the 16-component walk itself, bound by the net's kernel: does the p level split by spin, and which way?

Written 9 Dec 2026 (a sub-agent to a brief). One run, folder `sims/run2187/` (checked free before use). Nothing outside
the folder touched; 2185's files read, not edited (`run2185_copy.py` is a copy).
Files: `run.py` (solver), `bands.py` (band pick), `sym.py`, `sym2.py`, `probe*.py` (step's symmetry, band probes),
`analyse.py`, `analyse_full.py`, `analyse_full2.py`; batches `batch1.sh`, `batch2b.sh`, `batch3.sh`, `batch4.sh` (`batch2.sh`
stopped, see slips); outputs `out*.txt`, `res_*.json`, `table.json`, `out_table.txt`, `out_full*.txt`.

## 1. Searched first

- `registry.py find`: "doubler valley walk bound" (0), "spin orbit walk" (0), "fermion doubling" (3: MAT-119, CRY-108,
  CRY-417), "16-component bound state" (0). `seen.py`: "doubler valley", "spin orbit splitting", "doubling bound walker"
  (0 each). A regex over all titles (doubler | spin-orbit | valley) found the old map's doubling records (MAT-106 to
  MAT-132, QUA-128 to QUA-131), CRY-636 (run 1662: the tick's doubling is not evaded; seven further classes, spin-1 type
  nodes, for the MASSLESS V_L), CRY-1868 (the closure series 2, 6, 14, ... as a count on E8), CRY-1973, CRY-1974.
- Read: CRY-947 and run 1803's notes (the 16-component pair step; two spin-1/2 doublets, w type and theta type, equal at
  rest and on the cube axes); CRY-1569, CRY-1706 (the first atom, no spin); CRY-1185 (X commutes with the step at q = 0);
  CRY-1973, CRY-1974 and run 2185's predictions, notes, `run.py`, `valleys.py`, `out_valleys.txt`, `outA.txt`.
- Nothing on file had: the bound states of the 16-component step read by valley, the step's point group, or what the
  lattice turns do to the walker's spin. NEW relative to CRY-1973 (model B, the control): the same question on the walk's
  own step (CRY-947), with the doublers separated; NEW relative to CRY-947: the step's symmetry group and the second
  spin it carries.

## 2. What was tested and why

Run 2185's model A (the 16-component step, whole zone) was unreadable at L = 32. Question: is that the doublers, and
once they are separated, does the walk itself split the p level by spin, with which sign in way V (a phase per tick,
H = P[(w - m) - gK]P) and way S (the mass angle, H = P[(w - m) - gK X]P)? Binding put in exactly as in 2185 (run 1933's
K(r) -> 1/(pi r), g = pi/(a tan m)); the no-pair projection onto the positive-energy spin-1/2 bands as in 2185.

## 3. Predictions (predictions.md, written before any computation), scored

Scored in section 7 after the results.

## 4. What was found on the way about the step itself (computed, floating point, exact to 1e-14)

1. **Point group: D4h, not the cube's O_h** (`sym.py`, `out_sym.txt`). Of the 48 signed permutations R of the axes,
   exactly 16 have a unitary D_R with D_R U(q) D_R^-1 = U(R q) (null space of dimension 1, residual 5e-15; the others
   have none): the eight sign flips and the swaps of x and z. The step is tetragonal with y the special axis. The
   threefold turn about the body diagonal is NOT a symmetry. Reading: the fixed order of the thirds in V* (z y x in
   one block, x y z in the other) leaves the middle axis y apart. Time reversal T (antiunitary, D U(q)* D^-1 = U(-q)^dag)
   exists, with T^2 = +1 on all sixteen components.
2. **The 4-band Gamma valley has no hidden O_h either** (`probe2.py`): no constant 16 x 16 D carries the w + theta band
   projector at q to the one at Rq for the threefold turn; gauge-invariant overlap spectra <u(q1)|1 or X|u(q2)> change
   under the threefold turn by 7.7e-4, 3.1e-3, 1.2e-2, 4.5e-2, 0.14 at |q| = 0.05, 0.1, 0.2, 0.4, 0.8 (`probe3.py`): the
   breaking goes as q^2, the same order as the spin-orbit term itself. Under the fourfold turn about y: 3e-15.
3. **The lattice turns act on the walker as an ordinary (integer) representation.** The spin generators J (run 1659's
   JT; Casimir 3/4 on 8 components, 0 on 8) turn as a vector under every D_R (D J D^-1 = R^T J to 1e-15), but the bound
   states include one-dimensional irreducible pieces (levels of multiplicity 1 with C2x eigenvalue +-i and C4y eigenvalue
   e^{i pi/4} at once): D_C2x D_C4y D_C2x^-1 = i D_C4y^-1, which after a rescaling of D_C4y is the relation of an
   ordinary representation of D4 (C4y^4 = +1). So there is no Kramers pairing and no double-group degeneracy: exact
   degeneracies are 1 and 2. Reading: the step's components are quaternions turned from both sides; the turn acts on a
   second spin 1/2 beside J. In the Gamma valley the four positive-energy states at rest are J = 1/2 times this second
   1/2 (the w-type and theta-type doublets of run 1803): 1/2 x 1/2 = 0 + 1.
4. **The w-type doublet alone is not a smooth band at rest** (`probe.py`): near the cube axes its projector is continuous
   (change 7.6e-3 at distance 1e-2, 7.6e-4 at 1e-3), but at q = 0 its limit depends on the direction of approach (0.21 at
   both distances): the w and theta doublets meet at rest with a gap of order q^4 (1.4e-9 at |q| = 0.01, 1.4e-13 at
   0.001). So model A1 of the predictions (w doublet alone) was dropped before any bound-state run: the Gamma valley must
   keep both doublets (A4).
5. **2185's band pick was not wrong at m = pi/4**: the w band never rises above the heavy band (share 0 of 4000 random q),
   so sorting by quasi-energy (2185) and picking by the analytic labels (here) give the same four bands there.
6. **The doublers bind deeper than the particle**: in the whole zone (all valleys) at a = 2 the lowest levels are
   at -0.270 and -0.262 (Gamma share 0.34, radius 1.9 links), against the Gamma valley's own 1s near -0.12: the
   theta-type valleys at the X class and the six (pi/2, pi/2, 0) classes carry their own hydrogens, deeper and
   strongly mixed. This, and not a failure of the step, is why 2185's model A at L = 32 was unreadable (its lowest levels
   -0.2694, -0.2622 are these; reproduced here at L = 24 and 48 to 1e-3).

## 5. Method (how the valleys were separated, and why it is not a fit)

`run.py`: the no-pair Hamiltonian of 2185 written in momentum space on the momenta of the periodic box with |q| < qc,
the four positive-energy spin-1/2 bands (w type and theta type, picked by their analytic quasi-energies, not by order),
the kernel as the exact convolution <q|V|q'> = V~(q - q')/N_s (FFT of run 1933's -gK over the body-centred sites,
padded so there is no aliasing; the cut is the only change). qc = 1.1 is half the distance from the Gamma class to the
nearest doubler class (pi/2, pi/2, 0) at 2.22; 0.8 and 1.4 bracket it. The cut is a choice of which particle we are
looking at (the one at rest at q = 0, whose shell is the proven cos w = cos m prod cos q), not a parameter fitted to
anything; its effect is measured (section 6.3) and stated as a limit. The same code with model B (2185's control) at the
same cut separates what the walk's spinors do from what the cut does. Check without any cut: the whole zone ("qc = 0",
one representative per class of the body-centred net), with every level labelled by its weight in |q| < 1.1.
Labels per level: multiplicity, parity (D_P), traces of C4y and C2x (D4h), J^2, L^2 and J_y^2 from central differences
in real space (as 2185), mean radius, w-type share, Gamma share. Lanczos (eigsh, tol 1e-10) followed by completion of
every eigenspace with the step's symmetries (C4y, C2x, P, T) and a Rayleigh-Ritz step (residuals 1e-12 or better), so a
missed degenerate copy (2185's a = 4 slip) cannot recur in the valley runs.
Grouping (`analyse.py`): even parity with L^2 < 3 is s, odd parity is p; J^2 < 2.3 is j = 1/2, above is j = 3/2; the first
4 s states are 1s, the next 4 are 2s, the first 4 p states with j = 1/2 are p1/2 and the first 8 with j = 3/2 are p3/2
(A4; for B 2, 2, 2, 4). Each group is given by its centroid and its spread (max - min).

## 6. Results

Energies per step, E = w - m; group centroids (A4: 1s, 2s, p1/2 of 4 states, p3/2 of 8; B: 2, 2, 2, 4); split =
E(p3/2) - E(p1/2) (positive: p1/2 lower, the atom's order); rel = split / |p centroid|, p centroid = (2 E3/2 + E1/2)/3;
ratio = split / (p centroid - E 1s). Full table of every run: `python analyse.py` (writes `table.json`); every level of
every run in `res_*.json` and `out*.txt`.

### 6.1 The walk's Gamma valley (A4), qc = 1.1, largest box; the control B at the same cut; B of run 2185 with no cut

| way | a | m | L | E 1s (spread) | E 2s (spread) | E p1/2 (spread) | E p3/2 (spread) | split | rel | ratio | B same cut | B 2185 (no cut) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| V | 2 | 0.785 | 128 | -0.120332 (7.7e-3) | -0.032632 (2.0e-3) | -0.037203 (1.7e-3) | -0.032091 (7.2e-4) | +0.005112 | 0.151 | 0.059 | +0.004700 | +0.017906 |
| V | 3 | 0.785 | 128 | -0.056968 (3.2e-3) | -0.014631 (6.7e-4) | -0.015020 (2.5e-4) | -0.014073 (1.4e-4) | +0.000947 | 0.066 | 0.022 | +0.000902 | +0.001144 |
| V | 4 | 0.785 | 128 | -0.032309 (1.4e-3) | -0.008141 (2.5e-4) | -0.008149 (6.5e-5) | -0.007870 (4.3e-5) | +0.000279 | 0.035 | 0.0115 | +0.000276 | +0.000298 |
| V | 3 | 0.500 | 96 | -0.108701 (6.3e-3) | -0.028589 (1.5e-3) | -0.030808 (9.5e-4) | -0.026253 (2.9e-4) | +0.004556 | 0.164 | 0.056 | +0.004343 | +0.009761 |
| V | 3 | 1.100 | 96 | -0.028620 (1.6e-3) | -0.007295 (3.1e-4) | -0.007413 (9.9e-5) | -0.007119 (6.8e-5) | +0.000294 | 0.041 | 0.0137 | +0.000273 | +0.000320 |
| S | 2 | 0.785 | 96 | -0.101712 (5.6e-3) | -0.027535 (1.3e-3) | -0.026794 (3.9e-4) | -0.028960 (4.4e-4) | -0.002166 | 0.077 | 0.030 | -0.002004 | -0.002034 |
| S | 3 | 0.785 | 128 | -0.050354 (2.2e-3) | -0.013083 (4.4e-4) | -0.012814 (1.1e-4) | -0.013382 (1.1e-4) | -0.000568 | 0.043 | 0.015 | -0.000536 | -0.000537 |
| S | 4 | 0.785 | 128 | -0.029592 (9.8e-4) | -0.007561 (1.8e-4) | -0.007437 (4.0e-5) | -0.007642 (3.6e-5) | -0.000205 | 0.027 | 0.0093 | -0.000199 | -0.000199 |
| S | 3 | 0.500 | 96 | -0.087147 (3.4e-3) | -0.023176 (7.1e-4) | -0.021990 (1.4e-4) | -0.023696 (1.7e-4) | -0.001706 | 0.074 | 0.027 | -0.001652 | -0.001648 |
| S | 3 | 1.100 | 96 | -0.026283 (1.2e-3) | -0.006769 (2.3e-4) | -0.006683 (6.4e-5) | -0.006894 (5.6e-5) | -0.000211 | 0.031 | 0.011 | -0.000192 | -0.000193 |

(B of 2185 for S, a = 2 is its L = 62 value.) In every row the two p groups do not overlap ("clean" in `analyse.py`):
in V the highest p1/2 state lies below the lowest p3/2 state, in S the highest p3/2 state below the lowest p1/2 state.
The same holds in all 51 valley runs (boxes 64, 96, 128; cuts 0.8, 1.1, 1.4; A4 and B): every V split positive, every S split negative, no overlap.

Walk over control at the same cut (split_A4 / split_B): V 1.088, 1.051, 1.029, 1.049, 1.077; S 1.081, 1.063, 1.050,
1.033, 1.099 (rows in table order; walk and control both at L = 96). Levels: A4's 1s centroid lies 1.5 to 2.0 per cent below B's,
the p centroids 0.3 to 2.4 per cent.

### 6.2 Boxes
- V, a = 2: split +0.005111, +0.005113, +0.005112 at L = 64, 96, 128 (4e-4 relative); 1s -0.120280, -0.120334, -0.120332.
- V, a = 3: +0.000981, +0.000948, +0.000947 (L = 64, 96, 128). V, a = 4: +0.000327, +0.000284, +0.000279 (64 is too small:
  p1/2 J^2 1.16, the 2s pushed up); 96 to 128: 1.8 per cent.
- S, a = 2: -0.002174, -0.002166 (64, 96); S, a = 3: -0.000602, -0.000570, -0.000568 (64, 96, 128); S, a = 4: -0.000246, -0.000209,
  -0.000205 (64, 96, 128; 96 to 128: 2 per cent). Mass variants: 64 to 96 within 2 to 7 per cent; no 128.
- The 2s centroid moves most with the box (a = 4, S: -0.008681, -0.007668, -0.007561), as in 2185.

### 6.3 The cut (L = 96)
| | qc = 0.8 | 1.1 | 1.4 | no cut |
|---|---|---|---|---|
| V a = 2, walk | +0.003547 | +0.005113 | +0.006662 | (whole zone: no single number, see 6.4) |
| V a = 2, control | +0.003406 | +0.004700 | +0.005768 | +0.017906 (2185) |
| V a = 3, walk | +0.000831 | +0.000948 | +0.001020 | |
| V a = 3, control | +0.000802 | +0.000902 | +0.000959 | +0.001144 (2185) |
| S a = 2, walk | -0.001993 | -0.002166 | -0.002216 | -0.002247 (whole zone, L = 64) |
| S a = 2, control | -0.001869 | -0.002004 | -0.002033 | -0.002034 (2185) |
| S a = 3, walk | -0.000551 | -0.000570 | -0.000574 | -0.000611 (whole zone, L = 64; cut 1.1 at L = 64: -0.000602) |
| S a = 3, control | -0.000521 | -0.000536 | -0.000539 | -0.000537 (2185) |
Way S converges in the cut (the control with cut 1.4 equals the control with none to 0.05 per cent; the walk's whole
zone agrees with its cut 1.4 to 1.4 per cent). Way V does not at strong coupling: at a = 2 the control's split is 0.0058
with the cut and 0.0179 without; the spin-orbit term of a phase-like well comes from short distances, where the
doublers live. The sign does not move with the cut anywhere.

### 6.4 The whole zone, nothing removed (`analyse_full.py`, `analyse_full2.py`, `out_full2.txt`)
a = 2, m = pi/4, L = 48 and 64 (64 lowest states):
- Way S: the p3/2 group is 8 states with Gamma share 0.967 to 0.998, J^2 3.64 to 3.67, at -0.029061 (L = 64; -0.028897 at
  48); the p1/2 group: 3 states found (share 0.975 to 0.984; the fourth above the 64 found), at -0.026815 (L = 64):
  split -0.00225. The walk itself, with every valley present, has p3/2 lowest in way S.
- Way V: the p3/2 group is clean (7 of 8 found, share 0.90 to 0.99, -0.032459 at L = 64); the p1/2 weight (3.48 of 4) is
  spread over odd states mixed with the doublers' p levels (shares 0.10 to 0.56 each) between -0.0738 and -0.0355,
  weighted centroid -0.0476: every part of it below the p3/2 group. Same sign; no single p1/2 energy.
- The s levels are mixed with the doublers in both ways (no even state with share above 0.8 among the lowest 64): the
  1s and 2s of the walk itself are not readable at a = 2.
- a = 3, L = 64 (96 lowest states), way S: all four p1/2 states (Gamma share 0.990 to 0.992, J^2 0.96) at -0.012630 and
  all eight p3/2 (0.990 to 1.000, J^2 3.75) at -0.013241: split -0.000611, against -0.000602 for the cut 1.1 in the same
  box (1.5 per cent). The doublers do not touch the p level at a = 3 in way S.
- a = 3, L = 64 (96 lowest states), way V: the p3/2 group is clean (8 states, share 0.986 to 0.998, J^2 3.72) at
  -0.013982 (cut 1.1, same box: -0.013963); the p1/2 weight is again fragmented over states mixed with the doublers
  (shares 0.41 to 0.57) between -0.01680 and -0.01472, every part below the p3/2 group (cut 1.1, same box: -0.014944).

## 7. Predictions scored (predictions.md)

1. SYMMETRY: "the step has O_h (60 per cent) ... A1 levels clean x2, x2, x4" MISSED. The step has D4h (y apart), acting as
   an ordinary representation; exact degeneracies are 1 and 2; A1 (w doublet alone) was dropped because its projector is
   singular at rest. The levels are read by J^2 and parity as groups of 4, 4, 8 instead.
2. SIGN: "the same as model B in both ways" HIT: 51 of 51 valley runs; the whole zone at a = 2 (S clean, V by weight) and at a = 3 (S clean, split -0.000611; V: p3/2 clean, the p1/2 weight fragmented but all of it below).
3. SIZE: "levels within 2 per cent of B's at weak coupling" HIT at the edge (1s 1.5 to 2.0 per cent, p 0.3 to 2.4);
   "split within 30 per cent" HIT (3 to 10 per cent); "at a = 2 up to a factor 2" HIT (1.09 V, 1.08 S). But B here means
   B at the same cut; against 2185's B with no cut the V numbers at strong coupling differ by a factor 2 to 3.5 (the cut,
   not the walk).
4. A2: "each level twice (w and theta copies) split by less than the p binding; the theta copy splits with the same sign"
   PARTLY: the counts are right (4, 4, 8) and the spread is below the p binding (1s 6 per cent of its binding at a = 2, 3);
   but the four are not two copies: w and theta are mixed in every level (w share 0.05 to 0.69) and the groups split
   1 + 1 + 2 and 1 + 2 + 2 + 1 + 1 + 1 by the D4h pattern of j x 1/2. The sign is that of the whole group.
5. A3: "the whole zone still unreadable at the largest box" PARTLY MISSED: the s levels are unreadable (doublers deeper
   and mixed), but the p levels are readable by their Gamma share: way S cleanly, way V for p3/2 (p1/2 fragmented).
6. CONVERGENCE: "a = 2 and 3 splits to 1e-3 relative between two boxes" HIT (a = 2: 4e-4 over 64 to 128; a = 3 V: 1e-3 over
   96 to 128); "a = 4 to a few 1e-3" MISSED (1.8 and 2 per cent between 96 and 128). The cut is the larger systematic
   (6.3), not predicted.
7. FILLING: "in way S the second s lies below the p levels at all settings" MISSED as stated: with the cut 1.1 the walk's
   2s centroid lies above the p3/2 centroid in all five S settings (by 0.0014, 0.0003, 0.0001, 0.0005, 0.0001); the same
   holds for the control at the same cut, while the control without a cut (2185) has it below, and at cut 1.4 (a = 2) it
   is below again: the 2s place is set by the cut, not decided. No claim on the filling order from this run.

## 8. STRUCTURE / GUIDE / READING

STRUCTURE (computed on the walk's own step; floating point):
- The 16-component pair step has the point group D4h (16 of 48 signed permutations), y apart; time reversal with T^2 = +1;
  the lattice turns act as an ordinary representation; the 3-fold breaking of the band spinors goes as q^2.
- Its positive-energy spin-1/2 sector at rest is nine doublets' worth: Gamma (w and theta, 4 states), the X class (theta, 2),
  six (pi/2, pi/2, 0) classes (theta, 2 each). The doublers bind deeper than the particle at a = 2.
- Bound to a fixed centre by the net's kernel, the particle's (Gamma-valley) p level splits by J into a 4-state j = 1/2 group
  and an 8-state j = 3/2 group; with the kernel as a phase per tick (V) the j = 1/2 group is lower, with the kernel in the
  mass angle (S) the j = 3/2 group is lower; in every setting, box and cut; in way S also with no cut and every valley
  present. Size: the control's (CRY-1973) times 1.03 to 1.10 at the same cut.
GUIDE (said as a guide):
- Dirac's reduction (vector potential: j = 1/2 lower; scalar potential: opposite) is what the signs look like; recalled,
  not derived here.
- qc = 1.1 as half the distance to the nearest doubler; the cut is a choice of which particle is looked at, not tuned.
READING (not shown):
- That y is apart because of the fixed order of the thirds; that the second spin is the right-hand turning of the
  quaternion; that the 4 = 1/2 x 1/2 groups are the walker's "two kinds" of run 1803 rather than an extra label. 
- That the binding of a nucleon to a four is of the second kind (S). As in 2185, nothing here chooses V or S; the walk
  adds only that the sign is a property of each way, unchanged from the control to the walk itself.

## 9. What is put in

(1) The kernel K(r) -> 1/(pi r) of the net as a fixed centre's well, and (2) its strength g = pi/(a tan m), a = 2, 3, 4,
m = 0.5, pi/4, 1.1 (both as in 2185 and CRY-1569); (3) how it enters, V or S, both computed, neither chosen; (4) the
no-pair projection onto the four positive-energy spin-1/2 bands (2185's); (5) the cut qc (0.8, 1.1, 1.4) or, in the
whole-zone runs, none. No fit to measurement; no measured value used.

## 10. Slips

- The first run of `run.py` printed only the real part of the C2x trace, so one-dimensional levels looked like trace 0
  and I briefly suspected a broken symmetry; `dbg.py` showed the commutators vanish (3e-16) and the eigenvalue was i.
- The first classifier in `analyse.py` called a level s only if L^2 < 1, which dropped the tight 1s at a = 2 (L^2 1.01 by
  central differences) and gave a wrong 1s centroid; corrected (even parity, L^2 < 3) before any number was used.
- `analyse_full.py`'s first file pattern also caught the qc = 0.8 files; corrected.
- Batch 2 (L = 128 for every setting) was too slow; it was stopped after its a = 2, V run (a process I started) and
  replaced by batch 2b (L = 64 everywhere, 128 for a = 3, 4). No result of the stopped job was lost (its a = 2, S run had
  not finished; a = 2 is converged over 64, 96, 128 in V and 64, 96 in S).
- The whole-zone runs pick the bands arbitrarily at a few high-energy crossing points (w with the heavy band at the X
  class; several bands at (pi, pi/2, 0)-type points): 75 to 160 points; this breaks the D4h symmetry there slightly (C4y
  traces not of modulus 1 for doubler-mixed levels). Far from the bound states' momenta; not corrected.
- Predictions' model A1 was dropped after a probe (projector continuity), before any bound-state run of it.
- My background wait loops used `pgrep -f` on the batch names and matched their own command lines, so they never ended; I stopped them (my own shells) after every batch had finished. No run was affected.

## 11. Limits

- No-pair projection; a fixed centre; one walker; the kernel and its two ways are put in.
- Way V's absolute splitting at strong coupling (a = 2, m = 0.5) is not converged in the cut and cannot be, inside one
  valley: the walk's particle and its doublers are not separable there. Its sign is the same at every cut and, by weight,
  in the whole zone.
- The whole zone was run only at a = 2 (L = 48, 64) and a = 3 (L = 64), m = pi/4; larger whole-zone boxes and a = 4
  need more states and memory than the 4 GB per process allowed. In way V the walk's own p1/2 is never a clean level
  in the whole zone (it shares its weight with the doublers' p states); only its place (below p3/2) is read.
- Mass variants have two boxes (64, 96), not three. J^2 and L^2 are central-difference values (0.77 to 0.94 for j = 1/2,
  3.6 to 3.75 for j = 3/2).
- The order of the second s against the p levels is not decided (cut-dependent).
