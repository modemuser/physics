# run2185: a spin-1/2 walker about a fixed centre, bound by the net's kernel; the p level splits by spin

Written 9 Dec 2026 by a later session from the saved outputs. The run was launched and stopped by the previous session
before any analysis. No new computation was done for these notes except `analyse.py` and `fill.py` (both read the saved
`res_*.json`, seconds) and a small table script on the same json. One job, `run.py B 96 2 0.785 S 30`, was still running
when these notes were written (33 min of CPU, no `res_B_S_L96_a2_m0.785.json` yet): it is NOT included. If it lands, it adds
way S at a = 2 in the large box and up to 30 states (d levels in way S); the tables below then get one row and two checks.

## 0. The first thing to know: which step the converged numbers are for

`run.py` has two models. Model A is run 1803's 16-component pair step (CRY-947), the walk itself. Model B is a CONTROL: a
four-component Dirac step with the same mass shell cos w = cos m cx cy cz and the cube's full symmetry, normalised by hand
(`run.py` docstring: "NOT a local walk; a control"). Every converged number below (L = 62, 64, 96; all seven V and six S
rows) is model B. Model A was run only at L = 32 with 22 states (`outA.txt`) and is not readable: no degeneracies (every level
x1), J^2 = 1.2 to 3.0 and not j(j+1), and the p-like and s-like levels interleave. `valleys.py` / `out_valleys.txt` show why it
may be so: model A has band points at rest (w = m) at several momenta (Gamma with 4 states, and two families of 12 points with
2 states each on a 16^3 grid), so the low-energy sector is larger than one spin-1/2 doublet and the bound states of the valleys
mix (a reading, not tested). `batchA.sh` also planned L = 48 and 64 for model A; those never ran. So:

- NOT shown: that the walk's own 16-component step splits the p level as below. What is shown is that a spin-1/2 step with the
  walk's mass shell and the cube's symmetry does, and which way the sign goes.
- The handover's "the walk itself splits the p level" was a reading of `outD.txt`, which is model B. Corrected here.
- The doubling of run 1803 (two spin-1/2 doublets at rest) is not present in model B by construction (one doublet): not tested.

## 1. Searched first

CRY-1569 (run 1933, first atom): H = [w(k) - m] - g K on the BCC sites; 2s lies below 2p by 0.065 and 0.018 of the ground
level at a = 4, 6 (shrinking about as a^-3); shells 1, 1+3, 9; the 1s is shifted by graininess (50, 14, 6.5 per cent at
a = 4, 6, 8). CRY-1706 (run 1971): mirrors sort s, p, d; <2p_z|z|1s> = 0.41 a_B; <2s|z|1s> = 0. CRY-947 (run 1803): the
16-component walker, two doublets at rest, mass shell exact to 3e-15. CRY-1950 with its correction CRY-1954: with spin 1/2
and a pairing rule put in, 10 of 14 light ground states; four misses (Li-7, Be-9, B-10, O-17) are orbital; E8 enters neither
score. Nothing on file had a spin-orbit splitting on the net or a filling order for a walker with spin about a fixed centre.
NEW relative to CRY-1569 and CRY-1706: spin (j = l +- 1/2), the splitting and its sign by how the kernel enters, the order
of levels at j resolution.

## 2. What was tested and why

A fixed centre (a closed four, helium-4, spin 0, one site) and one nucleon as a spin-1/2 walker, bound by the net's kernel
K(r) -> 1/(pi r) (run 1933's `setup`, unchanged), g = pi/(tan m * a_B) so that the continuum 1s level is
E1c = -tan m (g/pi)^2 / 2. Two ways the same kernel enters (said apart):
- V (a phase per tick, as run 1933): H = P [ (w(q) - m) - g K(r) ] P, P the positive-energy spin-1/2 band projector;
- S (the mass angle, m -> m - g K(r), the rate of meeting): H = P [ (w(q) - m) - g K(r) X ] P, X the swap of the hands (beta),
  linearised in g K inside the projector.
Question: does anything in the step split j = 3/2 from j = 1/2 for l = 1, and with which sign; what is the order of levels
(filling); what do the E1 strengths do. Labels: multiplicity, parity (by the matrix D with D U(q) D^-1 = U(-q)), <L^2>, <J^2>
(central differences), cube irreps by multiplicity (2 = G6, 4 = G8; d5/2 = G7 + G8). Hermiticity 1e-14; ARPACK tol 1e-10.

## 3. Predictions (from predictions.md, written before any computation), scored

1. SIGN. "Way (V): ... j = 1/2- (G6-) BELOW j = 3/2- (G8-): the atom's sign. Way (S): the opposite sign, 3/2- below 1/2-."
   HIT in every setting computed: V p1/2 below p3/2 in 7 of 7; S p3/2 below p1/2 in 6 of 6 (model B).
   "Size: of order (g/pi)^2/4 of the p level's binding for (V)": PARTLY MISSED. Measured split / |E_p centroid| for V: 0.0376
   (a = 4), 0.0796 (a = 3), 0.474 (a = 2), 0.332 (a = 3, m = 0.5), 0.0444 (a = 3, m = 1.1), against (g/pi)^2/4 = 0.0156, 0.0278,
   0.0625, 0.093, 0.0072: larger by 2.4, 2.9, 7.6, 3.6, 6.2. On the other form of the prediction (ratio splitting/(E_p - E_1s)
   between alpha^2/12 and alpha^2/4, alpha = g/pi): inside the range at a = 4, a = 3 and m = 0.5 (3 of 5); above it at a = 2 and
   m = 1.1. "growing with g": HIT (a = 4, 3, 2: ratio 0.011, 0.021, 0.123). "falling with the mass angle roughly as 1/m^2":
   NOT TESTED at fixed well (g = pi/(tan m a) changes with m by construction); at fixed a = 3 the split falls 0.00976, 0.00114,
   0.00032 for m = 0.5, 0.785, 1.1: faster than 1/m^2.
   "d: (V) 3/2+ below 5/2+": HIT (a = 2, L = 96: 3/2+ below by 0.000428). "(S) 5/2+ below 3/2+": NOT TESTED (no d level in the
   S runs: only 12 states). "5/2 splits into G7 + G8 by the cube, slightly": HIT in V (6.1e-6; G7 part lower); S not tested.
   "Whether the doubling doubles every level": NOT TESTED (model B has no doubling; model A unresolved).
2. FILLING. "s holds 2 per kind, 4 with two kinds": HIT (every s level x2, J^2 = 0.75 to 0.82; but it is a count; "not the same
   statement" as the closed four is a reading, not tested). "With the net's 1/r kernel the second s state lies below the p":
   S: HIT 6 of 6 (2s below both p levels, by 1.4e-4 to 2.0e-3 below the p centroid); V: HIT 5 of 6 at a = 3, 4 and the mass
   variants (2s below both); at a = 2 (V) the 2s lies BETWEEN the two p levels (p1/2 -0.04973, 2s -0.04293, p3/2 -0.03182):
   a miss of the plain statement. "Closures per kind 2, 4, 10, 28 (hydrogen's), not 2, 8, 20": the order found has closures per
   kind 2, 4, 6, 10 (V, a = 3, 4) or 2, 4, 8, 10 (S) up to the p shell; the measured 2, 8, 20 is NOT reproduced (see 6). A closure
   at 8 per kind does appear in way S (1s^2 2s^2 p3/2^4), but it is not the measured one (1s^2 p3/2^4 p1/2^2). "A short well gives
   2, 6, 8 (S) or 2, 4, 8 (V)": NOT TESTED (no short well was run). "Six independent = p3/2 + p1/2 per kind: a count only":
   it is a count (4 + 2 = 6 per kind); no clean match.
3. SCORE. "Net's own order with way V: 3 to 5 of 12": HIT (forced 3, allowed 4; scored with `fill.py`, the rule is a put-in).
   "Order p before 2s with way S: odd-A all hit, even-even hit, 12 of 12 allowed, 9 of 12 forced": result 12 of 12 allowed,
   10 of 12 forced, odd-A all hit: allowed HIT, forced count was one better than predicted (a miss of the number). But this
   order is NOT the net's: the net's kernel puts the 2s below the p in every S setting, and with the net's own S order the
   score is forced 5, allowed 7, and Li-7, He-5 stay misses (third nucleon in 2s: 1/2+). "Li-7, Be-9, O-17 hit with (S)":
   true only for the assumed p-before-2s order. Note also that the d order for S in `fill.py` (d5/2 below d3/2, and where 3s
   and 2p sit) is typed in from the S sign, not computed.
4. A = 5. "the p level is BOUND for any 1/r kernel that binds s": HIT in the sense that in all 13 settings the p levels are bound
   (below the box edge -g/(pi L/2), marked ~ in `analyse.py` output for box states). The scene has no MeV scale: He-5's 20.6 MeV
   was not set up and He-5's unboundness is not tested; the kernel cannot decide it (as predicted).
5. E1. "no E1 s1/2 -> s1/2": HIT to 1e-4 or better (sum |<2s|r|1s>|^2 = 1e-9 to 6e-5; but 9e-3 at m = 0.5, V, where the 2s and
   the p1/2 lie within 4e-4 and the parity of the levels is 0.99, mixed; noise from the near-degeneracy, not chased).
   "B(p3/2 -> s) = B(p1/2 -> s) per decaying state up to the splitting's distortion (a few per cent)": HIT only for V at weak
   coupling (a = 4: ratio 0.990; a = 3, m = 1.1: 0.975; a = 3: 0.946); MISSED at a = 2 V (0.69), m = 0.5 V (0.75), and for all S rows
   (1.13 to 1.51). Rates by the cube of the line energies: V ratio 1.01 to 1.02 at a = 3, 4; S 1.10 to 1.51. Not tested: |Delta j|
   <= 1 for G6 <-> G8 as a selection rule on its own, E2, M1.

## 4. Results (model B, no-pair spin-1/2 Hamiltonian; energies per step, E = w - m; L = 96 unless noted)

split = E(p3/2) - E(p1/2) (positive: 1/2- lower, the atom's order); ratio = split / (p centroid - 1s); rel = split / |p centroid|;
p centroid = (4 E3/2 + 2 E1/2)/6; Delta_2s = E(2s) - p centroid.

| way | a | m | g | E 1s | E 2s | E p1/2 | E p3/2 | split | ratio | rel | Delta_2s |
|---|---|---|---|---|---|---|---|---|---|---|---|
| V | 2 | 0.785 | 1.5708 | -0.183351 | -0.042927 | -0.049728 | -0.031822 | +0.017906 | +0.1230 | +0.474 | -0.00514 |
| V | 3 | 0.785 | 1.0472 | -0.067744 | -0.016108 | -0.015142 | -0.013998 | +0.001144 | +0.0214 | +0.080 | -0.00173 |
| V | 4 | 0.785 | 0.7854 | -0.034767 | -0.008493 | -0.008120 | -0.007822 (x3) | +0.000298 | +0.0111 | +0.038 | -0.00057 |
| V | 3 | 0.500 | 1.9169 | -0.154245 | -0.036295 | -0.035869 | -0.026108 | +0.009761 | +0.0782 | +0.332 | -0.00693 |
| V | 3 | 1.100 | 0.5330 | -0.032376 | -0.007754 | -0.007404 | -0.007085 | +0.000320 | +0.0127 | +0.044 | -0.00056 |
| S | 2 | 0.785 | 1.5708 | -0.120374 | -0.029970 | -0.026640 | -0.028675 | -0.002034 | -0.0220 | -0.073 | -0.00197 |
| S | 3 | 0.785 | 1.0472 | -0.054116 | -0.013508 | -0.012773 | -0.013310 | -0.000537 | -0.0131 | -0.041 | -0.00038 |
| S | 4 | 0.785 | 0.7854 | -0.030633 | -0.007763 | -0.007390 | -0.007589 (x3) | -0.000199 | -0.0086 | -0.027 | -0.00024 |
| S | 3 | 0.500 | 1.9169 | -0.097004 | -0.024483 | -0.021944 | -0.023592 | -0.001648 | -0.0223 | -0.072 | -0.00144 |
| S | 3 | 1.100 | 0.5330 | -0.027917 | -0.006930 | -0.006663 | -0.006856 | -0.000193 | -0.0091 | -0.028 | -0.00014 |

The S, a = 2 row is the box L = 62 value (L = 96 not yet finished; L = 62 and 64 agree to 1.5e-3 of the split). V a = 2 row is
L = 96 (L = 62, 64 in 4.1). Higher levels: V, a = 2, L = 96 (30 states): 2p1/2 -0.020023 (x2), 3s -0.017549, d3/2 -0.014458 (x4),
2p3/2 -0.014266 (x4), d5/2 -0.014028 (G8, x4) and -0.014034 (G7, x2); the level at -0.0101 (parity -0.46) is a box state. All
p1/2 levels: J^2 0.69 to 0.80 (0.75 expected), L^2 1.5 to 2.0 (2 expected); p3/2: J^2 3.62 to 3.75 (3.75 expected), L^2 2.0 to
2.07; s: J^2 0.75 to 0.82, L^2 0.02 to 0.34. The deviations are the strongly bound, small-radius cases (a = 2), where the
central-difference L is poor: labels are by multiplicity and parity first.

Splitting against the Dirac-Coulomb rule alpha^2/12 on (E_p - E_1s) with alpha = g/pi = 1/(a tan m): V ratio / (alpha^2/12) =
5.9 (a = 2), 2.3 (a = 3), 2.1 (a = 4), 2.5 (m = 0.5), 5.3 (m = 1.1). A guide: V tends to about twice the textbook's number at
weak coupling, not to it (the denominator contains the 1s shifted by graininess, CRY-1569; not analysed further).
Way S against V: |split_S / split_V| = 0.11 (a = 2), 0.47 (a = 3), 0.67 (a = 4), 0.17 (m = 0.5), 0.60 (m = 1.1): the same
order of size, opposite sign, not equal and opposite.

### Convergence in L
- V, a = 2, m = pi/4 (L = 62, 64, 96): E(1s) -0.183354, -0.183350, -0.183351; E(p1/2) -0.049730, -0.049728, -0.049728; E(p3/2)
  -0.031816, -0.031818, -0.031822; split 0.017914, 0.017910, 0.017906 (4.5e-4 relative between 62 and 96). Higher levels move
  more (2p1/2 -0.019834, -0.019876, -0.020023): box states, not claimed.
- S, a = 2 (L = 62, 64 only): split -0.002034, -0.002031; 2s -0.029970, -0.029957.
- L = 16 (check runs `res_*_chk.json`, with `floquet.py`): the box is too small; p3/2 is unbound in S (+0.0032).
- For a = 3, 4 and the mass variants there is ONE size (L = 96) and no second size: convergence is not shown, only inferred
  (mean radius of the p levels 14 to 24 links against a half-width of 48; the same order and relative size as at a = 2).
  The brief's "converged in L at all five settings" holds for a = 2 (V) and a = 2 (S, L = 62 to 64 only); not demonstrated
  elsewhere.

### Check against the exact step (floquet.py, L = 16, a = 2, V and S)
The unitary W with the kernel, diagonalised exactly (no no-pair projection) against the no-pair Hamiltonian: sign and order
agree (V: p1/2 -0.0396 below p3/2 -0.0089 exact, against -0.0433 and -0.0090 no-pair; S: p3/2 +0.0043 below p1/2 +0.0113
exact, against +0.0032 and +0.0090). Energies differ by 4 to 10 per cent in the strong-coupling box (positive-band projection
dropped pair mixing, a limit). Only model B, only L = 16. Not done at the sizes of the table.

### A level missed, not a split (a = 4)
At a = 4 the fourfold shows as x3 in both ways (J^2 3.75, L^2 2.04, spread 1e-15) and the run asked for 12 states: the list
is 2 + 2 + 3 + 2 + 2 + 1, the last a box state. The cube cannot split a G8 (it is irreducible), the degeneracy of the three found
is 1e-15, and their mean J^2 is that of the fourfold: so one copy was missed by the Lanczos search (known: a single starting
vector can miss a degenerate copy), not split off. Not re-run (no new computations). The p3/2 energy at a = 4 is unaffected;
the J^2 and E1 sums at a = 4 are over 3 of 4 states (the B values are per decaying state, so also affected little).

## 5. Filling and score (fill.py; the filling rule is a put-in)

Rule: each kind fills the levels in order, 2j + 1 a level; closed levels and even numbers J = 0; odd A: the odd nucleon's j and
parity; odd-odd: J from the two j. Measured values `registry/data/iaea_ground_states.csv`. Orders, from the table above:
- net, way V (a = 3, 4 order): 1s, 2s, p1/2, p3/2, 3s, ... closures per kind 2, 4, 6, 10, 12: forced 3, allowed 4 of 12
  (misses He-5, Li-7, Be-9, B-10, B-11, C-13, N-15, O-17; hits Li-6, C-12, O-16). At a = 2 the V order is 1s, p1/2, 2s, p3/2.
  The typed order in `fill.py` beyond p3/2 does not follow the a = 2 list exactly (2p1/2 comes before 3s there): the score
  below p3/2 is not sensitive to it.
- net, way S: 1s, 2s, p3/2, p1/2: closures 2, 4, 8, 10: forced 5, allowed 7 (misses He-5, Li-7, C-13, N-15, O-17).
- p before 2s, way V sign (assumed, not the net's): forced 5, allowed 7. p before 2s, way S sign (assumed): forced 10, allowed
  12 of 12, every odd-A nucleus right.
The last is the textbook's j-j shell model order (1s, p3/2, p1/2, d5/2, 2s, d3/2); it is reached only by assuming a short well
that puts the p below the 2s. The net's own 1/r kernel does not do that at any setting tried. And it is not independent of
E8 or of the walk: CRY-1954 already says the pairing score does not involve E8; the even-even hits (J = 0) are automatic.

## 6. Structure, guide, reading

STRUCTURE (computed on the saved eigenvectors; model B, the no-pair step, L = 96 unless said):
- A spin-1/2 step with the net's mass shell and cube symmetry, bound to a fixed centre by 1/(pi r), has s (x2), p1/2 (x2),
  p3/2 (x4) levels with J^2 = 3/4 and 15/4, parity -, and the spin-orbit splitting is of one sign in way V (1/2- lower) and
  the opposite in way S (3/2- lower), in every setting computed. The splitting is of order 0.03 to 0.5 of the p binding.
- In way S the 2s level lies just below both p levels in all six settings; in way V it lies below both except at a = 2.
- E1 into the s level has the same strength from p3/2 and p1/2 per decaying state at weak coupling in way V (to 1 to 5 per cent
  at a = 3, 4), and not otherwise.
GUIDE (said each time as a guide, not a result):
- The opposite sign for a scalar coupling is the textbook's (a vector attractive potential and a scalar one enter the
  spin-orbit term with opposite signs); recalled, not opened in this run.
- The Dirac-Coulomb n = 2 rule alpha^2/12 as the weak-coupling reference; V is about twice it.
- The assumed p-before-2s order, which is what lithium-7 would need, as a target for which short well or which other change
  of the kernel would be required (not computed).
READING (not shown):
- That the binding of a nucleon to a four is of the second kind (a change of the mass angle, a meeting) and not the first
  (a phase). Nothing in this run chooses between V and S: the sign is set by which way the kernel is put in, so "the walk's own
  sign" is a statement about two readings, not a derived sign. This is why the run's result is conditional, not a derivation.
- That the doubling of the 16-component walk changes nothing here.

## 7. What is put in

(1) The kernel K(r) -> 1/(pi r) of the net, as a fixed centre's well (CRY-1569's put-in; the net's own kernel, the centre is not
derived as a closed four: a fixed site); (2) its strength g = pi/(a tan m), a parameter, a = 2, 3, 4, m = 0.5, 0.785, 1.1;
(3) HOW it enters: V or S, both computed, neither chosen; (4) spin 1/2 per nucleon across the modem (CRY-1950's put-in 1),
here the positive-energy bands of a four-component control step; (5) for the score only: the filling rule and the pairing rule
(CRY-1950's put-in 2, textbook independent-particle filling), and the typed orders. No fit to measurement; the measured J-parity
is used only in the score.

## 8. NOT done

- The 16-component walk itself (model A) at a size where it can be read: L = 48 and 64 never ran; the L = 32 output is not
  readable (section 0). So no claim about the walk's own step, and no test of the doubling.
- Convergence in L at a = 3, 4 and the mass variants (one L), and way S at a = 2 in L = 96 (job still running).
- d (and higher) levels in way S: the S d order and `fill.py`'s S orders beyond p are typed in, not computed.
- A short well (the one change that puts p below 2s): not run; the kernel's cubic part for p: none possible (G8 does not split).
- Mass dependence at fixed well (fixed g); a missing copy of the a = 4 fourfold.
- Item 4: He-5's binding in energy units (no MeV scale in the scene). Item 5 beyond E1 into s: E2, M1; the gamma table; mirror
  ratios; the dipole identity of CRY-1951 not tested here.
- Second line (slot label as orbital state) and the thin crack at five (CRY-1948): not started.
- Exact step beyond L = 16 (floquet.py).
No score was faked: where a prediction was not computed it is marked NOT TESTED above.

## 9. Slips

- The run was launched after the day's work had been wrapped up and stopped before analysis (coordinator's mistake, see the
  handover); analysis and these notes were finished from the outputs by a later session.
- The handover said "the walk itself splits the p level": the numbers it read were model B, the control, not the walk.
- The caller's summary said converged at all five settings: the L comparison exists only for a = 2.
- CRY-1569's a^-3 shrinking of the 2s - 2p gap was not compared with the Delta_2s column (not analysed).
- The a = 4 x3 is a missed copy, not a split.
- The forbidden-dipole sums at m = 0.5 (V) are 9e-3 and 0.6 for p3/2 <-> p1/2: the 2s and p1/2 are near-degenerate and the
  eigenvectors of that cluster are mixed in parity (0.99); a cluster artefact, not chased.
- L = 64 and 62 give different 2s-1s "forbidden" sums (3e-4 and 4e-9): noise in a quantity that should be zero.

## 10. Limits

One sign of the spin-orbit term and its size on a control step, in the no-pair approximation, for a fixed centre, a flat
(finite K(0) = 0.6966) 1/r well, one nucleon; no two-body force, no isospin (two kinds enter only the count); a box of L = 96
at most; no continuum, no He-5 resonance. The kernel is put in and its second-kind or first-kind coupling is not derived.
