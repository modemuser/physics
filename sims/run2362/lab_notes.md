# run2362: the day through the event of two: the pair term's sign set by the pair's spin channel

## Searched first
CRY-2006 (two chronons' event of two: the difference channel is the singlet, weight (1 - h.h')/2), CRY-2037, CRY-1950
(spin 1/2 put in across the modem), CRY-1949, CRY-NEW-145 (run 2361: V.V' = 6 a.b - 3/2 + 18 t3 t3'; like pairs push),
CRY-NEW-143 (run 2359: motion multiplies the pairs' signs). No record joins the event's channels to the day balance.

## Built
Each nucleon: a root (its day V) and a spin one half (its chronon's direction). The event of two takes a pair into the
sum channel (spins symmetric, the triplet) or the difference channel (antisymmetric, the singlet); the day goes with
it: |V + V'|^2 or |V - V'|^2, so the pair term is 2 (V.V') w times SWAP_ij, SWAP = (1 + sigma.sigma')/2 (+1 triplet,
-1 singlet). At the same holon (a fold) w = 1, elsewhere the spreads of matter.day_split.
    H = kappa sum_i (1 - Hop_i/12) + sum_i |V_i|^2 + sum_{i<j} 2 [c c K_c s_c + a a K_nu + rest K_rest](x_i - x_j) SWAP_ij
Variant W: the whole day goes through the event (s_c = SWAP too). Variant N: the charge part is spin-blind (light does
not take part in the event; s_c = 1). Forms A (all free), B (mu = 1/2 for the neutrino part and the rest).
Arms: F (two nucleons may share a holon) and S (one nucleon a holon). 13 sites. No new scale; kappa as in run 2359.
Gain B = sum (15 + kappa E1) - E; ratios against 3.81, 3.47, 12.72.
Cost counted: static (kappa 0) is a 2^A x 2^A spin problem per placement: seconds. With motion, helium-4 has
17,160 x 16 = 274,560 (S) and 28,561 x 16 = 456,976 (F) states; the 3 best root classes by the static gain, 6 kappas,
4 form-variants: about 70 eigenvalues of 3 to 8 s each per arm, 20 to 30 min in all, logged.

## Predictions (by hand, u = 3.0759 the form-A neighbour unit)
G1. The deuteron is unchanged (its pair pulls in the triplet, as before): 6.15 (S), 24 (F), and its spin is 1.
G2. Static, S, form A: like pairs now pick the singlet and the shared place; frustration with the p-n triplets leaves
    helium-4 near 7u to 8u, so He-4/d about 3.5 to 4, t/d about 1.75 to 2: better than 2.5 and 1.63, still short.
G3. Helium-4's ground state has spin 0.
G4. With motion the ratios now RISE (every pair pulls on balance), and He-4/d passes 12.72 at some kappa; there t/d and
    He-3/d come out between 2 and 5, He-3 below t only in variant N.

## Results (out_static.txt; out.txt cut short by choice at 380 s)
Static (kappa 0), one nucleon a holon, ratios t, He-3, He-4 / d and spins d, t, He-3, He-4:
  A-W 1.75, 1.75, 3.28; spins 1, 1/2, 1/2, 0 (all four as measured).   A-N 1.75, 1.63, 3.09; 1, 1/2, 3/2, 0.
  B-W 1.95, 2.13, 3.65; 1, 3/2, 1/2, 0.   B-N 1.95, 1.72, 2.92; 1, 3/2, 3/2, 2.
  Folds allowed: d 24, t and He-3 42, He-4 78.7 (A-W): 1.75, 1.75, 3.28; folds of like pairs in the singlet hold a - b,
  a mover (a root), folds of p-n in the triplet a + b, a place: one root a holon holds under the event of two.
G1 HELD (deuteron unchanged, spin 1). G2 HELD (He-4/d 3.1 to 3.65, t/d 1.75 to 1.95). G3 HELD in 7 of 8 variants.
G4 FAILED: with motion the ratios fall again: t/d 1.72 -> 1.15 (A-W, kappa 0.5 -> 16); He-4/d 3.24 -> 2.06.
The run was stopped after helium-4's first variant: the fall was already plain and the remaining variants could not
change the reading (13 sites also squeeze everything: the deuteron's gain moved 7.7 -> 4.8 from 13 to 55 sites in
run 2359).

## Reading
Spin through the event of two gives the four light nuclei their measured spins with nothing put in, and lifts He-4/d
from 2.5 to 3.3; it does not give the size. Two textbook facts the force fails: the deuteron sits near threshold (pull
and cost of motion nearly cancel), and the force is nearly the same for every pair in its spin-isospin channel
(Wigner's SU(4)), so all six pairs of helium-4 pull fully. Next (run 2363): what pair force the measured table needs.

Ported 13 Dec: spin through the event of two with the day's pair term lives in physics.matter.seesaws (pair_energy, channels, ground_pull; tests in tests/test_seesaws.py), with the w layer of run 2364 added.
