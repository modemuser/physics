# Run 2741: spin-orbit from the package's Dirac; Hund's third rule; the fine structure

Test-driven physics: the targets come first as tests (src/python/physics/tests/atoms/test_spin_orbit.py), seen red,
then the physics goes into the package (physics.atoms.spin_orbit). No scripts here; the tests are the run. Record
CRY-NEW-537.

## Searched first

The coordinator searched (registry.py find and seen.py, this repository and the private tree) with "spin orbit fine
structure" and "Dirac hydrogen level Lande"; I read the hits and the package:

- CRY-NEW-444 (run 2704, 2709): hydrogen's 66 NIST levels from the lens (Dirac's levels through the projection,
  modem.lens.level_speed, atoms.transitions.lens_binding) with the QED orders (atoms.lamb, atoms.lamb_orders): median
  relative deviation 1.28e-11. Hydrogen's fine structure E(n, j) to all orders in alpha is therefore REACHED already:
  tests/atoms/test_binding.py test_hydrogen_levels_are_the_electron_through_the_lens_at_bohr_speed (the lens equals
  quantum.spin.dirac_level for n <= 6, every j, to 1e-14) and test_bohr_is_the_slow_limit_of_the_lens (the alpha^4
  term mu alpha^4/8); the level rows in test_target_every_hydrogen_level_is_nists_within_its_error. Not redone here;
  the one row the brief names (2P3/2 - 2P1/2 = 10.969 GHz) is read off the same package levels as one test.
- CRY-2072, CRY-NEW-32 (run 2265, quantum.spin.solve_walk_fine_structure): the two-chirality walk's own 2p split
  approaches Dirac's as sec^2 m with m -> 0 (a lead at alpha = 0.3 .. 0.1).
- CRY-NEW-126 (run 2342): Dirac's equation in the atom engine, spin-free (X2C, atoms.field.hartree_fock
  .dirac_one_electron): no spin-orbit there.
- CRY-NEW-534 (run 2738): many-electron atoms; ground terms H to Ca are NIST's (Hund's first and second rules out of
  the repulsion and the modes' swap sign); Hund's third rule left red: many_electron.ground_level raises (no
  spin-orbit coupling in the package).
- No record derives the Breit-Pauli spin-orbit term from the package's Dirac, gives any J of a many-electron level,
  the Lande interval rule, the sodium D doublet or helium's 2 3P fine structure. New.

## Tested, and why (the targets, each a test)

Values only through physics.data (NIST ASD, data.nist). The NIST tables of C I and Na I are NOT in physics.data
(registry/data has H I, D I, He I, He II, Li I-III): fetching a new table needs approval (procedure, runs.md), so
those two targets are written against data.nist and stay expected failures until the table is there; the fetch
script lists them.

1. Hydrogen: 2P3/2 - 2P1/2 from the package's levels (lens + what the lens leaves out, atoms.transitions) is NIST's
   (H I levels), within NIST's error. Already reached by CRY-NEW-444's machinery; one row read.
2. The Foldy-Wouthuysen reduction of the package's Dirac (the walk's Weyl step and its mirror coupled by the mass
   meeting; generators read off the walk): the positive-energy vertex u(p')^+ u(p) = 1 - c^2 q^2/(8 m^2)
   + i c^2 sigma.(p' x p)/(4 m^2) + O(p^4) (Bjorken and Drell 1964, sec. 4.3; Berestetskii, Lifshitz, Pitaevskii
   sec. 83), and E(p) = m + c^2 p^2/(2m) - c^4 p^4/(8 m^3): coefficients 1/8 (Darwin), 1/4 (spin-orbit), 1/8 (kinetic)
   computed from the package's matrices. The Breit-Pauli spin-orbit term follows, H_so = (1/(2 m^2 c^2)) (1/r) dV/dr
   L.S (Bethe and Salpeter 1957, eq. 13.x).
3. With these coefficients the Breit-Pauli alpha^2 terms (mass-velocity, Darwin, spin-orbit), averaged over
   Schroedinger's hydrogen states, give the alpha^4 term of the package's exact Dirac level (quantum.spin.dirac_level)
   for every n <= 4, l, j: -(alpha^4/(2 n^3)) (1/(j + 1/2) - 3/(4n)) (Dirac 1928; Bethe and Salpeter eq. 17.x).
4. Hund's third rule: C 3P0, N 4S3/2, O 3P2 (NIST Ground Level), and the J of every ground level H to Ca.
   Many electrons: H_so = sum_i zeta(r_i) l_i.s_i, zeta = (alpha^2/2) (Z - N_others(r))/r^3 in the atom's own field
   (Gauss: (1/r) dV/dr of the nucleus and the others' charge); the two-body spin-other-orbit and spin-spin terms of
   Breit-Pauli are LEFT OUT (stated in the code). Diagonalized with the repulsion on the open subshell's modes; J read.
5. Lande's interval rule in carbon's 3P (NIST C I): (E(J=2) - E(J=1))/(E(J=1) - E(J=0)), measured 1.646 (pure LS with
   one-body spin-orbit: 2).
6. Stretch: the sodium D doublet 3p 2P3/2 - 2P1/2 (NIST Na I, 17.196 cm^-1) to 1 per cent; helium's 2 3P fine
   structure (NIST He I levels, the published theory Drake 2006 and Pachucki and Yerokhin): 2 3P0 - 2 3P1 = 0.98792
   cm^-1 (29.617 GHz), 2 3P1 - 2 3P2 = 0.07642 cm^-1 (2.291 GHz), to 1 per cent.

Guards: the package's Dirac pocket has the walk's dispersion (mass_tick's phases cos w = cos m prod cos(k_a/2) near
k = 0 against sqrt(m^2 + c^2 k^2), c = 1/2); its generators obey Clifford's algebra; the rest spinors carry spin 1/2
(Pauli's algebra on them); H_so is CPT- and rotation-even (commutes with J); the spin-orbit term vanishes on closed
subshells and on s electrons.

## Predicted (before running)

1. 2P3/2 - 2P1/2: REACHED within NIST's error (the levels' scale error cancels in a split; Lamb parts of 2p are tens
   of MHz and in the package).
2. FW coefficients 1/8, 1/4, 1/8: reached to 1e-6 (corrections O(p^2/m^2)).
3. Breit-Pauli against Dirac's alpha^4: reached to 1e-6 relative for every (n, l, j).
4. Hund's third rule C, N, O and all H to Ca: REACHED (only the sign of zeta matters: zeta > 0 below half filling
   gives the least J, above half the largest; half filling J = S).
5. Lande ratio in carbon: the package gives 2.00 (intermediate coupling moves it by zeta/(term spacing) ~ 1e-3):
   MISS against 1.646 (the spin-spin and spin-other-orbit terms left out); and the C I table is not in physics.data.
   Predicted zeta_2p(C) about 35 cm^-1 (one-body screened, overestimates: spin-other-orbit reduces it), intervals about
   17 and 35 cm^-1 against 16.4 and 27.0.
6. Na D doublet: about 14 to 17 cm^-1 from the frozen field (no core polarization): MISS of the 1 per cent; Na I table
   not in physics.data. Helium 2 3P: MISS, wrong order: one-body spin-orbit gives a regular triplet of about 0.1 and
   0.2 cm^-1, the measured one is dominated by spin-spin (J = 0 on top).

## Red first

tests/atoms/test_spin_orbit.py before any physics (11 tests): 10 FAIL (ImportError: no physics.atoms.spin_orbit),
1 ok: hydrogen's 2P3/2 - 2P1/2, already reached by the package's levels (CRY-NEW-444), as predicted.

## Results

Green now: 8 ok, 3 expected failures. tests/atoms/test_many_electron.py: Hund's third rule's mark removed (reached).

1. Hydrogen 2P3/2 - 2P1/2: the package's levels (lens plus atoms.lamb) give 0.3658878 cm^-1 (10.9691 GHz) against
   NIST's 0.3658881 +- 5e-7 cm^-1: -2.7e-7 cm^-1 (-8 kHz), within. REACHED (CRY-NEW-444's levels). Dirac alone (the
   lens) gives 0.3650421 cm^-1 (10.944 GHz); the Lamb parts of the two 2p levels add 0.000846 cm^-1 (25.4 MHz).
2. The package's Dirac (physics.atoms.spin_orbit.dirac_generators). The pocket step U(q, m) = (cos m - i sin m beta)
   diag(W(q), W(q)^+), W the walk's Weyl step; H = i log U, A_a = dH/dq_a and B = dH/dm at 0 (central differences):
   {A_a, A_b} = 2 c^2 delta_ab, {A_a, B} = 0, B^2 = 1, c = 1/2; the rest spinors carry Pauli's algebra
   (sigma_a = -(i/(2c^2)) eps_abc A_b A_c on B = +1). Its E(k) = sqrt(m^2 + c^2 k^2) agrees with the phase
   arccos(cos m prod cos(k_a/2)) of walk.mass_tick at m = 0.01, |k| = 0.014 to relative 1e-4 (O(k^2)).
3. Foldy-Wouthuysen from these matrices: u(p')^+ u(p) = 1 - d c^2 q^2/m^2 + i s c^2 sigma.(p' x p)/m^2,
   E = m + c^2 p^2/(2m) - k c^4 p^4/m^3, Richardson between eps = 0.02 and 0.01:
   d = 0.1249999969, s = 0.2499999938, k = 0.1249999991 (1/8, 1/4, 1/8). REACHED. So
   H_BP = p^2/2 + V - (alpha^2/8) p^4 + (alpha^2/8) lap V + (alpha^2/2) (1/r) V' L.S (Hartree units).
4. These terms over Schroedinger's hydrogen states give the alpha^4 term of the lens's exact Dirac level,
   -(1/(2n^3)) (1/(j + 1/2) - 3/(4n)), for every n <= 4, l, j to 6.5e-8 relative (largest, 1s); the spin-orbit term
   alone gives the j doublet 1/(2 n^3 l (l + 1)) to 1e-9. REACHED.
5. Many electrons: H_so = sum_i zeta(r_i) l_i.s_i, zeta_nl = (alpha^2/2) int P_nl^2 (Z - N_others(r))/r^3 dr in the
   exact-exchange field; l.s built from the subshell's modes; repulsion with the field's F^k (atoms.many_electron
   .repulsion, split out of terms); diagonalized; J, S, L read. Guards: l.s commutes with J and with time reversal
   exp(-i pi J_y) K, vanishes on p^6 and s, has 1/2 and -1 on one p electron. REACHED: C 3P0, N 4S3/2, O 3P2, and every
   ground level H to Ca is NIST's (B, Al 2P1/2; Si 3P0; P 4S3/2; S 3P2; F, Cl 2P3/2; s^1 2S1/2; closed 1S0).
6. Carbon's 3P: zeta_2p = 43.47 cm^-1; E(J=1) - E(J=0) = 21.85, E(J=2) - E(J=1) = 43.40 cm^-1, ratio 1.9859 (off
   Lande's 2 by the mixing with 1D2 and 1S0) against the measured 16.42, 27.00 cm^-1, ratio 1.645: EXPECTED FAILURE
   (the two-body Breit-Pauli terms are not in the package; and NIST's C I table is not in physics.data).
7. Sodium's D doublet: (3/2) zeta_3p = 12.619 cm^-1 (zeta_3p = 8.41) against 17.196: -26.6 per cent. EXPECTED
   FAILURE (and NIST's Na I table not in physics.data).
8. Helium's 2 3P: 2 3P0 - 2 3P1 = -0.2427, 2 3P1 - 2 3P2 = -0.4853 cm^-1 (zeta_2p = 2.21e-6 E_h = 0.485 cm^-1 in the
   1s2p field; a regular triplet) against NIST's +0.98792 and +0.07642 (J = 0 on top). EXPECTED FAILURE.

## Predictions against results

Held: 1, 2, 3, 4 (reached; 3 and 4 to 1e-7 and better), the J of C, N, O and of all H to Ca, the Lande miss and its
cause, helium's wrong order. FAILED: (a) the Lande ratio was predicted 2.00 to 1e-3: it is 1.986 (the intermediate
coupling moves it 0.7 per cent: zeta_2p is 43 cm^-1, not 35, and the 3P2-1D2 mixing is larger than the estimate
zeta/(term spacing)); (b) zeta_2p(C) predicted about 35 cm^-1: 43.5; (c) the sodium doublet predicted 14 to 17
cm^-1: 12.6 (-27 per cent; the frozen field's 3p sits too far out, and core polarization, left out, lifts it);
(d) helium's one-body intervals predicted about 0.1 and 0.2 cm^-1: 0.24 and 0.49 (the 2p sees more of Z = 2 than
the hydrogenic estimate).

## Slips

- many_electron._operators keeps the real part of L_z, which on the sixteens' basis is imaginary: its L_z is nought
  (unused there; L^2 and the terms are right). spin_orbit builds its own L_z; found when the first J came out half
  odd for two electrons.
- The guard on the walk's dispersion was written with atol 1e-8; the pocket agrees with the tick to O(k^2) relative,
  so 1e-4 relative (a guard's tolerance, not a target's).
- The kinetic coefficient first came out 0.12407: E - m loses digits (and m read as 1 while the matrices give
  1 + 1e-11); now E^2 - m^2 from H^2, the rest energy from the matrices: 0.1249999991.
- The alpha^4 term of quantum.spin.dirac_level fitted on alpha = 0.01 .. 0.04 loses digits (e_total - mass, up to
  8e-6 relative at n = 4); the test reads the level as the lens's -m u^2/(1 + sqrt(1 - u^2)) (equal, test_binding):
  2e-10.
- Helium's l_+ first written as l_-: J read 5/2; fixed.

## Limits

- The two-body Breit-Pauli terms (spin-other-orbit, the exchange part of spin-same-orbit, spin-spin) are left out;
  they set carbon's interval ratio and helium's 2 3P, and reduce zeta_2p(C) toward the measured ~29 cm^-1.
- Core polarization and correlation are left out of zeta (sodium -27 per cent).
- NIST's C I and Na I tables are not in physics.data: fetch_nist_atoms.py now lists them; fetched only when a new table is approved.
- The package's Dirac is the walk's Dirac pocket at linear order in (q, m); the walk's own fine structure at finite m
  is quantum.spin's (run 2265, sec^2 m).
- Computed, no Lean, no hostile read.
