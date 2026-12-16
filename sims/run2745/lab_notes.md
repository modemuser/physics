# Run 2745: two-body Breit-Pauli, two of the package's Dirac walkers exchanging one light

Test-driven physics: the targets come first as tests (src/python/physics/tests/atoms/test_breit.py), seen red, then
the physics goes into the package (physics.atoms.breit). No scripts here; the tests are the run. Record CRY-NEW-540.

## Searched first

The coordinator searched (registry.py find and seen.py, this repository and the private tree) with "Breit
spin-other-orbit" and "helium fine structure"; I searched again with "spin-spin helium", "transverse photon exchange
electrons" and "Hylleraas triplet helium", and read the hits and the package:

- CRY-NEW-537 (run 2741, atoms.spin_orbit): the package's Dirac (the walk's Weyl step and its mirror coupled by the
  mass meeting; c = 1/2) reduced by Foldy and Wouthuysen: the Coulomb vertex u(p')^+ u(p) = 1 - (1/8) c^2 q^2/m^2
  + (i/4) c^2 sigma.(q x p)/m^2, hence the ONE-body Breit-Pauli terms; Hund's third rule. Left red there and the
  reason of this run: carbon's interval ratio (1.986 against 1.645), sodium's D doublet (12.62 against 17.196 cm^-1),
  helium's 2 3P (a regular triplet against NIST's J = 0 on top). This run reuses its generators and spinors and does
  not edit atoms/spin_orbit.py.
- CRY-NEW-534 (run 2738, atoms.correlated): helium's ground and 1s2s with correlated Gaussians, L = 0 only; no P
  state, no spin-dependent operator.
- CRY-NEW-538 (run 2742, machine.condensate): light as the Cartan direction A the condensate does not see, coupling
  eQ: the charge; it does not give the light's spatial polarizations.
- CRY-963, CRY-945, CRY-650, CRY-622 (light as a pair, two electrons on a line, Bell on the framework's light):
  nothing on the current of a Dirac walker or a transverse exchange.
- No record has the current vertex of the package's Dirac, the two-body Breit-Pauli operator, helium's 2 3P
  nonrelativistic energy or its fine structure, or carbon's 3P with two-body terms. New.

## Tested, and why (the targets, each a test)

1. The current of the package's Dirac (its velocity operator dH/dp_a = A_a, the generators of run 2741) between its
   positive-energy spinors is Gordon's: u(p')^+ (A_a/c) u(p) = (c/m) [kappa (p + p')_a + i g_s (sigma x q)_a] + O(p^3)
   with kappa = 1/2 (convection) and g_s = 1/2 (the spin current; g = 4 g_s = 2) (Gordon 1928; Bjorken and Drell 1964,
   eq. 3.x; Bethe and Salpeter 1957, sec. 38).
2. One light exchanged between two of the package's walkers, Coulomb gauge at zero frequency (Breit 1929): the kernel
   (4 pi/q^2) [rho_1 rho_2 - J_1 . (1 - q q/q^2) . J_2], all from the package's 4 x 4 matrices, is the Breit-Pauli
   kernel of Berestetskii, Lifshitz and Pitaevskii (sec. 83, eq. 83.9) to O(p^4/m^4).
3. The two-body Breit-Pauli coefficients assembled from the vertices are Bethe and Salpeter's (eq. 39.14):
   spin-same-orbit 1, spin-other-orbit 2, spin-spin 1, orbit-orbit 1, the electrons' Darwin 1.
4. Helium's 1s2p 3P nonrelativistic energy (Hylleraas functions, a variational solve; no fit): Drake's
   -2.13316419077928 E_h (Drake 2006, Springer Handbook of Atomic, Molecular and Optical Physics, table 11.x), to 1e-6.
5. Helium's 2 3P fine structure (NIST He I; the published theory Drake 2002 and Pachucki and Yerokhin 2010 as a second
   source): 2 3P0 - 2 3P1 = 0.98792 cm^-1, 2 3P1 - 2 3P2 = 0.07642 cm^-1, each to 1 per cent; J = 0 on top.
6. Carbon's ground 3P (NIST C I, now in physics.data, run 2746): intervals 16.42 and 27.00 cm^-1 to 5 per cent and
   their ratio 1.645 to 1 per cent.
7. Sodium's D doublet (NIST Na I): 17.196 cm^-1 to 1 per cent.
8. Guards (rule 5, CPT): the kernel is even under parity, under time reversal and under the swap of the two
   electrons; the helium fine-structure operator commutes with J and with time reversal.

## Predicted (before running)

1. kappa = 1/2, g_s = 1/2 to 1e-6: REACHED (the Dirac current; Richardson as in run 2741).
2. Kernel: REACHED, the remainder O(p^4) (ratio 16 when the momenta halve).
3. Coefficients 1, 2, 1, 1, 1: REACHED.
4. Helium 2 3P with about 100 Hylleraas functions: -2.1331641 or better: REACHED to 1e-6.
5. Helium's 2 3P with g = 2 (the package's Dirac, no anomalous moment): J = 0 on top, 2 3P0 - 2 3P1 within 1 per cent
   (about 0.2 per cent off); 2 3P1 - 2 3P2 off by 1 to 3 per cent (a small difference of two large parts, each needing
   the anomalous moment alpha/2 pi at the 0.2 per cent level): EXPECTED FAILURE for P1 - P2.
6. Carbon with the open shell's two-body terms (2p-2p spin-same-orbit, spin-other-orbit, spin-spin) and the core's
   direct screening: ratio about 1.7 (from 1.99 toward 1.645); intervals 20 to 30 per cent high (the core's exchange
   spin-other-orbit, Blume and Watson 1962, left out): EXPECTED FAILURE for the intervals, perhaps for the ratio.
7. Sodium: unchanged at 12.6 cm^-1 (its two-body part is the core's exchange, a few per cent down; core polarization
   +35 per cent left out): EXPECTED FAILURE.
8. Guards: pass.

## Red first

tests/atoms/test_breit.py before any physics (11 tests): 11 FAIL (ImportError: no physics.atoms.breit). Two tests
were added after the first red run, before their physics: the guard that the stored Hylleraas exponents are the
energy's minimum, and time reversal's U for the guard on the operator (see Slips).

## Results

Green now: 10 ok, 4 expected failures (14 tests). Units: Hartree (E_h), alpha = alpha_em of config (put in);
1 cm^-1 = 4.5563e-6 E_h.

1. The current (physics.atoms.breit.current_vertex): u(p')^+ (A_a/c) u(p) = (c/m)[kappa (p + p')_a
   + i g_s (sigma x q)_a] with kappa = 0.4999999925, g_s = 0.4999999925 (Richardson, eps = 0.02, 0.01): Gordon's
   1/2, 1/2, g = 4 g_s = 2. REACHED.
2. One light (light_kernel): (4 pi/q^2)[rho_1 rho_2 - J_1.(1 - qq/q^2).J_2] from the package's 4 x 4 matrices minus
   the Breit-Pauli kernel (Berestetskii, Lifshitz and Pitaevskii 83.9, written in the test) is 0.56 to 0.62 (c p/m)^2
   of the order-p^2 part, the same at eps = 0.02, 0.01, 0.005: a remainder of order p^4. REACHED.
3. Two-body coefficients (two_body_coefficients): spin-same-orbit 4 s = 0.99999998, spin-other-orbit 8 kappa g_s =
   1.99999994, spin-spin 4 g_s^2 = 0.99999997, orbit-orbit 4 kappa^2 = 0.99999997, the electrons' Darwin 8 d =
   0.99999998: Bethe and Salpeter's 1, 2, 1, 1, 1. REACHED. So, Hartree units,
     H_fs = (alpha^2/2) sum_i Z l_i.s_i/r_i^3 - (alpha^2/2) sum_(i != j) (r_ij x p_i).(s_i + 2 s_j)/r_ij^3
            + alpha^2 sum_(i<j) [s_i.s_j/r_ij^3 - 3 (s_i.r_ij)(s_j.r_ij)/r_ij^5 - (8 pi/3) s_i.s_j delta(r_ij)].
4. Helium's 1s2p 3P on Hylleraas functions psi_a = sum c_k [G_k(r1, r2, r12) r2_a - G_k(r2, r1, r12) r1_a],
   G = r1^i r2^j r12^l exp(-A r1 - B r2), i + j + l <= Omega, exact Gauss-Laguerre in perimetric coordinates; the
   exponents the energy's minimum (Nelder-Mead):
     Omega  functions  A      B       E + 2.13316419077928 (E_h)
     6      84         1.960  0.828   2.63e-7
     7      120        2.182  0.845   9.62e-8        (the package's setting)
     8      165        2.092  0.889   2.66e-8
     9      220        2.277  0.905   9.67e-9
   E = -2.1331640946 against Drake's -2.1331641908: 4.5e-8 relative. REACHED (to 1e-6).
5. Helium's fine structure. On the nine states (L = 1 places x S = 1) the operator is built from four scalars of
   the solved amplitude (isotropy): per normalized place, R/(6n) = -0.0693140 (one-body Z l_i/r_i^3, each electron),
   -0.0343151 ((r_ij x grad_i)/r_ij^3, each), and t-scalar -0.0450381 (psi.T.psi/(6n), T the spin-spin tensor); the
   orbit's own R/(6n) = -1 (a check: L = -i eps). Nested Gauss-Legendre in (r1, r2, r12), converged to 1e-9
   (48/24 against 64/32 nodes, scale 0.7 to 1.5). Levels (cm^-1, g = 2, the package's Dirac):
     Omega   2 3P0 - 2 3P1   2 3P1 - 2 3P2   (with CODATA's a_e in place of g = 2: same two)
     4       0.987948        0.078992        0.989775  0.078244
     5       0.986136        0.077677        0.987959  0.076927
     6       0.986221        0.077225        0.988045  0.076473
     7       0.986092        0.077235        0.987915  0.076483
     8       0.986144        0.077238        0.987967  0.076487
     9       0.986145        0.077273        0.987968  0.076522
   NIST: 0.98792, 0.07643 (J = 0 on top). With g = 2: 2 3P0 - 2 3P1 = 0.98609 cm^-1 = 29 562 MHz, -0.18 per cent:
   REACHED (1 per cent); 2 3P1 - 2 3P2 = 0.07723 cm^-1 = 2 315 MHz, +1.06 per cent: EXPECTED FAILURE (the anomalous
   moment). With CODATA's a_e (physics.data; the package's own one-loop moment is not Schwinger's,
   test_anomalous_moment) in place of g = 2, g_s -> g_s (1 + a_e), s -> s (1 + 2 a_e): 0.98792 (+0.000 per cent) and
   0.07648 (+0.08 per cent) = 29 617 and 2 293 MHz against the measured 29 616.95 and 2 291.18 MHz. Helium's
   structure: E_J = A <L.S> + B (10, -5, 1) (<L.S> = -2, -1, 1 for J = 0, 1, 2); NIST's two intervals give
   A = -0.1965, B = +0.0528 cm^-1; the package (g = 2) A = -0.1965, B = +0.0526. A is the one-body term's +0.4050
   (on this correlated amplitude; run 2741's frozen field gave 0.243) plus the two-body spin-same-orbit and
   spin-other-orbit's -0.6015 (b = 2: the other electron's spin counts twice): the two-body terms turn the regular
   triplet over, and the spin-spin B puts J = 0 on top.
6. Carbon's 2s2 2p2 3P (carbon_ground_triplet): the open p^2 3P amplitude psi_c = R(r1) R(r2) (r1 x r2)_c/(r1 r2) with
   the exact-exchange field's 2p, the nucleus screened by the core alone (zeta_core = 44.29 cm^-1), run 2741's
   intermediate coupling plus the 2p-2p two-body terms on the 3P: E(J=1) - E(J=0) = 22.27, E(J=2) - E(J=1) = 38.33
   cm^-1, ratio 1.721 (run 2741: 21.85, 43.40, 1.986) against NIST's 16.42, 27.00, 1.644: the ratio moved two thirds
   of the way; EXPECTED FAILURE (ratio +4.7 per cent; intervals +36 and +42 per cent).
7. Sodium (sodium_doublet): 12.619 cm^-1 against 17.196, unchanged from run 2741 (one electron outside closed shells:
   the two-body terms' direct part is the core's screening, already in zeta). EXPECTED FAILURE.
8. Guards: the kernel is even under P (all momenta reversed), T (M = U^T M(-p1-q, -p2+q, q)^T U*), the swap and is
   Hermitian, to 1e-9; the helium operator commutes with J and with T = U K. Pass.

The published theory (second source; Crossref-checked: Drake 2002, Can. J. Phys. 80, 1195, doi 10.1139/p02-111;
Pachucki and Yerokhin 2010, Phys. Rev. Lett. 104, 070403, doi 10.1103/PhysRevLett.104.070403): the measured
intervals 29 616.95 and 2 291.18 MHz are reproduced there by the alpha^2 Breit-Pauli terms with exact amplitudes plus
the anomalous moment (order alpha^3) and higher orders; our g = 2 numbers are the first of these (29 562, 2 315 MHz),
the a_e numbers the first two.

## Predictions against results

Held: 1, 2, 3 (reached), 4 (reached, 4.5e-8), 5 (J = 0 on top; P0 - P1 within 1 per cent, -0.18 against the
predicted about 0.2; P1 - P2 missed by 1.06 per cent, inside the predicted 1 to 3), 7 (unchanged), 8. Carbon's ratio
moved to 1.72 as predicted (about 1.7). FAILED: carbon's intervals were predicted 20 to 30 per cent high: they are
36 and 42 per cent high (zeta_core 44.3 cm^-1; the core's exchange terms are larger than guessed).

## Slips

- The kernel test's first bound (remainder below 1e-3 of the order-p^2 part at eps = 0.02) was a guess, not a
  target: the remainder is 1.3e-3 there and scales as p^4 (ratio 16 per halving). The test now states the bound as
  remainder < (c p_max/m)^2 times the order-p^2 part (coefficient 0.56 to 0.62 found) besides the p^4 scaling.
- First Hylleraas solves were not variational (Omega 5 above Omega 3): the overlap's canonical orthogonalization cut
  at 1e-13 of the largest eigenvalue on unscaled functions threw away needed directions; the functions are now scaled
  to unit norm first (cut 1e-14).
- The time-reversal guard first used exp(-i pi J_y) K: that is time reversal in the |l m> basis, not on the real
  Cartesian places (there K alone reverses L). U is now 1 (x) exp(-i pi S_y) on real triplet states, and the guard
  checks U J* U^+ = -J first. The triplet states were complex (eigh of a complex-typed S^2): taken real.
- run 2741's operator is a sum of one-body l.s on the modes: its intermediate coupling for carbon is reused; the
  two-body terms enter on the 3P only (first order; their mixing of 3P with 1D2 and 1S0 is left out).

## Limits

- The light's transverse projector 1 - qq/q^2 (Coulomb gauge, zero frequency) is Maxwell's, not derived from the
  package's light; the coupling through the walker's own generators (p -> p - eA) is the package's.
- g = 2 exactly: the package's one-loop anomalous moment is not Schwinger's (test_anomalous_moment), so the helium
  P1 - P2 interval stays red; the diagnostic with CODATA's a_e is a statement in the reason, not a result.
- Infinite nuclear mass (recoil and mass polarization, ~1e-4 relative), no second-order mixing with 2 1P1, no order
  alpha^4 Ry terms (Douglas and Kroll 1974).
- Carbon and sodium: the closed core's exchange spin-other-orbit and spin-same-orbit (Blume and Watson 1962), core
  polarization and correlation left out; the 2p^2 two-body terms at first order on the 3P.
- Computed, no Lean, no hostile read.
