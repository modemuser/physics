# Run 2738: many-electron atoms, helium and lithium against NIST

Test-driven physics: the targets come first as tests (src/python/physics/tests/atoms/test_many_electron.py), seen red,
then the physics goes into the package. No scripts here; the tests are the run. Record CRY-NEW-534.

## Searched first

The coordinator's brief: `registry.py find` and `seen.py` with `helium lithium ionization` and `many electron walker
exchange Hund`, this repository and the private tree. Found, and what each reached:

- CRY-NEW-30, CRY-NEW-31 (run 2264, atoms.walkers.signed): signed walkers on the BCC net with the net's Green function
  as Coulomb. Signs and order right (1s2s singlet above triplet; lithium's third electron in 2s, 2S < 2P < 4S); the
  alpha -> 0 extrapolation over alpha = 0.20 .. 0.08 gives the 1s2s split 0.0689 +- 0.0026 Ry against NIST's
  0.05855 Ry (the quantity: E(1s2s 1S0) - E(1s2s 3S1) = 6421.4659 cm^-1, in units of hydrogen's R_H), IE(Li I) 6.05 +-
  0.26 eV against 5.3917. Both stay expected failures in tests/atoms/test_manybody.py. The core of the net at the
  nucleus (Z alpha = 0.24 at alpha = 0.08 for lithium) keeps IE(Li III) 10 per cent off: the walkers' reachable alpha
  is too coarse for per-mille targets.
- CRY-NEW-122 (run 2338): the local-exchange engine, He -2.724 Ha.
- CRY-NEW-128 (run 2344, atoms.field.correlation): exact exchange plus second order: He ionization 24.45 eV (0.6 per
  cent low), Li 5.383 (0.2 per cent low).
- CRY-NEW-106 (run 2323, quantum.fermions): the swap sign of many electrons from the sixteen's fermion modes.
- atoms.valence (run 2333 to 2337): 2S + 1 from the modes with Hund's first rule PUT IN as a reading; the fill order
  built by the screened field (run 2336).
- No record has helium's ground energy at Drake's value, the 1s2s split or lithium's ionization at per mille, the
  ionization table H to Ca as one test, or the ground terms (L as well as S) from the electrons' repulsion.

## The quantity of the brief's "0.069 vs 0.059 Ry"

It is helium's 1s2s singlet-triplet split, Delta = E(1s2s 1S0) - E(1s2s 3S1). NIST He I: 166277.437635 - 159855.971776
= 6421.465859 cm^-1 = 0.02925839 E_h = 0.05854794 R_H (R_H = 109678.77 cm^-1, the unit run 2264 used; 0.0585168 in
R_infinity). The nonrelativistic, infinite-nuclear-mass value (Aznabaev, Bekbaev, Korobov 2018, agreeing with Drake's):
-2.145974046 + 2.175229378 = 0.029255332 E_h; NIST's is 1.0e-4 larger (recoil, relativity, QED). The walkers' 0.0689 Ry is 18 per cent above.

## Tested, and why (the targets, each a test)

Targets from physics.data only (NIST ASD through data.nist; the published eigenvalues through a new data module,
data.aznabaev2018, read from registry/data/aznabaev2018_helium.csv: Aznabaev, Bekbaev, Korobov 2018,
arXiv:1810.11288, Table II; their Table III agrees with Drake et al. 2002 to every digit Drake gives):
1. Helium's ground state, -2.903724377 E_h (the published value; Pekeris 1959 first to -2.90372), to 1e-5 E_h: the same
   Hamiltonian (nonrelativistic, infinite nuclear mass), so agreement tests the solution.
2. Helium's first ionization, NIST 24.587389 eV, to 1e-3 relative.
3. Helium's 1s2s split, NIST 6421.4659 cm^-1, to 1e-3 relative; and its two levels, the published 2 3S and 2 1S, to
   1e-4 E_h.
4. Lithium's first ionization, NIST 5.391715 eV, to 1e-3 relative.
   (1e-3: the package is nonrelativistic with a fixed nucleus; recoil m_e/M is 1.4e-4 for helium, relativity and QED
   smaller; a tolerance below 1e-3 would ask for physics the package does not claim.)
5. The first ionization energies H to Ca (NIST), each to 1 per cent (an exact nonrelativistic answer reaches it:
   relativity moves the first ionization of K and Ca by a few tenths of a per cent at most).
6. The shell closures H to Ca where NIST's ionization drops (Z = 2, 10, 18; data.nist.closed_shells with
   config's shell_drop), read from the computed ionizations.
7. The ground configurations H to Ca (NIST Ground Shells) from the screened field's order.
8. Hund's rules: carbon, nitrogen, oxygen ground terms 3P, 4S, 3P (NIST Ground Level); and every ground term H to Ca.
9. Hund's third rule: C 3P0, N 4S3/2, O 3P2 (the J of the ground level).

Guards: the correlated solver gives the one-electron ion -Z^2/2 exactly; the spatial swap of the singlet and triplet
amplitudes has the modes' signs; the term solver's states are eigenstates of S^2 and L^2.

## The physics (planned)

The net's walkers in the limit alpha -> 0 are H_inf = sum_i (-(1/2) nabla_i^2 + q_e Z q_p / r_i) + sum_(i<j) q_e q_e
/ r_ij in Hartree units (the walkers' Hamiltonian, K = 1 - (1/8) sum over the eight hops -> q^2/2, V = alpha
interaction(q_a, q_b) G(r), G -> 1/r; charges from feynman_kac.bitstream_charges, the sign from light.exchange). The
walkers cannot reach small enough alpha on this machine; H_inf is solved instead with explicitly correlated Gaussians
(ECG, stochastic variational choice of the widths), antisymmetrized with the swap sign of the modes
(quantum.fermions.amplitude): physics.atoms.correlated. Heavier atoms: the exact-exchange field plus second-order
correlation (atoms.field) on the built configuration. Terms: the open subshell's electrons put in by the sixteen's
modes (quantum.fermions.net_modes), their repulsion with the field's own radial Slater integrals F^k, diagonalized;
S^2 and L^2 read on the lowest state: Hund's first and second rules as output, not put in.

## Predicted (before running)

1. He ground: reached, to 1e-6 E_h with about fifty Gaussians.
2. He ionization: reached, 24.5916 eV (1.7e-4 above NIST: the recoil).
3. He 1s2s split: reached, 0.0292553 E_h (1.0e-4 below NIST).
4. Li ionization: reached, but close: E(Li) needs to be within 2e-4 E_h with a hundred or so Gaussians.
5. The table H to Ca to 1 per cent: NOT reached by the field plus second order; guess six to ten elements outside 1
   per cent (the open p shells B, C, O, F and Al to Cl, where second order on the spherical average is weakest).
6. Closures 2, 10, 18: reached.
7. Configurations: reached (already, run 2336).
8. Ground terms C, N, O and all H to Ca: reached, from F^2 > 0 alone.
9. J: NOT reached: the package has no spin-orbit coupling (hydrogen's fine structure, target A-03, is open).

## Red first

Before any physics (tests/atoms/test_many_electron.py, 14 tests): 13 FAIL (ImportError: no physics.atoms.correlated,
no physics.atoms.many_electron), 1 ok (the ground configurations H to Ca, already built by the screened field, run
2336).

## Results

Green now: 12 ok, 2 expected failures.

1. The limit (physics.atoms.correlated). H_inf with the walkers' charges and sign, solved with correlated Gaussians
   Psi = sum_k c_k sum_P sign(P) P[exp(-r^T A_k r) chi]; sign(P) from fermions.amplitude (guard: the six signs of three
   electrons; the singlet's space sign +1, the triplet's -1, as fermions.space_sign). Matrix elements with C = A + B:
   S = (pi^N/det C)^(3/2), T = 3 tr(A C^-1 B) S, <1/|w.r|> = 2 sqrt(c/pi) S, c = 1/(w C^-1 w). Widths by the energy
   alone; numerics setting ecg_basis (24, 100, 300 functions; seed 2738). Guard: -Z^2/2 to 4e-8 (Z = 1, 2, 3).
2. Helium: E(1 1S) = -2.9037199 E_h, published -2.9037244 (+4.5e-6, target 1e-5: REACHED). E(2 3S) = -2.1752286
   (+8.1e-7), E(2 1S) = -2.1459677 (+6.4e-6): REACHED. IE = 0.9037199 E_h = 24.5915 eV against NIST 24.587389
   (+1.66e-4: REACHED; the remainder is the recoil, m_e/M_He = 1.4e-4, and relativity, both outside H_inf). Split
   0.0292609 E_h against NIST 0.0292584 (+8.8e-5: REACHED); the published nonrelativistic split is 0.0292553.
3. Lithium: E(Li) = -7.4779819 (exact nonrelativistic -7.4780603, +7.8e-5), E(Li+) = -7.2799092 (+4.3e-6); IE =
   5.3898 eV against NIST 5.391715 (-3.5e-4: REACHED). With 200 functions it was 5.3846 (-1.3e-3, a miss); 300 were
   needed.
4. The table H to Ca (first_ionization: correlated Gaussians to Li, then the exact-exchange field with second order
   on the built configuration), per cent off NIST: H +0.05 (13.6057 eV: no recoil), He +0.02, Li -0.03; Be +6.0, B +3.1, C +6.0, N +7.7, O -0.35,
   F +2.4, Ne +3.5, Na +0.8, Mg -2.3, Al +36.9, Si +10.0, P +9.5, S -1.1, Cl +2.6, Ar +4.8, K +0.1, Ca -1.6. Within
   1 per cent: 6 of 20. EXPECTED FAILURE. Al: E2(3p^1) = -0.311 E_h, E2(ion) = -0.212; field only 5.50 eV (-8 per cent).
5. Closures from the computed ionizations, drop > shell_drop: 2, 10, 18, as NIST's. REACHED.
6. Terms (physics.atoms.many_electron.terms): p^2 gives 3P, 1D, 1S at F0 - 5F2, F0 + F2, F0 + 10F2; p^3 4S, 2D, 2P at
   -15, -6, 0 F2 (F2 = F^2/25), Condon and Shortley's; each level an eigenstate of S^2 and L^2. With F^k from the
   atom's own field (F^2 > 0 always) the lowest term is NIST's ground term for all twenty elements H to Ca, C 3P,
   N 4S, O 3P among them. REACHED: Hund's first and second rules come out of the repulsion and the modes' sign; in
   atoms.valence the first was put in as a reading.
7. Hund's third rule (C 3P0, N 4S3/2, O 3P2): EXPECTED FAILURE, the package has no spin-orbit coupling.

## Predictions against results

Held: 2 (24.5915 eV, +1.66e-4); 4 (lithium, closer to the edge than predicted: 300 functions needed, not "a hundred
or so"); 6, 7, 8, 9. In part: 1, the target is reached but at 4.5e-6 E_h with 100 Gaussians, not 1e-6 with fifty;
3, the target is reached but the split came out 8.8e-5 ABOVE NIST, not 1.0e-4 below: the 2 1S level is 6.4e-6 E_h
above its published value (basis), which pushes the split 5.6e-6 above the nonrelativistic one. FAILED: 5, the table: predicted six to ten misses, low, on the open p shells; there are 14, mostly HIGH
(second order overshoots), Al by 37 per cent.

## Slips

- The first secular-equation solver read the new function's overlaps with unnormalized basis functions against a
  normalized basis: hydrogen came out at -0.77 E_h, below the exact -0.5 (variational collapse). Fixed by normalizing
  the basis's side (_norms); caught by the one-electron guard.
- The two-body term solver first applied a_(m3) a_(m4) in the wrong order: every term order came out reversed (3P
  highest). Caught by the p^2 guard (Condon and Shortley's order and spacing).
- Without the walk in log width, random widths alone left Li 0.14 E_h high at 60 functions.

## Limits

- What is solved is the walkers' limit H_inf, not the net at finite alpha: the walkers' own alpha -> 0 extrapolation
  (run 2264) stays an expected failure in test_manybody. The step from the net to H_inf rests on the walk's
  dispersion and the net's Green function (records on coulomb_from_the_net, CRY-NEW-356; law_coulomb_1_over_r).
- No recoil (the nucleus is fixed), no relativity, no QED: below the 1e-3 tolerance for He and Li.
- Beyond lithium the method is second order, not exact: the table's misses are the method's, not H_inf's.
- The terms use one configuration and the field's average orbital (F^k): enough for the order of terms, not their
  spacings to per cent.
