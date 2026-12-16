# Run 2749: superconductivity's universal numbers

Test-driven physics: the targets are the chapter, src/python/physics/tests/thermo/test_superconductivity.py (each with
its source, DOIs checked at Crossref), written first and seen red; then the physics in the package
(physics/thermo/superconductivity.py; there is no physics/matter/ folder, so the module sits in thermo/ as the brief
says; where it should live for good is a question for the coordinator). The measured gaps in physics.data
(data/superconductor_gaps.py, registry/data/superconductor_gaps.csv). Record CRY-NEW-544.

## Searched first

Both registries (brief): `superconductivity gap` and `pairing fermions BCS`: no record on superconductivity. The nearest
are CRY-2052 and CRY-2053 (run 2217, the old tree: BCS pairing with blocking in the nucleus's deformed shell sum, a
nuclear chart fit; its solver lived in the run, not in this package) and CRY-1186 (the exchange sign: all fermions in
one Weyl multiplet of the 248). Mine, again with other words: `registry.py find` superconduct / Cooper pair / flux
quantum / London penetration / energy gap Tc: nothing. `seen.py flux quantum Josephson`: run 2548 and 2561 place the
flux quantum h/2e and Josephson's 2e/h in the unit cube ("charge to the first power, half a root"); they take the 2 as
given, they do not say where it comes from.

In the package (grep phonon, cooper, debye, superconduct, london, meissner, josephson, attract, bcs):
- quantum/fermions.py (run 2323): a place's sixteen carries two fermion modes, up and down (CRY-766); Jordan-Wigner
  over the places; net_spin; space_sign (singlet even, triplet odd in space). The pair is built from these.
- light/exchange.py (run 2324): a rank-1 exchange (light) repels like charges, rank 2 attracts every pair.
- light/views.py: Debye screening (debye_screened_green_box), the continuum Debye ODE.
- tests/laws/test_views_of_the_basics.py: the Fermi function as the shares, f = omega, 1 - 2f = alpha - omega =
  tanh(x/2), the Boltzmann ratio alpha/omega = e^x (law_maxent_boltzmann, borrowed).
- dictionary.reading(r).charge: the electron roots' Q = -1.
- No phonons, no ion lattice, no sound on the net, no BCS solver, no gap equation in the package.

What is new relative to them: the pair operator of a place's two modes and its algebra (singlet, charge two, bosons
across places), the 2 in h/2e from it, Cooper's bound state, the gap equation and its three universal numbers, the
London length from pairs, the induced attraction through a second charged species, and the measured gaps of
Kittel's table against the one BCS number.

## Tested, and why (the targets, each a test)

1. The pair (BCS 1957; Byers and Yang 1961): P_x = c_(x,down) c_(x,up) on the sixteen's modes. P_x^dagger |vac> is a
   spin singlet (S^2 = 0); [N, P^dagger] = 2 P^dagger (two electrons' charge, Q = 2 Q_e = -2 from the dictionary);
   pairs at different places commute, [P_x, P_y^dagger] = 0, and [P_x, P_x^dagger] = 1 - N_x (hard-core bosons,
   BCS's b_k); the (k up, -k down) singlet is even in space (s-wave allowed).
2. Flux quantisation (Deaver and Fairbank 1961; Doll and Naebauer 1961): Phi_0 = h/(|q*| e) with q* the charge of the
   pair (from 1) against CODATA 2022's magnetic flux quantum; K_J = |q*| e/h against CODATA's Josephson constant.
3. Cooper 1956: two electrons above a filled sea, constant density of states, attraction -V in a shell omega above
   the sea, lambda = N(0) V: a bound state for every lambda > 0, E_b = 2 omega / (e^(2/lambda) - 1) (exact for this
   model), from the two-electron matrix's lowest eigenvalue.
4. BCS 1957, the gap equation 1/lambda = int_0^omega dxi tanh(E/2T)/E, E^2 = xi^2 + Delta^2:
   (a) 2 Delta(0)/(k_B T_c) = 2 pi e^(-gamma) = 3.528 (weak coupling), for any small lambda;
   (b) Delta C/(gamma T_c) = 12/(7 zeta(3)) = 1.426, gamma = (2 pi^2/3) N(0) k_B^2;
   (c) near T_c: Delta(T) = 3.063 k_B T_c sqrt(1 - T/T_c), 3.063 = pi sqrt(8/(7 zeta(3))).
5. Measured gaps (Kittel, Introduction to Solid State Physics, 8th ed., ch. 10, Table 3: E_g(0) = 2 Delta(0) and
   E_g(0)/k_B T_c for 14 elements) against the one weak-coupling number 3.528, at the table's printed precision (half
   a unit of the last digit): Al 3.3, Sn 3.5, Pb 4.38, Nb 3.80, and the whole table.
6. Strong coupling (Carbotte 1990, the Mitrovic, Zarate and Carbotte 1984 fit 2 Delta/k_B T_c = 3.53 [1 + 12.5 x^2
   ln(1/(2x))], x = T_c/omega_ln): Pb's 4.38 and Nb's 3.80 from the package's own omega_ln.
7. The Meissner effect (London and London 1935): lambda_L^2 = m/(mu_0 n e^2); from pairs (mass 2m, charge 2e, density
   n/2) the same; the field inside falls as e^(-x/lambda_L) (solved, not assumed); near T_c the superfluid share
   n_s/n -> 2(1 - T/T_c) (BCS's clean local kernel, Yosida's function).
8. The attraction (Froehlich 1950; Bardeen and Pines 1955; Bohm and Staver 1951): through a second charged species
   (the ions, free, heavy) the interaction of two like charges is
   V(q, w) = 4 pi e^2/(q^2 + k_s^2) * w^2/(w^2 - Omega_q^2), Omega_q^2 = Omega_p^2 q^2/(q^2 + k_s^2):
   attractive below Omega_q for any sign of the ions' charge (the ions enter squared), and Omega_q -> c_s q with
   c_s^2 = Z m v_F^2/(3M) (Bohm-Staver).
9. Al's T_c from the package (lambda and omega_D of aluminium): T_c = E_g/(3.3 k_B) = 1.2 K from Kittel's row.

## Predictions (written before the tests were run)

1. GREEN, exact: the pair's two modes sit at one place, the parity strings cancel, so pairs commute across places.
2. GREEN: q* = 2; CODATA's Phi_0 is h/2e by definition since 2019, so the test holds the 2, not a measurement of h.
3. GREEN to 1e-3 relative with ~2000 levels for lambda = 0.3 to 1.
4. GREEN to 1e-3: (a) 3.5278, (b) 1.4261, (c) 3.0633, independent of lambda at lambda <= 0.3.
5. Sn GREEN (3.5 against 3.528: inside 0.05); Al RED (3.3, off by 0.23: the gap's anisotropy, not in the package);
   Pb RED (4.38) and Nb RED (3.80): strong coupling; the whole table RED: of 14 rows only Sn and Ga (3.5) fall within
   their printed digit.
6. RED: no phonon spectrum, so no omega_ln, in the package.
7. GREEN (the counts cancel: (2m)/((n/2)(2e)^2) = m/(n e^2)); decay GREEN; 2(1 - t) GREEN to 1e-2 at t = 0.999.
8. GREEN for the form and the sign (coded as a borrowed law: Thomas-Fermi screening and Newton's free ion), and
   Bohm-Staver GREEN as an identity of the coded form; what the package does not have is the ions: this is not a
   derivation from E8.
9. RED: lambda and omega_D are not in the package.

## Results (computed; tests/thermo/test_superconductivity.py: red first 19 FAIL, 5 xfail with the module empty (red.txt); now 18 ok, 6 expected failures (green.txt), about 4 s)

The package: physics/thermo/superconductivity.py; the measured table physics/data/superconductor_gaps.py
(registry/data/superconductor_gaps.csv, Kittel's Table 3 as printed, 14 rows). Borrowed laws declared in config:
law_bcs_reduced_pairing, law_jellium_overscreening (new); law_maxent_boltzmann (now also used for tanh(E/2T)).

1. HELD (exact). P^dagger|vac> at one place: S^2 = 0, S_z = 0. [N, P^dagger] = 2 P^dagger; q* = 2 Q_e = -2 with
   Q_e from dictionary.reading(electron root). On three places (4096 states): max|[P_x, P_y^dagger]| = max|[P_x, P_y]|
   = 0, [P_x, P_x^dagger] = 1 - N_x and P_x^2 = 0 to the last bit. The singlet is even in space (+1), the triplet odd.
2. HELD. Phi_0 = h/(2e) = 2.0678338484e-15 Wb, K_J = 2e/h = 4.835978484e14 Hz/V, CODATA's to its printed digits.
   The test holds the 2 (CODATA defines Phi_0 = h/2e since 2019): with q* = 1 it fails by a factor 2.
3. HELD. Cooper's E_b on a Gauss-Legendre shell (60 geometric panels x 16 nodes): lambda 0.3: 0.0025485, 0.5:
   0.037315, 1.0: 0.31304, each equal to 2 omega/(e^(2/lambda) - 1) to 1e-13 relative.
4. HELD. With the cutoff removed (T_c = 1),
       int_0^inf dxi [tanh(E/2t)/E - tanh(xi/2)/xi] = 0  (tail beyond 80 in closed form):
   (a) 2 Delta(0)/k_B T_c = 3.527753977724089 against 2 pi e^-gamma = 3.527753977724091;
   (b) Delta C/(gamma T_c) = 1.426126871 against 12/(7 zeta(3)) = 1.426126924 (gamma = C_en/T = 6.5797 = 2 pi^2/3,
       computed by the same integral, no pi typed);
   (c) Delta(t)/sqrt(1 - t) -> 3.063256289 against pi sqrt(8/(7 zeta(3))) = 3.063256282;
   with the cutoff kept, 2 Delta(0)/T_c = 3.528 (1 + e^(-2/lambda)) as Delta(0) = omega/sinh(1/lambda) says:
   lambda 0.1: -2.8e-6 (quadrature), 0.15: -1.1e-6, 0.2: +4.3e-5, 0.25: +3.3e-4, 0.3: +1.27e-3 relative.
   Delta(t) falls from 1.7639 at t = 0 to 0.0968 at t = 0.999, never rising (flat to e^(-1.76/t) at low t).
5. Sn GREEN (3.5); Al, Pb, Nb expected failures; the whole table: Ga and Sn within their printed digit, 12 of 14 not.
   As predicted, Ga included.
6. Expected failure, as predicted: no omega_ln.
7. HELD. lambda_L from pairs = sqrt(m/(mu_0 n e^2)) to 1e-14 (the 2's cancel: (2m)/((n/2)(2e)^2)); B'' = B/lambda^2
   solved by finite differences: e^(-x/lambda) to 1e-3 over five lengths; n_s/n at t = 0.999 is 1.9996 (1 - t),
   at t = 0.5 0.834, at 0 exactly 1.
8. HELD as the coded textbook form: V = 4 pi e^2/(q^2 + k_s^2) w^2/(w^2 - Omega_q^2), negative exactly for
   w < Omega_q, the same for ions of charge +1 and -1 (they enter as Z^2); Omega_q/q -> sqrt(Z m v_F^2/(3M)).
9. Expected failure, as predicted.

## Slips

- The first test of the cutoff gap equation used lambda = 0.2, 0.25, 0.3 at 1e-3 absolute, and I predicted the
  ratio independent of lambda there. It failed at 0.25 (3.52894): the sharp cutoff's own correction 1 + e^(-2/lambda)
  (3.3e-4 at 0.25), not a numerical error. The test now uses lambda = 0.1, 0.15, 0.2 and says the correction in its
  docstring; the failed prediction stands here.
- The constant for (c) in the first test was typed as pi e^(-gamma) sqrt(8/(7 zeta(3))) = 1.72; the BCS number is
  pi sqrt(8/(7 zeta(3))) = 3.0633 (Delta(0) = pi e^(-gamma) T_c times 1.74). The test's docstring said 3.06 from the
  start; the slip was mine in the constant (also in these notes' list above, corrected).
- "Monotonically falling" was first tested strictly: Delta(0) and Delta(0.026) are equal to 4e-16 (the gap is flat
  to e^(-1.76/t)); the test now says "never rising" with 1e-12 and strict above t = 0.08.
- test_turn: the tests first typed pi through math.pi for the closed forms (2 pi e^-gamma); the package's guard
  forbids a library pi outside its listed papers' lines, so the targets are now their decimals with the closed form
  in the comment, and the module reads pi as alphabet.half_turn() (Bohm-Staver's 4 pi, 6 pi) or computes it
  (gamma = 2 pi^2/3 as the normal-state integral).

## Limits

- The attraction is not found in E8: its sign comes from the coded jellium form (borrowed) on top of light's rank-1
  exchange; its strength lambda and the cutoff omega are not in the package at all (no ions, no phonons). The
  universal numbers do not need them; T_c, the strong-coupling ratios and the anisotropy of Al do.
- The pair's spin and charge are the package's (the sixteen's modes, the dictionary's electron); the mean field and
  the reduced pairing Hamiltonian are borrowed; the many-electron ground state of the reduced Hamiltonian on the
  sixteen's modes was not solved (Richardson's exact solution would be the next test).
- London's j = -(n_s q^2/m) A is used, not derived from the condensate's phase; the London kernel is local and clean
  (Pippard's nonlocal lengths are not targets here).
- Kittel's table has no error bars; "within the printed digit" is the strictest reading of it.
- The data module first read "Boltzmann constant in eV/K" from CODATA by name; test_scoreboard asks that every
  CODATA constant the package reads be an input or a compared row, and that one is neither. The implied T_c now
  goes through physics.si (si.to_si(E_g, "eV") / si.value("k_B")), the package's one door to units.
- Staging: the shared index held run 2747's staged files when I wrote my shared-file blobs into it; my update-index
  replaced its staged run_all.py and crystal.jsonl for about a minute. Restored from its own blobs (the dangling
  objects, checked against HEAD: its two run_all lines, its one record) before anything was committed.
