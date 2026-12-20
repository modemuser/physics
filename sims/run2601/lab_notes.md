# Run 2601: the chronon's i, the base e and the golden phi, each one shared object; the machine reads no turn

The owner, 15 Dec: "the I is the one thing connecting everything. It's the spiral part of complex time in the chronon,
and it carries through the whole structure ... let's do the same what we just did for pi. Let's do it for I and for E
as well, I guess. And perhaps phi."

## Searched first

- `registry.py find one shared i`: CRY-857 (put in, 2 Dec: one i for all walkers, the tick one step for everything,
  one time), CRY-860 (the one i is the quarter turn of time, J = A(-A^2)^(-1/2) for any real orthogonal step; the E8
  tick has its own J(W) on 6 of its 8 dimensions, none on the day's vector or the mode 15; "a quarter turn is never a
  whole number of ticks"), CRY-1043 (the lifted tick's J is i sign(sin turn k/60) on the mode k: not one shared scalar),
  CRY-2094 (taking out the one i: independent sources combine over the reals and Renou's test is capped at 7.6605
  against 8.09(1) measured: the one i is fixed against real quantum theory), CRY-1632, CRY-1698 (the mirror's i), CRY-2029.
- `registry.py find CRY-857`: CRY-859 (the charge's i comes from the chi's pair plane), CRY-866 (second reads).
- `registry.py find chronon quaternion complex time`, `chronon quaternion`, `complex time spiral`,
  `quarter turn imaginary unit`, `chi quaternion phase`, `i square minus one`: no records.
- `seen.py one shared i`: the old map's HL-18 (the tick's unit J), README "the chronon's two squares"
  (chi = (sqrt(alpha) e^(ia), sqrt(omega) e^(ib)), Hopf's square). `seen.py chronon quaternion spiral`: README line 51,
  the Born records CRY-2026..2062, CRY-2094.
- Runs 2596 (the turn, Euler), 2598 (every pi a fraction of the turn), sims/run2598 limits: "machine-side closed forms
  2cos(pi/h) now read the turn, but in substance they are algebraic numbers of E8's own".
- Package: the chronon's quaternion is built three times: `quantum.walk._qmul` and `modem.walk_spin._qmul` (the four
  links of a place hold Psi = psi_0 + psi_1 e_x + psi_2 e_y + psi_3 e_z; L_a^2 = -1), and `e8.icosian.Icosians`
  (E8's 240 roots as the icosians, a quaternion algebra over Q(phi) built from the tick and the hub-less turn).
  No record and no code gave the package one i: about 140 `1j`, `2j`, `complex(cos, sin)`, `sp.I` in 30 modules.

New here relative to CRY-857 and CRY-860: the i as one shared object of the package, taken from the chronon's
quaternion and tied by tests to E8's icosians (30 roots square to minus the unit); the day's roots of unity shown
exactly to hold -1 but not i; the machine side read without the turn.

## Tested (test first; physics/tests/test_turn.py)

    i^2 = -1, i = the complex form of the chronon's unit e_x (q = (q0 + q1 i) + (q2 + q3 i) j),
    spiral(x) = e^(i turn x),   spiral(1/4) = i (Euler's link of the turn and the chronon's i),
    e = the base: ln e = 1, spiral(x) = e^(i turn x);   phi^2 = phi + 1, 2 cos(turn/10) = phi, sqrt5 = 2 phi - 1
    E8's icosians: a root x with x x = -1 (the unit's opposite); L_x^2 = -1 exactly, eigenvalues +-i
    the day: W^DAY = 1, so every power of the tick has its eigenvalues among the DAY-th roots of unity;
             gcd(x^DAY - 1, x^2 + 1) = 1 (4 does not divide DAY): no i;  x + 1 divides the tick's polynomial: -1 is there
    guards: no i, e or phi spelled outside alphabet; no turn read on the machine side outside an allowlist with reasons

Predictions (before the change): the guards fail on ~140 i's, 1 e, ~12 phi's and sqrt5's; the storey guard fails on
e8/first_numbers, e8/series, e8/lattice, machine/two_ticks and particles/goldstones (and unskew, machine_sheet in scope);
the turn-free machine test fails on unskew.own_numbers (its clock cosines move with the turn). After: every result
bitwise, or within 1e-12 where an exponent's order of operations changes (spiral(k/DAY) against e^(i turn k)/DAY).

## Seen red

test_turn before the change: 8 of the 10 new tests failed (no alphabet.i, e, phi, CHRONON_UNITS, clock_cosine; 93 i's in
27 modules, 4 e's in 3, 17 phi's and sqrt5's in 9; the storey guard on first_numbers.largest_eigenvalue,
lattice.coxeter_orbit_radii, series.spectral, two_ticks.coxeter_radii, unskew.own_numbers; under turn -> 3/2 turn the
storeys' own numbers moved). The two that held at once state facts of E8, not code: the day's roots hold no i, and the
storey scanner's self-test. Prediction missed: particles/goldstones was found but sits in the allowlist from the start.

## Where the chronon's i comes from in code

`alphabet.CHRONON_UNITS` (1, e_x, e_y, e_z) and `alphabet.chronon_product` (Hamilton's, whole numbers); `alphabet.i()`
is the first unit with square -1, e_x, read in the chronon's complex form q = (q0 + q1 i) + (q2 + q3 i) j as
complex(q0, q1). Tied by tests to: the walk's quaternion on the four links (quantum.walk._qmul, modem.walk_spin._qmul:
the same table on all 16 unit pairs); E8's icosians (e8.icosian.Icosians, from the tick and the hub-less turn): with a
root e as unit, exactly DAY = 30 roots x have x x = -e, each L_x a whole-number 8 x 8 matrix with L_x^2 = -1 and
eigenvalues +i(), -i() four times each. i_exact() is the same form in sympy.

    i^2 = -1,    spiral(x) = e^(i turn x),    spiral(1/4) = i (Euler),    quarter_turn() = spiral(1/4)

## Changes

alphabet: CHRONON_UNITS, chronon_product, i, i_exact, spiral, quarter_turn = spiral(1/4), e, e_exact, phi, phi_exact.
e8.first_numbers: real_cyclotomic(m) = Psi_m from Phi_m by a resultant; clock_cosine(k, d) = zeta_d^k + zeta_d^-k exact
(radicals to degree 2, CRootOf above); largest_eigenvalue finds 2cos(turn/2h) as the clock's Psi_2h, no turn.
e8.series.spectral: the smallest angle is 1/d for the clock d that returns the eigenvalue of largest real part; Salem
angles (E10 up) through `_continuum_angle`, the one turn read. e8.lattice.first_root_of_the_day(w): zeta_DAY among
eigenvalues as the order-DAY eigenvalue of the upper half plane with the largest real part; used by
lattice.coxeter_orbit_radii, machine.two_ticks.coxeter_radii and particles.pmns_turn.coxeter_plane.
unskew.own_numbers: the clocks' numbers from clock_cosine (lru_cache, no turn_cache); _born_values() replaces the module
table (sqrt5 = 2 phi - 1). machine_sheet.value: the written \pi, \varphi, i, e read as the alphabet's.

### i, by module (59 reads of alphabet.i(), each once per call at the top of the outermost function)
Laws: quantum/{__init__, walk (pauli() replaces the module constant SIG), spin, gravity_entangles, thread, exchange,
fermions, net}, modem/walk_spin, atoms/hydrogen, atoms/walkers/feynman_kac, particles/{masses, mixing, mixing_broken,
pmns_guesses, pmns_turn, quark_angle, anomalous_moment}, nuclei/{day_split, spin_isospin (_spin() replaces _SPIN)},
spacetime/ways, light/kernel, modem/modulation, thermo/surface_bits (merged mid-run).
Mathematics: modem/screen (odd eigenvalues +-i sqrt3, +-i sqrt((5 +- sqrt5)/2)); eigensolver tricks (M - M^T)/i
(exchange, spin, walk_spin).
spiral(): anomalous_moment (cyclo_value, tick_projectors, continuous_power), day_split.kernel_at_frequency,
mixing.measured_pmns_matrix and pmns_guesses.pdg_matrix (spiral(delta/2), delta in half turns), pmns_guesses.rotation
and left_matrices, pmns_turn.fourier_basis (spiral(1/N)), mixing_broken._phase, surface_bits.two_body_reduced_entropy
(spiral(phi/turn)), test_surface_bits (spiral(1/2)).
Machine-side rewrites: e8/first_numbers, e8/series, e8/lattice, machine/two_ticks, unskew.own_numbers.
phi and sqrt5: e8/icosian, modem/screen, particles/pmns_guesses, modem/numbers, markov, unskew, machine_sheet,
modem/angular_momentum, machine/plate (the hue step 0.6180339887 is now phi - 1; the palette's bytes are unchanged).
e: modem/numbers (the alphabet of irrationals), machine_sheet, unskew (the written e).
Data, not an i, rewritten through i for the guard: mixing.wolfenstein's undefined value nan (1 + i); exchange's
rounded R^2 eigenvalues re + i im; feynman_kac's sqrt(5.0) was the square root of five blocks: sqrt(len(blocks)).

## The storeys: the allowlist (tests/test_turn.py STOREY_ALLOWLIST)

Scope: physics.e8, physics.machine (trinification of run 2600 included: no hit), physics.stack, the machine side of
physics.particles (physics.sides), unskew and machine_sheet. physics.units (math side) is left out: its parsec is the
observer's degree.

    e8.series._continuum_angle          above E9 a Salem conjugate on the unit circle that no clock returns: a real angle
    particles.goldstones.lightest_allowed, most_allowed_at
                                        the modem's running of 1/alpha(0), (w/3 pi) ln(mu^2/m^2), kept in particles
                                        (machine side by physics.sides, which this run may not edit)
    unskew._Parser.atom, unskew._kind, unskew.audit
                                        the written pi and e of the sheets' formulas (audit's cache keyed on the turn)
    machine_sheet.value, conductor, transcendental
                                        the same, for the machine sheet (a written cosine's argument as a turn fraction)

So the machine proper (E8, the tick, the stack) reads the continuum in one place only: Salem angles above E9.

## Census

i by role
- the phase of time (the walk's and Schroedinger's i): the mass step cos m - i sin m X (walk_spin._mass, spin._u_batch,
  _control_u_batch, quarter_turn_audit), the coin cos theta - i sin theta sigma_x (gravity_entangles.step), e^(-iHt)
  (quantum.margolus_levitin_overlap, hydrogen.tick_one_day_roundtrip, feynman_kac.wick_rotation_check), the band
  phases e^(i omega) (walk_spin octet projectors and rest spin, light/kernel, exchange holonomy), the walk pair's
  e^(i chi), the day's phases e^(i delta t) (masses.day, mixing.turn_factor, mixing_broken._frames), thread.turn.
- Fourier and FFT: feynman_kac.walk_green_sum e^(+-iq), quantum/net trapping e^(ik), exchange.real_space_loop_audit,
  day_split.kernel_at_frequency, anomalous_moment's projectors and continuous power, pmns_turn.fourier_basis,
  pmns_guesses' F3, quark_angle's Fourier of three, mixing_broken.hand_tables, modulation.lowest_harmonic,
  spacetime/ways' amplitude sums.
- the Wick rotation: thread.observer, observer_by_steps (step(net, i dt)), feynman_kac._unitary_step; thread.apply_h
  and angles_that_keep_the_total carry complex states.
- Dirac's gamma and Pauli's sigma: quantum.walk.pauli (sigma_y), spin_isospin._spin, spin._control_u_batch's alpha
  and beta, fermions' Jordan-Wigner modes (T2 + i T3)/2 and spins (S+ - S-)/2i, the spin generators g/i with
  [g_x, g_y] = i g_z (spin, walk_spin), exchange's projectors (1 + i L_a)/2, walk_spin.real_step (1 -+ i G)/2,
  spin._j2_for_odd_modes L = -i q x grad.
- the spirals of the clocks: spiral(k/DAY), spiral(1/N), spiral(root/3), spiral(psi), spiral(delta/2), zeta_60,
  screen's odd eigenvalues of the clocks' skew parts.
- one shared i across tensor factors: fermions.net_spin (one i over all places, Jordan-Wigner), spin.quarter_turn_audit
  (diag(1, i): the real walk as the complex one), surface_bits' two-body table, gravity_entangles' pair.
- numerics only: random complex starts (spin 0.1 i noise, thread), the eigensolver trick (M - M^T)/i.
e by role: the numerology alphabet's e (modem/numbers); the written e of the sheets (machine_sheet, unskew). No other e
was spelled; exponential functions of real arguments (Boltzmann, decay, Coleman-Weinberg) stay.
phi by law: the clock of five's 2 cos(turn/10) = phi (first_numbers.clock_cosine(1, 10), E4's largest eigenvalue); the
screen's golden radii and the projectors (P5 +- K/sqrt5)/2 onto V(5,1), V(5,2); the icosians' centre Q(phi) and its
Galois halves; the PMNS golden patterns (tan theta12 = 1/phi, cos theta12 = phi/2, phi^-n); Markov's Lagrange values;
Coxeter angular momenta in Q(sqrt5); the numerology alphabet; the plate's hue step.

Where i enters as a storey: the day does not hold it (W^DAY = 1, 4 does not divide DAY, gcd(x^30 - 1, x^2 + 1) = 1;
the day's field Q(zeta_30) holds sqrt5 and -1 but no sqrt(-1)). Among the storeys' clocks it is first built at E5
(D5's clock of eight: zeta_8^2 = i; first_numbers.first_storey(-1) = 5). The chronon (E1) carries it as its quaternion
unit, and E8 as its 30 icosians of square -1: an i that no power of the tick makes.

## Results

Old against new (a copy of the tree before the run, same calls): bitwise for the storeys' radii, two_ticks radii,
largest eigenvalues n = 1..16 (now exact CRootOf for n = 5..8, the same floats), own_numbers, the Salem angles, rho,
fourier_basis, coxeter_plane, pdg_matrix, rotation, left_matrices, measured_pmns_matrix, wolfenstein, _phase,
kernel_at_frequency, the plate's palette, screen (PHI, odd eigenvalues, P5+), numbers.irrationals, angular momenta,
icosian Galois halves, thread.turn, place_spin, Margolus-Levitin, weyl_step, node chiralities, spin-isospin operators,
Markov's machine numbers, exchange audit; surface_bits' entropy equal to its old cmath form. Within 1e-14 of scale:
anomalous_moment's cyclo_value (1.6e-16), tick_projectors (4.3e-15), continuous_power (7.4e-15): e^(i turn k/n) now
taken as spiral(k/n). The spectral angles of E4..E9 and E13 are now exact 1/d (old floats off by up to 7e-15).
test_numbers: alphabet's Fraction(1, 4) written as one turn over four; plate 50 -> 49 bare numbers; baseline 812 -> 811.

Tests (92 modules touching a changed module, xargs -P 6): wall 139 s, 762 s summed; slowest atoms.test_manybody 80 s,
atoms.test_feynman_kac 73 s, particles.test_anomalous_moment 63 s, light.test_kernel 55 s. 91 pass. test_unskew fails
test_the_audit_headline_counts (filled 659 against 658, open 130 against 131): the tree before this run gives the
same 659/130, so it predates run 2601 (the sheets changed under the test); left alone (cheatsheet not to be edited).

## Slips

- spectral(n) raises IndexError for n = 1..3 (no clocks there), as before; the turn-move test covers n = 4..9.
- The baseline copy needed the registry linked; the first copy failed on codata.
- particles.pmns_turn.coxeter_plane sits outside the storey guard's scope (pmns_turn is not on the machine side);
  it was rewritten to first_root_of_the_day all the same, so it reads no turn.
- test_unskew's headline counts are stale before this run (see Results); not mine to fix here.

## Limits

- The guard sees spellings in code; a complex number built from data (a 0j, dtype=complex, np.angle) is data and passes.
- The module-level PHI constants (icosian, screen, pmns_guesses) read phi at import: phi is forced, no setting moves it.
- i() is read once per call, not per loop; a function that hands i to a nested closure binds it in the outer function.
