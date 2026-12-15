# Run 2598: no pi outside the alphabet; every pi a fraction of the one turn

Asked (15 Dec): "Shouldn't we guard against any pi?" Every pi is a fraction of the one turn T (config "turn"):
pi = T/2 (half), pi/2 = T/4 (quarter), pi/4 = T/8 (eighth, the mass angle), 4 pi = 2T, 8 pi G = 4T G.

## Searched first
- run 2596 (the turn guard: no bare `2*pi`, the cascade under `config.override(turn=...)`); its guard caught only the
  full turn. `tests/test_turn.py`, `alphabet.turn()`, `turn_cache`, `turn_exact()`.
- grep of the package: ~170 library pi spellings in ~50 modules, ~120 in ~45 test modules.

## Tested (test first, seen red: 3 fails, then green)
- `test_the_pi_guard_sees_every_spelling`: a self-test per spelling: `math.pi`, `np.pi`, `numpy.pi`, `cmath.pi`, `sp.pi`,
  `sympy.pi`, `S.Pi`, `mpmath.pi`, `scipy.constants.pi`, `torch.pi`, `from math import pi` (and aliased),
  `from sympy import pi`, a typed 3.14159..., `np.unwrap(x)` without `period=`. A library's own internal pi is allowed.
- `test_no_pi_in_the_package`: none outside alphabet.py and config.py.
- `test_every_pi_in_the_tests_is_a_papers`: a test may keep a typed pi only on a line marked `# the paper's pi` and listed
  in `PAPERS_PI` with its reason (14 lines: CODATA forms hbar 2pi = h, e^2/(4 pi eps0 hbar c), Bjerrum, Coulomb,
  Stefan-Boltzmann, m_W from G_F; Zamolodchikov's cosines; Inui-Konishi-Konno trapping; Petermann's c2). Stale and
  unlisted entries fail.
- `test_each_fraction_of_the_turn_is_exact`: half_turn() == turn()/2 bitwise; half_turn_exact() == sympy pi;
  turn_atoms() == {pi}.
- `test_the_cascade_half_quarter_and_eighth_turns_follow_the_one_turn`: 15 laws move as turn^p under turn -> 3/2 turn
  (rel 1e-12): config mass_angle, g, electric_coupling (+1, now `OfTurn(1/8)`, kind "put in" unchanged), the
  Viewpoint's angle_b (+1), lam_from_theta(0) (+1), the net Green's (1-P)G = (T/4) delta (+1), the walk band edge
  m(1+1/N) = T/2 (+1), the PDG delta in half turns (+1), alpha/(3 pi) pair screening (-1), the parsec (-1),
  6 pi^5 (+5), Watson fcc (-4), Watson G0 (-3), the horizon's eta = 1/4 (0: the turns cancel), the hole's nats (+1).

Prediction: a pure refactor, every number bitwise equal at the default turn (T/2 == math.pi exactly; scaling by
powers of two is exact). Held: see results.

## Changes
alphabet: `half_turn()`, `half_turn_exact()`, `turn_atoms()`, `turn_exact` cached on the turn.
config: `OfTurn(float)` (a fraction of the turn, resolved by `get` at the current turn); mass_angle, g,
electric_coupling are `OfTurn(1/8)`; PRICES read "pi/4 = turn/8".
Module constants made functions (they had read pi at import): screened.b0(), on_the_net.watson_g0(),
day_split.watson_fcc(), angle_guesses.domain(), numbers.irrationals(), units.parsec_m()/mpc_m(),
spacetime.measured.mpc(); on_the_net's `_K` and chart's `_S` became turn_cache tables (chart read the turn at
import: a slip of 2596, fixed). Turn read once per call, hoisted out of loops.
Laws (half/quarter/eighth turns in physics): quantum/{spin, exchange, walk, gravity_entangles}, spacetime/{gravity,
net, horizons, measured}, modem/{projection, screening, dictionary}, particles/{anomalous_moment, goldstones,
hand_pairing, mixing, pmns_guesses, pmns_turn, pdg_views, quark_angle, quark_colour, mass_law_guesses,
angle_guesses}, light/{kernel, views}, atoms/{lamb, on_the_net, field/screened, field/self_consistent},
thermo/{modem_information, boltzmann}, pipeline, units, si, rotation_sheet, molecules/hydrogen.
Mathematics only: modem/numbers (pi^p alphabet, ball volume), e8/first_numbers (2cos(pi/h)), machine_sheet
(transcendental check), nuclei/{chart, day_split, deformation, slots}, atoms/walkers/{feynman_kac, signed},
atoms/element_views, unskew.

## Census: the fractions of the turn and who uses them
Physics laws
- half turn T/2 (pi):
  - spin 1/2: a full turn gives -1 (spin.py, the double cover; test_laws CRY-171); the exchange audit's half turn
    (quantum/exchange: a swap of two is a half turn);
  - light bending: the sweep beyond a half turn (gravity._eikonal_deflection); perihelion 6pi/p = 3T/p;
  - the walk's band edge pi - m and the turn-back clock (gravity.walk_turn_back_clock); Klein band edges (walk);
  - QED/QCD running: alpha/(3 pi), C_F alpha_s/pi, 1/alpha(0) matching w/pi (screening, anomalous_moment's
    Schwinger alpha/(2pi) = alpha/T);
  - weak: m_W = sqrt(pi alpha_W / (sqrt2 G_F)) (pdg_views, mass_law_guesses);
  - nuclei: quadrupole beta with sqrt(5 pi) (deformation; counted as law where it meets a measurement);
  - horizon: area A = pi d^2 terms, dA = pi d(A/pi) (horizons, modem_information);
  - mixing: the PDG delta_CP in half turns (mixing, pmns_*, quark_angle);
  - Debye/Coulomb kernels 1/(pi r) (light/views, thermo, atoms).
- quarter turn T/4 (pi/2): the net's normalisation g_net = pi/2 (net, gravity.net_green_box); Wick rotation
  theta = pi/2 (gravity_entangles, walk); theta = 2 lambda - pi/2 (projection.lam_from_theta); Euler's i.
- eighth turn T/8 (pi/4): the mass angle m (config, light/kernel, screened); g and the electric coupling (config);
  CHSH settings 0, pi/4, pi/8, 3pi/8 (pipeline, dictionary.chsh: Tsirelson 2sqrt2); the C4z spinor angle (spin).
- sixth T/6 (pi/3): the delta domain (angle_guesses), the hand pairing, the quark colour angle.
- two, four, eight turns: the sphere's 4 pi = 2T; 8 pi M in Hawking's T = kappa/T (dictionary.temperature now returns
  kappa/2 as the coefficient of 1/half-turn, the same Fraction); 16 pi M^2 = 8T M^2; 8 pi G = 4T G.
Pure mathematics
- Watson integrals G0 (pi^-3) and W_fcc (pi^-4); the ball volume pi^(d/2); the Hann taper cos(pi t);
  Thomas-Fermi (3 pi/4)^(2/3); the Coxeter 2cos(pi/h) in e8.first_numbers and nuclei.slots; the parsec's
  648000/pi; the numerology alphabet's pi^p (modem/numbers); the depth continued fraction of pi.
Fact noted on the way: the tick's W^15 negates only 2 of the 240 roots; the Coxeter element has c^15 = -1.
`alphabet.turn_census()` not added (not cheap: it would need a hand-kept table; the census lives here).

## Results
- Guard green; 0 package hits, 14 marked test lines, all listed.
- Bitwise: 65 results compared between HEAD (git archive) and the working tree at the default turn: all equal bitwise
  (floats, arrays, sympy, Fractions), incl. kernel tables, Watson integrals, net Green's box, screening, PMNS, CHSH,
  quark colour verdicts, parsec, horizons. One apparent difference (unskew.audit) came from the archive lacking files
  outside src/python; loaded side by side in one tree the old and new unskew agree exactly.
- test_numbers: two bare numbers fewer (light/kernel 13 -> 12, thermo/modem_information 2 -> 1); baseline lowered
  814 -> 812 with `--lower`.
- Touched tests: see the times below.

## Slips
- nuclei/test_day_split still read `DS.WATSON_FCC` after it became a function: failed once, fixed.
- An edit script with nested triple quotes broke; one replacement count was wrong; both caught by the edit helper's
  count assertions before any file changed.

## Limits
- lru_cache functions that call turn-reading functions further down (e.g. two caches in particles/quark_colour) were
  not all converted to turn_cache; at the default turn nothing changes, under an override they may return a stale
  value. The cascade test does not cover them.
- Machine-side closed forms 2cos(pi/h) (Coxeter numbers) now read the turn, but in substance they are algebraic
  numbers of E8's own; under a turn override the closed form no longer equals the eigenvalue. Recorded, not changed.
- Module-level reads in tests remain (QUARTER/EIGHTH in test_coulomb_from_the_net, KMS_MPC in test_cosmos): they read
  the turn at import of the test, harmless at the default turn.

## Test times (xargs -P 6, 97 modules: the five named plus every test module that imports a changed package module)
Wall 196 s, 1079 s summed. 95 green at first pass; 2 red, both fixed and re-run green: nuclei/test_day_split (read
the old WATSON_FCC; 2 s) and test_numbers (fewer bare numbers than the baseline; lowered; 2 s). Slowest:
atoms/test_field 176 s, atoms/test_manybody 91 s, atoms/test_feynman_kac 82 s, light/test_kernel 67 s,
particles/test_anomalous_moment 63 s, atoms/test_atom 58 s. test_turn 7 s, test_config 5 s, test_alphabet 1 s, test_sides 1 s,
test_numbers 2 s.
