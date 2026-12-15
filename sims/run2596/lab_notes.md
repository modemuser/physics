# Run 2596: the full turn is one shared object

The owner, 15 Dec: the 2 pi is one shared object, the full turn, together with i, e and 1. Euler gives
e^(i turn) = 1, and i is a quarter turn, e^(i turn/4). Thirty ticks return all 240 roots, signs included: S^DAY = 1 is
counted. The modem reads the tick's power continuously, S^u = sum_j P_j e^(i turn j u/DAY) (run 2592), so the counted
day IS e^(i turn) = 1. A pure refactor: no number may move beyond 1e-12 relative.

## Searched first

- `registry.py find full turn unit`: WAL-034 (adopted, 20 Nov: a full turn is given), BOT-125 (open: shares on a
  line, their roots on a circle), CRY-858 (the crowd's 1/T). `seen.py full turn unit of the model`: old-map rows only.
- Runs 2591, 2592 (the modem's read-out a_2 = r + (DAY/(2 pi)) y; "a 2 pi that is one full turn is the model's unit"),
  run 2595 (horizons.turn() with a TEMPORARY fallback, and the failing sharing test that names three private 2 pi).
- Package: config Setting "turn" (kind given, 2 pi, price modem) already there; about 90 bare 2 pi in 40 modules.

## Tested (tests first: physics/tests/test_turn.py, seen red before the change)

    e^(i TURN) = 1,  i = e^(i TURN/4),  i^2 = -1,  four quarter turns = TURN,  TURN = config "turn" read at call time
    W^DAY r = r on all 240 roots, no fewer ticks do;  S^DAY = 1 for the lifted (signed) tick
    S^u = sum_j P_j e^(i TURN j' u/DAY),  P_j = (1/DAY) sum_s e^(-i TURN j s/DAY) S^s:  S^0 = 1, S^1 = S, S^DAY = 1,
          S P_j = e^(i TURN j/DAY) P_j,  sum_j P_j = 1
    W^15 != -1 (it negates exactly 2 of 240 roots);  Coxeter c = s_1 ... s_8: c^15 = -1   (recorded, not a defect)
    guard: no product of a 2 (or 2j) and a pi, no pi + pi, no math.tau, no typed 6.283 in the package (config.py
          holds the given's value and is the one file not scanned); the scanner's own spellings checked
    cascade under config.override(turn = 3/2 TURN): every listed law moves as TURN^p

Red before: no alphabet.turn, no continuous_power, 92 bare turns, and test_horizons' sharing test failing on
reader_temperature, dictionary.horizon_mode_share, dictionary.temperature.

## Done

- `physics/alphabet.py`: `turn()` (config "turn", imported inside the function; alphabet still reads nothing else),
  `quarter_turn()` = e^(i TURN/4), `turn_exact()` = (TURN/pi) pi for sympy (2 pi at the given), and
  `turn_cache(maxsize)`, an lru_cache keyed on the turn too, so no cache captures it. test_sides passes: the math side
  may read the settings.
- `spacetime/horizons.turn()` reads alphabet.turn (fallback removed); `_read` takes its i from the quarter turn,
  r = eps - i with i = e^(i TURN/4), so the reader's weight exp(-TURN nu/g) is four quarter turns of the shared turn.
- `modem/dictionary`: horizon_mode_share e^(TURN E/kappa); temperature returns kappa pi/TURN as the coefficient of
  1/pi (pi/TURN = 1/2 exactly at the given, so 1/(8M) stays an exact Fraction).
- `particles/anomalous_moment`: `tick_projectors()` and `continuous_power(u, nyquist)` (new, the modem's S^u);
  one_loop_modem_value's DAY/TURN and cyclo_value's zeta_60 = e^(i TURN/60).
- Every other bare 2 pi in the package reads alphabet.turn(): once per function call (hoisted out of loops and out
  of functions that read it more than once); cached functions that read it use alphabet.turn_cache.
- `rotation_sheet.TURN` is now the accessor itself (TURN()); `si.value("hbar")` = h/TURN.
- config "turn" used_by: alphabet.turn.

### Physics laws (the turn carries physics)

si (hbar = h/TURN); spacetime/horizons (T = kappa/TURN, a/TURN, H/TURN, the thermal share, the reader's weight);
modem/dictionary; thermo/information (Hawking's ln 2 kappa/TURN); modem/screening and particles/quark_angle (one-loop
running b0 ln/TURN; Koide's cos(delta + TURN k/3)); modem/projection (Koide masses); modem/unification
(M = M_Z e^(TURN t)); particles/anomalous_moment (Schwinger read-out DAY/TURN, zeta_60); particles/pmns_guesses,
pmns_turn, pmns_tick, mixing, mixing_broken, masses (angles and phases in turns, the family cycle's Fourier phases);
spacetime/gravity (perihelion advance beyond one turn); modem/angular_momentum (Coxeter angles in turns);
modem/modulation (the carrier of five); spacetime/ways (the clock's angle in turns); quantum/exchange (holonomy angle),
quantum/thread (observer weights, tick turns, angles that keep the total), quantum/gravity_entangles (phase wrap).

### Pure mathematics (a full turn as a period or a conversion)

FFT momentum grids q = TURN fftfreq(L): atoms/hydrogen, atoms/on_the_net, atoms/walkers/feynman_kac,
atoms/coulomb_from_the_net (the cutoff q_c = TURN n/BOX), light/kernel, spacetime/net, thermo/boltzmann, quantum/spin,
quantum/net, quantum/gravity_entangles (momentum grid), modem/walk_spin, nuclei/chart, nuclei/day_split; eigenvalue
angles in turns: e8/lattice, e8/series; sympy cosines: machine_sheet, unskew; the drawing rotation_sheet.

## Results

All green; no number moved (the replacement is bitwise: 2.0 * math.pi equals config's float; 1j * TURN equals 2j * pi;
reader_temperature checked against the old r = eps - i at g = 1/4, 1/12, 2: identical to the last digit).

    test_turn              9 tests ok   4.3 s  (the cascade 2.5 s; the guard 0.6 s)
    test_horizons          ok, 3 expected failures as before; the sharing test passes now   < 1 s
    test_alphabet          ok   1 s;   test_numbers ok (no count changed)   2 s
    test_config            ok   4 s;   test_sides ok (alphabet may read config)   1 s
    81 touched test modules (every test module importing a changed module), 866 test functions, 0 failures,
    137 s wall on 6 processes; slowest test_manybody 81 s, test_feynman_kac 73 s, test_anomalous_moment 62 s

The cascade (turn -> 3/2 turn) moves every listed law: hbar = h/TURN; Hawking, Unruh, Gibbons-Hawking, the thermal
share, the reader's temperature, the dictionary's mode share and temperature, Hawking's ln 2 kappa/TURN (all as
1/TURN); the one-loop running in screening and quark_angle (1/TURN); ln(M/M_Z) = TURN t in unification, the PMNS
rotation's angle and phase, the complementarity's thirtieth (as TURN); Schwinger's read-out r + (DAY/TURN)
sum y_k e^(i TURN k/60). Checked that the test names a law with a planted private 2 pi
(horizon_mode_share, cyclo_value). No law kept a private turn.

## Slips and limits

- Left as they are, and not scanned: a lone pi (a half turn: phi > pi, delta in units of pi, Gamma functions), areas
  and 4 pi, 8 pi (4 pi R^2, 8 pi G) outside the Hawking note, and the textbook's degrees (math.degrees in
  molecules/water, molecules/molecule, rotation_sheet, thermo/boltzmann) and np.unwrap's default period in
  atoms/walkers/feynman_kac: each hides a turn (360 degrees, a 2 pi period) without spelling it.
- turn_exact reads TURN/pi as a ratio of whole numbers (nsimplify); under an override that is no simple multiple of pi
  it gives a rational approximation.
- Under an override with TURN != 2 pi, e^(i TURN) != 1: the cyclotomic arithmetic of anomalous_moment (zeta_60^60 = 1)
  holds only at the given; the cascade test checks that the read-out follows the turn, not that the algebra survives.
