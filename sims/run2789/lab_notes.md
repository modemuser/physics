# Run 2789: how bodies were created, and how they interact now

The owner, 18 Dec: "at creation, chronons were also interacting, but on some other level where they ... could get so
close ... that they actually create a body. And now the same thing happens, but the chronons don't get so close, so
they don't form bodies without forming an antibody."

Package: `physics.modem.interaction` (new), `physics.observer.spacetime.pair_freeze_out` (new); tests
`tests/modem/test_interaction.py`, `tests/observer/spacetime/test_pair_freeze_out.py`. Built on run 2786
(`modem.body`, imported only) and line/27 (another agent's `observer.spacetime.freeze_out`, merged in).

## Searched first (twice, different words)

- `registry.py find pair creation` (1591 loose hits; the relevant ones read whole): CRY-1619 (chronons that all meet:
  Gram 3I - J, sum norm k(3 - k), four perpendicular roots on E12's four links), CRY-1631 (a free body gives off no
  light; Compton's relation an identity of the links' form), CRY-1703 (a chronon and its opposite on one link: null,
  label-free; on two links space-like), CRY-1817, CRY-1831, CRY-1832 (meetings on the plate bind nothing),
  CRY-NEW-518 (no pair map annihilates every electron pair), CRY-NEW-570 (run 2786, the body of four).
- grep of the records for Breit-Wheeler, Thomson cross, Rutherford, all-meeting four: none; Compton: CRY-1131, CRY-1631,
  CRY-1703. `seen.py "pair creation threshold"`, `seen.py "Compton Thomson Rutherford scattering"`: nothing.
- In the package: tests/established/test_est_electromagnetism.py already holds H-196 (Compton, Klein-Nishina) and
  H-197 (Thomson) as expected failures on a missing observer.light.compton; observer.light.exchange (rank-1 exchange on
  E12's links, like charges repel), observer.spacetime.net.green_table (the net's Green function, (pi/2)/(1 - cx cy cz)),
  observer.spacetime.freeze_out (Gamma = H, Friedmann H with alpha_G = 2^-127), modem.stack.headings (the ansatz
  light_heading: a light is null in G12 with E8 part nought).

NEW relative to those: closeness as a number of the package (the product at E12 of two chronons placed by their day
sums); the census of all-meeting fours in that placement; the proof that every one is a body and carries the day's
charge; the antibody's backward time; the strict one rule's split; the threshold, Compton and Rutherford as tests of
one meeting.

## Predictions (written before computing)

P1  E8: 2240 all-meeting triples (CRY-1619), no four. E9's form is semidefinite (one null direction): no four. E10 is
    the first level with a negative direction (signature (9, 1)), and an explicit four exists there.
P2  Placing a chronon a of frame i at E12 as r = (a, f(a) n_i), the product of two in different frames is
    <a, b> - f(a) f(b). For an all-meeting four (all products -1) the identity |V|^2 = |s|^2 - m^2 gives
    m^2 = |s|^2 + 4: every one reads time-like (a body); s = 0 is impossible (T = f(s) = 0 forces m^2 <= 0), so the
    least m^2 is 6 (|s|^2 >= 2). Count unknown: guess 10^4 to 10^6 sets.
P3  The antibody (the four of opposite roots, the bracket's C) has d -> -d: T < 0 for every body (the day sum is
    linear in the root): it runs back in its own time. Q, B, L of the pair cancel (B and L odd under a -> -a).
P4  Strict rule (the E12 sum kept): lights (E8 part nought, T > 0) can never become bodies, since bodies' total
    T = f(their E8 sum) = f(0) = 0. Pair creation from lights then needs the observer's forward reading of the
    antibody (Feynman-Stueckelberg), an ansatz; with it every lattice pair obeys s >= (2m)^2, equality at rest.
P5  Compton's shift is an identity of the links' form for every lattice exchange (by hand, as in CRY-1631). A rewrite
    of a body's chronons that keeps their E8 sum keeps T. Thomson's sigma_T stays an expected failure (no amplitude's
    normalisation). Rutherford's 1/sin^4(theta/2) from one exchange with the net's propagator: within 1 per cent at
    small momentum.
P6  e+e- freeze-out with sigma v = pi alpha^2/m_e^2 (Dirac 1930) against Friedmann's H: x_f = m_e/T_f near 38 to 40,
    within a few per cent of Kolb and Turner's (5.43); the brief's 'm_e/20' is the weak-scale number and is missed.
P7  The one rule (E12 sum kept, closeness the only dial) gives exchange at every closeness but no pair creation:
    an expected failure stating where they split.

## Red, then green

Red first (no module): `test_interaction` 12 FAIL, 1 xfail (Thomson, its own reason); `test_pair_freeze_out` 2 FAIL.
Green: `test_interaction` 11 ok, 2 xfail; `test_pair_freeze_out` 2 ok.

## Results (record CRY-NEW-573)

- I1, the level (exact). Gram 3I - J, sum norm k(3 - k). E8: 2240 all-meeting triples, no four. E_(8+k) as E8 beside
  k null links of form I - J: det 9 - n (as E_n's own diagram); inertia (8,0,0), (8,1,0), (9,0,1), (10,0,1), (11,0,1)
  for n = 8..12. First all-meeting four: E10 (found by search). Four perpendicular roots of day sum 1, one per link of
  E12, all meet and sum to the four-vector (1,1,1,1): a body at rest. P1 held.
- Closeness (ansatz chronon_placement): r = (a, f(a) n_i), <r, r'> = <a, a'> - f f', kappa = -<r, r'>.
  All-meeting fours in this placement: 1800 sets (P2's guess of 10^4 to 10^6 was too high), all time-like,
  m^2 = |s|^2 + 4 for every one, m^2 in {6: 240, 10: 960, 12: 120, 18: 480}, least 6 as predicted; four-vectors
  +-(0,1,1,1), +-(1,1,1,1), +-(0,1,1,2), +-(1,1,1,2); none with s = 0, none with T = 0; 820 distinct E8 sums.
- I2. The antibody runs back in T (d -> -d) for all: P3 held. Q, B, L cancel for all 1800 (B and L odd under
  a -> -a). Strict rule: lights never make bodies (total T = f(0) = 0): P4 held. With the forward reading (ansatz
  antibody_reading): 1408 same-charge pairs, 0 below s = (m_1 + m_2)^2, 644 at it, equality iff the two move together,
  two null headings make every pair at threshold: Breit and Wheeler reached.
- I3. e+e- freeze-out (Boltzmann, Dirac's sigma v, Friedmann's H with the package's M_Pl = m_p/sqrt(2^-127),
  eta = 0): x_f = 37.857, T_f = 13.50 keV, against Kolb and Turner's (5.43) 37.811: 0.12 per cent. Relic
  Y = 2.06e-17. P6 held; the 'm_e/20' of the brief is the weak-scale x_f and not e+e-'s (not made a target).
- I4. A rewrite keeping the E8 sum keeps T. Link-to-link exchanges g = f (T - p_i)/(T - p_j + f): 402 on the census
  bodies with f <= 120 (they end: f + D must divide D A), 78 keep T, eight angles. Compton's shift exact for all
  (an identity of the form, as in CRY-1631). Rutherford: sin^4(theta/2) d sigma/d Omega constant to 4.6e-4 over
  10 to 170 degrees, four directions, two planes, p = 0.02 (ansatz one_exchange_amplitude). Thomson: expected failure.
- I5. Strict rule: exchange at every closeness (264 light-body exchanges below s = 4 m^2, 138 above), no creation:
  expected failure stating the split. With the forward reading both hold.

## Slips

- The guard `test_creation_is_open_only_above_threshold` first used T = m/10, where (m/T)^(3/2) e^(-m/T) / e^(-1) is
  3.9e-3, not below 1e-3: my arithmetic, moved to T = m/20 (5e-7). Not a target.
- A first link-to-link exchange formula had the sign of B(k, k') wrong (g came out negative for every body); fixed
  before the tests ran green: g = f (T - p_i) / (T - p_j + f).
- The rung was first spliced into a layout pair by hand; redone as its own pair.

## Limits

- Closeness rests on the placement (a, f(a) n_i), an ansatz; CRY-1619's unit link parts are the other choice.
- Creation from lights needs the antibody read forward: an ansatz, the split of the one rule. T is the day sum, a
  charge, so a four's energy and a charge are one number; nothing here separates them.
- Exchanges only with lights on single links; null headings beyond them not tried.
- The freeze-out borrows Dirac's rate, the Boltzmann equation and Friedmann's H; the package gives M_Pl, eta = 0 and
  the threshold's exp(-m/T).
- Rutherford's law is the 1/q^2 of the net's propagator at small q with Born's first order; its strength is put in.
