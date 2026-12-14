# Run 2449: momentum, test first, then through the modem

Searched first: CRY-NEW-244 (the shape as tests: the linear move is a charge; owed boost, box, carrier), CRY-NEW-245
(light, energy = squared bits, E = m c^2 exact for radiation, box owed: no recoil). The order of work (asked): write
physics' momentum shape as tests, then look through the modem where momentum lands.

Probes before the tests (scratch, then made tests):
- Two back-to-back lights E1 e_j + E2 P e_j (a year: 4 E1 e_j + 4 E2 P e_j) weigh m2 = 48 E1 E2 on E12's links, for
  all E1, E2 to 30: physics' 4 E1 E2 for two photons. A moving mass is lights of unequal energy; a boost is
  E1 -> l E1, E2 -> E2 / l; equal energies (radiation) are at rest.
- All hand-overs (640 000 ordered, both chronons roots): 86 240 elastic, all keep each energy; 100 000 inelastic keep
  the total energy and move energy between the two by -15 to +15 (0 in 20 640), symmetric; 552 960 change the total.
  A Compton channel exists; the meeting skips it.
- Through the modem: the momentum of the energy move over a window, p_j(a) = a^T Pi_j a with Pi_j = Q_j - mean Q,
  lands on cross terms between the clocks, not on brightnesses: in digits, mostly 3 x 5 at day scales; exactly, under
  't mod 4' over 60 ticks, p = (f s2 / 30)(1, -1, 1, -1) for every root, f the day sum (steady amplitude), s2 = sum_day
  (-1)^t g_t (the clock of two: 0 for 126 roots, +-15 for 112, +-30 for 2). Over the default order's year p = 0.
  Short windows carry some brightness too (up to 0.04 by least squares): not claimed.

Predictions for the tests:
- P1 holds: four-momentum kept in radiation (2 E (1,1,1,1) before and after).
- P2 owed: a perfect mirror cannot recoil: keeping each energy and the four-momentum would leave the body
  c_b' = (E_b - 2 E_a)(1,1,1,1) + 8 E_a e_j, m2 = 12 E_b^2 - 48 E_a^2: its mass must drop, and for E_b < 2 E_a no body
  can take it. Most pairs (E from 6 to 30) fall there.
- P3 owed: no body carries momentum over the year (each link sees each tick of the day once).
- P4 holds: the 't mod 4' formula above.

## Results (tests/modem/test_recoil.py, all six pass, 66 s)

All four predictions held (P1, P4 hold; P2, P3 owed, as predicted). Counts: of the 14 888 unique elastic reflections, in
14 408 the body is lighter than twice the light (E_b < 2 E_a) and no body can take the recoil; in the other 480 the
body's mass would have to drop. Compton channel (light and body from ROOTS[::3], both orders): 2 306 inelastic
hand-overs keep each energy, 8 920 move energy, symmetric, up to 13.

Slips: two counts written into the tests before they were measured (13 640 guessed, measured 14 408; a sum added by
hand as 9 542, it is 8 920); the first Compton sample was not symmetric (light from a subset, body from all).

Reading: energy is the diagonal of the clocks (brightness, each clock by its turns), momentum the off-diagonal (how two
clocks hang together; exactly, under 't mod 4' over 60 ticks, the steady clock times the clock of two). Recoil needs
the Compton channel (an inelastic hand-over that keeps the total energy) and a body that carries momentum: lights of
unequal energy, or a body read inside the year.

## Second part: the one place (asked: put the claim in code; energy, mass and momentum in one place in the modem)

Proven in code (tests/modem/test_recoil.py, test_seesaw.py):
- The tick acts on quadratic forms by B -> W^T B W. Forms it fixes (energies): dimension 5, every one block-diagonal on
  the clocks. Forms it negates: exactly one, A, living only on the steady x two block, a^T A a = +-f s2 / 15.
- A chronon's day of squared bits splits by the tick's parity into two sides, E_even + E_odd = E, E_even - E_odd =
  2 f s2 / 30 (the form A). Read through the modem's projection, from_counts(E_odd, E_even): B = E, B u = p,
  B^2 interval = m^2 = 4 E_even E_odd, u = v = tanh(phi). At rest E = 6, 12, 14, 20, 30; moving E = 15 (v = +-1/3,
  m^2 = 200; v = +-1/5, m^2 = 216), E = 19 (v = +-1/19, m^2 = 360).
- One tick swaps the sides (parity on the seesaw). A boost E_even -> l E_even, E_odd -> E_odd / l keeps the mass and
  adds ln l to the rapidity.
- Recoil: a meeting keeping both sides of the pair keeps energy and momentum. Of the ordered pairs from ROOTS[::2],
  exactly one such hand-over that moves energy for 2 846 (a recoil, forced), one that moves nothing for 876, none for
  1 902. Built: the world's meeting 'recoil' (opposites radiate; the one side-keeping hand-over applied). In a sample,
  355 recoils and 79 reflections in 30 ticks.
- Inertia: in every push (energies kept, momentum moved) E_a du_a = -E_b du_b.
- Geometry: the links are a tetrahedron's corners (lights); a chronon with even ticks on link j and odd on link k
  moves E_even e_j + E_odd e_k, m2 = 2 E_even E_odd, on the edge between the two corners at u; the centre is rest.

Probes on the way: with each chronon's energy fixed (the old 'reflect'), keeping the four-momentum needs the body to
lose mass (m2 drops by 1728 or 1440 straight back) and allows 3 to 9 sideways turns: no forced choice; no meeting turns
the light and keeps the body's rest mass. That led to the sides.

Not closed: Einstein's box in the places. A light's heading momentum (corner to corner, in the places) and the
seesaw's momentum (on an edge, in the chronon's own day) are not yet one quantity in the places' steps: under the
default order every link gets both parities, so the seesaw's momentum has no direction in space there.
- The four corners (asked: energy, mass, momentum, recoil, inertia, rest mass as one shape): two chronons that meet
  have four sides, a table of two bodies by two parities; normalised, a point in a tetrahedron. Energies, momenta and
  rest masses are row sums, differences and products; the pair's momentum and mass are column difference and product,
  m_pair^2 = m_a^2 + m_b^2 + 4 (E_e^a E_o^b + E_o^a E_e^b) (the cross term: the mass of relative motion, Einstein's
  box). A recoil keeps both column sums (a line in the tetrahedron): pair mass kept in all 18 512 recoils of the
  sample; the two rest masses together kept in 17 008, changed by +-16, +-32, +-96 in the rest, the cross term making
  up the difference (test_a_meeting_is_a_point_in_a_tetrahedron_of_four_corners).
