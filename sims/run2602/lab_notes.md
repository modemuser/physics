# Run 2602: the families from the side: the two triangles through the modem

The owner, 15 Dec: "the 3 generations are kind of the same 3 colors. But what splits them? It feels a bit like 2
triangles coinciding, but you have to see it from the side to see the difference. And what makes us see things from a
different angle? It's the modem projecting."

Run 2600 (machine.trinification): the fused hour c*^10 = w = W^10 t_family t_right t_weak, four turns of three on four
orthogonal A2 (colour, family, right, weak); colour and family are exchanged by elements commuting with w, so inside E8
the three families are the same three as the three colours. Here the same four A2 are read through the modem: the
tick's carriers P_1, P_2, P_3, P_5 (modulation) and the projection u = sin theta = tanh phi (projection, momentum.seesaw).

Code: `physics/modem/families_from_the_side.py`, tests `physics/tests/modem/test_families_from_the_side.py` (both new;
names checked free with ls). Imports `physics.machine.trinification`, `physics.machine.two_ticks`,
`physics.modem.modulation`, `physics.modem.momentum`, `physics.modem.projection`. No existing module edited.

## Searched first

- `registry.py find family split`: CRY-727 (run 1744: family counts as shares of one event, sum s_j^2 = 6; no count
  gives the scale or the hierarchy).
- `find generations projection`, `find generation mass hierarchy`, `find three families mass`: 0 records.
- `find family carrier`: CRY-1007 (the two old readings scored: reading A's three light lepton masses obey
  s_0^2 = s_1^2 + s_2^2, Koide's Q at most 1/2). `find family weight`: CRY-682 (unrelated, E18).
- `find sideways ring mass ladder`: CRY-1112 (run 1870: "a mass ladder from a ring seen sideways, tested and not
  found": no rational reading of a ring of THREE is Koide-balanced, by descent; 2/9 is not a lattice angle).
- `seen.py family triangle modem projection`: HL-36 (the observer's angle), HL-76 (Koide from three mixings round a
  triangle), CRY-954 (lepton masses as a direction on three generation seats, 45 degrees to the family axis, azimuth
  2/9: old seats), CRY-1513, CRY-558 (A2 = E6-perp is the family SU(3), old labels), CRY-674 (the family helix).
- `seen.py generation hierarchy carrier colour`: CRY-997, CRY-1098, CRY-1054 (colour and family not exchanged in the
  old readings), CRY-1468 (four copies one apart in day sum, old seats), CRY-1718 (the ripple energy r = r_2 + r_3 +
  r_5 per kind: "one value per kind at every place, because the tick keeps r and cycles the places").

New relative to these: none of them reads the family A2 of the ONE label set (ring places 1, 2, 3) against the tick's
carriers, nor splits the carrier of five into its two planes; CRY-1112 read rings of three along fixed directions, not
the family triangle's projection onto the modem's planes; CRY-1718 says why a per-kind reading of single roots cannot
split the places (the tick cycles them), which is a prediction here.

## Predictions (written before computing)

P1. The two triangles through the modulation (shares tr(P_d P_A) of each A2's plane on each carrier; they add to 2).
  (a) colour lies wholly on the carrier of three: (P_1, P_2, P_3, P_5) = (0, 0, 2, 0) (W^10 turns colour alone and
      W^10 turns exactly the carrier of three).
  (b) family lies wholly on the carrier of five: (0, 0, 0, 2) (it lies in the ring's A4, which W^6 turns).
  (c) weak: (1/5, 1, 0, 4/5); right: (4/5, 0, 0, 6/5) (T3 is the carrier of two, |P_2 a|^2 = 2 T3^2; hypercharge the
      steady line, split 1/3 : 4/3 over weak and right, run 2600).
  (d) the carrier of five is two planes (W turns one by a fifth, the other by two fifths); W + W^-1 has eigenvalues
      phi - 1 and -phi there. The family plane's shares on them are (2/15)(9 - phi^2) and (2/15)(9 - phi^-2), if W
      cycles the places 0 -> 1 -> 2 -> 3 -> 4 (other orders permute the two).
  (e) the exchange g (colour <-> family, commuting with w) does not commute with W, for every one of them: g carries
      the carrier of three onto the family plane, which is orthogonal to it: tr(P_3 g P_3 g^-1) = 0.
P2. From the side: the three family weights lambda_j through the modem.
  (a) each lambda_j lies on the carrier of five; its seesaw (squared bits on even and odd ticks) has u = 0 (no
      period-two beat between fifth roots), so theta = phi = 0 for all three: they stand at rest on the projection.
  (b) its energy E_j = sum_t <W^t lambda_j, theta>^2 = k_a |P_a lambda_j|^2 + k_b |P_b lambda_j|^2 (an invariant form
      on each plane is a multiple of the identity): the three families split 2 + 1, the two ends of the triangle
      {1, 2, 3} on the ring (seen from the gap {0, 4}) equal, the middle one apart. Three different values: NOT
      expected.
  (c) the three colour weights: equal on every reading (W turns the carrier of three by a third, carrying the three
      colours into each other).
  (d) single-place family roots (Q, u^c, e^c at place j): the same energy and |u| for j = 1, 2, 3 (CRY-1718). Pair
      roots (d^c, L on {0, j}): split by whether {0, j} are neighbours on W's cycle of places.
P3. A hierarchy: a 2 + 1 split cannot carry three different masses; the measured e, mu, tau (and u, c, t; d, s, b)
    have none equal. Expected: disagreement, stated plainly.
P4. Colour stays equal under whatever splits the families (P2c).

## Results (tests/modem/test_families_from_the_side.py, 21 tests, all pass, about 12 s)

Test first: the test file was written and run before the module existed (ImportError, red); the module followed. The
first full run held P1 and P2a, and failed P2b (test_the_families_split_two_and_one: E = 4, 4, 4) and P2d; those tests
were rewritten to hold what was found, and the screen tests were added.

Notation: phi^2 = phi + 1, read off the tick (golden(): minus the smaller root of the quadratic factor of
charpoly(W + W^-1)); sqrt 5 = 2 phi - 1. The planes: P_1 (steady), P_2, P_3, and P_5 = P_screen + P_window, with
W + W^-1 = phi - 1 on the screen (W turns it by a fifth) and -phi on the window (two fifths). These two are
modem.screen's P5_plus (the 72-degree screen) and P5_minus (the 144-degree window), checked to 1e-12.

### 1. The two triangles through the modulation (shares tr(P_X P_A))

| A2 | P_1 | P_2 | P_3 | screen | window |
|---|---|---|---|---|---|
| colour | 0 | 0 | 2 | 0 | 0 |
| family | 0 | 0 | 0 | (2/15)(9 - phi^2) = 16/15 - 2phi/15 | (2/15)(9 - phi^-2) = 14/15 + 2phi/15 |
| weak | 1/5 | 1 | 0 | 4/15 + 4phi/15 | 8/15 - 4phi/15 |
| right | 4/5 | 0 | 0 | 2/3 - 2phi/15 | 8/15 + 2phi/15 |

P1a, P1b, P1c, P1d HELD exactly (the tick cycles the places 0 -> 1 -> 2 -> 3 -> 4). Under the fused clock c* each of the
four has share 2 on its one carrier (d = DAY): alike; the tick tells them apart.
P1e HELD, and sharper: all 162 elements swapping colour and family and commuting with w fail to commute with W; each
carries P_3 exactly onto the family plane, tr(P_3 g P_3 g^-1) = 0 (the whole carrier of three is moved off itself).
The obstruction in one line: anything commuting with W keeps every carrier; colour IS the carrier of three and family
lies in the carrier of five. Of the quad's 62208 whole-number symmetries, those commuting with W are exactly the
twelve +-W^(5k), and they keep each A2.

### 2. From the side

- The day by the planes, exact for all 240 roots: E = E_even + E_odd = DAY sum_X |P_X theta|^2 |P_X v|^2 / rank_X,
  E_even - E_odd = +-2 DAY <P_1 v, theta><P_2 v, theta> (one sign for all); the seesaw (momentum.seesaw) is these.
- theta's pieces: (1/DAY, 1/2, 2/3, 2/5, 2/5): E9's node lies EVENLY on screen and window.
- P2a HELD: the three family weights and the three colour weights stand at rest, u = 0 (theta = phi = 0).
- P2b FAILED: the day does not split the families: E(lambda_j) = DAY (2/5)/2 x 2/3 = 4 for j = 1, 2, 3. The colours:
  E = DAY (2/3)/2 x 2/3 = 20/3 each. Because theta weighs screen and window alike, the day sees only |P_5 v|^2.
- P2d FAILED: the seesaw (E, |u|) of every left root of family j is the same for j = 1, 2, 3, the pair roots d^c, L
  included (Q 19, 1/19; u^c 12, 0; e^c 6, 0; d^c 14, 0; L 15, 1/5).
- What does split them: the screen alone (the modem's cut-and-project plane). On the screen the places 1, 2, 3 are
  three corners of the ring's pentagon: sides 1-2 and 2-3 have squared length (2/5)(3 - phi), side 1-3
  (2/5)(2 + phi) = phi^2 times that: the golden gnomon, its 108-degree corner at family 2. On the window the lengths
  swap: the golden triangle, its sharp corner at family 2. The family weights:
      |P_screen lambda_j|^2 = (2/45)(6 + phi^2) (j = 1, 3),   (2/9) phi^-2 (j = 2)
      |P_window lambda_j|^2 = (2/45)(6 + phi^-2) (j = 1, 3),  (2/9) phi^2  (j = 2)
  each family's two adding to 2/3. Ends over middle on the screen: (9 phi + 8)/5 (about 4.51). Two and one, as P2b
  predicted for the planes, not for the day.
- The left roots on the screen: Q, u^c, e^c at place j: 2/5 on each plane for every j (no split); d^c, L on {0, j}:
  (2/5) phi^2 on the screen for j = 1 (0 and 1 neighbours on the tick's cycle), (2/5) phi^-2 for j = 2, 3 (two apart);
  the window the other way. The pair roots single out family 1, the weights family 2: what is singled out depends on
  what is projected (the set-aside place k0 = 0 enters through the pairs).
- P2c / P4 HELD: the three colour weights have equal pieces on every plane, one energy, and W carries them into each
  other.
- The free choice, each once: which A2 of the quad is the family. Through the day's energy of the 3 and the 3bar:
  colour 20/3 thrice; family 4 thrice; right 4/3, 10/3, 10/3; weak 10/3, 25/3, 25/3 (the doublet moving, u = +-3/25,
  the singlet at rest). Never three different values.

### 3. A hierarchy? (target, one round, no tuning)

The modem's splits, each as it stands: family weights on the screen (9 phi + 8)/5 (ln 1.51); pair roots on the
screen phi^4 (ln 1.92); right on the day 5/2 (ln 0.92); weak on the day 5/2. Measured (particles.measured, PDG):
every triple (e, mu, tau; u, c, t; d, s, b) has three different masses, and each step ln(m_2/m_1), ln(m_3/m_2) is
larger than ln 1.92 (the smallest is ln(m_tau/m_mu), about 2.8). DISAGREEMENT, plainly: the modem splits the families
two and one, by a ratio smaller than any measured step; the measured hierarchy is one, one and one.

### 4. The colours stay equal

Held: on every plane and on the day, the three colour weights are equal; colour lies on one carrier, which W turns by
a third, so the modem sees its three as one orbit.

## What splits the families and what does not

Splits (two and one): the screen and the window separately, i.e. the modem's projection onto one plane of the carrier
of five, where the family triangle is three corners of a pentagon (the middle family at the 108-degree corner).
Does not split: the day's energy and the seesaw (theta lies evenly on screen and window), every per-root reading of
the single-place roots (the tick cycles the places), the fused clock. Colour is never split: it is the carrier of
three. Nothing tested gives three different values.

## Slips and limits

- P2b assumed theta's two pieces on the planes of five differ; they are equal (2/5, 2/5).
- P2d assumed a per-plane difference would reach the day; the day only sees |P_5 v|^2.
- The comparison with measured masses used each reading at power one; the power that turns a reading into a mass is
  not fixed here and no other was tried (that would be tuning).
- Which family is 'middle' depends on the labels: the family A2 is places {1, 2, 3} and k0 = 0 (run 2600's choice);
  the tick's cycle 0 -> 1 -> 2 -> 3 -> 4 puts the gap {4, 0} beside the triangle.
- Guards: test_sides, test_config, test_turn's three guards pass; test_numbers fails on alphabet.py (1 -> 2) and
  machine/plate.py (50 -> 49), both being edited by run 2601, not here; the new module has no bare number
  (bare_in_source returns []).
- No Setting needed; no existing module edited.
