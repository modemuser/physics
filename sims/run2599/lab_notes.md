# Run 2599: the product form of the three clocks (E8's Coxeter element) as a tool: generations, the weak pair, the order of fusion, the rings

The owner, 15 Dec: "I feel like this Coxeter form wants to tell us something ... I know stuff breaks, but I feel some
things might be explained. Like generations or something." The lead: the product form c ~ W_2 (x) W_3 (x) W_5 is one
fused clock (nothing told apart); the sum form W = 1 (+) W_2 (+) W_3 (+) W_5, reached by adding E9's node
(W = s_theta c'), separates the clocks and brings the steady part. Here c is used as a tool, to see what it explains.

Code: `physics/machine/two_ticks.py`, tests `physics/tests/machine/test_two_ticks.py` (both new; names checked free).

## Searched first

- `registry.py find generations Coxeter`, `find unification order couplings`: 0 records. `find family turn`: CRY-2091
  (E8 > E6 x SU(3)_F by the turn of three s_7 s_8; Bars and Guenaydin). `find unification`: MAT-143 / HL-26
  (sin^2 = 3/8), CRY-1554 (the old map's angle 15/64), CRY-438. `find three generations`: MAT-053 (three put in), MAT-086,
  BOT-060 (thirds), CRY-1134 (anomaly-free sets of places only for three under hypercharge), CRY-1381 (W^6: 20 fixed
  roots, 44 five-cycles). `find Zamolodchikov`: CRY-563 (c's rings have Zamolodchikov's radii), CRY-568 (the E8 mass
  matrix from the arrow over E9's nine nodes), H-042, H-043.
- `seen.py generations Coxeter`: HL-15 (order four on nodes 7, 8 and the affine node: day sums one apart along four
  generations), HL-28 (three copies alike and a fourth apart), HL-102 (c^15 = -1 negates every charge), CRY-973 (the
  tick as three clocks in all 256 orders; the clocks are NOT the old labels' weak, colour, long arm, in any order),
  CRY-1534, CRY-1590. `seen.py unification running`: CRY-NEW-360 (run 2543, modem.unification: b = (41/10, -19/6, -7)
  counted on the roots; from the machine's own couplings (modem.tick_laws) 1/alpha = (294/5, 30, 10) the meetings are at 432/109 (1-2),
  488/111 (1-3), 120/23 (2-3) turns; H-139 not evaded).
- Run 2597 (commit 513b1da0, tests/machine/test_two_coxeter_elements.py): W in class A4 + A2 + A1, c ~ W_2 (x) W_3 (x) W_5
  in GL_8(Z), W = s_theta c', c^15 = -1, the package under c: 353 hold, 283 break.
- The package's generations: the one label set (particles, 12 Dec) puts a family at a ring place j, k0 = 0 set aside
  (particles.in_family, modem.unification.family, mixing.FAMILIES = (1, 2, 3)): the labels' reading (A). The seats of
  reading (B) are retired from the package; what is left of them is machine.tick.generations, the turn of four
  C4 = s_0 s_8 s_7 (four roots, day sums F .. F+3). Both are used here.

New relative to these: the label action of the powers of c (none recorded), W^15's pair named, the classes of
W(E8) with clocks d | 30 and their one-reflection links, the measured couplings' meetings (CRY-NEW-360 ran from the
machine's couplings, not from the measured values), and the W-ring / c-ring table.

## Predictions (written before computing)

P1 (generations from the fused clock).
  (a) By the tensor form, c^10 ~ 1 (x) W_3 (x) 1 = W_3 on four copies (a colour clock on all eight directions),
      c^6 ~ W_5 on two copies (a ring clock), c^15 ~ -1. So if a power of c speaks of the generations (the ring of
      five), it is c^6, not c^10.
  (b) The obstruction is total, not partial: no power c^k, 0 < k < DAY, of ANY Coxeter element keeps hypercharge
      (c^k has no fixed vector), and hypercharge is invariant under the Standard Model's Weyl group S3 x S2, so no
      c^k keeps the gauge labels even up to that group, for any order of the reflections and any conjugate. Exact.
  (c) Sharper bound: the roots whose Y is kept by g are those orthogonal to g^-1 h_Y - h_Y, a hyperplane: at most 126
      of 240 (E7's roots) keep Y under any g that does not keep h_Y.
  (d) Counts for c' and c (guess): c'^6 keeps the name of fewer than half the roots; it maps a family's roots to
      another family's roots of the same name on some roots only; no Coxeter order does it on all 64 family roots.
  (e) Conjugating by the labels' stabiliser (S3 x S2 on colour and weak, S5 on the ring) changes no count.
P2 (W's half turn). W^15 is the reflection in the two roots of the weak clock, which in the tick's frame are the W
  boson roots: name W, T3 = +-1, Y = 0, colour neutral, ring weight 0, charge +-1.
P3 (the order of fusion).
  (a) Every neighbour s_r c of a Coxeter element keeps exactly one direction (Carter: codim Fix = reflection length,
      and s_r c has length 7). Among them, with clocks d | 30: the tick (A4 + A2 + A1, Phi_1 Phi_2 Phi_3 Phi_5), and
      I expect A5-type (Phi_6: 2 and 3 fused) and D-type (Phi_10: 2 and 5 fused) classes. Phi_15 (3 and 5 fused) has
      no fixed vector, so it is not a neighbour of c; it is -c.
  (b) All three partial fusions Phi_6, Phi_10, Phi_15 occur in W(E8).
  (c) The measured couplings (PDG, MS-bar at M_Z) on the package's one-loop slopes meet pairwise going up as:
      hypercharge-weak first (about 1e13 GeV), hypercharge-colour (about 1e14), weak-colour last (about 1e17).
  (d) The comparison FAILS: hypercharge is the steady part (d = 1), not a clock, so two of the three meetings
      (those with hypercharge) have no fusion of clocks to match; only weak-colour = Phi_6 has one.
P4 (rings). No W ring lies whole in one ring of c' beyond chance: the 23 x 8 table of shared roots has no block form,
  and the c' rings (Zamolodchikov's masses) do not order W's rings by length or name.

## Results (tests/machine/test_two_ticks.py, 16 tests, all pass, 7 s)

### P1. Generations from the fused clock

- (a) HELD. For c', c and all 128 Coxeter elements: c^15 = -1 (Phi_2^8), c^10 has Phi_3^4, c^6 has Phi_5^2.
- (b) HELD, exact. det(c^k - 1) != 0 for all 128 Coxeter elements and every k = 1 .. 29: no power of any fused clock
  keeps a direction, so none keeps h_Y = -5 b (W^k h_Y = h_Y for every k), so none keeps the labels even up to S3 x S2.
  Conjugates have the same powers' fixed spaces, so this is the whole class.
- (c) HELD: Y(g r) = Y(r) only for r orthogonal to g^-1 h_Y - h_Y: at most 126 roots.
- (d) Counts. Names kept (of 240) by c'^15, c'^10, c'^6: 40, 16, 32 (40 = the self-conjugate gluon, W, X, ring roots);
  hypercharge kept on 28, 16, 32. Best over the 128 orders: 40, 60, 32. Family roots sent to the same name in the next
  family (1 -> 2 -> 3): c'^10 one Q and one Qbar, c'^6 none; at most 6 over all 128 orders. Prediction (d) HELD.
- (e) HELD: conjugating c' by the tick and by gluon and ring reflections (all keep every name) changes no count.
- NEW, beyond the predictions: the hour of a fused clock is four turns of three at once on four orthogonal A2
  (E8 > SU(3)^4). Asking it to turn colour (as the tick's hour W^10 turns it) and the generations 1 -> 2 -> 3 forces
  the other two: the twelve roots orthogonal to both are two A2,
      weak  = {W, L, Lbar on places 0, 4}          (the weak doublet of the set-aside pair with the W),
      right = {e^c, e at places 0 and 4, the ring root between 0 and 4}.
  This is colour x family x SU(3)_L x SU(3)_R: trinification with a family SU(3) (published relatives: de Rujula,
  Georgi, Glashow 1984, trinification; Bars and Guenaydin, PRL 45, 859 (1980), E8 > E6 x SU(3)_F, CRY-2091). The
  product w of the four turns has Phi_3^4 for all four orientations, and for each there is a Coxeter element c with
  c^10 = w (found as g c' g^-1, g a whole-number isometry of E8 matching four orthogonal turned A2 of c'^10 to the
  frame). That hour keeps 60 names (the most found anywhere) and carries to the next generation with its name only
  Q (9) and Qbar (9): every other kind changes name, because h_Y and T3 lie in the weak and right A2, which the same
  hour turns. So the fused clock CAN turn the three generations, but only together with colour and with a turn of the
  electroweak pair of the fourth family and the set-aside place: the generations' turn cannot be had alone.

### P2. W's half turn

HELD. W^15 = s_W: the two roots it negates are the W boson's, force weight (0, 0, 0, +-1, -+1), T3 = -+1, Y = 0, no
colour, ring weight 0, charge -+1. Under c every root goes to its conjugate (c^15 = -1); under W only the W pair does.

### P3. The order in which the clocks part

- (a) HELD, sharper. s_r c' over the 120 positive roots: eight classes, 15 reflections each, each keeping exactly one
  direction: E7 (Phi_1 Phi_2 Phi_18), D7 (Phi_1 Phi_2 Phi_4 Phi_12), A7 (Phi_1 Phi_2 Phi_4 Phi_8), E6 + A1
  (Phi_1 Phi_2 Phi_3 Phi_12), D5 + A2 (Phi_1 Phi_2 Phi_3 Phi_8), A4 + A3 (Phi_1 Phi_2 Phi_4 Phi_5), A6 + A1
  (Phi_1 Phi_2 Phi_7) and the tick's A4 + A2 + A1 (orders 18, 12, 8, 12, 24, 20, 14, 30). Only the tick's keeps the
  day: of the eight ways to take one reflection off the fused clock, only one keeps the thirty ticks, and it separates
  all three clocks and brings the steady part at once.
  The tick's own neighbours s_r W keeping the day: Phi_30 (30 of 120), Phi_5^2 (6), Phi_2^2 Phi_3^2 Phi_6 (5),
  Phi_1^2 Phi_2^2 Phi_3^2 (5), Phi_1^2 Phi_2^2 Phi_5 (3), Phi_1^2 Phi_3 Phi_5 (1).
- (b) FAILED as stated. The partial fusions with the third clock apart do NOT exist: no element of W(E8) has
  Phi_5 Phi_6 (2 and 3 fused, 5 apart) or Phi_3 Phi_10 (2 and 5 fused, 3 apart); Phi_15 (3 and 5 fused) fills all eight
  directions and is -c, so the clock of two has no room beside it. Proof: such a w has w^6 with Phi_1^4 Phi_5, a
  Coxeter element of an A4 (Steinberg: the fixer of Fix(w^6) is generated by the reflections in the roots orthogonal to
  it; among rank-four systems only W(A4) has an element of order five); all A4 in E8 are one class (the classification),
  so w lies, after conjugation, in the centraliser of the tick's clock of five W^6. Computed: W^6 turns the ring A4 and
  fixes the forces' A4; -1 on the ring's space is not whole (not in W(E8)), so the centraliser ties the signs:
  +-<W^6> x W(A4 of the forces), 1200 elements. Its polynomials with one Phi_5 are Phi_5 times the six cycle types of
  S5 other than the five-cycle, and with one Phi_10 their negatives: twelve, none Phi_5 Phi_6 or Phi_3 Phi_10 (S5 has
  no six-cycle). The fusions that do exist: -W = Phi_1 Phi_2 Phi_6 Phi_10 (the half turn put into the clocks of three
  and of five separately) and -c = Phi_15. (A random walk of 40,000 elements of W(E8), both signs, found 51
  polynomials with d | 30 and none of the forbidden two, in agreement; it misses small classes such as c^10's Phi_3^4.)
- (c) HELD. Measured couplings (PDG 2024 via particles.measured: 1/alpha_em(M_Z) MS-bar, sin^2 theta_W MS-bar,
  alpha_s(M_Z)) with 1/alpha_1 = k cos^2/alpha_em, k = 3/5, on the package's slopes b = (41/10, -19/6, -7)
  (modem.unification, borrowed one_loop_running): 1/alpha = (59.00, 29.59, 8.47) at M_Z, meeting at
      t_12 = 4.048 turns (1.0e13 GeV),   t_13 = 4.552 turns (2.4e14 GeV),   t_23 = 5.508 turns (9.8e16 GeV),
  ln(M/M_Z) = turn x t. Going up: hypercharge-weak, then hypercharge-colour, then weak-colour.
- (d) HELD (the comparison FAILS), for a sharper reason than predicted: the clocks have no stage with one pair fused,
  so there is no order of fusion; one reflection (W = s_theta c', or 15 of c's 120) takes the fused clock to the three
  clocks apart with the steady part. The couplings meet at three scales. And hypercharge is the steady part, not a
  clock, so the two meetings with hypercharge have no fusion to match in any case.

### P4. The rings

c's rings have Zamolodchikov's radii (to 1e-9, against e8.e8_mass_ratios). The table of shared roots, 23 W rings x 8
c' rings (by radius m_1 .. m_8; each W ring has one name, the tick keeps names):

| W ring (length, name) | m_1 | m_2 | m_3 | m_4 | m_5 | m_6 | m_7 | m_8 |
|---|---|---|---|---|---|---|---|---|
| 2 W | | | | 2 | | | | |
| 3 gluon (x2) | | 2 | | | | 1 | | |
| 5 e | | | | | | | | 5 |
| 5 e^c | | | | | | | | 5 |
| 5 ring (x2) | 4 | | | | | | 1 | |
| 5 ring (x2) | | | 3 | | 2 | | | |
| 6 X (x2) | | | | | | | 4 | 2 |
| 10 L, Lbar (one each) | | | 2 | | 6 | | | 2 |
| 10 L, Lbar (one each) | | | | 6 | | 2 | 2 | |
| 15 d, d^c (one each) | 1 | | 8 | | | 4 | | 2 |
| 15 d, d^c (one each) | | 7 | | 4 | 2 | | 2 | |
| 15 u, u^c | | | | | 3 | 6 | 4 | 2 |
| 30 Q, Qbar | 10 | 6 | 2 | 4 | 2 | 2 | 2 | 2 |

Three W rings lie whole in one c' ring: the W pair (m_4; forced, since r and -r share every ring of any c), e and e^c
(both in m_8, the heaviest). No ordering by length (rings of five in m_1, m_3, m_5, m_7, m_8). The table belongs to the
order: under c = s_1 ... s_8 only the W pair lies whole; under the colour-family c the W pair and the two gluon rings
(m_6). P4 HELD for the ordering (none); the e, e^c rows in the heaviest ring under c' are a fact of the tick's own
order, kept as a lead.

## What the product form explains, and what it does not

Explains (exact):
- why the tick keeps the day: of the eight classes one reflection off the fused clock, only the tick's has all its
  clocks in 2, 3, 5; and the clocks cannot part one at a time (no pair fused beside the third), so the day's
  separation is all at once, with the steady part (hypercharge) appearing in the same step;
- the generations' turn sits inside the fused hour only as one of four simultaneous turns of three, beside colour and
  the two electroweak A2 of the fourth family and the set-aside place (trinification x family): the fused clock
  unifies the family turn with colour, SU(3)_L and SU(3)_R, and cannot keep hypercharge;
- W's only half turn is the W boson's reflection, against c's half turn on everything.
Does not explain:
- three generations or which three: the hour turns places 1, 2, 3 only when built to; the tick's own c' moves one Q;
- the measured couplings' pairwise meetings: no order of fusion exists to compare;
- masses through the rings: the W-ring / c-ring table has no ordering; it depends on the order of the reflections.

## Slips and limits

- P1 test written first expected no next-family steps under c'^10; it moves one Q and one Qbar (the test was corrected
  to the computed counts). The first count of the clock of five's polynomials expected fourteen; the five-cycle gives
  Phi_5^2 (two factors), so twelve.
- First sign check of the centraliser used the span of the MOVED roots (all of E8) and read "whole"; corrected to the
  roots lying in the moving space (20 ring roots): not whole.
- The step "all A4 in E8 are one class" is taken from the classification (Dynkin; Carter 1972), checked here only for
  the tick's own A4 (its commutant is the forces' A4). The random walk of W(E8) is a check of existence only.
- One loop, no thresholds; the measured couplings are taken at M_Z in MS-bar.
- No Setting was needed.
