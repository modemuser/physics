# run2169: what the tick, the frame at E12 and the modem see in a cluster of nucleon roots (9 Dec 2026)

A subagent's run to a brief. `predictions.md` (closed before `run.py` was written), `run.py` (14 s;
`PYTHONPATH=. .venv/bin/python sims/run2169/run.py > sims/run2169/out.txt`), `out.txt` (1191 lines), `out_first_pass.txt`
(first pass, its 59,000 'HIT' lines taken out: see Slips), `results.json`, `err.txt` (empty), `draft_record.json` (a list
of two drafts). Nothing outside `sims/run2169/` touched; nothing filed; no git. 27 checks, none failing.
Labels: the tick's frame (places, proton and neutron roots, changer, movers as runs 2160 to 2167). Every number below
was computed in BOTH orders of the reflections, core's STANDARD_ORDER (4,2,3,5,1,6,7,8,0) and LITERAL_ORDER (8,..,1,0);
where the two differ it is said. Exact: integers and Fractions; digits only for mu^2 (lambda_12 = 1.2612309611),
square roots, atanh and the measured guide.

    g_t(a) = <W^t a, theta>, t = 0..29 (physics.tick.bits);   day of a cluster S:  G_t = sum over members g_t(a)

## Searched first
`registry.py find` and `seen.py`: 'day of bits' (0 records, 0 lines), 'overlap of days' (0, 0), 'cluster frame' (0, 0),
'autocorrelation' (7 records: CRY-1761 is the one that matters, mu^2 as the autocorrelation of ONE root's day; 47 lines),
'summed frame' (2 records: CRY-1734, CRY-1738, frames of several roots added link by link, for quarks). Nothing on the
day of a set of nucleon roots, the overlap of two days, or a cluster through the modem.
Built on: CRY-1760, CRY-1761, CRY-1649, CRY-1556, CRY-1611, CRY-1738, CRY-1885, CRY-1898 to CRY-1906.

## STRUCTURE

**1. Days of single roots** (the same tables in both orders):

    class            sum f   sum g^2   empty ticks   steady f^2/30   period 2   period 3   period 5    the day
    place (5)         -6        6          24            6/5            0          0         24/5      one bit -1 every fifth tick
    proton root (10)  -3       15          15            3/10          15/2        0         36/5      period 10:  0 0 + - 0 - + 0 0 -
    neutron root (10) -3       15          15            3/10          15/2        0         36/5      period 10:  - + 0 0 - 0 0 + - 0
    changer (1)        0       30           0             0             30         0          0        +-(-1)^t
    mover (20)         0       12          18             0              0         0         12        period 5:  - + 0 0 0

- g(p) - g(n) = g(c) for p, n of one slot. The five places have their bits on five disjoint sets of ticks.
- A nucleon root is empty on exactly half the ticks: alpha = omega = 1/2, u = 0.
- The split of period 5 into its two lines is 18/5 +- (6/5) sqrt5 for nucleon roots (five of each sign per kind),
  12/5 each for a place, 6 +- (6/5) sqrt5 for movers. No other harmonic (CRY-1649, asserted for every day computed).
- All 240 roots, (f, sum g^2, empty): (+-6, 6, 24) 5 each; (+-5, 15, 15) 6; (+-4, 12, 18) 15; (+-3, 15, 15) 20;
  (+-2, 14, 16) 30; (+-1, 19, 14) 30; (0, 12, 18) 20; (0, 20, 10) 6; (0, 30, 0) 2.

**1b. The overlap of two days is the invariant form weighted by the tick's rings** (all 240 x 240 pairs, both orders):

    B(a,b) = sum_t g_t(a) g_t(b) = <a, (Pi_1 + 15 Pi_2 + 10 Pi_3 + 6 Pi_5) b>          (Pi_k: projection on the ring of k; dimensions 1, 1, 2, 4)
           = 6 <a,b> - f_a f_b / 6 + (9/2) <a,c><b,c> + 4 <a, Pi_3 b>
           = 6 <a,b> - 6 Y_a Y_b + 18 T3_a T3_b + 4 <a, Pi_3 b>                         (f = -6Y, <a,c> = 2 T3, CRY-1885; Pi_3 the colour plane)

  (by hand: the weights are 30 |theta_k|^2 / dim, theta's parts having squared lengths 1/30, 1/2, 2/3, 4/5.)
  So a day is linear in the root, and everything quadratic in the day is E8's form plus the tick's own charges.
  Two nucleon roots: like kinds B = 6<a,b> + 3 (3 or 9); unlike B = 6<a,b> - 6 (-12 linked, -6, 0 in one slot).
  Nucleon root with a place: -3 (product 0), +3 (product 1). Two different places: 0. Nucleon root with the changer: +-15.

**2. Clusters.** G_t depends only on the sum S of the members. For Z proton and N neutron roots (3730 clusters, all classes):

    sum_t G_t^2 = 6 |S|^2 - (3/2) A^2 + (9/2) (N - Z)^2
    overlap  X = sum_(a != b) sum_t g_t(a) g_t(b) = sum G^2 - 15 A = 12 sum_(i<j) <a_i,a_j> + 6 [C(Z,2) + C(N,2)] - 12 Z N

    cluster (class, choices)                  sum G^2   overlap X   steady   per.2   per.5   empty   sum|G|   cancelled K   u      N     psi^2
    d, p + n = h (30)                             6        -24       6/5       0     24/5     24       6         24        -3/5    4     4/25
    d, product 0 (60)                            18        -12       6/5       0     84/5     12      18         12         1/5   2/3   36/25
    d, one slot, p - n = c (10)                  30          0       6/5       0    144/5      0      30          0          1     0      4
    t and He-3, two links (30 each)              15        -30      27/10    15/2    24/5     15      15         30          0     1      1
    closed four (30)                             24        -36      24/5       0     96/5     24      12         48        -3/5    4     4/25
    closed four + fifth AT the place (120+120)   51        -24      15/2     15/2     36      12      27         48         1/5   2/3   36/25
    closed four + fifth elsewhere (120+120)      27        -48      15/2     15/2     12      12      21         54         1/5   2/3   36/25
    two closed fours, one place (45)             96        -24      96/5       0    384/5     24      24         96        -3/5    4     4/25
    two closed fours, two places (180)           48        -72      96/5       0    144/5     18      24         96        -1/5   3/2   16/25

  (K = sum over members of sum_t |g_t| minus sum_t |G_t|: the bits cancelled inside the cluster. 'At the place': <r,h> = 1.)
- The linked deuteron's day IS its place's day; the closed four's day is twice its place's day. Every total
  quantity that is quadratic in the day is therefore exactly 4 : 1 between them.
- The other classes of t (7), He-3 (7), fours (25): `out.txt` section 2; the tick's quantities are one value per class.
- The lagged C(l) = sum_t G_t G_(t+l): d 6 at l = 0, 5, 10, 15, else 0; t and He-3 15, -6, 9, -6, 9, 0, ..; four 24
  at multiples of 5. The lagged CROSS parts are not one list per class.
- mu^2 = 2 k+ k- <u+,u-> of the summed root (digits; the bits formula of CRY-1760 was checked for both orders, 240
  roots, to 1e-38): linked d 1.0162 (the place's own value, the same for all five places), closed four 4.0647 (four
  times), t and He-3 one of 1.7424, 2.3380, 2.6280 (mean 2.3349), two fours at one place 16.259. The same sets class
  by class in both orders. The aperiodic autocorrelations A_l (integers) are in `out.txt` section 2b.
- The frame at E12, frames added link by link (the by-hand rule of CRY-1738): own time adds, T(S) = sum T(a);
  mean T is -12 for a proton root and -8 for a neutron root (T(p) - T(n) = T(c) = -4 in one slot). m^2 = (3/4)T^2 - |s|^2
  is NOT a function of the class: the linked d has m^2 = 184, 238 or 432 (its place's frame), the closed four 736, 952,
  1728 (four times). m(S) - sum m(a) >= 0 on every cluster where all are time-like: the reverse triangle inequality,
  so frames added never give a mass defect (zero only for parallel frames). m^2 - sum m^2 is positive too.

**3. The three exact questions.**
- (i) The fifth and the second four. X(five) - X(four) = 4 B(h, r): +12 for a fifth AT the place (the sign of every
  earlier step reversed: d -24, third -6, fourth -6), -12 for a fifth elsewhere. Bits cancelled by the fifth: 0 at the
  place, 6 elsewhere (the third cancels 6, the fourth 18). Two closed fours: X(8) - 2 X(4) = 8 B(h, h') = 0 EXACTLY at
  two places (days of different places share no tick), +48 at one place; bits cancelled between two closed fours: 0 in
  all four classes. So: the overlap vanishes between fours at different places and changes sign for a fifth at the place.
- (ii) Triton against helium-3. The reflection in the changer commutes with the tick and flips only the period-2
  part; every quantity of the day is the same for the two, class by class: sum G^2, overlap, carriers, empty ticks,
  cancelled bits, the modem's u, N, psi^2, and the sets of mu^2. They differ in the SIGN of the period-2 amplitude,
  (1/30) sum (-1)^t G_t = -1/2 (t), +1/2 (He-3), and at E12 in own time: T in {-32, -30, -24} (t), {-36, -34, -28} (He-3),
  a shift by T(c) = -4; and in y (the position along the turn above E8).
- (iii) The closed four among the 25 classes: NO quantity computed has a value on the closed four that no other four
  has. The day sees only S = 2h, and 105 fours have S = 2h: the 30 closed and 75 made of two linked pairs at one place
  (classes (1,-1,0,0,-1,1) x60 and (0,-1,1,1,-1,0) x15). Those 105 are exactly the fours with 24 empty ticks (the most);
  K = 48 (the most) is shared by 10 classes; the least sum G^2 is 12 (|S|^2 = 6), not the closed four's 24.

**4. The modem**, u = omega - alpha = tanh(phi), N = alpha/omega = e^(-2 phi), psi^2 = (2 omega)^2, shares from empty ticks
(the papers' u = (Q - E)/B): nucleon root u = 0, phi = 0, N = 1, psi^2 = 1. Linked d AND closed four AND two fours at one
place: the place's u = -3/5, phi = -ln 2, N = 4, psi^2 = 4/25, N psi^2 = 16/25. Triton, He-3: u = 0. Five: u = 1/5,
phi = (1/2) ln(3/2), N = 2/3. Two fours at two places: u = -1/5, N = 3/2. With shares by magnitude (omega = sum|G|/30A):
1/10, 1/6, 1/10, 9/50 or 7/50, 1/10. Binding is neither a difference of rapidities nor a ratio of clocks in these
readings: phi is -ln 2, 0, -ln 2 for d, t, He-4 (not additive, not monotone), N is 4, 1, 4.

**The two orders.** Days by class, overlaps, the cluster formula, every tick and modem quantity class by class, and mu^2
class by class: THE SAME. Not the same: the frame at E12 (the multiset of the 240 frames differs: m^2 of the roots takes
-16, -12, -8, -4, 4, 8, 40, 44, 184, 188 only in the standard order and -20, -10, 2, 38, 182 only in the literal one; own times T agree as
a multiset), and y by a constant. So the single values of m^2 are not structure; T is.

## GUIDE (measured from registry/data/iaea_ground_states.csv, run 2162's loader: B = 2.2246, 8.4818, 7.7180, 28.2957,
27.5607 (He-5), 56.4995 (Be-8) MeV; ratios to d 3.813, 3.469, 12.720, 12.389, 25.398; nothing fitted)

    quantity (headline classes)         d       t      He-3    He-4     He-5 (at place / elsewhere)   two fours (1 / 2 places)   t/d (dev)      He-4/d (dev)
    sum G^2                             6      15      15       24       51 / 27                       96 / 48                    2.50 (-34%)    4.00 (-69%)
    - overlap X                        24      30      30       36       24 / 48                       24 / 72                    1.25 (-67%)    1.50 (-88%)
    cancelled bits K                   24      30      30       48       48 / 54                       96 / 96                    1.25 (-67%)    2.00 (-84%)
    steady cross part = 0.3 A(A-1)    0.6     1.8     1.8      3.6       6                             16.8                       3.00 (-21%)    6.00 (-53%)
    period-5 power                    4.8     4.8     4.8     19.2       36 / 12                       76.8 / 28.8                1.00 (-74%)    4.00 (-69%)
    empty ticks                        24      15      15       24       12                            24 / 18                    0.63           1.00
    rapidity phi                    -0.693      0       0    -0.693      0.203                         -0.693 / -0.203            0              1.00
    clock N                             4       1       1        4       2/3                           4 / 3/2                    0.25           1.00
    ruler psi^2                      4/25       1       1      4/25      36/25                         4/25 / 16/25               6.25 (+64%)    1.00 (-92%)
    mu^2 (summed root)               1.016   2.335~  2.335~   4.065      6.11~ / 6.69~                 16.26 / 17.40~             2.30 (-40%)    4.00 (-69%)
    m^2 - sum m^2 (class mean)       132.8   361.2    ..      875.2       ..                            ..                         2.72 (-29%)    6.59 (-48%)   [literal: 2.68, 6.50]
    (~ = mean over the class; the quantity is not one value on it)

- With the headline clusters NOTHING is within 10 per cent on both ratios, in either order. Nearest: the class mean of
  m^2 - sum m^2 (-29%, -48%; order-dependent in its values) and the steady cross part, which is the count of pairs
  1 : 3 : 6 (-21%, -53%). Every total quantity gives He-4/d = 4 or less; the non-linear ones give 1 or 2.
- Scan over all classes (34 quantities x 3 classes of d x 7 of t x 25 of fours, one value per class or the class mean:
  13,713 combinations, 13,663 in the literal order): 3 within 10 per cent on both, the same three in both orders, all
  one case: the period-5 power P5 = 6|S|^2 - (9/5)A^2 - 3(N-Z)^2 = 4.8 (linked d), 16.8 (a triton with |S|^2 = 6),
  55.2 (the four with three exchange pairs and no link, x180, |S|^2 = 14): 3.50 (-8%), 11.50 (-10%). It is a choice of
  |S|^2 = 2, 6, 14 among those on offer, with the least bound four of run 2164, not the closed one: a guide, at the edge.
- Quantities that depend on the choice of roots inside a class (frames, mu^2 - sum): on the headline classes
  m^2 - sum m^2 has 8 of 660 triples of values within 10 per cent on both (10 of 660 in the literal order, 3 the same
  triple, e.g. 108, 388, 1256), but 8 (10) of 25 OTHER targets are hit as well: chance, not a finding.
- What would be needed: the overlap by carrier (steady, period 2, period 5) is d (3/5, -15, -48/5), t (9/5, -15, -84/5),
  closed four (18/5, -30, -48/5); a re-weighting of the rings gives both measured ratios only at
  w_1 : w_2 : w_5 = 17.0 : -4.1 : 6 against the tick's 1 : 15 : 6: a NEGATIVE weight on period 2. Two numbers for two
  numbers, not a result; it says no positive weighting of the tick's rings does it.

## READING (kept apart)
What the tick sees in a cluster that the algebra does not: not the members, only their sum S; and of S it weighs the
four rings differently (1 : 15 : 10 : 6 where the invariant form has 1 : 1 : 1 : 1). In charges that is exactly E8's
form plus the tick's own Cartan: a term in hypercharge (the steady part, -(3/2)A^2), a term in weak isospin (period 2,
+(9/2)(N-Z)^2, a cost of unequal kinds with no 1/A) and colour (period 3, absent here). So the frame run 2167 asked
for does tell unlike pairs (overlap -6, -12 linked) from like pairs (+3, +9), tells a fifth at the place (+12, no bit
cancelled) from the fourth, and gives two fours at different places exactly no overlap: the signs of a nucleus. What
it lacks is anything that tells a closed four from its place doubled: the day of p + n = h is the place's day, the
day of the closed four twice it, and 75 other fours have the same day. Sizes therefore stay at 4 : 1 or below. A worth
of 12.7 needs a quantity that is NOT a function of the summed root: one that keeps the members apart (coincidences of
bits tick by tick, levels on the stack, positions), which the sum of days erases.
Shapes (the agent's): a nucleon root sits at u = 0 exactly and a place at u = -3/5 (phi = -ln 2, N = 4): binding a
linked pair moves the modem's reading from the nucleon's to the place's, and the closed four does not move it further.

## Predictions: held and FAILED
Held: P1 (places, movers, changer, nucleon roots: steady + 2 + 5, no period 3; sum g^2 = 15 inside the guessed 9..21);
P2 (a) 24 : 6 exactly; (b); (c) overlap -24, -36, a miss; (d) mu^2 4 : 1; (e) T adds; P3 (ii) for the periodic
quantities; P4 (place's shares -3/5, -ln 2, 4, 4/25; 1/10 by magnitude; neither reading of binding fits); P5 for the
headline clusters; the tick's tables the same in the other order.
**FAILED**: (1) P3 (i) 'no quantity vanishes': the overlap between two closed fours at two places is exactly 0, the
bits cancelled between two closed fours are 0 in every class, and a fifth at the place cancels none. (2) P3 (ii) 'the
count of empty ticks and mu^2 tell triton from helium-3': they do not (15 and 15; the same sets of mu^2). (3) P3 (iii)
'24 empty ticks singles out the closed four; no other four sums to twice a root': 75 others do. (4) P2 (f) / P5 in
the letter: 'NO frame quantity within 10 per cent on both': with the classes free there is one (period-5 power, a
non-closed four), in both orders. (5) Not predicted: the frames at E12 are NOT the same in the literal order.
Not predicted, now known: B = <a, (Pi_1 + 15 Pi_2 + 10 Pi_3 + 6 Pi_5) b>; the closed formula with (N - Z)^2; nucleon
roots at u = 0 with period 10; m(S) - sum m(a) >= 0 always.

## Slips
- First pass: the scan took every value a choice-dependent quantity (frame, mu^2 - sum) has inside a class as if it
  were the class's value: 30,808 'hits' of 17.8 million combinations, an artefact of free choice. Replaced by class
  functions (one value or the class mean) and a separate count on the headline classes with 25 null targets.
  `out_first_pass.txt` is that pass with the HIT lines removed.
- First pass asserted 'the multiset of frames at E12 is the same in both orders' as a check; it is false (a finding).
- The table of two fours was keyed by mu^2 and m^2 values (169 lines); re-keyed.

## Limits
- The frame at E12 in the literal order is physics.frame.frame(root, order): the same turn of four with the literal
  order's day vector. Whether the turn of four should be conjugated with the order was not examined; the order
  dependence of m^2 may be that pairing.
- mu^2 at E12 only, element 'tick in the given order, then s_10, s_11, s_12'; digits. The day is cut at t = 0.
- The modem's shares for a cluster are the agent's two definitions (empty ticks of G; sum |G| over 30 A).
- He-5 analogue = a closed four and one nucleon root (480 choices); two fours = two disjoint closed fours (225 pairs).
  Members enter with weight +1; no member is taken at another level of the stack.
- The identification of proton and neutron roots in the literal order uses run 2164's rule (sums over odd and even
  ticks (-9, 6), (6, -9)); it gave 10 + 10, one changer and 30 closed fours there too.
- Published: nothing here is compared with a published calculation; the tables are elementary. No hostile read.

## New relative to which record
CRY-1761 (mu^2 as the autocorrelation of one root's day): extended to sums of roots; the place's value for a linked d.
CRY-1905 (invariants are blind: one root scaled by sqrt A): the tick is NOT blind in that way, it adds Y and T3 terms,
but it is blind to everything except the sum S; the closed four is its place doubled.
CRY-1899, CRY-1904 ('no fifth' as exchange, as the Casimir's weight): a third form: the fifth at the place has
overlap +12 and cancels no bit. CRY-1900 (between fours every count is pairwise): the overlap between fours at
two places is zero. CRY-1738 (frames added by hand): never a mass defect (reverse triangle inequality); T adds.
New outright: the overlap of days as the form weighted 1, 15, 10, 6; the cluster formula; nucleon roots at u = 0.

Next computation: a worth that is not a function of the summed root: coincidences of bits tick by tick between
members, N_ab = #{t : g_t(a) g_t(b) != 0} and its signed parts, and the same with each member at its own level of the
stack; for the same clusters, both orders.
