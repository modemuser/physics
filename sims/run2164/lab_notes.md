# run2164: what E8's algebra gives for a pair, a three, a closed four, and for what joins next (9 Dec 2026)

A subagent's run to a brief (our lead of 9 Dec: the pixels are connected by the algebra; the table of nuclei as a
target). `predictions.md` (closed before `run.py`), `run.py` (6 s; `PYTHONPATH=. .venv/bin/python sims/run2164/run.py >
sims/run2164/out.txt`), `out.txt`, `out_first_pass.txt` (the first pass, three checks failing: see FAILED), `results.json`,
`err.txt` (empty, exit 0), `draft_record.json` (a list of three drafts). Nothing outside `sims/run2164/` touched; nothing
filed; no git. 26 checks in the final script, none failing. Labels: the tick's frame only (places, proton and neutron
roots, changer of CRY-1873); standard order. Bracket signs: Frenkel and Kac's cocycle, run 2161's file.
All counts are exact integers (STRUCTURE); every number beside a measured binding is a float and a GUIDE.

## Searched first
`registry.py find`: 'root subsystem D4 closed four', 'saturation mutually orthogonal four place', 'Casimir cluster
energy', 'fifth nucleon', 'obtuse product -1 three', 'coarse triangle Be-8': 0 hits each. `seen.py`: 'D4 closed four',
'exchange term': 0; 'saturation', 'Casimir', 'fifth', 'three-body': old-map lines only (pair Casimir of a contact rule on
colour; CRY-158's bond saturation on the net of twelve). Built on: CRY-1872 (closed threes reached over slot choices: 0/1,
0/1/4, 0/1/2/4/10/16), CRY-1873, CRY-1884, CRY-1886, CRY-1888, CRY-1890 (1 : 3.81 : 12.72 against 1, 4, 10 and 1, 4, 16),
CRY-1892, CRY-1894. New relative to them: at the end.

## STRUCTURE

**0. Products among the 20 nucleon roots** (slots = the two empty places):

    same kind:    <a,b> = +1 if the slots share one place (30 + 30 pairs), 0 if disjoint (15 + 15)
    p with n:     +1 same slot (10; p - n = c), 0 one shared place (60), -1 disjoint slots (30; p + n = the fifth place)

Each nucleon root has 3 with product -1, 7 with +1, 9 orthogonal.

**1. Clusters as root systems** (generated under addition, with opposites; 'span' = all roots in the rational span,
which is the system 'with the place it sums to'):

    d  (100 choices): <p,n> = -1 (30): A2, one closed three, sums to a place;  +1 (10): A2 (p, -n, c);  0 (60): A1 + A1
    t  (450): A3 in 240 (12 roots, 4 threes; 30 of them with two links, both sums places), A2 + A1 in 150, 3 A1 in 60
    He-3: the same seven classes with the kinds swapped
    He-4 (2025; 25 classes): D4 in 480 (four classes of 120, none closed; 24 roots, 16 threes), A4 in 960 (20 roots, 10
       threes), A3 + A1 300, A3 (rank 3) 105, A2 + A2 30, A2 + 2A1 240, and
       the 30 CLOSED FOURS: 4 A1 = four commuting sl2, 8 roots, NO closed three, no bracket and no exchange pair among
       the members, the place not in the system.  In its span: D4, 24 roots, 16 threes, the place h = half sum,
       and 8 nucleon roots: the four and their mass partners h - a, which are the complementary closed four.

So under the bracket a closed four generates nothing: its D4 appears only when the place h (or one partner h - a) is
added. For d and t the span adds nothing. The numbers 1, 4, 16 of CRY-1872 are the closed threes of A2, A3, D4.

**2. Quadratic quantities.** v = sum of e_a, v~ = sum of e_-a over the members:

    K([v, v~], [v, v~]) = |sum a|^2 + sum_g c_g^2,   c_g = sum over pairs with a - b = g of (signs);
    two-body Casimir on a product state:  <Omega> = sum_(i<j) <a_i, a_j> = (|sum a|^2 - 2k)/2;
    exchange term on e_a (x) e_b with <a,b> = +1:  +1 for all 13,440 ordered pairs (symmetric 2, antisymmetric 0).

    cluster              |sum|^2   pair sum   symmetric   antisymmetric   K([v,v~],[v,v~])
    d, p + n = h            2        -1          -1           -1              2
    d, one slot             6        +1          +2            0              8
    t, two links            4        -1           0           -2              6
    closed four             8         0           0            0              8  (= four single roots)
    least over all choices: -1 for d, t, He-3 and He-4 alike (30, 90, 90, 480 choices)

The cross terms depend on the members' phases only where two pairs have one difference (three classes of rank-3 fours:
8..16, 16..32); elsewhere they are a number. Every quadratic quantity gives 1 : 1 : 1 or less: the least pair sum is
one link for any size, and the closed four is exactly zero. By hand (from <l, l + 2 rho>): Omega on two adjoints is
+2, 0, -12, -30, -60 on 27000, 30380, 3875, 248, 1. NOT computed: Omega's spectrum on the weight space 2h of four
adjoints (the four's own lowest state), the one quadratic question left; pairs of roots with the sum n + n': 7.

**3a. A fifth root beside a closed four** (the same for all 30). Products x_i with the members: sum x_i = 2<r,h>,
sum x_i^2 <= 4. All 236 other roots: (1,1,1,1): h only; (-1,-1,-1,-1): -h only; linked to all four: the 16 half sums.
The 16 other nucleon roots:

    4: (1,1,1,-1)  at the place: the mass partners h - a; with the four they give D4 (+16 roots, +16 threes)
    4: (1,1,0,0)   at the place: A3 + 2A1 (+8 roots, +4 threes), two exchange pairs, no link
    8: (1,0,0,-1)  not at the place: A3 + 2A1 (+8, +4), one link (p + n = another place), one exchange pair

EXACT 'no fifth', in two forms: (i) every fifth nucleon root has product +1 with a member; the largest sets of nucleon
roots with NO exchange pair have four members, two of each kind (30 closed fours with no link, 120 others with one);
reason: two of a kind are free of exchange only on disjoint slots, and five places hold two disjoint slots.
(ii) the signed pair sum rises by 2<r,h> = 0 or 2, never falls. NO obstruction in the generated system: every fifth
raises roots and threes by more than a pair's worth (A2: 6 roots, 1 three); five roots reach D4, six D5, seven E6
(all 20 nucleon roots generate E6, 72 roots).

**3b. Fours beside fours** (435 pairs of the 30):

    same place, no common root:  15 pairs (complementary: union = the D4's 8)  4 links, 12 exchange;  30 pairs: 2, 10 (D5)
    two places, no common root:  60 pairs: 4 links, 8 exchange, ONE further closed four in the union (D5);
                                 120 pairs: 3 links, 7 exchange, none (E6)
    sharing roots: 30 (same place, 2 shared), 120 (two places, 1), 60 (two places, 2)
    always (exchange) - (links) = <2h, 2h'> = 4 at two places, 8 at one.
    three disjoint fours (390 sets): 6 to 12 links (10 or 12 on three places), 2 or 3 further closed fours; four (90 sets): 18 or 20 links, 6
    further closed fours (10 in 16 roots); five disjoint: none (CRY-1884).

No closed three of three nucleon roots exists (day sums -3 -3 -3): every count between fours is a sum over PAIRS of
fours; the further closed fours go 0 or 1, 2 or 3, 6 = up to C(u,2). So on the five places one pair of fours is NOT
empty, and three fours carry nothing that their pairs do not: the test proposed in run 2163 comes out against
'an edge carries nothing' at the level of nucleon roots.

**3c. The coarse layer** (fours as pixels of 2 E8; nine coarse pixels 0, 2h_1..2h_8 mutually adjacent). The bracket
needs three: u mutually adjacent pixels carry C(u,2) edges (chronons) and C(u,3) closed threes = 0, 1, 4, 10, ..:
one edge has no bracket, a triangle exactly one. This is the same sentence as at the fine level (a deuteron is the
triangle 0, p, h). Fine roots of a coarse edge 0--2h: the 56 with <a,h> = 1; round a coarse triangle 0, 2h_1, 2h_2
there are 542 closed threes with one root on each edge (27 roots lie on two edges, none on three); two disjoint
nucleon fours at h_1, h_2 have 4 of their 7 or 8 exchange differences on the third edge.

**4. Saturation.**

    all products -1:      at most 3 roots, and then a + b + c = 0 (13,440 ordered triples, all closed; no four)
    products in {-1, 0}:  at most 12 (branch and bound, complete) = four orthogonal closed threes (4 A2), degree 2 each
    one root's linked neighbours inside such a set: at most FOUR, mutually orthogonal, and four always sum to -2a
       (630 fours: a closed four about the opposite root); exactly 2 if two of them are linked (a closed three)
    nucleon roots: 3 links each, the three partners never orthogonal to each other.

So saturation is in the bracket in this sense: 'mutually linked' stops at three because three is closed; without
exchange pairs a root has at most four links and four links IS a closed four with its place (-h at the centre:
affine D4). With exchange pairs allowed there is no bound but 56.

## GUIDE (measured values from registry/data/iaea_ground_states.csv by run 2162's loader; nothing fitted)
- t/d = 3.813, He-3/d = 3.470, He-4/d = 12.720. Largest systems (A2, A3, closed four as 4 A1 / as D4):

      quantity                 d    t    He-4        t/d            He-4/d
      closed threes            1    4    0 / 16      4   (+4.9%)    0 / 16 (+25.8%)
      Weyl order               6    24   16 / 192    4   (+4.9%)    2.67 / 32
      roots                    6    12   8 / 24      2   (-47.5%)   1.33 / 4 (-68.6%)
      dimension                8    15   12 / 28     1.875          1.5 / 3.5
      K([v,v~],[v,v~])         2    6    8           3   (-21.3%)   4 (-68.6%)
      |sum|^2                  2    4    8           2              4
      links among members      1    2    0           2              0
      pair sum                -1   -1    0           1              0
      A4 fours instead of D4:  closed threes 10 (-21.4%), roots 20

  Every quantity (28) x every class of d (3) x of t (7) x of He-4 (25): 10,325 combinations, NONE within 10 per cent on
  both ratios. Three products declared in the script (span roots x rank, threes x rank, roots x Coxeter number): none.
  On one ratio only: closed threes and Weyl order of A3 (4 against 3.81). So the algebra's integers do not give
  12.72; the closed four's worth is not a count of roots, threes or pairs in the system it spans.
- B - u B(He-4), u = 2..10: -0.09, 7.27, 14.44, 19.17, 28.48, 38.47, 45.41, 52.06, 59.10 MeV; ratios to u = 3:
  -0.01, 1, 1.98, 2.64, 3.92, 5.29, 6.24, 7.16, 8.12. Triangles (the bracket's own count): simplex 0, 1, 4, 10;
  net of twelve 0, 1, 4, 5, 8: oxygen-16 MISSES by a factor 2. Links counted only when they lie in a triangle (net of
  twelve: 0, 3, 6, 8, 12, 15, 18, 21, 25, i.e. /3: 0, 1, 2, 2.67, 4, 5, 6, 7, 8.33): within 5.5 per cent for u = 2..10,
  0.8 per cent at oxygen. That is CRY-1892's flat link with beryllium-8 set to zero by a RULE of counting (an edge
  counts when a third pixel closes it); it is not a count the bracket gives by itself, and 'every link of a densest
  cluster of three or more lies in a triangle' was assumed, not checked edge by edge.

## READING (kept apart)
- A closed four is 'closed' in a second sense: its members do nothing to each other in the bracket (no link, no
  exchange), it is the largest set of nucleon roots with no exchange pair, and its place is the half sum. What it
  is worth cannot be read from pairs or threes among its members; the candidates left are the D4 it spans with its
  place (16 threes, 26 per cent over) and a four-body quantity not computed here.
- 'No fifth' as exchange: a fifth nucleon always differs from a member of its own kind by a mover (or from its slot
  partner by c). If an exchange pair costs, helium-5 and lithium-5 fall apart for the reason two of a kind fill a
  shell; that an exchange pair costs is not shown (its two-body Casimir is +2 or 0, not negative: a hint, no more).
- Beryllium-8: at the level of nucleon roots two fours have 3 or 4 links and 7 or 8 exchange pairs, exchange minus
  links fixed at 4 = <2h, 2h'>; at the coarse level one edge has no bracket. Both say 'two fours: nothing gained' only
  if exchange is counted against links one for one with a pair sum of +4 left over; three fours then give +12, not a
  binding. The triangle rule fits the guide but is put in.

## Predictions: held and FAILED
Held: d classes A2, A2, A1 + A1; t best A3 with 4 threes; non-closed fours A4 and D4 'by another route'; no integer
within 10 per cent on both ratios; the closed four worth nothing in every quadratic quantity; exchange sign +1;
sum x_i = 2<r,h>, sum x_i^2 <= 4, the 16 half sums, patterns of the fifth; pair sum rises by 2<r,h>; no obstruction in
the generated system; cross sum 4 or 8; no closed three of three nucleon roots; coarse counts C(u,3); oxygen misses on
triangles by 2 and fits on links in a triangle; saturation: 3, 12, four orthogonal linked neighbours, 3 links a nucleon root.
**FAILED**: (1) 'the closed four generates D4': FALSE. Four orthogonal roots generate 4 A1; D4 needs the place. (My
first script asserted it and failed; the span system was added and the check reworded.) (2) 'among nucleon roots none
is linked to all four members': FALSE: the four mass partners h - a are (products 1, 1, 1, -1), and they are the
complementary closed four. (3) 'cross terms of [v, v~] are a range for clusters with p - n = c twice': a range only
in three rank-3 classes of fours; for the closed four there are no cross terms at all.
Did not know, now known: 25 classes of fours; 480 non-closed fours are D4; two fours at two places: 3 or 4 links,
7 or 8 exchange; further closed fours 0/1, 2/3, 6; the largest exchange-free sets are four (not predicted at all).
Slips: first pass (kept as `out_first_pass.txt`): the branch and bound's colouring bound had a wrong sign and reported
11 as complete while 12 exist; fixed, now 12 and complete. A check used 24 roots as the four's base instead of 8.
`recn`'s line 'largest set .. 0 links' prints the first found; the tally above it is the full statement.

## Limits
Computed, not proven (short arguments by hand for 3, 12, four neighbours, sum x^2 <= 4, two disjoint slots). Five
places only for the nucleon roots (on eight places the kinds are grades, CRY-1884: exchange-free sets there not
computed). Classes are by tables of products with kinds kept, one member's system checked against five others of
its class. 'Energy' candidates are those listed; a four-body invariant and Omega's spectrum on four adjoints were not
computed. The net-of-twelve counts are run 2162's. Published: A2, A3, D4 systems, obtuse sets and affine diagrams are
textbook (Bourbaki; from memory, not opened); nothing here is new mathematics. Not read by a hostile referee.

## New relative to which record
CRY-1872 (1, 4, 10, 16 as counts): new: they are A2, A3, A4, D4, and the CLOSED four does not generate its 16; which
classes do. CRY-1873, CRY-1886: new: the product rule by slots; the mass partners are the complementary four.
CRY-1890: new: no integer of the systems fits both ratios (10,325 tried); quadratic quantities give 1 : 1 : 1.
CRY-1894 / run 2163's test: done: between fours everything is pairwise, a pair is not empty; coarse bracket C(u,3).
CRY-1892: the flat link restated as 'links in a triangle' with beryllium-8 at zero (a rule put in).
New outright: the exact 'no fifth' (four is the largest exchange-free set), the obtuse maximum 12, four linked
neighbours = a closed four about the opposite root.

Next computation: the two-body Casimir summed over pairs on the weight space 2h of four adjoints restricted to the D4
(28-dimensional algebra, weight 2h: small), to get the closed four's lowest value against the pair's -30/-12 ladder.
