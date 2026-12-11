# Run 1954: the chi at a pixel as that pixel's mirrors (an EXPLORATION; item 1 is plain mathematics)

new: against CRY-1560, CRY-1039 (the nine in every order), CRY-1562 (a dot is a meeting of two chi), CRY-1579 (events cause events; an
arbitrary order of pairing), CRY-1572, CRY-1508 (the continued tick at E12, factor 1.2612), CRY-1511 (above the hinge node by node), CRY-1434,
CRY-1483 (perpendicular fours by quaternion turns), CRY-1512 (four copies, four links):
(i) a tenth mirror: W s_b for all 240 roots b: twelve families (a ring of W with its opposite), twelve classes; the order, characteristic
polynomial and rings on the roots are those of the nine with ONE NODE LEFT OUT, the node's mark being |f(b)| (f = 0: four classes with a
fixed plane); the enlarged diagram is never a tree; with f(b) not 0 every day sum is zero; the mean shares stay (21/40, 19/40) for any step.
(ii) three mirrors in a closed triple multiply to ONE reflection (the middle one) in any lattice; infinite order needs the three to sum to a
null vector (an affine triangle): then the square of the product is the translation by m (a - c).
(iii) at E12 one more mirror (b, x): 273 characteristic polynomials; growth factor from 1 (no growth; all b with |f| >= 5 at the origin) to 2.57
at the origin pixel and to 7.30 one link away; not a function of f, of the class or of the ring.
(iv) the play: mirrors give interaction without creation; every variant depends on the list order; only for two chi is that a hand.
(v) item 7: roots that pairwise have product -1: Gram 3 I - J; 2240 triples and no four in E8; none of four on the stack; four exist already at
E10 (E8 parts not perpendicular; a set of eight was reached); four with mutually perpendicular E8 parts need four null links: E12 first;
122,850 perpendicular fours of lines (113,400 in one frame of eight, 9,450 in three); the step of four: x^4 - 7x^3 - 15x^2 - 7x + 1, factor
8.7946 (rho + 1/rho = (7 + 3 sqrt13)/2), six classes of orders; the four generations of a matter root have mutual products +1, never 0.
reproduced: CRY-1039 / CRY-1560 (256 orders, 256 matrices, all conjugate: here joined constructively by single-node conjugations); the classes
of counts and 19/40 (CRY-1508, CRY-1562); W_12's polynomial (x^2 + x + 1)(x^10 - x^8 - x^5 - x^2 + 1) and 1.2612309611 (CRY-1572); the four
null links with products -1, the sum w of norm -12 (CRY-1511, CRY-1512); 2025 frames of eight, 135 through a line (physics.lattice).

## Searched first

`registry.py find Coxeter element conjugate orientation` (154 hits): CRY-255, CRY-1039 (Lean: the 256 orders are the 2^8
orientations of the eight joins; the 256 matrices pairwise conjugate), CRY-967, CRY-1100, CRY-1163, CRY-1166 (the tick in all
256 orders), CRY-1560 (conjugator in theta's stabiliser), CRY-981 (the turn with the hub left out), CRY-1568 (the tick by the
arms; centraliser of order 60). `registry.py find reflection mirror meeting order hand` (198 hits): CRY-249, CRY-252 (a turn
of the nine holds one hop), CRY-257, CRY-260 (half-steps; two alike things), CRY-680 (the meeting on the stack: which hand),
CRY-1203 (two hands, two sets of 128), CRY-280 (loops of place mirrors in E10, E11 give boosts). `find extra mirror tenth
reflection present pixel clock`: 5 weak hits, none on a tenth mirror. `seen.py affine A2 closed triple translation glide`: 0
lines. `seen.py chi present mirror changes clock body`: old-map horizon records only.
On file, then: the nine in every order; a dot as a meeting of two chi (CRY-1562); events cause events with an arbitrary
pairing order (CRY-1579). NOT on file: a tenth mirror W s_b for a root b; products of three reflections in a closed triple;
the pixel's counts under a step with a chi present; the growth factor at E12 with one more mirror.

## Tested

Items 1 to 6 of the brief (P1 to P4 of the coordinator's proposal). Standard order (4,2,3,5,1,6,7,8,0), first listed applied
first; tick's-frame labels for the names of kinds; exact integers; sympy for characteristic polynomials; floats only for
printed growth factors (mpmath on the exact polynomial).
Definitions fixed before running:
- W_b = W s_b (s_b applied first). Inserting b before letter i of the word is W s_(A_i^-1 b), A_i the first i letters (by
  hand: B s_b A = B A (A^-1 s_b A)): so 'position' only renames the root; the question is which roots give conjugate steps.
- W s_(W b) = W (W s_b) W^-1 and s_(-b) = s_b: the class of W_b depends only on b's ring under W, up to sign (by hand).
- the pixel's counts under W_b: bits g_t(a) = <W_b^t a, theta>, t < D = order of W_b; (E, Q) scaled to shares.
- on the stack the mirror is (b, level 0); the day vector of W_b is B_b = sum_t W_b^(-t) theta.
- at E12: mirror r = (b, 0) or (b, n_i); step G = W_12 s_r; growth factor = largest modulus of an eigenvalue.
- the play (item 5): world = list of (chi, pixel); a tick = (mirrors at each pixel) then (dot g = <chi, theta>; hop g along
  link 1 + (t mod 4)) then W. Mirror variants: V1 every chi at the pixel is turned by the one product of all mirrors there
  (itself included); V2 every chi is turned by the product of the OTHER mirrors there. R-a: all chi at the pixel are mirrors;
  R-b: only chi with an empty tick (g = 0: they stay). The list order of the world is the arbitrary order; compared: the
  order as listed, reversed, three shuffles (seeded).

## Predicted (written before running)

1. Pairs: order of s_a s_b is 2 for product 0, 3 for product +-1, 1 for +-2 (inside E8). By hand: s_a s_b sends
   a -> b -> c -> a for the closed triple a + b + c = 0 (product -1); the other order is the inverse. HOLDS expected.
2. The nine: all 256 orders joined by conjugations with single node reflections (constructive). Expected to hold.
3. Closed triple inside E8, by hand: s_a s_b s_c = s_b when a + b + c = 0 (since s_c = s_a s_b s_a): a single reflection,
   order 2, fixed space of dimension 7: NOT a translation, and no winding classes (a reflection is its own inverse; the three
   cyclic cuts give s_a, s_b, s_c, conjugate). I predict the same at E12 for three roots that sum to ZERO (three norm-2
   vectors with sum zero span a positive A2 whatever the lattice): finite, a reflection. Infinite order needs the three
   to be independent with all products -1: then their sum is a NULL vector (Gram determinant 0): e.g. (a, 0), (b, 0),
   (-a-b, n_i): 'closed up to one link'. I predict that product is of infinite order with a Jordan block (a glide: its
   square moves things along the link), eigenvalues all of modulus 1.
   Also predicted: at E12 two roots can have products beyond +-1: product +-2 (not proportional) gives infinite order
   (unipotent: a translation), product +-3 a boost with factor phi^4 = 6.854.
4. One more mirror in E8: W_b is an even element of E8's Weyl group. Fixed space: dimension 2 exactly when f(b) = 0
   (28 roots: W, gluons, the 20 with f = 0 in (15,15)), else 0 (reflection length 6 or 8). b = theta gives E8's Coxeter
   element (order 30, Phi_30). Orders guessed to lie among 5, 6, 8, 9, 10, 12, 14, 15, 18, 20, 24, 30. Number of classes: at
   most the number of rings up to sign (about 12 to 14); guessed 8 to 12 distinct.
   The enlarged diagram is a tree exactly when b is off-perpendicular to exactly one of the nine; guessed: few roots (under 30).
5. The pixel's clock: the MEAN shares over the 240 are (21/40, 19/40) for every b (any step permutes the roots, 114 have a
   nonzero product with theta): so N = 21/19 is unchanged in the mean; what changes is the distribution of classes.
   Guess: nothing systematic by kind for the spread; the reader theta's own share changes.
6. On the stack: B_b lies in the fixed space of W_b, so B_b = 0 whenever f(b) != 0: with such a chi present no chi climbs the
   stack over a day (all day sums zero). For f(b) = 0: B_b nonzero expected.
7. Two more mirrors: W s_b s_c against W s_c s_b: equal when <b, c> = 0; for +-1 different elements; guessed conjugate in
   some cases and not in others (the enlarged diagram has cycles). b with -b at different positions: not the empty tick.
8. E12: growth factor with one more mirror: guessed to differ from 1.2612 for most b, both larger and smaller, some equal
   to 1 (no growth); guessed to depend on the pixel of the mirror; no clean relation to f guessed (a weak one with |f|).
9. Perpendicular to all nine: none (the nine span). Guess for the maximum: perpendicular to 7 of the nine.
10. Play: V1 turns a lone chi into its opposite at every tick (self-mirror); count of chi conserved in every variant; kinds
    change; outcomes depend on the list order for three or more at a pixel; for two, V1's two orders are the two hands, V2
    has no order at all (both become the same root for product -1). After the first ticks chi disperse by their dots and
    meetings become rare on pixels: guessed fewer than 10 per cent of chi share a pixel with a non-perpendicular chi at tick 60
    for a cast of 240 from one pixel.

## Item 7 (added by the coordinator during the run, from)

Searched first: `registry.py find four roots pairwise mutually perpendicular tetrahedron` (49 hits): CRY-1434, CRY-1483 (Lean: chi, I chi, J chi, K chi
mutually perpendicular; 30 octets), CRY-1512 (four copies and four links as weights of one A6), MAT-098, MAT-100 (tetrahedron of neutral
directions). `seen.py "3 I - J" Gram pairwise product meet four`: 0 lines. Not on file: sets of roots that pairwise have product -1; their span's
signature; four roots (a_i, n_i) at E12.

Script: run7.py (written after the first script's output was seen; these predictions were written before run7.py was run).

Predicted:
- (a) Gram 3 I - J: eigenvalues 3 (k - 1 times) and 3 - k; sum of norm k (3 - k): 2, 2, 0, -4, -10, -18 for k = 1..6. Null vectors, Gram I - J:
  eigenvalues 1 (k - 1 times), 1 - k; sum of norm -k (k - 1): 0, -2, -6, -12, -20, -30.
- (b) E8: largest set 3; 2240 closed triples. Stack: triples with sum m delta for every integer m; no four (the form is positive semi-definite).
  Four mutually perpendicular roots at E12 on the four links: norm 2 each, products -1, sum of norm -4.
  The coordinator's '135' is the number of frames of eight through one line; the frames number 2025 (physics.lattice).
- (c) AGAINST the coordinator's hint: I predict four roots pairwise -1 exist ALREADY AT E10, with E8 parts not perpendicular: by hand
  (a, 0), (b, 0), (c, n_1), (c, 3 n_2) with a + b + c = 0, n_1, n_2 the two null directions of E10's light cone. So 'four that all meet' does not
  by itself force E12; what does is 'four that pass each other in E8 (perpendicular) and meet only through the links': k such chi need k null
  vectors with mutual product -1, of signature (k - 1, 1): first at E_(8+k). Expected to hold row by row.
- (d) the product of the four reflections: infinite order with a real eigenvalue above 1 (a guess: between 2 and 8); the 24 orders: one
  characteristic polynomial (the Gram has the symmetry of all permutations), and 6 classes under source-to-sink moves (the cyclic orders of
  four), in three mirror pairs: so the freedom is NOT only a hand: three necklaces times a hand. For three: 2 classes (a hand); on the stack
  the square of the product is the translation by a - c (level shift <v, a - c>). For two: order 3.
- (e) the four generations C4^i alpha of a matter root are not mutually perpendicular (guess: no root has all four perpendicular).
- kinds among perpendicular fours: guess: many multisets; four of one kind possible.


## Results (files: out.txt, results.json from run.py; out7.txt, results7.json from run7.py; out7b.txt from check7b.py)

Standing: item 1 and item 7 (a) to (d) are plain mathematics, verified exactly. Items 2 and 3 are machine side, exact. Item 4 is at E12 (the
tick carried there, CRY-1572's ruling), exact polynomials, digits for the factors. Item 5 is a play with rules I wrote (an exploration).

### Item 1
- Pairs in E8: order of s_a s_b is 2 (product 0), 3 (product +-1), 1 (+-2). For all 13,440 ordered pairs with product -1 and c = -(a + b):
  s_a s_b: a -> b -> c -> a; s_b s_a the inverse. One meeting's order is a hand.
- The nine: 256 orders, 256 matrices, one family under conjugation by single node reflections.
- Closed triple a + b + c = 0: s_a s_b s_c = s_b (1960 triples in E8; also at E12 with pixel parts). Six orders give s_a, s_b, s_c, each for
  an order and its reverse. By hand: three norm-2 vectors with sum zero span a positive A2 in any lattice. No translation, no winding.
- Three roots with all products -1 and sum a null vector ((a,0), (b,0), (-a-b, n_i)): infinite order; characteristic polynomial
  (x - 1)^11 (x + 1); (G^2 - 1)^3 = 0, (G^2 - 1)^2 not 0; on E8 roots G^2 v = v + m <v, a - c> delta (third root c + m delta; all 240, m = 1, 2, -1).
  The reversed order is the inverse; in the group of the three mirrors the two are not conjugate (by hand; the classical theorem).
- Pairs at E12: product -2 ((a,0), (-a,n_1); (a,n_1), (b,n_2)): infinite order, unipotent, no growth; product -3 ((a,n_1), (-a,n_2)): factor
  phi^4 = 6.8541.

### Item 2
- No root gives a tree: a root fails to commute with 2, 3, 4, 5, 6, 7 of the nine for 12, 46, 82, 66, 32, 2 roots (18 roots are plus or
  minus a node). R-c: no root is perpendicular to all nine (at most 7: 12 roots).
- Insertion at any of the ten positions is W s_(b') for another root b' (checked): the position only renames the root.
- Table (family: roots; kinds; |f|; order; cyclotomic factors; fixed dimension):
  60 Q/Qbar, |f| 1: order 30, Phi_30, 0 (E8's Coxeter element; node 0 left out)
  30 d^c/dbar, |f| 2: order 14, Phi_2^2 Phi_14 (node 1 left out: D8) | 30 d^c/dbar, |f| 2: order 18, Phi_2^2 Phi_18 (node 8: E7 + A1)
  20 L/Lbar, |f| 3: order 9, Phi_3 Phi_9 (node 2: A8) | 20 L/Lbar, |f| 3: order 12, Phi_3^2 Phi_12 (node 7: E6 + A2)
  30 u^c/ubar, |f| 4: order 8, Phi_2^2 Phi_4 Phi_8 (node 3 or 6: A7 + A1 and D5 + A3 agree in order, polynomial and rings; which: not decided)
  12 X, |f| 5: order 5, Phi_5^2 (node 5: A4 + A4) | 10 e^c/ebar, |f| 6: order 6, Phi_2^2 Phi_3^2 Phi_6 (the hub: A5 + A2 + A1)
  f = 0 (fixed dimension 2): 2 W: order 15, Phi_1^2 Phi_3 Phi_5 | 6 gluon: order 10, Phi_1^2 Phi_2^2 Phi_5 | 10 singlets: order 6,
  Phi_1^2 Phi_2^2 Phi_3^2 | 10 singlets: order 12, Phi_1^2 Phi_2^2 Phi_3 Phi_4.
  The match with 'one node left out' is by order, characteristic polynomial and rings on the 240 roots (all nine nodes hit; every class of
  W s_b with f not 0 is one of them). It is not a proof of conjugacy.
- The pixel's clock: mean omega over the 240 = 19/40 for every b (exact; any step permutes the roots). The spread grows for every b
  (variance of omega 0.00854 empty; 0.0127 to 0.249 with a chi). The mean over roots of the root's own E/Q (empty 1.2128) goes both ways:
  Q 1.25 to 1.39, gluon 1.38 to 1.46, W 1.247, e^c 1.25, X 1.028, singlets 0.94 to 1.21, L 0.34 to 1.29, d^c 0 to 1.69, u^c 0.71 to 1.29;
  it depends on where b stands on its ring (the reader is not carried by the conjugation), not on the kind alone. Nothing systematic by kind.
- On the stack: with f(b) not 0 (212 roots) every chi's day sum under W s_b is zero: nothing climbs. With f(b) = 0 day sums up to 15 occur.

### Item 3
- <b, c> = 0: W s_b s_c = W s_c s_b (400 of 400). Product +-1: never equal; same order, polynomial and rings in 75 and 59 of 400, different in
  325 and 341: the order of two non-perpendicular chi among the nine changes the class of the step: more than a hand.
- Placements of two mirrors among the nine (110): 26, 25, 14 distinct steps for (L, e^c; -1), (L, Q; 0), (L, Q; +1); orders 6, 12, 14, 20, 24, 30.
  A chi and its opposite (the same mirror twice) at different places: 11 distinct steps, not the empty tick.
- The root joining a left L and a right e^c with product -1 is always an L (60 of 60) in the tick's frame. The closed triple present acts as one
  mirror: W s_L s_ec s_third = W s_ec; the six orders give two classes (orders 6 and 12).

### Item 4 (E12)
- Mirror at the origin pixel: 112 larger, 128 smaller than 1.2612, 92 with no growth (factor 1), largest 2.5708 (plus or minus theta and two
  more Q-type roots), 21 distinct values; mean of ln 0.286 against 0.232. By |f|: |f| = 6, 5: always 1; 4: 1 or 1.657; 3: 1 to 1.947; 2: 1 to
  2.163; 1: 1.230 to 2.571; 0: 1.401 to 2.268. Correlation of ln with |f|: -0.60. Not a function of f, class, ring.
- Mirror one link away: 217 to 221 larger, 19 to 23 smaller, 15 to 17 with factor 1, largest 5.81 (n_1, n_4) and 7.30 (n_2, n_3); mean of ln 0.94
  and 1.11. (theta, n_3), (theta, n_4): 1; (-theta, n_3): 7.30.

### Item 5 (play; my rules)
- Count conserved in every variant (by construction: a reflection turns one chi into another). No creation.
- V1 (self included): a lone chi is turned into its opposite on every tick. V2 (others only): a pair with product -1 becomes two copies of
  a + b and stays on one pixel for all 60 ticks.
- From 240 at one pixel: chi with a non-perpendicular mirror at their pixel: V1/R-a 240, 238, 234, 228, 224 on ticks 1 to 5, 97 at tick 10, 18
  at 30, 5 at 60 (pixels 231); V2/R-a 195 of 240 still at tick 60 (clumps). Kinds at tick 60: 147 (V1), 81 (V2).
- Order: every cast with non-perpendicular chi gives different worlds for different list orders (5 of 5 for nine or more chi). One
  application: pair: V1 two outcomes (the two hands), V2 one; closed triple: V1 three outcomes (an order and its reverse agree: not a hand),
  V2 six; a chain of three: four; the nine as chi and mirrors: 140 outcomes in 300 orders (the products are conjugate; the cast is not carried).

### Item 7
- (a) as predicted: 3 I - J: sums of norm 2, 2, 0, -4, -10, -18; signatures (1,0), (2,0), (2,0)+null, (3,1), (4,1), (5,1). I - J: 0, -2, -6, -12, -20, -30.
- (b) E8: 6720 pairs, 2240 triples (each pair in exactly one), no four. Stack: sum m delta for every m; no four. E12: (a_i, n_i) with a_i
  perpendicular: Gram 3 I - J, sum of norm 8 - 12 = -4 (53,136 sign and four choices checked). 122,850 fours of lines (1,965,600 of roots);
  113,400 lie in one frame of eight and 9,450 in three. Kinds: 181 multisets; most common (L, Q, d^c, u^c) 5760; four of one kind: Q 60, d^c 450, L 30.
- (c) four pairwise -1 exist at E10: (a,0), (b,0), (c,n_1), (c,3 n_2), all real roots; a set of eight was reached greedily. With E8 parts
  perpendicular: k chi need k null vectors of Gram I - J: E_(8+k): E10 two (sum a root), E11 three (sum null), E12 four (sum -4), E13 five (-10).
- (d) k = 2: x^2 + x + 1, order 3, one class. k = 3: (x - 1)^2 (x + 1), infinite order, no growth, two classes (a hand). k = 4:
  x^4 - 7x^3 - 15x^2 - 7x + 1, factor 8.7946210475, the growing direction null; 24 orders, 24 steps, 6 classes (cyclic orders), none its own
  reverse; the reverse is the inverse and is carried to the original by relabelling the four. k = 5: factor 23.686, 24 classes.
- (e) C4 on the 240: 40 fixed, 10 orbits of two, 45 of four; no orbit of four is mutually perpendicular; the four generations of each of the
  128 matter roots have all six mutual products +1. So the body's four frames (four generations' day sums on the links) and four
  perpendicular chi on the links are different fours.
- (f) Two that meet: their sum is a root (E8's own; Lean-able). Three that all meet: sum null: zero in E8, m delta on the stack (the hinge's
  degenerate direction): rests on the Gram alone. Four that all meet: span of signature (3, 1), sum of norm -4: rests on the Gram alone; where
  they exist rests on the lattice: not in E8, not on the stack, already at E10. E12 is forced only with the further condition that the four
  pass each other in E8 and meet through four null links. 'A chi', 'light', 'a body' are the reading.

## Item 6
'The chi at a pixel are its mirrors': P1 holds as an identity (the tick is nine reflections, a meeting is s_b(a) = a - <a, b> b), with a
condition: the nine nodes are mirrors that are never themselves stepped; a chi that is both a mirror and stepped is an addition, and it brings a
choice (does a chi reflect itself: V1, V2) the structure does not make. P2 holds inside E8; between pixels at E12 two mirrors can also translate
(product -2) or boost (product 3). P3 holds for a forest; for a cycle it fails as stated: a closed triple is one reflection; the translation
needs the sum to be a null vector; and for four mutual meetings the classes are six, not a hand. P4 fails inside E8: no root makes the ten a
tree, none is E10's node (that needs a pixel part); a chi present acts like a node of mark |f| LEFT OUT. It gives: interaction; a changed
day (order 30 becomes 5 to 30), a stopped climb, a changed growth factor at E12; a hand for two. It cannot give creation, nor an outcome free of
the order. The one further thing: which things stand still as mirrors while others are stepped (the nodes do; a chi does not): a mirror
that stays while its image leaves is a creation; the structure has that only for the nine.

## Slips
- First run: mpmath polyroots failed on repeated roots; the growth factor now comes from the non-cyclotomic factors (sympy nroots).
- run7.py's line 'frames containing a perpendicular four' used physics.lattice's line numbering against mine: wrong; replaced by check7b.py.
- run7.py's addendum compared f = 0 with 'the hub and one more node left out' (an odd product against an even one): a wrong comparison; f = 0 is
  named by characteristic polynomial only (A4 + A2, A4 + 2A1, A3 + A2 + A1, 2A2 + 2A1 by their cyclotomic factors; not constructed).
- A stray sentence in out.txt under item 3 ('odd elements again ...') says only: W s_b s_c has determinant -1.

## Failed predictions
- Tree cases 'under 30': none at all. Classes '8 to 12': 12 (at the edge). Orders: 14 was guessed, 15 and 10 for f = 0 too; 20, 24 do not occur
  with one mirror. 'Perpendicular to at most 7': held.
- 'Nothing systematic' for the clock: held for the kinds; not predicted: the spread ALWAYS grows; |f| is the left-out node's mark.
- Two mirrors: 'conjugate in some cases': the invariants agree in about a sixth of the cases only.
- E12: 'depends on the pixel': held; 'weak relation with |f|': -0.60 at the origin, and |f| >= 5 means no growth: stronger than guessed.
- Play: 'fewer than 10 per cent meeting at tick 60': held for V1 (2 per cent), failed for V2 (81 per cent: clumps).
- Item 7: all predictions held; the eigenvalue guess 'between 2 and 8' failed (8.79). The coordinator's hint that four mutually meeting roots
  first exist at E12 fails (E10); his 135 is frames through a line.

## Limits
- Conjugacy is certified only where a conjugator is exhibited (the nine; rings of W; relabellings). 'Same class' elsewhere means same order,
  characteristic polynomial and rings on the roots.
- The classical theorems are quoted from memory (no network).
- Standard order only for items 2 to 4; W s_b only (s_b applied first); at E12 one position of the mirror in the word.
- The play's rules (V1, V2, R-a, R-b, the hop along link 1 + t mod 4) are mine; 60 ticks; five list orders.
- The greedy set of eight at E10 is a lower bound, not the maximum.
