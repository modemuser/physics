# run2176: the second unit as a second holon: two pixels of the raster, and E8' at E17 (9 Dec 2026)

A subagent's run to a brief. `predictions.md` (closed before `run.py`
was written), `run.py` (8 s; `PYTHONPATH=. .venv/bin/python sims/run2176/run.py > sims/run2176/out.txt`), `out.txt`
(281 lines), `results.json`, `err.txt` (empty), `draft_record.json` (a list of two drafts). Nothing outside
`sims/run2176/` touched; nothing filed; no git; nothing fetched. 17 checks, none failing in the final script (two
failed on the first pass: see FAILED and Slips).
Labels: the tick's frame (CRY-1885), standard order, five places (20 nucleon roots). Part B: observer's side (the
links of E17, no tick applied). Exact integers. Measured side: run 2174's loader, unchanged.

## Searched first
`registry.py find` and `seen.py`: 'two holons cluster' (0), 'second E8 nucleon' (0), 'E8 + E8 pairs' (0), 'between
two pixels' (CRY-1889 only), 'edge closure' (0), 'neighbouring pixel nucleon' (0). On file and used: CRY-1887 to
CRY-1889, CRY-1899, CRY-1900, CRY-1907 to CRY-1909, CRY-1916 to CRY-1918, CRY-1925, CRY-1926. Not on file: a nucleon
root 'at' a pixel, closures through the edge between pixels, clusters with members in E8'.

## Definitions (fixed in predictions.md)
Member = (pixel, nucleon root); inside a pixel all members perpendicular (a block: 259 of them; at most 2 protons and
2 neutrons; the 30 closed fours when full). Pixels of a cluster mutually adjacent, edge r_ij = x_j - x_i. Between
a in pixel i and b in pixel j:

    L: <a,b> = -1    E: <a,b> = +1    D: <a,b> = 2 (the same root in both pixels)
    CL: a + b = +-r_ij    CE: a - b = +-r_ij    C = CL + CE    U = E - CE    C - E = CL - U
    fewest pixels: m = max(ceil(Z/2), ceil(N/2))

## STRUCTURE, part A (every line asserted or printed by run.py)
**0. The nucleon roots by slot.** P_S, N_S with S two of the five places:

    <P_S,P_T> = <N_S,N_T> = 1 (S, T share one place), 0 (disjoint);   <P_S,N_T> = +1 (S = T), 0 (share one), -1 (disjoint)
    link: P_S + N_T = h_m (m the fifth place);  exchange: P_S - P_T = +-(h_i - h_j) (a mover),  P_S - N_S = +-c (the changer)

So **only 32 of the 240 edges can close a three with nucleon roots: the 10 places (+-), the 20 movers, +-changer.**
No gluon and none of the other 202 roots joins anything. In the tick's labels a place is e^c (Q = 1, Y = 1), a mover
is a neutral singlet (nu^c / singlet, Q = 0).

**1. Beside a closed four** F about h (sum 2h): for every nucleon root b

    sum_{a in F} <b,a> = 2 <b,h>  in {0, 2}

so a root linked to a member always has an exchange pair with another member. The fifth root is (L,E,D) = (1,3,0)
4 roots, (1,1,0) 8, (0,2,0) 4, (0,0,1) 4 (the four's own roots, next pixel). Hence for a four and ANY block beside
it, on any edge: **C - E = CL - U <= 0**, and 0 only with no link closed (best case: the four's own roots repeated).
One edge closes with a four at most 4 pairs: the changer, the four's own place h, and the two movers between its
places that are not its slots; the partners are each time the kind-flipped four, whose 4 links and 12 exchange pairs
with the four lie exactly on these four edges. Every other mover or place: 2 pairs.

Table (four {P12 P34 N13 N24} about h5 in pixel 0, X in pixel x + r; all X, all 240 edges):

| outside (dZ,dN) | nuclide | sets X | most closures C | best C - E | best C - U (exchange on the edge forgiven), edge |
|---|---|---|---|---|---|
| (0,1), (1,0) | He-5, Li-5 | 10 | 1 | 0 | 1: {N15}, mover h3-h5 |
| (0,2), (2,0) | He-6, Be-6 | 15 | 2 | 0 | 1: {N13 N25}, mover h4-h5 (one root twice) |
| (1,1) | Li-6 | 60 | 2 | 0 | 2: {P15 N45}, mover h2-h5: L 2, E 2, CE 2, D 0 |
| (1,2), (2,1) | Li-7, Be-7 | 60 | 3 | 0 | 2: {P15 N13 N45}, mover h2-h5 (one root twice) |
| (2,2) | Be-8 | 30 | 4 | 0 | 2: {P12 P35 N13 N25}, mover h4-h5 (two roots twice) |
| (0,3), (0,4), (1,3), (3,1), (3,0), (4,0) | He-7, He-8, Li-8, B-8, B-7, C-8 | none | | | need a third pixel |

Best C - E = 0 is always the trivial case (roots of the four repeated, nothing closed). The best C - U is always on
a MOVER h_i - h_5 between a place of the four and the four's own place; for Li-6 the two closures have the same sign,
a - b = r: P12 (pixel x) and P15 (pixel x + r) end at the same pixel, and so do N24 and N45.
**Which edge joins: a mover, not a place.** A place as edge closes links (CL) but every such link comes with an
exchange pair that a place cannot close.

**2. Pixels needed.** Two pixels hold at most (4,4). Be-8, C-12, O-16 fill 2, 3, 4 pixels exactly; He-7, He-8, Li-8,
B-8, B-7, C-8 need three. Triangles of pixels: 13,440 ordered pairs of edges at a pixel, 169 distinct triples of edge
classes: (place, place, mover) 60, (mover, mover, mover) 60, (place, other, other) 15, (mover, other, other) 30,
(changer, other, other) 3, none 1. The changer is never in a triangle with a place or a mover. Tetrahedra: 362,880
and 1297.

**3. Two, three, four fours.**

    Be-8 (1 pair of pixels):   most closures 4 (4 a pair),    best C - E 0,  best C - U 2
    C-12 (3 pairs):            most closures 8 (8/3 a pair),  best C - E 0,  best C - U 2 (2/3 a pair)
    O-16 (6 pairs):            most closures 13 (13/6 a pair), best C - E 0, best C - U 0

A four against the 30 fours (L, E, D, most closures on one edge): (0,0,4,0) 1; (0,4,2,2) 2; (2,2,2,2) 4; (2,4,1,1) 8;
(2,10,0,2) 2; (3,7,0,1) 8; (4,8,0,2) 4; (4,12,0,4) 1 (its flip). The triangle closes LESS per pair than two pixels
(its three edges cannot all be one of the four edges of a four and its flip: the changer is in no such triangle). Of
the ten yes/no features the triangle of fours meets 11 combinations Be-8 does not, all of them weaker (none has 'every
exchange pair on the edge'; e.g. 'a link closure and an exchange closure, every pixel pair closed'), and misses 7 that
Be-8 meets. The tetrahedron adds 5 (e.g. 'every member in a closure with an exchange closure'). Nothing here that
C-12 has and Be-8 lacks is a closure that holds.

## GUIDE, part C: the score (nothing fitted; measured table of run 2174: 27 nuclides A <= 8, 13 bound; C-12, O-16 bound)
'four' = one pixel holds a closed four where Z, N >= 2; 'general' = any blocks. Bound iff SOME cluster meets it.

| criterion | A <= 8 (27) | with C-12, O-16 (29) | A = 5 | Be-8 | Li-6, Li-7, Li-8 | misses |
|---|---|---|---|---|---|---|
| R12 baseline (run 2174, one E8) | 20 | 20 | unbound | unbound | none | He-6 Li-6 Li-7 Be-7 He-8 Li-8 B-8 C-12 O-16 |
| K1 four: E = 0 and a closure (the brief's) | 17 | 17 | unbound | unbound | none | the baseline's nine + H-4 Li-4 H-6 bound |
| K1 general | 16 | 16 | BOUND | unbound | Li-6, Li-8 | H-4 Li-4 He-5 Li-5 H-6 He-7 B-7 bound; He-6 Li-7 Be-7 He-8 C-12 O-16 not |
| K2 = K4: every exchange pair on the edge, a closure (both families) | 13 | 13 | BOUND | BOUND | all | all 14 unbound called bound; C-12, O-16 not |
| K3 four: CL > U | 17 | 17 | unbound | unbound | none | as K1 four |
| K3 general | 16 | 16 | BOUND | unbound | Li-6, Li-8 | as K1 general |
| K5, K8, K9 (both families) | 20 | 20 | unbound | unbound | none | exactly the baseline's nine |
| K6: L > U (both families) | 15 | 17 | BOUND | BOUND | all | H-4 Li-4 H-5 He-5 Li-5 H-6 Be-6 H-7 He-7 B-7 Be-8 C-8 called bound |
| K7: K2 and no root twice (both families) | 17 | 17 | BOUND | unbound | Li-6 only | H-4 Li-4 He-5 Li-5 bound; He-6 Li-7 Be-7 He-8 Li-8 B-8 C-12 O-16 not |
| B: four on the links + the rest in E8', sum at rest in a stage (best marked pair) | 21 | 21 | BOUND | BOUND | Li-6, Li-7 | He-5 Li-5 Be-8 bound; He-8 Li-8 B-8 C-12 O-16 no cluster |
| all bound / all unbound | 13 / 14 | 15 / 14 | | | | |

**Plainly: no. Lithium does not come out with A = 5 and Be-8 unbound under any criterion of the list.** No criterion
beats the baseline's 20 of 27 except B's 21, which gets there by calling A = 5 and Be-8 bound. Whenever lithium-6 is
bound, A = 5 is bound too (K1 general, K2, K3 general, K6, K7, B). Be-8 unbound with Li-6 bound happens only by
forbidding a root twice (K7), and then Li-7 and Be-7 go as well. The brief's own criterion (a closed three through the
edge and no exchange pair with the four) is met by nothing beside a four: that is the identity sum <b,a> = 2<b,h>.
Post hoc search (a guide, 10 yes/no features, rules 'a cluster with exactly these features exists'; an exact vector is
the most permissive such rule): four-first, Li-6 has one vector no unbound nuclide has ('no root twice, an exchange
closure, L > U >= 1'), Li-7, Be-7, He-6 none; general, Li-6, Li-7, Be-7 none. So no rule on these features separates
either. Symmetry under the exchange of kinds caps any criterion here at 25 of 27 (He-6 / Be-6, He-8 / C-8).

## STRUCTURE, part B (E17; M_17 on nine links, <a,b> = a.b - AB; phi of run 2168: origin -> link 9, the five places ->
links 1..5, the added three -> 6..8; E8' = r(E8''), r the mirror in d_0 = (-2 at the marked pair, 1 elsewhere))
- Under phi a proton root is +(n_i + n_j + n_k - N/3) on the three places of the five outside its slot; a neutron
  root is -(n_9 + the two links of its slot - N/3).
- Products of a triangle with a root b of E8' at level A:  <triangle, b> = (sum of b on its three links) - A/3:
  an integer only at levels 0 and +-3. Level 0: -1, 0, 1; |A| = 1: thirds from -5/3 to 5/3; |A| = 2: to +-8/3;
  |A| = 3: integers -4..4; |A| = 4: thirds to +-13/3. Product -1 (a sum of norm 2): 1848 pairs with a root of the
  common A6 + A1 (the sum is then a root of E8'': the first holon's own bracket) and 1008 pairs with a root of level
  +-3 (the sum is a vector in thirds, in neither E8, not in M_17). **No triangle plus a root of E8' is a root of E8'
  or a vector of M_17.** The two holons do not bracket into each other.
- 'The same nucleon root in the second holon', mu = r(phi(a)), depends on the marked pair (five classes against the
  five places, the added three and the origin): levels +-1, +-2, +-4. Alone in the 126 stages: level +-1 at rest in
  15 with m^2 = 4/3 (one link's mass); level +-2 at rest in 1 (4/3), time-like in 118; level +-4 at rest in 15 with
  m^2 = 12 (three link masses), time-like in all 126. Kinds differ: e.g. marked pair 'one added and the origin':
  all neutrons level -1, all protons level -2.
- **A closed four of the second holon**, r(2(n_k - n_9)): where the marked pair holds exactly one of k and the origin
  it is a doubled root of level +-3, time-like in ALL 126 stages, at rest in 15 with m^2 = 64/3 = 16 x (4/3): four
  link masses (12, 6, 24, 0, 30 of the 30 fours for the five classes); otherwise it is the doubled edge again.
- All members of a closed four at rest in one stage: 0 (run 2168), so 0 for every cluster holding one. The SUM of a
  four on the links and a block X in the second holon:

      rests in some stage (clusters of all):  marked pair both of the five | five+added | five+origin | both added | added+origin
      He-5 (0,1)   282/300 | 228 | 300 | 120 | 300          Li-5 (1,0)   270/300 | 180 | 300 |   0 | 300
      He-6 (0,2)   252/450 | 162 | 306 |  90 |  90          Be-6 (2,0)     0/450 | 162 |  90 |  90 |  90
      Li-6 (1,1)  1044/1800 | 648 | 1080 |  0 | 1800        Li-7 (1,2)  1620/1800 | 1080 | 1800 | 0 | 1800
      Be-7 (2,1)  1548/1800 | 1080 | 1656 | 720 | 1080      Be-8 (2,2)   360/900 | 180 | 720 |   0 | 900
      m^2 at rest: 4/3, 12 (A = 5); 4/3, 16/3, 12, 64/3 (A = 6); 4/3, 12, 100/3 (A = 7); 64/3 only (A = 8)

  So yes, adding members from the second holon creates stages where the whole cluster rests (the four alone: none),
  already for ONE more member and for a second four: there is no gap at A = 5 and none at Be-8. With all members in
  the first holon instead, the sum rests for A = 5 and 7 (every cluster), for He-6 (all), Be-6 (90), and for NO
  cluster of Li-6 or Be-8 (even numbers of each kind added: the sum stays an edge-like vector).
  A four plus ONE root of E8' of level 1, 3, 4: at rest somewhere for every one (2520, 840, 420 clusters).

## READING (kept apart)
A second pixel adds two things to run 2174's count: the same root may sit in both pixels, and the edge marks some
pairs as closed threes. Neither changes the sign of the pair count beside a helium-4, because that sign is the
identity sum <b,a> = 2<b,h> >= 0, which does not know about pixels. What the edge can do is take exchange pairs off
the count; then one more nucleon is held as well as two, and A = 5 is bound with lithium. So in this probe the
second unit as a neighbouring pixel is not what tells lithium from A = 5. The same at E17: the second holon gives
the cluster a rest frame at once, for A = 5 as for A = 6.
Shapes (the agent's): (1) the edge that joins is a neutral mover from the four's own place to one of its four
places, and for Li-6 the joined members end at one common pixel: the picture is two pixels a mover apart whose
members point at shared pixels, not a nucleon handed across a charged place. (2) A four and its flip are completely
joined by four edges (changer, own place, two movers), but those four edges never form a triangle: three fours
cannot all be each other's flips, which is CRY-1900's 'three fours carry nothing their pairs do not' with a
geometric reason. (3) In the second holon a closed four is a body of four link masses at rest, and a nucleon of one
(or three): the mirror turns the first holon's doubled edge (never time-like) into something with a mass. Not
compared with any measured mass.

## Predictions: held and FAILED
Held: P1 (products by slot; 32 edges; no gluon). P2 (the identity; the fifth root's four types; K1 and K9 four-first
empty above A = 4). P4 (He-5 passes K2 by a mover; Li-6 = {P15 N45} on h2 - h5 with CE = 2; Be-8 passes K2 only with
roots twice; K7: Be-8 and Li-7 unbound, Li-6 and A = 5 bound; no criterion separates). P5 (pixels needed; the triangle
gives C-12 nothing that holds). P6. P7 (no rule; Li-6 has one exact vector four-first, none general). P8. P9 (0 for
members; sums rest already with one extra; no gap). P10 in its main statement.
**FAILED**: (1) P3: 'one edge closes 4 pairs with a four only for the changer and its own place': also for the two
movers between its places that are not its slots. (2) P10's 'best score at most 22' held, but not as meant: I did
not expect K1 general (the brief's criterion without a four in pixel 0) to be met at A = 5 ({P12 P34 N13 | N13 N25}:
one closed link, no exchange pair), nor that criteria would fall BELOW the baseline by binding H-4, Li-4, H-6.
(3) P9's guess 'the count of stages does not follow bound / unbound' held; not predicted: the first-holon-only sum
rests for odd A and never for Li-6, Be-8; a mirrored four has mass four.
Not predicted: O-16's best C - U is 0, below C-12's 2.

## Slips
- First pass, check A1 (P3 above) failed and was restated to what was found.
- First pass, the check of phi had the kinds the wrong way round (by hand I took protons as the triangles through
  the origin; it is the neutrons). Part A does not depend on it (symmetric in the kinds); restated.
- `signed_types` in run.py is clumsy but its output was checked by hand for the one line it prints.

## Limits
- Standard order, five places, the tick's labels. Blocks inside a pixel are run 2174's R12 (all products 0): the
  linked deuteron and triton are not blocks. Fewest pixels only; pixels mutually adjacent only (no chains).
- Criteria are 'some cluster exists'; the list of nine and the ten features were fixed before counting; the witness
  search is post hoc and a guide. Scores are classes (bound / unbound), not level counts.
- Three-pixel clusters: pixel 0 taken as the S_5 representative of its composition, compositions sorted (valid: the
  features are symmetric in the pixels); O-16 with pixel 0 fixed and all 30^3 fours.
- B: one phi (origin -> link 9), five classes of marked pair, mu = r(phi) as 'the same root in the second holon' is
  a choice; C-12 and O-16 would need E25, E33 and were not done in B; 'at rest' is run 2168's projection reading.
- No hostile read. Nothing in Lean.

## New relative to which record
- CRY-1926 (run 2174): its 'a four holds nothing beside it' was a count on one E8. New: the identity behind it,
  sum <b,a> = 2<b,h>; that a second pixel with any edge leaves C - E <= 0; that forgiving exchange pairs on the edge
  binds A = 5 with lithium; the scored table for nine criteria in two families (none above 20 of 27 without binding
  A = 5); which 32 edges can join at all and that the best is a mover.
- CRY-1900: pairs of fours now with edges (a four and its flip joined completely by four edges; triangle 8/3,
  tetrahedron 13/6 closures a pair). CRY-1887, CRY-1888: triangles of pixels by edge kind (169 classes).
- CRY-1909 (run 2168): it had 'a closed four rests in none'. New: products triangle x E8' by level; no bracket
  between the holons; the nucleon roots and the closed four mirrored into E8' (masses 1, 3 and 4 link masses);
  sums of a four with members of E8' rest for every A = 5..8, in five classes of marked pair.

Next computation: drop 'all products 0 inside a pixel' for the OUTSIDE pixel only (a linked deuteron or triton as the
second unit, the measured break-up channels alpha + d, alpha + t) and ask whether C - E beside a four is then
positive for d and t and not for n, p and a second four: the identity gives sum <b,a> >= 0 per root, so the answer
is again a per-root count and can be done by hand first.
