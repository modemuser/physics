# run2176: predictions, closed before run.py was written (9 Dec 2026)

Question (brief): run 2174 on ONE E8 gets everything up to helium-4 and
everything unbound right and misses every bound nucleus above helium-4. Probe the second unit as a second holon:
(A) a second PIXEL of the raster (run 2161), joined to the first by an edge r (a root); (B) the second HOLON at E17
(run 2168). Labels: the tick's frame, standard order, five places. Exact integers.

Searched first (`registry.py find`, `seen.py`): 'two holons cluster' (0), 'second E8 nucleon' (0), 'E8 + E8 pairs'
(0), 'between two pixels' (CRY-1889 only: a charge is a difference of two pixels), 'edge closure' (0), 'neighbouring
pixel nucleon' (0). On file and built on: CRY-1887 to CRY-1889 (nine pixels, bracket as connection), CRY-1899,
CRY-1900 (saturation; pairs of fours), CRY-1907 to CRY-1909 (E17, 126 stages), CRY-1916 to CRY-1918, CRY-1925,
CRY-1926 (rules scored; a four holds nothing beside it). Nothing on a nucleon root 'at' a pixel, on closures through
the edge between two pixels, or on clusters with members in E8'.

## Definitions, fixed here
A member is (pixel, nucleon root). Inside a pixel all members are mutually perpendicular (run 2174's R12: a block,
at most two protons and two neutrons, a closed four when full). Pixels of a cluster are mutually adjacent; the edge
between pixels i, j is the root r_ij = x_j - x_i (r_ij + r_jk = r_ik). Between members a (pixel i), b (pixel j):
  L links <a,b> = -1;  E exchange pairs <a,b> = +1;  D the same root in both pixels <a,b> = 2;
  CL link closures a + b = +-r_ij;  CE exchange closures a - b = +-r_ij;  C = CL + CE;  U = E - CE (exchange pairs
  not on the edge).  'Closures less exchange pairs' = C - E = CL - U.
A nuclide uses the FEWEST pixels, m = max(ceil(Z/2), ceil(N/2)). Two families: 'four-first' (one pixel holds a
closed four whenever Z, N >= 2) and 'general' (any blocks). A <= 4 on one pixel: bound iff a block exists (R12).
Criteria (bound iff SOME cluster of the nuclide meets it), all parameter-free:
  K1 E = 0 and C >= 1 (the brief's: a closed three through the edge and no exchange pair between the pixels)
  K2 U = 0 and C >= 1 (every exchange pair between pixels lies on the edge)
  K3 CL > U            K4 U = 0 and every pair of pixels has a closure
  K5 U = 0 and every member lies in a closure        K6 L > U
  K7 = K2 and D = 0    K8 = K5 and D = 0             K9 = K1 and D = 0
Ten yes/no features of a cluster (E=0, U=0, D=0, CL>=1, CE>=1, every pixel pair closed, every member closed, L>U,
CL>U, all links closed) are also searched for ANY 'there is a cluster with these features' rule that separates bound
from unbound: that search is post hoc and is a GUIDE only.
B: phi carries the first holon to the links (origin -> link 9, five places -> links 1..5, added three -> 6..8); the
second holon's roots are E8' = r(E8''), r the mirror in d_0 (marked pair of links (i,j): five classes against
five / added / origin, all done); 'the same nucleon root in the second holon' is mu_b = r(phi(b)). A cluster = a
closed four phi(F) plus a block X in the second holon (mu). 'Rests' = the SUM is at rest in a four-link stage.

## Predictions (by hand, before any count)
P1 (by hand, sure). With slots S (two of five places): <P_S,P_T> = <N_S,N_T> = 1 if they share one place, 0 if
   disjoint; <P_S,N_T> = +1 same slot, 0 sharing one, -1 disjoint. A link sums to a place; an exchange pair differs
   by a mover (same kind) or by the changer (same slot). So only 32 of the 240 edges close anything: +-5 places,
   20 movers, +-changer. No gluon, no other root ever joins.
P2 (by hand, sure). For a closed four F about h and any nucleon root b: sum_{a in F} <b,a> = 2<b,h> in {0, 2}. So a
   member linked to the four always has an exchange pair with it: beside a four the fifth root is (L,E,D) = (1,3,0)
   four roots, (1,1,0) eight, (0,2,0) four, (0,0,1) four (the four itself in the next pixel). K1 and K9, four-first,
   are met by NO nuclide with A >= 5: they score as R12 (20 of 27).
P3. One edge closes at most 2 pairs with a four if it is a mover or another place, 4 if it is the changer or the
   four's own place (the partner is then the kind-flipped four). So Be-8 as F and its flip across its own place:
   CL = 4, E = 12.
P4. K2, four-first: He-5 passes (one neutron, a mover as edge), Li-6 passes (P15 + N45 beside P12 P34 N13 N24, edge
   the mover h2 - h5, CE = 2), Be-8 passes only with two roots shared (D = 2). K7: Be-8 unbound, Li-6 bound, A = 5
   bound, Li-7 unbound (guess). So NO criterion of the list gives lithium bound and A = 5 unbound, four-first.
   General family: not known; guess the same (a pair count plus one edge cannot tell one more from two more).
P5. Two pixels hold at most (4,4): He-7, He-8, Li-8, B-8, B-7, C-8 need THREE pixels; Be-8, C-12, O-16 fill 2, 3, 4
   pixels exactly. Guess: the triangle of pixels gives C-12 no feature Be-8 lacks (closures are pairwise; the
   4-closure partner of a four is unique, so the three edges cannot all be at their best).
P6. The structure is symmetric under the exchange of kinds, so He-6 / Be-6 and He-8 / C-8 (one bound, its mirror
   not) cannot both be right: no criterion here can exceed 25 of 27.
P7. Feature search: guess no rule separates Li-6 and Li-7 from A = 5 and Be-8.
P8 (B, by hand). <triangle, b> = sum of b on its three links - A/3: an integer only at levels 0, +-3. phi(a) + b is
   never in M_17 and never a root of E8'; it is a root of E8'' only when b is at level 0 (the common A6 + A1).
P9 (B). Every member of a closed four at rest together: 0 stages (run 2168), so 0 for every cluster holding a four
   (sure). The SUM: not known. Guess: sums with one extra already rest in some stage (so no A = 5 gap), and the
   count of stages does not follow bound / unbound.
P10 (C). Lithium does not come out with A = 5 and Be-8 unbound under any listed criterion; best score at most 22.
