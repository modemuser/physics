# Run 1817: the tick on the roots for every order of the nine mirrors (256 ticks)

Date: 3 Dec 2026. Folder: sims/run1817/ (run.py, results.json, lab_notes.md). Exact integers and rationals.

## Searched first
`registry.py find` / `seen.py` with the three requested word sets returned 0 hits (the search wants single
words); single words: "coil" (CRY-004, CRY-020, CRY-034, BOT-404), "coxeter" (112 records, BOT-275: A8 Coxeter
element, 26 orbits of 9 + 2 of 3), "DayOutFromHub" (CRY-244 all 256 days, CRY-246, CRY-256 the 256 days are
corners of a box, CRY-258 any two orders agreeing at every join give the same turn, in Lean, CRY-956 seven seats).
So the 256 days (translation part b) are known (CRY-244/256/258); what is new here is W on the 240 roots,
orbits, classes, and parity, for all 256. Batch 7 (CRY-961 region) did only two orders.

## Numbering
lib_hinge / tower.e8 node index j = node j+1 (Bourbaki, tower order), closing node = index 8 hung on index 7.
The Lean file DayOutFromHub uses 0-based Fin 9 with the same indices (joins list: (2,0),(3,2),(3,1),(3,4),
(4,5),(5,6),(6,7),(7,8)); its c = s9 s8 s7 s6 s1 s5 s3 s2 s4 is 1-based names, s_k = index k-1, s4 (hub, index 3)
applied first: order [3,1,2,4,0,5,6,7,8]. So the map is index = Lean name minus 1; no relabelling.
Edges (0-based): E = (0,2),(2,3),(3,1),(3,4),(4,5),(5,6),(6,7),(7,8). Orientation bit = 1 when the first of the
pair is applied first.

## Predictions (before computing)
1. 256 distinct maps; random linear extensions of one orientation give the same map. (by theory: reflections at
   non-adjacent nodes commute)
2. All 256 ticks are conjugate (in the affine Weyl group, tree => all Coxeter elements conjugate), so W is
   conjugate in W(E8) to one fixed element: invariant: histogram of f (13 values, 5,6,15,20,30,30,28,30,30,20,15,6,5),
   histogram of return times, cycle type, |odd f| = 112, <b,b> = 30.
3. Return time is NOT 30 for every root (batch 7 saw 5, 10, 15). Values in {1?,2,3,5,6,10,15,30}; the
   "projected return" of batch 7 is exactly p = least p>0 with W^p alpha = alpha (the E8 projection), the frames gained
   at that return are f p/30; a root whose projection returns after p has f divisible by 30/p. So "return after
   10" is not a different thing from "order 30": W has order 30 but not every root has full period.
4. Which root returns after 10 depends on the order: e_L[1] has p = 10 in only some of the 256 (guess: about
   a third); the class labels are not conjugation-invariant.
5. Conserved linear charges: the fixed space of W is spanned by b (dim 1?); b varies with the order (256 different
   b, CRY-256), photon share not constant.
6. Orbits of a matter root visit Higgs-shaped roots in most but not all orders.
7. 112 odd roots in all 256, but the odd set is the 112 non-matter roots in only some orders.

## Results (run.py, 33 s; all exact integers/rationals; status "computed exactly" unless marked)
Edges and orientations: bit = 1 when the first of the pair is applied first, edges in the order above.
256 distinct tick maps; 3 random linear extensions of every orientation give the same 9x9 matrix (asserted for
all 256, not only a sample). Named orders: batch 7 reverse [8..0] = bits 00100000 (index 32); bipartite
[8,0,3,5,7,1,2,4,6] = 10110100 (index 180); the Lean c (out from the hub) = 00111111 (index 63); its b equals
Lean's betaC = (-3,-6,-8,-15,-10,-6,-3,-1) exactly (sign convention of stack.py = Lean's). Night-7 numbers reproduced
(reverse: e_L[1] f=3 p=10; e^c f=-2 p=15; nu f=6 p=5).

Invariant over all 256 (conjugacy invariants of W):
* <b,b> = 30; W^30 = 1; W fixes b; fixed space of W is one-dimensional (so b spans every conserved linear charge).
* f histogram on -6..6: (5,6,15,20,30,30,28,30,30,20,15,6,5), identical in all 256.
* Return times p (least p>0, W^p alpha = alpha), counts over the 240 roots: p=2:2, 3:6, 5:30, 6:12, 10:40, 15:90, 30:60.
  Cycle type of W on roots: 1x2, 2x3, 6x5, 2x6, 4x10, 6x15, 2x30 (23 orbits; NOT 8 orbits of 30).
* Frames gained at return = f p/30 (always an integer).
* 112 roots have odd f; 128 even.
* Colour share of b = 8, room share = 10, photon + Z share = 12 (the photon share alone is 12 or 3/4; Z 0 or 45/4).
Varies: b (256 different), b.Q in {+-1,+-4} (64 each), Y = +-5/2, T3 = +-3/2, B-L in {0 (128),+-4}, colour
charges (2,2),(2,-4),(-2,4),(-2,-2); b is proportional to none of Q, Y, T3, B-L, Z in any order; none of Q, Y, T3, B-L,
colour charges is constant along orbits in any order.

What batch 7's "return after ten" is: exactly p(alpha), the E8 part returns while the frame has moved by f p/30; it
is the same thing as order 30 for W (W^30 = 1) but W is not a Coxeter element of E8, its cycles are 2,3,5,6,10,15,30.
e_L[1]: p = 10 in 128 of 256 orders, p = 5 in the other 128; f in {-6 (16), -3 (64), 0 (96), 3 (64), 6 (16)}
(always a multiple of 3); (f,p) pairs: (+-6,5), (0,5), (+-3,10). p and f of e_L[1] are decided by the four joins
(hub-2, hub-5, 5-6, 6-7), i.e. edges 2,3,4,5 of the list, and by no smaller set. nu_L[1] has the same
distribution; e^c[1] p in {6 (64), 15 (128), 30 (64)}, f in +-{1,2,4,5}. The three colours of a quark never all share (f,p) in any of the 256 orders.
Copies: f(m[c]) - f(m[1]) = <carrier(1,c), b> does not depend on the member, in all 256. (d2,d3,d4) is one of 8
triples: +(1,2,3),(1,3,2),(3,1,2),(3,2,1) or the negatives, 32 orders each. So the four copies always read four
consecutive integers; the project's reading (1,0,-1,-2), d = (-1,-2,-3), is one of the 8 (32 orders).
Orbit of e_L[1] when p = 10 (128 orders): visits all four copies, quarks and leptons, a Higgs-shaped root, a
room carrier, always an antiparticle; a nu or nu^c member in 96 of the 128. When p = 5 (128 orders): copies {1,c} only, no
room carrier; a Higgs-shaped root in 48 of 128.
Matter orbits generally: orbit of a matter root visits a Higgs-shaped root: 104 to 112 of the 128, depending on the
order, never all 128; all four copies: exactly 116 of 128 in every order; leptons and quarks both: 92 to 108.
Orbit contents by kind: only 2 distinct multisets over the 256 (128 orders each); orbit lengths with matter counts
(length, matter): (2,0), (3,2), (5,2), (5,4), (6,4), (10,4), (10,8), (15,6), (15,8), (30,16): the long orbits
(30) hold 16 matter of 30 in every order; the form is not decided by any single join.
Parity: f odd for 112 roots in all 256; the odd set is never the 112 non-matter roots: it holds 64 matter + 48
non-matter roots in all 256. f mod 2 = <alpha, beta> mod 2 for a root beta (unique up to sign) in all 256: the
odd roots are the 112 roots at inner product +-1 with beta, the even 128 are E7xA1 roots of beta; beta is
always a Higgs-shaped root (class Higgs_10_6), 8 distinct pairs +-beta over the 256 orders (b mod 2 takes 8 values).

## Predictions: how they fared
1 held. 2 held (also cycle type, bb, fixed dim). 3 half: the "return after ten" reading was right, the values
are {2,3,5,6,10,15,30} (I did not list 2 and 3 as likely); 8 orbits of 30 is wrong (23 orbits). 4 failed in
number: half, not a third, and only {5,10} for e_L[1]. 5 held (photon share not constant, but colour 8, room 10
and photon+Z 12 are, which I did not predict). 6 failed: never "every", min 104 of 128. 7 failed: odd is never
the non-matter set; instead f mod 2 is a Higgs-shaped root's parity.

## Limits / slips
Higgs-shaped = lh.classify_root "Higgs_10_6" (24 roots, colourless, |2T3|=1, |Y|=1/2: includes charged ones);
labels (matter, copies, Q...) are the project's conventions (CRY-213, run 1802), put in. f and p are pure
E8-diagram facts. Classes are not invariant under the conjugation relating the 256 ticks, which is why the class
statements vary. Not tested: why the orbit-content form is 2-valued; the length of the 4-edge dependence beyond
the exhaustive search (it was exhaustive over edge subsets, exact). Sign: f follows stack.py/Lean betaC.
Not recorded (no registry touch, per instruction).
