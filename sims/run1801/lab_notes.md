# Run 1801: is the project's E8 the integral octonions, with the four copies as its quaternions?

Exploration (the working rules "Exploring"): a lead, not a result. Folder checked free with `ls`, created. Exact arithmetic (integers /
Fractions, numpy int tables). Nothing outside this folder; no git, registry, network.

## Searched first (registry.py find / seen.py)
- "integral octonions": **CRY-202** (the roof as a pair of quaternions, 28 Nov): the 240 x 240 products close under the octonion
  product (Cayley-Dickson over the two fours) exactly for the odd glues; 48 quaternion products on a four (24 identities x two
  hands); computed only (Lean index-4 and the 48 listed); rediscovers old BOT-399 (run 1343); the Coxeter/Kirmse story from memory.
  Lean: Physics/Counts/PairOfFours.lean. So "the 240 are closed under an octonion product" IS on record, in the roof's
  two-fours coordinates (D4 + D4' halves), as a pair of fours. NOT on record: the product tied to the four COPIES tau_1..tau_4
  (the copies' span is a different D4 from the roof's fours), the identity as a particle, the family cycle, the coset split, the
  count of products, the link of E16.
- "Cayley integers", "Hurwitz units D4", "octonion E8 roots product": 0 hits at half the words. (Hurwitz D4: old map BOT-398,
  CRY-060, Mixed/Bridge/FourIsAChi, found via run 1788 notes.)
- Records read: CRY-851/852/853/867 (tau, the row of seven, the tetrahedron, the quaternions of the copies, spine/row-of-seven.md),
  CRY-898/899/908 (E16 links; via notes/batch4/E16SubStages.md: 240 Fano families x 16 signed tables = 3840, none forced by 1 - J_8).

## Method
E8 = tower/e8.py (Bourbaki node order, 240 roots in simple-root coordinates, <x,y> = x^T C y, roots norm 2). tau_j from run 1787
(`base.RPLUS`, as run 1787 twelve.py). Normalised roots s/sqrt2 (norm 1); an octonion order = 240 unit vectors closed under a
normed product with identity one of them (a finite closed set of units must contain 1: x^m = 1). So 1 is a root; u (norm 1,
not a root) cannot be the identity of any order that contains the roots: the spine's u = 1 and the order's 1 differ.
Search: fix identity r0; ordered frames (r0, e1, e2, e12, l, e1 l, e2 l, e12 l) of mutually orthogonal roots, Cayley-Dickson table
(H = <1,e1,e2,e12> with e1e2 = e12, O = H + H l, (a+bl)(c+dl) = (ac - conj(d) b) + (da + b conj(c)) l), full 240 x 240 closure.
Every closing structure arises this way (its imaginary roots are the roots orthogonal to 1). Move to other identities by W(E8).

## Predictions (written BEFORE computing)
- P1 (0.8) Closing structures exist. With identity fixed there are N(r0) = 240 of them (= |W(E8)| / (240 |G2(2)|) with
  |G2(2)| = 12096, W(E8) transitive on them), 57600 over all identities. (by hand from memory of Aut = G2(2))
- P2 (0.9) The identity cannot be u; it is a root. For tau-compatible structures (V = span tau_j a subalgebra) the identity is one of
  the 24 D4 roots; every such root occurs; the restricted product on V is the spine's Hamilton product twisted,
  x o y = x r0^{-1} y (up to the hand), for exactly the 48 = 24 x 2 quaternion products of CRY-202.
- P3 (0.6) The number of tau-compatible octonion products is a multiple of 24 (one per identity at least), the stabiliser W(D4-perp)
  of order 192 acts on them; they are not unique: more than one orbit is unlikely, I predict ONE orbit.
- P4 (0.5) The family cycle (3-cycle of tau_1..3 in W) is NOT left multiplication by a unit of the order (L_g has no fixed root,
  the cycle has many) and is not an automorphism of the product (it moves the identity); it may be a "twisted conjugation".
- P5 (0.8) Split 240 = 24 + 216; the 216 = 9 left cosets of 24 (24 x 9), one of them the D4-perp (24), the others the 192 mixed roots
  in 8 cosets. Relation of 8 x 27 / 128 + 112 to the copies: not expected (no relation).
- P6 (0.7) No natural exact isometry from the E8 octonion frame to the eight links: the links live in a Lorentzian M (1 - J_8)
  orthogonal to E8; only the trivial map f_j -> tau_4 - n_j onto the orthonormal E_{4..11}.
- P7 (0.6) Verdict: true in part: E8 is the integral octonions (Coxeter) on the project's roots, the copies' D4 is a Hurwitz
  sub-order, but the tau_j are not units of the order (they are half-sums of two orthogonal roots, not lattice vectors).

Scripts: run.py (search of all closing products, identity r0 fixed; ~1 min) -> run2.py (transport by W(E8), tau-compatible
products, stabiliser, identity labels, twist test) -> run3.py (family cycle, L_g, cosets, blocks) -> run4.py, run5.py, run6.py
(family cycle vs all 1152; frames; Hurwitz sub-orders). Each writes a pickle the next reads (deleted after; rerun in order).

## Results (all EXACT: integers/Fractions, exhaustive over finite sets, unless marked)
1. **Product exists.** Searching every frame (r0, e1, e2, e12, l, e1l, e2l, e12l) of mutually orthogonal roots (691,200 with e1
   fixed; e1 fixed loses nothing, every imaginary root is some e1) and closing 240x240: exactly **240** closing octonion
   products with identity r0, so **57,600** over the 240 identities (W(E8) moves them; = 696,729,600 / 12,096, the order of
   G2(2) by memory). Every one is non-associative, left-alternative (sampled), norm-multiplicative.
   Identity must be a root (finite closed set of units contains 1). So u (the spine's 1, norm 1, not a root) is not an identity.
2. **tau-compatible** (span V of tau_1..tau_4 a sub-order): identity in V, one of the 24 D4 roots; **1152 = 24 x 48** products; the
   restricted product is the spine's Hamilton product twisted, x o y = x s0^{-1} y (s0 the identity root, exact on 24 x 24),
   for 576 (x r^-1 y with the spine's even-minus orientation) and the mirror hand for the other 576 (CRY-202's 48 products on a four).
   The pointwise stabiliser of tau_1..tau_4 in W(E8) is W(D4 perp), order 192 (reflections in the 24 roots orthogonal to V);
   it fixes each identity and acts on the 48 products of one identity in two orbits of 24 (one per hand), the stabiliser of one
   product has order 8: so given identity and hand the product is UNIQUE up to the symmetries fixing the tau_j (24 solutions, one
   orbit); the identity (24) and the hand (2) are not fixed: 48 classes, 24 for the spine's hand. Every structure has 63 Hurwitz
   sub-orders (D4 closed under the product) through its identity, V is one of them (63 x 240 = 315 D4 through a root x 48).
   (a) Identity: 12 neutral Higgs-shaped roots +-(tau_j+tau_k): colour singlet, weak2 = -+1 (T3 = -+1/2), hypercharge (reading A of
   run 1369) +-1/2, electric 0; or 12 roots tau_j - tau_k: colourless, T3 0, Y 0, Q 0. None is matter (matter = odd coefficient
   on node 6, 128 roots; both classes are in the other 112). The identity is a Higgs-shaped or neutral gauge-like root, not a particle of the sixteen.
   (c) 126 imaginary roots (orthogonal to the identity): 6 in V (+-i,+-j,+-k of the Hurwitz order), 24 in V-perp, 96 mixed. A
   Cayley-Dickson frame: (1, e1, e2, e12) in V (roots), (l, e1 l, e2 l, e12 l) in V-perp (roots); the 16 other D4 roots are the
   half-sums (+-1 +-e1 +-e2 +-e12)/2. The tau_j are not units: with identity r0 = tau_1+tau_2 (normalised): tau_1,2 = (-1 +- e)/sqrt2
   (45-degree rotators, tau^2 = -+e) and tau_3,4 = (e1 -+ e12)/sqrt2 (pure imaginary units, not roots, irrational in the root
   coordinates). tau_j are half-sums of two orthogonal roots over sqrt2 (not lattice vectors).
   (b) The family cycle F (the element of <reflections in tau_j - tau_k> = S4 that acts on V as x -> tau_4 x tau_4^{-1}, spine
   product): order 3, 72 fixed roots + 56 triples, fixes copy 4 and permutes the others. It is NOT: an automorphism of any of the 1152
   products; left multiplication, L_g^2, or conjugation by any unit g of any of the 1152 products (0 of 1152 x 240 each); conjugation by
   the vector tau_4 (maps only 112 of 240 roots to roots, 24 of them in V, and is not F even on V). Left multiplication by the
   Hurwitz unit g = tau_4 s0 (a root, order 6): L_g order 6, 40 orbits of 6, no fixed root; L_g^2 order 3, 80 orbits of 3, no fixed
   root; conj by g order 3, 78 triples + 6 fixed; none sends the 8 copies (16-sets) onto copies. L_tau4 leaves S entirely (sqrt2).
   (d) 240 = 24 (V) + 24 (V-perp) + 192 (mixed): the 128 matter roots lie ENTIRELY in the mixed 192; 192 = 128 matter + 64 other;
   the 112 non-matter = 24 + 24 + 64; each of the eight copies (16) is wholly in the mixed part. The group generated by left
   multiplication by V's units has orbits 24, 24, 192. The sets H x (x in S) have 24 elements but are NOT a partition (98 distinct;
   96 in the mixed part, each with 16 matter + 8 non-matter roots): "24 x 9 cosets" is not a coset decomposition. 8 x 27 not found.
3. **E16 links.** Per frame (1,e_i) of E8 (135 frames through a root, 2025 in all): 112 closing structures = 7 Fano planes x 16
   signed tables (the 16 matches the E16 count of valid tables per Fano plane); each structure closes 63 frames. E8's closure
   therefore picks 7 of the 30 Fano planes. An exact linear map exists in many ways (any frame f_j -> E_{4+j}, then n_j = tau_4 -
   Phi(f_j)), none is forced by anything found. Natural test: in E16, <tau_4, E_a> = 1 for the eight E_{4+j}; the E8
   analogue is a frame of roots with <tau_4, f> = +-1/2 on all eight (norm 1: 8 x 1/8): such frames exist (240), but pairings
   of tau_4 with the D4 roots of V are 0, +-1, so none of them contains a root of V, hence none is a frame of a tau-compatible
   structure. Literal analogy fails; the seven sub-stages S_alpha of E16 (each a copy of E12's complement) parallel the 63 Hurwitz
   sub-orders only in shape. Not forced, not claimed.

## Predictions scored
- P1 held (240 per identity, 57600 total). P2 held (identity a root; all 24; twisted Hamilton exact).
- P3 FAILED in part: not one orbit: 48 orbits of 24 under W(D4 perp) (24 identities x 2 hands); one orbit per identity and hand.
- P4 held (F is not a left multiplication, conjugation or automorphism).
- P5 partly failed: 24 + 24 + 192 holds, but 216 = 24 x 9 cosets does not (sets H x overlap; the left-multiplication group has one
  orbit of 192, not 8 of 24). The relation to copies is only the containment 128 matter in the mixed 192.
- P6 held (with the refinement of the half-frames). P7 held.

## Slips
- First search loop was too slow (every frame closed in full, 0.3 s each): killed, added a cheap sample test and a skip of frames
  that agree with an already found table (valid: a frame fixes its Cayley-Dickson table).
- Assumed 135 frames in E8 in total in my head; it is 135 through a given root (2025 in all).
- Mis-scaled tau's norm in thought (tau_j has norm 1 in the metric where the roots have norm sqrt2; normalised roots are not tau_j).

## Limits
- "G2(2) = 12,096" and Coxeter / Kirmse / Conway-Smith are from memory; the counts 240, 57600, 63, 112 are computed.
- Closure was exhausted for the 240 products with one identity; transport to others and the V-subalgebra test is exact but done
  by computer, not Lean. The two identity classes were analysed on one representative each (F-tests on all 1152).
- Weak/hyper labels: the tower's reading A (PUT IN, run 1369); not a derivation.
- Not shown: a canonical reason for the identity (24 choices), the hand, or the Fano plane; no link to E16 beyond counts.
