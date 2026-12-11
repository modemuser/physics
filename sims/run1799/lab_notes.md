# Run 1799: what sits above E8 and does not meet E8's light (exact, sympy/integers)

## Searched first
registry find "dark matter alpha_9 E10 level-1 root" -> CRY-135 (open, top-down target), CRY-494 (parked), COS-007 (open question), CRY-587 (frozen sector; hunch, not this).
find "delta imaginary root multiplicity eight", "null root stack wires": 0 records. seen.py "alpha_9 decoupled", "orthogonal complement E8 E12 roots",
"E8-perp complement E12 links", "imaginary roots timelike": 0 lines. Source notes: notes/storeys/knot-wave2-s3-..., knot-wave5-w2-... (alpha_9 section 4.2 / 2.1).
Numbering: Physics/SpaceTime/FourNullLinks.lean G: chain c1..c11 = idx 0..10, extra node x = idx 11 on idx 2; E8 = idx 0..6 and 11;
idx 7 = affine node (E9), idx 8 = E10 node, idx 9 = E11, idx 10 = E12. (The old notes' "alpha_9" is 0-indexed in their C10: the E10 node, = idx 8 here.)

## Predictions (before computing)
P1 E10: the E8-complement is Z delta + Z alpha_9 (Gram [[0,-1],[-1,2]]); its only norm-2 vectors are +-alpha_9. Exactly 2 E8-blind real roots.
P2 E11: complement = span(n1,n2,n3), norm-2 vectors infinite (Sum a_i a_j = -1); E12 likewise with 4 links; most or all are real roots (reduction reaches a simple root).
   Guess: in E11/E12 some norm-2 lattice vectors are NOT roots (E11, E12 not hyperbolic).
P3 n1 = delta of E9, n2 = delta+alpha_9, n3, n4 add alpha_10, alpha_11: the links are imaginary roots (null).
P4 labels (colour, T3, Y, Q) are pairings with E8 Cartan vectors: all zero on the complement. alpha_9 pairs -1 with delta, 0 with 240 E8 roots.
P5 a norm-2 vector is space-like, so no real root can be at rest; a timelike E8-blind object, if any, is an imaginary root (norm<0), e.g. n_i+n_j (norm -2): TO TEST with Kac's criterion by reduction.

## Results (exact integers; roots decided by Weyl reduction: positive vector, reflect at a node with positive pairing; real if it reaches a simple root, imaginary if it reaches Kac's set K, none if the signs mix)
- E8: 240 roots regenerated (orbit); all four links pair 0 with the eight E8 simple roots, Gram 1-J (asserted).
- P1 held. E10 complement = Z delta + Z alpha_9 (n1 = delta of E9; n2 = delta + alpha_9). Norm-2 vectors (box |a|<=12): exactly +-alpha_9; both real roots.
- P2 half wrong. E11 (box 30): 648 norm-2 vectors of the complement, only 6 are real roots (n_i - n_j, i,j<=3); 642 are not roots (mixed signs). E12 (box 10): 1692 norm-2 vectors, only 12 are real roots, exactly n_i - n_j (all s = sum a_i = 0). Every norm-2 vector with s != 0 fails. My guess "most are roots" FAILED: almost none are. (Box bounds only; no proof for unbounded a.)
- P3 held: n1..n4 are imaginary roots (null); n1 = delta, n2 = delta+alpha_9, n3 = n2+alpha_10, n4 = n3+alpha_11. n_i - n_j are real roots; they are the simple roots alpha_9, alpha_10, alpha_11 and their sums (alpha_9, alpha_10, alpha_11, alpha_9+alpha_10, alpha_10+alpha_11, alpha_9+alpha_10+alpha_11, and negatives).
- P4 held: alpha_9 pairs 0 with all 240 E8 roots, -1 with delta and with the affine node, -n with alpha+n delta; alpha_9 + r has norm 4 (not a root) for all 240 r; alpha_9 + r + delta is a real root. alpha_10, alpha_11 also pair 0 with all 240. Labels (colour, T3, Y, Q of CRY-213) are pairings with vectors in E8's span (by hand), so zero on any vector orthogonal to E8; not recomputed.
- P5: x = sum a_i n_i has norm -2 sum_{i<j} a_i a_j and <x,w> = -3 s. Real roots all have s = 0: orthogonal to w, pure space step. Timelike E8-blind imaginary roots EXIST: all positive combinations (a_i in 0..4, sum <= 6) with norm < 0 are imaginary roots: 13 in E10, 59 in E11, 173 in E12, none excluded. Examples n1+n2 = 2 delta + alpha_9 (norm -2), w = sum n_i (norm -12). Multiplicities not computed (delta+alpha_9 has 8 per the knot-wave note, from the records).
## Limits
Boxes only; multiplicities of imaginary roots not computed; "stand still" read only as norm <= 0 (a world-line along a time-like direction); no dynamics, no Lean.
