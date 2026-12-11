# run1625: where does the second hand live? the roof-to-floor seam (E9 node), E8 > D5+A3, E8 > D6+A1+A1

## Searched first
registry.py find: "roof floor feeds" (0), "latch" (81), "mirror hand" (0), "horizon twist" (0), "roof latches floor" (0), "seam horizon", "NOR NAND mirror", "E2 latch"; seen.py: "roof floor" (runs 1337, 1392), "mirror hand" (runs 1282, 1470), "seam horizon" (0).
Read: BOT-117/118/205/206/217/268/402/403/404, MAT-046/075/163, CRY-001..010, 026-028, 273, 275, 404; notes/ROUGH-MAP.md (J2, J3), notes/HANDOVER.md, notes/nuts/tower-sources-address-and-seam.md, notes/nuts/three-mirrors-2026-11-28.md, Physics/E8/Roof.lean, Latch.lean; sims/run1623/lab_notes.md.

## Tested (exact, sympy/python ints and Fractions; no Lean)
A. Extended E8 diagram (a0 = -theta, a1..a8 Bourbaki = tower order): delete each node, sublattice index = mark; components, glue group, root counts.
B. E8 > D5 + A3 (delete B6): D5 = <B1..B5>, A3 = <a0,B8,B7> = E8-perp of D5. Decompose the 240 by (D5 class, A3 class). Minimal A3* vectors per class, D5 weights beside them.
C. Is there an E8 root (or lattice vector) with D5 class s and A3 class 3? Which isometries flip the A3 hand and stay in E8?
D. Compare with M = Z-span n_i in Q(E12): glue of M over (Zw + A3_web), classes of n_i, m_i, -n_i.
E. Q(E12) over D5 + A3_int + A3_web + Zw: total glue index; the Z4 discriminant forms of A3_int and A3_web.
F. E8 > D6 + A1 + A1 (E2 = <B1,B2>): decomposition of 240; do the two A1 pair with 32 and 32'?

## Predictions (before computing)
P1 Marks give indices 2,3,4,6,5,4,3,2 with D8, A8, A1+A7 (B3), A1+A2+A5 (B4), A4+A4 (B5), D5+A3 (B6), E6+A2 (B7), E7+A1 (B8). (My own recollection: mark 4 has two nodes, B3 gives A1+A7 and B6 gives D5+A3; the task text lists only D5+A3.)
P2 B6 deleted: 240 = 40+12 (class 0,0: 52) + (v,2): 60 + (s,1): 64 + (c,3): 64. A3* minimal vectors: class 1 gives the 4 (tetrahedron), class 3 gives the 4bar (opposite tetrahedron), norm 3/4; together the 8 vertices of a cube; class 2 the 6 (octahedron, norm 1).
P3 No E8 vector has (s,3): the glue is a graph of an isomorphism, so the hand of A3 flips only together with s<->c of D5. The 16bar tetrahedron is not "m_i with the same partner" but the analogue of -n_i (time reversed). So "second hand in the particles" will hold as: the other tetrahedron exists, tied to the conjugate partner class; it will NOT supply m_i (same time class, other hand).
P4 M = (Zw + A3_web) glued by Z4 = <(w/4, class 1)>; w/4 has norm -3/4, the opposite of A3*'s 3/4. Q(E12) index over D5+A3+A3+Zw = 16 (two Z4 glues), if nothing else.
P5 E8 > D6+A1+A1 gives 60+2+2+48+64+64 with the two spinor chiralities attached one to each A1; exchanging the two A1 in W(E8) needs the D6 spinor swap (an odd reflection of O(12)).
Failure criterion for the proposal: an E8 vector of class (s,3), or a glue of M with (w/4, 3).

## Results (run.py, out.txt, results.json; exact integers and sympy rationals; not Lean)
Sources found (quotes in the report to the coordinator): no source says "the second hand meets at E2"; see "What the sources say" below.

A. Extended E8, delete node k (node a0 = -theta kept, E7-style labels Bourbaki): index = mark, quotient = cyclic Z_mark, roots of E8 in the span:
 B1 (mark 2): D8, 112 roots, Z2 | B2 (3): A8, 72, Z3 | B3 (4): A7+A1, 58, Z4 | B4 (6): A5+A2+A1, 38, Z6 | B5 (5): A4+A4, 40, Z5 | B6 (4): A3+D5, 52, Z4 | B7 (3): A2+E6, 78, Z3 | B8 (2): A1+E7, 128, Z2 (A1 = <a0> = <theta>).
 Mark 4 has TWO nodes: B3 gives A7+A1 (not A3+D5). P1 held.
 E7+A1: 128 + 112 = 240, the 112 = roots with r.theta = +-1 = (56,2): halves (theta/2) appear.
B. E8 > D5 + A3, D5 = <B1..B5>, A3 = <a0,B8,B7> = E8-perp of D5 (computed orthogonal, det 4 each, index 4). Roots by (D5 class, A3 class): (0,0) 52 = 40 + 12; (v,2) 60; (spinor, 3) 64; (spinor-conjugate, 1) 64; no other pair occurs (glue is the graph of an anti-isomorphism Z4 -> Z4 in my labelling: spinor class 1 with A3 class 3, 3 with 1; the labelling of which spinor is "16" is a convention). 64 = 16 distinct D5 weights x 4 A3 vectors, in each spinor class. Minimal A3* vectors (norm 3/4): class 1: (1,0,0),(0,0,-1),(0,-1,1),(-1,1,0) (Dynkin labels on a0,B8,B7); class 3: their negatives; class 2: 6 (norm 1). The 8 = vertices of a cube = two tetrahedra; class 1 = tetrahedron, class 3 = the other. P2 held.
C. Isometries of E8 of the form (map on D5) + (map on A3): all 240 roots go to roots for: id+id, sigma_D5 (swap B2<->B5, = 16<->16bar) + (-1 on A3), sigma_D5 + sigma_A3, -1 + -1. Only 112 of 240 for: id + (-1), sigma_D5 + id, id + sigma_A3. So the hand flip of the internal A3 stays inside E8 only together with the 16 <-> 16bar swap of D5 (CP). No root with the "wrong" pair (spinor class k, A3 class k): 0. P3 held.
D. M = span of n_i in Q(E12): n_i = w/4 + s_i, t = 1 (t := -(x.w)/3 mod 4), s_i Gram 3/4 on the diagonal, -1/4 off, sum s_i = 0: s_i = the 4 minimal vectors of A3_web* (class 1 of web chain B10-B11-B12). Mirror links m_i = w/2 - n_i: t = 1, web class 3 (not in Q(E12), checked: w/2 and w/4 are not in Q either). -n_i: t = -1, web class 3. On the generators of M (n_i and B10, B11, B12): t = class mod 4 exactly: M = (Zw + A3_web) glued by Z4 = <(w/4, class 1)>, index 4. Q(E12) over D5 + A3_int + A3_web + Zw has index 16 = 4 x 4: all four pieces mutually orthogonal (computed).
   Discriminant values mod 2: D5 spinor class 5/4; A3 class 1: 3/4; w/4: -3/4 = 5/4 mod 2. So the 4-torsion of the time line <w> has the SAME form as D5's spinor class, and both are glued to an A3 by the Z4 glue.
F. E8 > D6 + A1 + A1, E2 = <B1,B2>: pairs (r.B1, r.B2): (0,0) 60 = D6; (+-2,0) 2; (0,+-2) 2; (+-1,+-1) 48 = (12,2,2); (+-1,0) 64 = (32,2,1); (0,+-1) 64 = (32',1,2). Total 60+2+2+48+64+64 = 240. D6 cosets: the 64 with odd r.B1 form ONE coset, the 64 with odd r.B2 ANOTHER, the 48 a third (the vector), all distinct from the trivial class: so the two A1 carry the two different D6 spinor classes. The Weyl element swapping (B1,B2) -> (B2,B1) (word of 8 simple reflections, found by BFS) maps the odd-B1 coset onto the odd-B2 coset: it exchanges the two hands only together with the D6 spinor swap. P5 held.

## Predictions vs results
All five held. Not predicted: mark 4 deletion count (I remembered B3); the cube picture (class 3 = minus class 1 exactly); that the 4-torsion of the time line has the same quadratic value as D5's spinor class (found while checking P4).

## What the sources say (found / not found)
- Found, the machine as a cycle and the seam: the working rules (26 Nov); BOT-205 (the roof's latch feeds the floor); notes/nuts/tower-sources-address-and-seam.md (run 676; 'E8's dangling +1 is this valve: the seam where the roof's NAND meets the floor's NOR'; "the plateau as the infinite loop back (affine E8 / E9)" is "our reading only"); notes/ROUGH-MAP.md (the seam = closing node, the one mirror that counts a frame; J3 the tenth mirror = the twist "same from both sides, bits flipped"); BOT-403/404; Physics/E8/Roof.lean ("closing := -theta ... the loop's own period"; "no gate loop is tied to the closing node").
- Found, mirrors: MAT-075 (three mirrors: the other hand; the mirror in time, behind the wall; NOR against NAND); MAT-163; notes/nuts/three-mirrors-2026-11-28.md (each mirror is the other two together, all three change nothing).
- Found, E2: Mixed/E8/Latch.lean header: "the tower's own withdrawal (run 599): E2 is the weak SU(2) beside a proto-colour SU(2), not the two hands"; CRY-006/007; ATLAS: "kind of the latch is the Higgs" (84c42d5c MSG 1101), "The latch, being an eighth turn, is the thing that breaks it" (tower, MSG 1244).
- NOT found: any source saying the two hands, the tetrahedron or "the meeting" are at E2, or at the roof-floor seam; our 30 Nov recollection is not in the registry or notes (searches "mirror hand", "roof floor feeds", "seam horizon": no record). The tower's chats end 14 Nov. In the tower the latch is a gate loop (two NORs), not the root pair; the new map's name "E2 the latch" is the same storey, a different object.

## Slips
- First table had D5 class computed with 2(l_B1 + l_B3); the vector class is 2(l_B1 + l_B4); the glue check failed visibly (spinor class paired with both A3 classes 1 and 3), I fixed the function and reran. Final numbers are from the fixed run.
- sed edit failed once (macOS); done with the editor.
## Limits
Not Lean. "Class 1 is 16" is a labelling choice: swapping the D5 diagram automorphism relabels. No isometry of Q(E12) exchanging A3_int and A3_web was searched (I only argued partner types differ: D5 of rank 5 against Zw of rank 1; not a proof). The identification of the two Z4 is fixed only up to the sign, which is the hand itself. The correspondence D5-class <-> time class is a reading.
