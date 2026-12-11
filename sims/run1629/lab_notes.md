# run1629: do the four copies of the 16 and the four light-like links sit in one chain multiplet? (families vs the arrow)

## Searched first
registry.py find: "families copy four" (83 hits: CRY-436, 358, 157, 229 ...), "A7 mirror chain" (0); seen.py: "internal tetrahedron", "chain reflection B9 web" (0), "b-charge copy" (0). Read: run1619/1622/1623/1625/1626 notes, Families.lean/Sixteen.lean headers, CRY-157/229/273/275/358/436. Not found: the A7 = <B6..B12> standard-rep reading as 4 + 4, nor b-charges per copy.

## Predictions (written before the first successful run)
P1 The A3_int weights y1..y4 (labels on (a0,B8,B7): (1,0,0),(-1,1,0),(0,-1,1),(0,0,-1)) each belong to one copy; a0,B8,B7 act as (12),(23),(34) on y; copy4 (triple (-3,-2,-1), in E6's 78) is the A2_E8=<a0,B8> singlet = y4 (the B7 end).
P2 In the A6 = <B7..B12> standard rep x1..x7 with x1-x2=B7: E8 parts are -y4,-y3,-y2 (+ common 3y1/7) and -4y1/7 for ALL of x4..x7; M parts -w/7 for x1..x3 and n_i - w/7 for x4..x7. So the "odd" internal weight on the joined chain is y1 (the a0 end), NOT y4. I expect this to be a mismatch with copy4 = A2_E8 singlet (A2=<a0,B8> vs A2=<B7,B8>).
P3 A7=<B6..B12> (the chain mu of run1623 is about B9 only on A7): weights x0..x7 split 4+4 (x0..x3 | x4..x7), B9 = x3-x4. A3'=<B6,B7,B8> has perp of rank 5; a D5-conjugate, not equal to the standard D5; A3' does not preserve the copies (B6 moves D5 weights).
P4 b-charges: four copies differ; the b-sum over a copy is not zero for the three, maybe zero for none. Grading counts 28,30,30,20,15,6,5 stay.
Failure criterion for the reading: copy4 (the A2_E8 singlet) is not the copy paired with the arrow n1.

## Results (run.py -> results.json, out.txt; part2.py -> results2.json; exact ints/sympy; not Lean)
Triples are (c6,c7,c8). Four copies of one kind: (1,0,0),(1,1,0),(1,1,1),(-3,-2,-1).
1. A3_int labels (r.a0,r.B8,r.B7) constant on a copy: (1,0,0)->(0,0,-1)=y4; (1,1,0)->(0,-1,1)=y3; (1,1,1)->(-1,1,0)=y2; (-3,-2,-1)->(1,0,0)=y1. Reflections: s_B7 swaps (1,0,0)<->(1,1,0); s_B8 swaps (1,1,0)<->(1,1,1); s_a0 swaps (1,1,1)<->(-3,-2,-1). s_B6 moves every copy out of itself (not a copy carrier).
   A2_E8=<a0,B8>=E6-perp (E6=<B1..B6>): singlet (1,0,0) (the 72+... roots in the 78; c6=1); triplet (1,1,0),(1,1,1),(-3,-2,-1) with (r.a,r.a0)=(-1,0),(0,-1),(1,1). A2'=<B7,B8>: singlet (-3,-2,-1) (CRY-216's fourth; hub -6..-3; c6=3), triplet the other three. 4 choices of A2 in A3_int <-> 4 E6 over D5.
   P1 FAILED in detail: I predicted the copy in E6's 78 is (-3,-2,-1); it is (1,0,0).
2. Chain A6=<B7..B12>, weights x1..x7 (x_j-x_{j+1}=B): x1,x2,x3 have E8 part -y4,-y3,-y2 (+3y1/7); x4..x7 ALL have E8 part -4y1/7 (same), M part n_i - w/7; x1..x3 M part -w/7. So 7 = 3 copies + (fourth copy (-3,-2,-1) x 4 links). B9=a0-n1 = x3-x4: carrier (1,1,1)->(-3,-2,-1) (= -theta, CRY-216) minus the arrow. A7=<B6..B12>: x0..x3 | x4..x7; x1..x3 same copies, x0 = B6-end (norm 245/256 outside A3_int), x4..x7 again ~ y1 and n_i. P2 held.
3. A3'=<B6,B7,B8>: perp 40 roots (one component, D5-conjugate); 240 = 40+12+64+60+64 as for A3_int; A3' does not preserve copies. The storey mirror (CRY-273/275, complement of storey 5) is A3_int, the literal chain mu of run1623 uses A3'; both share <B7,B8>. Bijection copies<->links: none 4<->4; mu gives x3<->x4 ... x1<->x6, x0<->x7: (1,1,1),(1,1,0),(1,0,0) <-> n1,n2,n3, B6-weight <-> n4.
4. b = -(1,0,0,3,0,2,0,1), labels on B1..B8 (-2,3,4,-6,5,-4,3,-2); dominant image after 55 reflections = omega4 (hub coweight, norm 30): b is W(E8)-conjugate of the hub coweight, NOT equal; same spectrum 28,30,30,20,15,6,5. e.b = -6c4 + (-2c1+3c2+4c3+5c5-4c6+3c7-2c8). Hub levels c4: three copies 0..3 (2,6,6,2), fourth -6..-3 (CRY-216 reproduced). e.b per copy: (1,0,0): -6..3, sum -24; (1,1,0): -3..6, +24; (1,1,1): -5..4, -8; (-3,-2,-1): -4..5, +8; b.y = -3/2, 3/2, -1/2, 1/2 (b's A3_int part (1/2,-1/2,3/2,-3/2) in y1..y4 order, norm 5); every copy two-sided, none singled out. Mirror of (1,0,0) has the spectrum of (1,1,0), of (1,1,1) that of (-3,-2,-1).
Predictions: P3, P4 held; b conjugate of hub not predicted.
## Limits
Not Lean. The labelling of "copy4" in CRY-436 vs here not reconciled (my E6=<B1..B6> singlet is (1,0,0)). Weights of A6 are of the dual of the 4 (-y): conjugate chain gives +y and the 16bar/16 swap. Hub level = c4 taken as grading by node 4 (CRY-216's text). No claim which W-conjugate of omega4 is "the" day.
