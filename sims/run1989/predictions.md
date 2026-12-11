# Run 1989: predictions, closed before any computation

Question: storey by storey (E9 to E16), which ring of the tick W (1 + 1 + 2 + 4: fixed line, ring of two, ring of three, ring of five)
feeds the links that the storey adds (1, 1, 2, 4 at E9, E10, E12, E16)?

Searched first (registry.py find, seen.py; words: 'ring of two links', 'ten objects', 'Coxeter element boost', 'storey links ring five',
'ring links storey', 'ten objects permutation'): no record on which ring feeds which link. Near it: CRY-1633/1634 (the four rings),
CRY-1598/1599 (links), CRY-877/1608 (1, 2, 4, 8), CRY-1346 and CRY-1170 (Coxeter element above E8: translation at nine, rho above),
CRY-1512/1602 (frame turns with the links' turn of four), CRY-1029 / HL-31 / HL-49 (the turns T_j alpha = W alpha + g n_j, permuted by S_k),
CRY-1049/1078 (ten objects, W = (5)(3)(2)), CRY-1169 (hub-less turns above E8), run 1980 (ring of two as a second frame).

By hand before running (this is the basis of the predictions): in E_n, a_9 = -n_1 - theta and a_(8+j) = n_(j-1) - n_j (j >= 2).
So s_10..s_n are transpositions of neighbouring links and do not touch E8; s_9 is the only reflection that couples:
(e, c) -> (s_theta e + sigma theta, c_1 -> c_1 - <e, theta> + sigma), sigma = c_2 + ... + c_k.

Predictions
1. (a) The tick extended to E_n: only link 1 is ever fed from E8; the other links are fixed and feed E8 (a source sigma theta each tick).
   (b), (c): the tick followed by s_10..s_n (in the standard order out from the hub) IS a Coxeter element of E_n, so (c) is a case of (b).
   Its E8 block is W; its link block is a k-cycle of the links times a shear.
2. One application: the block E8 -> links has rank 1 at every storey (one form, a bit g = <W' e, theta>), fed to one link.
   This form is a mixture of all four rings (as theta is: 30 P_k theta all non-zero). So the single-step forms are NOT pure rings. Expect this.
   Over a period (lcm(30, k) ticks), to first order (ignoring the feedback of the links into E8), link j collects the bits of the ticks
   t = j mod k. Hence the forms that feed the links see only the rings whose period divides gcd(30, k):
     E9 (k=1): fixed line.  E10 (k=2): fixed + ring of two.  E11 (k=3): fixed + ring of three.  E12 (k=4): fixed + ring of two only (gcd 2).
     E13 (k=5): fixed + ring of five.  E14 (k=6): fixed + two + three.  E15 (k=7): fixed only.  E16 (k=8): fixed + ring of two only.
   So I predict the pattern asked for (E10 two, E12 three, E16 five) holds at E10 and FAILS at E12 and E16: the ring of three is fed at
   E11 and E14, the ring of five at E13, everything only at k = 30 (E38). I do not know whether the feedback through the links changes this
   for the exact period block; I expect the span to stay the same or grow.
3. Spans: dimensions 1, 2, 3, 2, 5, 4, 1, 2 for E9..E16 (first order). Kernel: the complement.
4. Link block: (a) unipotent, (x - 1)^k. (c) a k-cycle with a shear: I do not know the characteristic polynomial; I guess it is NOT x^k - 1
   and that x + 1, x^2 + x + 1, Phi_5 do not appear in general. The full Coxeter polynomial at E10 is Lehmer's (irreducible): no x + 1 there.
5. The frame by rings at E12 (b, b2, two of the ring of three on the four links): blind to the ring of five by construction (forms in
   P1 + P2 + P3 vanish on the turning A4). I expect mixed kinds (time-like, space-like, null all occurring) and that it is a different object
   from the project's frame: the four vectors C4^-i b are not W-invariant as a set; I expect their span to have a part in the ring of five.
   I do not know the numbers.
6. Ten. E8 has dimension 8, the reduced permutation representation of ten points dimension 9: so literally no; over Q the tick is the
   permutation module of (5)(3)(2) on ten points modulo two fixed lines (yes, by the characteristic polynomial, W being of finite order).
   Over Z I do not know; guess: the lattice spanned by the ten objects is not E8 itself (index > 1 or fractional).
   E18: the Coxeter element gives a 10-cycle with shear, not (5)(3)(2); the element s on the sub-chain A4 + A2 + A1 of nodes 10..18
   (leaving out nodes 14 and 17) is a (5)(3)(2) on the ten links by construction. Guess: natural, but not forced by a Coxeter element.
