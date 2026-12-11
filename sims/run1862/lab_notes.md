# Run 1862: the clock of four one storey down (affine E7, E6, and E8 again as a check)

## Searched first
`registry.py find "clock of four"`, `"affine E7"`, `"E7 tick"`: 0 records. `seen.py "affine E7 turn"`: nothing; `seen.py "E6 tick"`: only unrelated lines (run 1172, a tower note on storeys).
Reused: sims/run1860 (braid test, Schreier-Sims orders, coset enumeration of <a,b|a^p,b^p,aba=bab>: 6, 24, 96, 600), sims/batch9/lib_batch9.py and sims/run1857/common.py (W = s_theta c8, H0 = 2,3,5,1,6,7,8, g from the 40-word of Physics/Particles/HubLessConjugateToTick.lean), run 1829 (CRY-981).
New here: the same construction on E6 and E7; the clock of four; E7 inside E8; a first look at the affine E8 group.

## Method
Root systems E_n (Bourbaki), roots in simple-root coordinates, reflections S_k = 1 - e_k (C .). Outward order of the nine/eight/seven affine reflections: 4,2,3,5,1,6,..,n, then the affine node 0 (s_theta) last; W_n = its linear part (= s_theta c_n). Hub-less turn H_n = product of the finite reflections 2,3,5,1,6,..,n (hub 4 and the affine node left out). Clocks W^k, H^k of the same order p; braid test a b a = b a b; orders by Schreier-Sims on the permutation of the roots (72 / 126 / 240).

## Predictions (written before running; guides, not results)
1. Reproducing E8: W, H as run1857, orders 30, braid quotients 6, 24, 600.
2. W_7 has order 12 (A1+A3+A3 would give lcm(2,4)=4 for the affine hub-less product, but the linear part of the affine Coxeter element of E7 should have the Coxeter-number-like order; my guess: 12), with a clock of four, W_7^3. H_7 (finite hub-less A1+A2+A3) has order 12 too (lcm(2,3,4)).
3. W_7 and H_7 are conjugate (same characteristic polynomial); the clocks of four (W_7^3, H_7^3) braid as first built (E8's H was built by the same rule), generating the group of order 96 = G_8 with centre C_4.
   Fallback (if not): some conjugate partner does, giving 96.
4. E6: W_6 and H_6 have order 12? No: I expect order lcm(2,3,..)=6 or 12; clocks of three braid (24 = SL(2,3)). Several clocks of three; only some pairs braid.
5. E7 in E8: the order-4 element commutes with s_theta, squares to -1 on the 56+56 odd roots (like the lifted mirror n_gamma on the 112 of CRY-1004), cycle type 4^28 on each 56.
6. E9: the hub-less affine product (A1+A2+A5, elliptic, order 6) has braiding conjugate pairs; the group they generate contains translations (infinite: the p6 type).

## Results (run.py, 5 s; out.txt, results.json)
1. Turns (exact). E8 by the same code reproduces run1857's W, H (order 30, fixed vectors b, omega4, H = g W g^-1) and the clocks: p=2,3,5 braid with groups 6, 24, 600 (= the presented quotients); p=6 (W^5,H^5) braids with group 144 (S3 x SL(2,3), run 1860 k=5).
   E7: W_7 and H_7 both order 12, det +1, charpoly (x-1)(x+1)^2(x^2+1)(x^2+x+1) (same for both), fixed vectors (1,2,3,6,3,1,0) and (4,6,8,12,9,6,3). 300 random orders of the eight affine reflections: one characteristic polynomial, one order (as expected for a tree).
   E6: W_6, H_6 order 6, det -1, charpoly (x-1)(x+1)(x^2+x+1)^2, fixed vectors (0,1,1,3,1,0) and (2,3,4,6,4,2); H_6 is in the class of W_6 in W(E6) (checked, class of 1440).
2. E7, as first built, clocks of four a = W_7^3, b = H_7^3: aba = bab holds (also a^-1,b^-1; not a b^-1), |<a,b>| = 96 = presented quotient (coset enumeration 96), so <W_7^3,H_7^3> is the braid quotient of order 96 (G_8 by the count), centre C_4, derived subgroup of order 24. Other E7 clocks: p=3 braid, 24; p=2 (W^6, a product of two orthogonal reflections, not a reflection) no braid, D_4-type of order 8; p=6 and 12 no braid (25920, 51840).
   Partners inside the class of the order-4 clock (7560 conjugates, whole class by BFS): 128 braid with W_7^3, 48 generate 96, 80 generate 24 (S_4).
3. E6: the clock of three W_6^2, H_6^2 braids as first built: |<a,b>| = 24 (centre 2, derived 8: SL(2,3)); clock of two (reflections) gives S_3 (6). Class of order-3 clocks has 480 elements; 45 braid with a given one: 18 give 24, 27 give 12. The order-6 turns themselves do not braid (576).
4. E7 in E8 (E7 = nodes 1..7 = roots orthogonal to theta; 126 + 56 + 56 + 2 roots by the pairing 0, +1, -1, +-2): W_7^3 embedded (E7 words realised by E8's reflections) has order 4, commutes with s_theta, fixes theta, charpoly in 8 dimensions (x-1)^4 (x+1)^2 (x^2+1); on each 56 its cycles are 2^8 4^10 (not 4^14); its square is a product of two orthogonal reflections (eigenvalues -1 twice), so it does NOT square to -1 on the odd states and is not the Weyl-group image of the lifted mirror n_gamma (whose square is -1 on all 112; that lift lives on the 248 states, not on the roots). Separate fact: W8^15 = s_gamma with gamma = (1,2,2,3,2,2,1,1); W8 preserves the 126 roots orthogonal to gamma and acts there with order 15 (W8^3: 5, W8^5: 3), no order 4. Not compared with the 4-cycle of the copies (CRY-1025 part 5; not run).
5. Ladder (arms finite / affine, order of W = H, braiding clocks with group order):
   E6 (2,3,3)/(3,3,3), order 6: p=2 S3 (6), p=3 SL(2,3) (24).
   E7 (2,3,4)/(2,4,4), order 12: p=3 (24), p=4 (96); the p=2 clock of E7 is not a reflection and does not braid.
   E8 (2,3,5)/(2,3,6), order 30: p=2 (6), 3 (24), 5 (600); p=6: 144 (S3 x SL(2,3)), a product, not a braid quotient of order 600-type.
   1/2+1/3+1/6 = 1/3+1/3+1/3 = 1/2+1/4+1/4 = 1 for all three affine diagrams.
   So the prime clocks sit at 2,3,4,5: one more than before: the clock of four at E7, five at E8; at E6 only 2, 3.
6. E9 (exploratory, 9x9 integer affine matrices on the root lattice). The affine Coxeter element W~ (nine reflections) has infinite order; W~^30 is the translation by b = (3,6,8,15,10,6,3,1) (nonzero: so W~^k never gives an elliptic clock). The hub-less affine product (A1+A2+A5, eight reflections) is elliptic of order 6, linear charpoly (x+1)^2 (x^2-x+1)(x^2+x+1)^2. Conjugates by translations of roots: none braid with it. Conjugates by words of up to 6 affine reflections (1506 of them): 5 braid, generating groups of order 18 (2) and 24 (3), translation subgroup rank 0 in all (BFS cap 6000 not reached). No infinite (2,3,6)-type group found.

## Predictions scored
1 held. 2 held (order 12 for both; I did not know beforehand it would be a clean 12). 3 held as first built: the clocks of four of W_7, H_7 braid and give 96 with no search; the search was only a side look (partners give 96 or 24). 4 partly: W_6, H_6 order 6 (my "6 or 12"), clocks of three braid, 24; several clocks of three (480), only some pairs braid (45 of 480): held. 5 FAILED: the embedded order-4 element does not square to -1 on the odd roots and has cycles 2^8 4^10 on each 56. 6 FAILED in the tested range: no braiding pair with translations.

## Slips
- First embedding of E7 into E8 padded the 7x7 matrix with an identity row, which is not the E8 action (KeyError, root not found); fixed by building the E7 words from E8's own reflections (nodes 1..7 and the reflection in the E7 highest root padded with a 0).
- My first check s_gamma = W8^15 used gamma0 = omega4 - omega5 from the library and failed; the reflection W8^15 is in the root (1,2,2,3,2,2,1,1) in the simple-root basis (checked as the reflection permutation).

## Limits
Order of E7 turn conjugacy W_7 ~ H_7 only by the characteristic polynomial (not tested by a conjugating element). Group identifications (96 = G_8, 24 = SL(2,3)) are by order and coset enumeration plus centre/derived orders, not by a matrix model. Item 4 compares only the Weyl-group action on roots, not the lift to the 248 states and not CRY-1025 part 5. Item 5 E9 search: translations by roots and reflection-word conjugates to length 6 only; the stack of run 1842 (E8 plus a null link) was not used; "no infinite group found" is a miss of these candidates, not a statement about E9.
