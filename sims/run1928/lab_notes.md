# Run 1928: pooling a mass pair (left with right partner): is the pooled 2/9 (E=40, Q=20 over 60 ticks) tied to mass pairs, kinds, copies? (machine side, exact)

(Status: predictions written before the run; results are appended below after it.)

## new:
Relative to run 1923 (pooled e + e^c copy 1 = 40:20) and CRY-1509/1468/1514/824/1114. Files: run.py -> out.txt, run2.py -> out2.txt (exact integers and Fractions).
1. In reading B no same-copy mass pair (e,e^c), (nu,nu^c), (u,u^c), (d,d^c) is joined by a root: 80 diagonal pairs, none has L+R a root (ip 0 or 1). Every pair with L+R a root is between DIFFERENT copies: 96 pairs (e,nu: 12 copy pairs x 1; u,d: 12 x 3), all 96 joiners are Higgs_10_6 roots (16 of them in the neutral twelve), joiner classes (14,16) x48, (15,15) x16, (16,14) x16, (0,30) x16. So in B the Higgs-type root joins copy j of L to copy k != j of R: the copy label is a place on the ladder and the mass term is off-diagonal in it.
2. Pooled (40,20)/(20,40): exactly 4 of 320 (L,R) root pairs over all copy pairings (80 diagonal + 240 off-diagonal): e1+e^c1, u4+u^c4 twice (roots ip 0 and ip 1), and u4 with u^c copy 2 (one). None of the 4 is joined by a root; none of the 96 joined pairs hits. The hit is on unjoined pairs.
3. Chance: base rate over all root pairs 615/28680 = 2.14 percent (E=40: 600, E=20: 15); over the 8128 matter-matter pairs 1.45 percent. Diagonal: 3 hits in 80 pairs, expected 1.16, P(>= 3) = 0.111. Cells (kind, copy) with a hit: 2 of 16 ({e,1}, {u,4}); permutation null (relabel the R copy by any permutation, per kind): P(>= 2 cells) = 1/8. Not significant.
4. Reading A: classes are constant per kind, so the pooled counts are constants: L(Q=-1)+e^c = (39,21) (aw 91/400), Q+u^c = (32,28), Q+d^c = (30,30), L+d^c = (31,29), L(Q=0)+nu^c = (33,27); not one of the 3500 doublet x singlet pairs pools to E in {20,40}. A has no copy to single out (places are not distinguished by class; the 20 sixteens pool to 253..277 empty of 480).
5. alpha*omega per copy (B, pooled pair): e: 2/9, 1/4, 6/25, 1/4; nu: 899/3600, 56/225, 899/3600, 6/25; u (all roots of u, u^c of the copy): 899/3600, 56/225, 899/3600, 6/25; d: 494/2025, 2021/8100, 506/2025, 2021/8100. Sum over copies 1-3 for e: 641/900; mean 641/2700 (= 0.2374), not 2/9; four copies pooled (240 ticks): e (136,104), aw 221/900; nothing at 2/9.
6. Whole generation (16 roots, 480 ticks): copies 1,4: (260,220), 13/24 empty; copies 2,3: (244,236), 61/120. Four copies 64 roots: alpha = 21/40 (E=1008 of 1920); 128 matter roots and the 240 roots: also 21/40 (omega 19/40, the figure on file). No generation, no frame at a third and two thirds.
7. The triples (L,R,h) of Higgs-joined pairs, 90 ticks: 8 of 96 pool to (30,60), i.e. alpha = 1/3, aw = 2/9. All eight are a pair at (30,30) plus the joiner at class (0,30) (the root (1,2,2,3,2,2,1,1) or its negative, a bit every tick), which occurs only for the copy pairings (1,3), (3,1), (2,4), (4,2) (e: 2 4, 4 2; nu: 1 3; u: 1 3, 3 1; d: 2 4, 4 2). That is arithmetic of the classes (15,15)+(15,15)+(0,30), not a share of the pair.
8. Signed bits: for a joined pair g_L + g_R = g(L+R) = -g(h), so the signed sum has the class of the joiner (identity; checked as sign-free E,Q). For the unjoined diagonal hit e1 + e^c1 the signed sum has (E0,Q) = (12,18) (sq 24) and the difference (14,16); not a third.
9. P (the family cycle) maps every diagonal pair to a diagonal pair of the same kind pair (80 of 80) and keeps pooled counts on 31 of 80; it carries e1+e^c1 to (30,30) and (36,24) (e2, e3), and u4+u^c4 to itself. C4 maps diagonal pairs to diagonal pairs (80 of 80) but keeps pooled counts on 4 of 80, and carries the two hits to (30,30), (29,31). So the hit is neither P- nor C4-invariant.

## reproduced:
Run 1923: the pooled e1 + e^c1 = (40,20) and u4 + u^c4 = (40,20); 600 of 28680 root pairs at E=40; run 1917 counts; the classes and sizes; reading-A kind classes (run 1918); run 1912/1918 P and C4 (carriers) as products of reflections; 128 matter and 240 roots at alpha 21/40 (CRY on file 19/40 as omega).

## Results
See `new:` (items 1 to 9). Predictions hit and missed:
1. Right in a stronger form: no diagonal pair is joined at all; the joining roots are off-diagonal in copies.
2. Right in outline: the hits are e copy 1 and u copy 4 (plus one off-diagonal u4 with u^c2: not predicted), not significant (P = 0.11 and 1/8); no ladder.
3. Right (641/900 sum; no mean 2/9).
4. Right (13/24, 61/120, 21/40).
5. WRONG in part: 8 of 96 triples are at (30,60), a third and two thirds; but by arithmetic of the joiner's class (0,30), not by the pair.
6. Right (39:21, 32:28, 30:30, 33:27; no (40,20) in A).
7. Right.

## Slips and limits
- 'mass pair' = same name with its c partner (e with e^c, etc.); the label convention of reading B is our old one; whether the 'e^c' root is the right-handed field's weight or its conjugate matters for joining (L+R vs L-R). I did both: L - R is a root for some u/u^c diagonal pairs (ip 1) with joiner class (18,12), (16,14), (24,6), but none of those pools to (40,20) except u4 + u^c4 ip 1 (norm of the difference is 2: a root), pooled (40,20): that pair is joined by a DIFFERENCE. So the statement 'no hit is joined' holds for sums only; one of four hits is a difference-root pair. I did not tabulate L - R systematically over all 320 pairs beyond the table rows (diffroot column in out.txt, diagonal only).
- Reading A has no copy label; I did not use the ring's place order.
- The null (matter-pair base rate) ignores that classes, not roots, decide counts; the permutation null handles that for cells.
- Only the standard order of the nine reflections. Counts are the E9 counts of CRY-1508.

## Predictions (written before the run)
1. Reading B: e and e^c of the same copy are orthogonal (run 1923: sum has norm 4, not a root) for at least some copies; so a Yukawa closed triple (L, R, h, sum zero) is NOT always copy-diagonal. I expect to find that the root that joins a mass pair is a Higgs-type root only for part of the (kind, copy) cells.
2. Pooled (40,20) or (20,40) hits among mass pairs: e copy 1 and u copy 4 (run 1923) and a few more, but not significant against the shuffled null (within each kind and copy cell), because 600/28680 = 2.1 percent of all root pairs pool to E=40 and the number of mass-pair cells with colours is large. Not one copy for all kinds; no clean ladder along copies.
3. alpha*omega per copy for e over copies 1..4: 2/9 at copy 1 only; the mean over copies 1-3 or 1-4 is not 2/9; same for the other kinds.
4. A whole generation (16 roots, 480 ticks) is NOT at shares 1/3, 2/3 (near 1/2); nor 128 matter roots; 240 roots at 19/40 (on file).
5. Closed-triple unsigned counts (90 ticks): no 1/3 share at the triple level in general.
6. Reading A: classes are constant by kind, so pooled pairs have fixed counts: L(15,15)+e^c(24,6) = 39:21, Q(14,16)+u^c(18,12) = 32:28, Q+d^c(16,14) = 30:30, L+nu^c(18,12) = 33:27: no (40,20) in A at all.
7. Signed sum g_L + g_R: when L + R is a root it IS the bit sequence of that root (bits are linear in the root), so its (E,Q) is the class of the joining root: this is an identity, not a new fact.
Net expectation: the 2/9 pooled hit is an accident of two copies, not a law; I will say so unless the table shows a pattern.

## Searched first
`registry.py find left right pair mass counts`: 259 hits at half of the words; on file: CRY-824 (pairing each left member of the sixteen with its right partner keeps colour, charge, B-L; the joining weight is colourless, charged 0...), CRY-1114 (mass graph on the five places), CRY-644 (Higgs-shaped roots), CRY-1509 (classes), CRY-1468/1470 (copies differ by 1; C4, P), CRY-1513, CRY-664, run 1923 (pooled e + e^c copy 1 is 40:20; u copy 4 with u^c). NOT on file: the full table of pooled counts over every mass pair, kind, copy and colour with the closed-triple joiner.
