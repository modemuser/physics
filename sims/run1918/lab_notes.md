# Run 1918: who sits in the classes of the E9 counts (machine side, exact)

## Searched first
registry find "empty ticks ring share" (619 hits, mostly old map; relevant on file: CRY-1208, CRY-1508, CRY-1507, CRY-1468, CRY-1470, CRY-835, CRY-975, CRY-978); seen.py "alpha = omega" roots.
On file (read before the run):
- CRY-1208: bit g = <W a, theta> takes -2..2 on 1,56,126,56,1 roots; mean of g^2 over roots is exactly 1/2; plain share 19/40.
- CRY-1508 (run 1917): the E9 counts of every root; classes (E,Q): (0,30) x2, (10,20) x6, (14,16) x60, (15,15) x52, (16,14) x60, (18,12) x50, (24,6) x10; (E,Q) constant on a ring. Who sits in these classes: NOT on file.
- CRY-1507 (run 1916): charged leptons not on the rings with share 2/9 (old labels, ring of nine); that statement is about the ring of nine, not about this (E,Q) table.
- CRY-1468 / CRY-1470: copies differ by exactly 1 in day sum; C4 = turn of the last three nodes (node 7, node 8, highest root); P = s_7 s_8 cycles copies 1,2,3.
- CRY-835: ring length 30/gcd(30,f); f=0 roots (28) stay.
- CRY-975/978: reading A (tick's frame).
Code used: run1912 header (ROOTS, W = word(STD), labels via sims/batch9/lib_batch9.py: RB = old labels, RA = reading A).

## Predictions (written before the run)
1. The 6 roots (10,20) are an A2 (inner products +-1, closed under negation), f = 0 each, bit sequence a 3-beat (1,0,-1) with shift. I predict they are NOT the A2 of alpha_7, alpha_8 (although P = s_7 s_8 acts on that A2 by construction), and not the colour A2 (nodes 1,3): a third A2.
2. The 52 are a MIX: gauge roots and matter of several kinds, not one kind; no single simple property (height, f parity, p_k) characterises them exactly. Not all have f = 0.
3. The 2 roots (0,30) are plus/minus theta-like (a bit +1 or -1 on every tick), kind 'gluon/W-type' (a gauge root), not matter.
4. N = E/Q and alpha*omega are NOT constant on a kind or on a copy (only on a ring), probably not on a colour multiplet or a weak doublet.
5. The charged leptons e, e^c are not at (15,15) and not at (10,20).
6. Reflections s_k do not preserve the classes (they are not conjugations of W).

(Files: run.py -> out.txt (main), run2.py -> out2.txt (extra checks). Both exact integers/Fractions; sys.dont_write_bytecode. Setup copied from run1912; labels via sims/batch9/lib_batch9.py (RB = old labels, reading B; RA = reading A, the tick's frame).)

## new:
1. The classes are fixed by the day sum f = <alpha,b> = 6Y' (reading A) up to f = 0: for f != 0, (E,Q) is a function of |f| alone: |f| = 1 -> (14,16); 2 -> (16,14); 3 -> (15,15); 4 -> (18,12); 5 -> (15,15); 6 -> (24,6). For f = 0 (28 roots) it splits 2 + 6 + 20 into (0,30), (10,20), (18,12). The 52 are EXACTLY the roots with |f| in {3,5} (40 + 12), equivalently the roots whose W-ring has length 10 or 6 (CRY-835's 30/gcd(30,f)); sq = 15 for all.
2. In reading A (tick's frame) the classes are exactly the multiplets: (0,30) = the 2 W (SU(2) gauge roots), (10,20) = the 6 gluons (the colour A2), (14,16) = Q + Qbar (60), (15,15) = L + Lbar (40) + X (12), (16,14) = d^c + dbar, (18,12) = u^c + ubar (30) + the 20 singlets nu^c (an A4), (24,6) = e^c + ebar (the 10). Charged-lepton doublet member (L, Q=-1) and its neutrino (L, Q=0) are BOTH at (15,15); the singlet e^c is at (24,6).
3. The six are an A2 whose centraliser in E8 is E6 (72 roots); orthogonal to alpha_2 and alpha_4 (so s_2 and s_4 fix each of the six); they are NOT (no common root with) A2(7,8) [the family cycle's A2], the colour A2 of nodes 1,3 (old labels), the joint's A3 (0,8,7), A2(0,8), A2(2,4), A4 (1,3,4,2). They are the colour A2 of reading A. W acts on them as a Coxeter element (two rings of 3). The tick without its flip, W s_2 (order 9), acts on the six exactly as W does (s_2 is trivial on them).
4. The two (0,30) are NOT +-theta: they are (1,2,2,3,2,2,1,1) and its negative, height +-14, <alpha,theta> = +-1, f = 0, bits +1,-1,+1,-1,... (period 2), W(a) = -a (ring 2). Orthogonal to the six. Together with the six and the 20: the 28 roots with f = 0 generate A1 + A2 + A4 (SU(2) x SU(3) x SU(5) roots, rank 7 = perp of b).
5. The ten (24,6) = the 10 roots with one bit (+1 or -1) in five ticks, ring 5, generate A5 (30 roots); the hub reflection s_4's root alpha_4 is one of them (bits 1 0 0 0 0 repeating).
6. Reflections: s_4 (node 4, the hub) preserves both the two and the six set-wise; s_1, s_3 preserve the two; s_2 and s_4 fix the six pointwise. No reflection preserves any of the other classes; no reflection preserves all classes. P = s_7 s_8 and C4 do not preserve the six (images in (14,16), (16,14)) and so do not preserve the beat.
7. Signed bits (shares): (0,30): +-1 at 1/2 each; (10,20): -1, 0, +1 at 1/3 each; (14,16): 0 at 7/15, +-1 at 1/4, +-2 at 1/60 each (every root of this class has exactly one bit +-2 per day); (15,15): 0 at 1/2, +-1 at 1/4; (16,14): 0 at 8/15, +-1 at 7/30; (18,12): 0 at 3/5, +-1 at 1/5; (24,6): 0 at 4/5, +-1 at 1/10. Bits of size 2 occur only in (14,16).
8. Ring advance: every root with f != 0 advances the level by exactly +-1 per ring (f*ring/30 = +-1), except 15 roots at (18,12) with f = +-4 and ring 15 -> +-2 (output: per-ring advance -2, 0, 2 for (18,12): ring 15 with |f| = 4 gives 2; ring 5 with f=0 gives 0). The 52 are not flat: net slope f/30 = +-1/10 (40) or +-1/6 (12). Flat (f = 0, level confined to {-1,0} or {0,1}): only the two, the six and the 20.

## reproduced:
run 1917's (E,Q,sq) for all 240 roots (0 mismatches), the class sizes 2, 6, 60, 52, 60, 50, 10, the ring lengths {2:1, 3:2, 5:6, 6:2, 10:4, 15:6, 30:2} and (E,Q) constant on every ring; <alpha,b> = signed sum of bits for all 240 (f of run 1917 agrees; sign relative to run 1917 equals mine); CRY-835's ring law 30/gcd; run 1912's C4 = s_theta s_8 s_7 (as the product: order (7, 8, 0) in the 'first applied first' list, i.e. s_7 first then s_8 then s_theta), order 4; P order 3; b = (3,6,8,15,10,6,3,1).

## Results by question
1. Old labels (reading B), counts by kind per class (cls names are the code's: Higgs_10_6, other_triplet_or_10_6, leptoquark_3_2, room_carrier, W_boson, gluon; matter by name):
 (0,30) x2: Higgs_10_6 x2.
 (10,20) x6: u^c(copy 2), -u^c, d^c(copy 3), -d^c, 2 other_triplet (copies +-2, +-3; charges +-1/3, +-2/3): no lepton, no gauge-named root.
 (24,6) x10: e (copy 1) and -e (copy -1) [matter charged leptons], u (copy 4), -u, 2 leptoquark_3_2, 4 other_triplet.
 (15,15) x52: matter 40 (d 4, d^c 4, e 4, e^c 4 [copies 2,4 and negatives], nu 2, nu^c 2, u 6, u^c 6 and the anti-kinds as listed in out.txt), Higgs_10_6 x4, W_boson x2, leptoquark_3_2 x2, other_triplet x10, room_carrier x2. A MIX (gauge-type, Higgs, leptoquark, quarks and leptons); neutrinos included (nu copy 1, nu^c copy 3 and antis).
 (14,16) x60, (16,14) x60, (18,12) x50: mixed; gluon(old label) 4 at (16,14) and 2 at (18,12).
 Charged leptons (old labels; (E,Q), f, N, alpha*omega):
  e  copy 1 (24,6) f=6 N=4 4/25; copy 2 (15,15) f=5 N=1 1/4; copy 3 (18,12) f=4 N=3/2 6/25; copy 4 (15,15) f=3 N=1 1/4.
  e^c copy 1 (16,14) f=-2 N=8/7 56/225; copy 2 (15,15) f=-3; copy 3 (18,12) f=-4; copy 4 (15,15) f=-5.
  None at (10,20) or (0,30); alpha*omega = 2/9 occurs on exactly 6 roots of 240.
 Reading A: see new:2.
2. Structure (out.txt part 2): (0,30) A1; (10,20) A2, 6 roots, gram -2:3, +-1:6 each; (24,6) generates A5; (18,12) generates A7 (56 roots); (16,14) generates E7 (126); (14,16) and (15,15) generate E8 (240). Each class is closed under negation. Ring lengths: 2 / 3 / 30 / {6:12, 10:40} / 15 / {5:20,15:30} / 5. W^15 negates the two; W^10 and W^6 fix them; W^3 fixes the six; W^10 fixes the 40, W^6 the 12 (of the 52).
3. See new:3. Also <alpha,b> = 0 on the six, <alpha,theta> = -1,0,-1,1,0,1.
4. The 52: f in {-5:6, -3:20, 3:20, 5:6}, sq 15 for all, none with f = 0. Exact characterisations: |f| in {3,5}; ring length in {6,10}; sq = 15. Not exact: a single p_k, <alpha,theta>, height, f mod 2,3,5. 52 + 2 generate E8; 52 + 6 generate E8. No identification of 52 with dim F4 or 2 x 26 found: no structure of F4 or 26 appeared (not tested further).
5. N = E/Q and alpha*omega: constant on every W-ring (23/23) and on every reading-A kind, (kind,Q) and (kind,colour,weak). In old labels: NOT constant on a kind (0 of 16 matter kinds), a copy (0 of 8), electric charge (0 of 9 values); on (kind,copy) constant on 32 of 64 groups (the singlets; none of the 32 colour triplets); on weak doublets (copy, colour wire, Y, BL): N constant on 0 of the 32 doublet pairs, alpha*omega on 8 of them (E <-> Q swaps).
6. See new:7 and the beat: the six have bits (1,0,-1) repeating; shift s with g[t] = pat[(t+s) % 3]: roots (-2,-2,-3,-4,-3,-2,-2,-1): ('+',0); (1,1,1,2,2,1,1,1): ('+',1); (1,1,2,2,1,1,1,0): ('+',2); negatives carry the reverse orientation ('-') with shifts 0, 2, 1 respectively (see out.txt). W moves every shift by +1 (mod 3). W^3 = identity. s_2, s_4 fix each root (shift unchanged). s_8 and s_3 fix 2 of the six ((+,0) and (-,0)); s_7 fixes ('-',1) and ('+',1); s_theta and s_1 fix the two roots with shift 2 ('+',2) and ('-',2). P and C4 take the six out of the class (to (14,16) / (16,14), no 3-beat).
7. The nine reflections (reflection root, class, f = c_k = <alpha_k,b>, ring, storey, mark = Kac label of the affine E8 diagram (a reading of 'mark': marks 2,3,4,6,5,4,3,2 and 1 for node 0, squares sum to 120)):
 s_0 (affine root -theta; theta in the table): (14,16), c_0 = -1 (theta: +1), ring 30, E9, mark 1; bits of theta contain a bit 2 on the last tick.
 s_1: (16,14), c = -2, ring 15, E1, mark 2.  s_2: (15,15), c = -3, ring 10, E2, mark 3 (bits -1 1 -1 1 -1 0 0 0 0 0 repeated).  s_3: (16,14), c = -2, ring 15, E3, mark 4.  s_4 (hub): (24,6), c = +6, ring 5, E4, mark 6 (bits 1 0 0 0 0 repeated).  s_5, s_6, s_7, s_8: (14,16), c = -1 each, ring 30, E5, E6, E7, E8, marks 5, 4, 3, 2.
 Check: sum over k = 0..8 of mark_k c_k = 0 (with c_0 = -1): the marks and the day sums cancel (this is <delta,b> = 0).
 Preserved classes (set-wise): s_1, s_3: {(0,30)}; s_2: {(10,20)}; s_4: {(0,30), (10,20)}; s_0, s_5, s_6, s_7, s_8: none. Each s_k has 126 fixed roots; E-count preserved root by root: s_1, s_3, s_4: 152/240; the others 128/240.

## Predictions: hit and miss
1. Six = A2 ok; "not A2(7,8), not colour(1,3)" ok; (also not A3-joint, A2(0,8), A2(2,4)). The 'third A2' is the colour A2 of reading A with centraliser E6: not predicted.
2. WRONG in part: "no single simple property characterises the 52": |f| in {3,5} (or ring length 6/10) does, exactly; the A-reading gives the multiplet. Right: a mix in old labels; no f = 0.
3. WRONG in part: the two are not +-theta; they are W in reading A (gauge) and 'Higgs_10_6' in old labels.
4. ok (N not constant on kind, copy, colour multiplet or doublet).
5. WRONG in part: e and e^c copies 2 and 4 ARE at (15,15) in old labels (alpha = omega, N = 1); ok that none at (10,20).
6. ok.

## Slips and limits
- First reading of the 'mark': I took mark = Kac label; the instruction did not define it. If 'mark' means something else (e.g. the gate's heat of CRY-?), the column 'mark' is wrong.
- The class-to-multiplet match in reading A is partly by construction: A defines Y' = f/6, so |f| fixes the class for f != 0; what is not by construction is that (E,Q) at f = 0 follows the colour/weak labels (2 W, 6 gluons, 20 singlets) and that the same |f| = 3 and 5 give the same (15,15). Not tested: whether this is forced for other orders of the nine reflections (all done in the standard order STD only).
- Old-label code names (Higgs_10_6, room_carrier, other_triplet_or_10_6) are the label code's, not interpreted here.
- Not tested: relation to run 1915/1916's ring of nine beyond W s_2 acting on the six as W.
- Interpretations (a), (b), (c) are our readings; the computation addresses the structure under them, not whether they are physics.
