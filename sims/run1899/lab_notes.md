# Run 1899: where a root goes on the four links (machine side, whole counts only)

new: (relative to CRY-1022, CRY-1057, CRY-1139, CRY-1202, CRY-1204; nothing found by registry find "level on the links" / "where a root goes") the table of the four whole numbers (L_1..L_4) a root collects when its bit is added on the links, under three schedules, over 240 ticks: how many distinct quadruples, which lattice, who is at (0,0,0,0), and the meeting table (same four levels at the same tick) for all 28,680 pairs.
reproduced: g counts 1, 56, 126, 56, 1 on values -2..2; W^30 = 1 on the 240 roots; W has 23 rings (lengths 30x2, 15x6, 10x4, 6x2, 5x6, 3x2, 2x1); f = <a, b_A> has 28 roots at 0 (CRY-1022's day as a shear by the day vector). Read only the registry lines of CRY-1022/1057/994/1139/1202/1204 (truncated) and not the batch 11/17 notes: what they hold beyond that is unchecked here.

## Searched
registry.py find "level on the links", "where a root goes": nothing. seen.py "day is a shear", "four ticks": CRY-684, MAP-old lines on four ticks, CRY-1022.

## Tested
Levels: start (0,0,0,0); tick t (1-indexed) adds the bit g(W^(t-1) a) = <W^t a, theta> to the chosen link(s). S1: link (t-1) mod 4. S2: all four links. S3: link ((t-1) div 30) mod 4. 240 ticks. Meeting: equal quadruple at the same tick. E8/E12 copied from run1888 (W equals lib_batch9's W_MAT; checked).
Extra check not asked: composing the real E12 matrices T_j on (a, 0) and reading the n-coefficients.

## Predicted (before running)
(1) day change on a ticked link is f; f = 0 roots return daily. (2) roots with equal bit sequence stay together; at most 23 x ring-position classes. (3) a root and its opposite meet only where both are at 0. Mine: distinct quadruples after one tick = 5 (the five bit values); S2 puts every root on the diagonal (L,L,L,L).

## Results (see out.txt)
- Day change is minus f, not f (S2: each link changes by -f per day; S1: the four day-changes add to -f; S3: link 1 by -f in day 1). Prediction wrong in sign.
- S2 and S3: change per day constant (S2 all 240 roots; S3 per 4 days), the 28 f=0 roots are at (0,0,0,0) after every day, and no others. S1: only 10 roots have the same change every day (links shift by 30 mod 4 = 2, so the change repeats with period 2 days); only 2 of the 28 f=0 roots are at zero after one day, 26 after 4 days. Prediction right for S2, S3; wrong for S1.
- No root sits still (all 240 have some nonzero bit on their ring). f=0 roots wander within |L_j| <= 1 (S2,S3: all 28; S1: 26, and 2 reach 8) and come back.
- Distinct quadruples after t ticks, all roots: t=1: 5; S1: 13, 27, 51, 59 (t=2..5), 153 at 15, 127 at 30, 21 at 60/120/240. S2,S3: 5 up to t=10, 7 at 15, 9 at 20, 13 from 30 on. All quadruples ever seen: S1 7707 (generate all of Z^4, no parity or sum condition; sum parity mixed), S2 97 (all on (1,1,1,1)Z, rank 1), S3 425 (all of Z^4 as a lattice, sum parity mixed).
- Together for ever: none. 240 classes of size 1 in every schedule, equal to the 240 distinct bit sequences. Prediction (2) wrong: ring-mates carry the same bits shifted, so on a ring of length n there are n different histories (checked per ring).
- Pairs (28,680): S1 never together at all ticks; 24,759 part and never meet again within 240 ticks, 3,921 meet again (first-return waits 4 to 59 ticks, 4 and 7 most common). S2 and S3: 4,244 never meet again, 24,436 meet again, first-return waits 1 to 29 (1: 11,055; 2: 6,261; 3: 3,592).
- Root and opposite: levels exactly opposite at every tick (all schedules), so they meet exactly when at (0,0,0,0). S1: 86 roots never again after the start; the rest from 1 to 60 ticks of 240. S2,S3: 18 never; 28 meet at every day end; S1: 26 at even day ends, 2 at odd ones.
- Naive accumulation is not the same as composing the E12 ticks: roots whose n-coefficients equal the naive level at t=1,2,3,4,5,10,30,60: 240, 126, 72, 40, 20, 0, 0, 0 (T_j moves the n-part of what an earlier tick wrote; CRY-1057's T_other_link). Everything above is the naive count; the composed one was not tabulated further.

## Slips and limits
Horizon 240 ticks: "never meet again" means within 240. Label readings A and B: all classes are single roots, so there is no class content to read. Lean not run. Nothing here is a result for the map without the second read.
