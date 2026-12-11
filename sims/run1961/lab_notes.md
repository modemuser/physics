# Run 1961: the five χ asked further

Follows run 1960 (CRY-1624: the day vector is the sum of five roots, one per place). Searched first: as run 1960; CRY-1509 (the class
of counts is a function of |f|), CRY-1558 (the reader θ), CRY-1470 (nodes 7, 8 and the affine node).

## Tested and predicted
(1) what the six further roots are (no prediction); (2) one χ as the reader: predicted that five ticks of <W^t α, χ_1> give the day
sum, because the tick carries the five round; (3) the five as mirrors: predicted order 6 (five roots pairwise +1 are an A5);
(4) the five in the old labels (no prediction); (5) the classes of counts as products with the five: predicted that the kind is
the number of χ a root meets.

## Results (out.txt)
(5) held, and is the main thing: every root has products in {0, -1} or in {0, +1} with the five (movers one of each, the five
themselves a 2), and the number it meets is its kind: 0 the gluons and the W (8); 1 the quark doublets (60); 2 the down-type
antiquarks (60); 3 the lepton doublets (40); 4 the up-type antiquarks (30); 5 the twelve X; the five themselves and their opposites
(10: products 2, 1, 1, 1, 1, day sum 6); the 20 movers meet one with +1 and one with -1 (day sum 0). So |f| = how many of the five
a root meets, and the class of counts follows (CRY-1509).
(1) the six further roots are six of the twelve X (day sum -5); mutual products 1 (9 pairs) and 0 (6 pairs).
(2) held: for all 240 roots sum over five ticks of <W^t α, χ_1> = -f(α); over thirty ticks 6 f. θ is a quark-doublet root at place 4;
<θ, χ_k> = (0, 0, 0, -1, 0); θ + χ_4 is a root.
(3) held: order 6 in all 120 orderings; two of the mirrors make order 3. The product does not commute with the tick. The roots
perpendicular to all five are exactly the 8 gluon and W roots.
(4) carried to the old labels' frame the five are α_5, α_5 + α_6, α_5 + α_6 + α_7, α_5 + α_6 + α_7 + α_8 and that plus the affine node
(minus the highest root): node 5 and the partial sums along the arm 6, 7, 8, 0. In the old labels four of them are the e^c of
generations 1 to 4 and the fifth (α_5 alone) has no generation.

## Slips
A leftover line in the script computes an unused counter; harmless.

## Limits
Tick's-frame labels for the kinds; the old-label statement is through run 1937's element. Not in Lean.
