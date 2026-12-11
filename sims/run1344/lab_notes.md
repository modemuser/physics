# Run 1344: redo of tower run 745 (charges counted from held states), 28 Nov

## Searched first
`registry.py find` (hypercharge hand latch; counter balanced lone) and `seen.py` (hypercharge counters; "Q = four" latch charge sixths). On the map already: MAT-055 (the sixteen charges from five slots, proven, weights put in), MAT-166 (jobs 3 and 4 are this run), BOT-157, BOT-206, BOT-306 (held states of latch and mutual four, exact), MAT-092, MAT-094 (charges put in), MAT-156. Code: notes/tower-code/runs/run745.py (matches the notebook entry: balanced counters, lone state a half, Y = four + R x latch, Q = four + latch). It is pure arithmetic on labels: it never steps a gate. run696.py and run697.py read; the index line of 745 is not in runs-index.md but the notebook entry (a private notebook, line 3637) matches the code.

## Tested
Latch, mutual three, four, five: all starts stepped (attractors and still states). The union of four + weak latch + hand latch (8 nodes, 256 starts) plus one hub reader node. The E8 hand bit of run 696 (hexagon with chord, 64 starts). Symmetries of the mutual four (24 permutations tried). Counter family (l,l,l,-3l) and (+m,-m) against MAT-055's sixteen. The tower's 16-row table with Q, Y, T3, 6Y, 3Q, compared with MAT-055 as multisets of (Q,Y) and of (Q,Y,T3).

## Predicted before
predicted.md (saved before the first run). Ours: same sixteen and charges as MAT-055; gates supply only held-state counts; weights, 3+1 split and product rule put in.

## Results
Computed:
- Held states: latch 2, mutual three 3, four 4, five 5 (one node on); also a period-2 attractor all-off/all-on (12 of 16 starts for the four). Unjoined product four x latch x latch: 16 held states. A reader NOR(left, down) over the hand and weak latch equals "right and up" on all 16.
- The hand: run 696's E8 bit (hexagon, chord 0 to 3) has two held states 101010 and 010101 with basins 49 and 1; the other 14 starts end on the period-2 cycle all-off/all-on. So it IS a held bit, lopsided 49:1 (prediction 6 was wrong, see Slips).
- Tower table for the sixteen: matches run 745's own typed-in textbook list (a check against the list, not an independent test). 6Y and 3Q are whole for all 16.
- Against MAT-055: the multiset of (Q,Y) of the tower's sixteen equals MAT-055's sixteen EXACTLY if a right-handed state is read as the conjugate left-handed state (charges Q, Y negated); also the triples (Q,Y,T3). Without that reading they differ: tower Q in thirds: six at +2, six at -1, two at 0, two at -3; MAT-055 has -3, three of -2, three of -1, two of 0, three of 1, three of 2, 3. So the tower's sixteen are four kinds x both hands of a particle; MAT-055's sixteen are one hand of particles and antiparticles. Same charges, a different reading of "sixteen"; the match needs the conjugation. Sum of Q and of Y over the sixteen is nought both ways.
- Q reads the four and the latch only (no hand); T3 = Q - Y = (1 - R) x latch reads the latch and the hand only; Y reads all three. T3 does not depend on the four.
Variation (one round):
- Counter family: balanced and symmetric among three nodes leaves ONE free number l: (l,l,l,-3l) (dimension 1, computed from the stabiliser orbits {0,1,2},{3}). With the latch half m = 1/2 put in, scan over twelfths in [-1,1]: only l = 1/6 gives MAT-055's multiset (m = -1/2 is the same table with up and down renamed). l = 1/6 is the same as "the neutrino has Q = 0" (-3l + m = 0), and as the tower's "lone state counts one half" (lone value -3l = -m). So -1/2 and +1/6 are one requirement (a neutral state exists), not two numbers; the unit m = 1/2 is the unit of charge (put in).
- Number of colours n (mutual n+1 with lone -1/2): up-type Q = 1/2 + 1/(2n): 1, 3/4, 2/3, 5/8, 3/5 for n = 1 to 5: only n = 3 gives the thirds.
- Coefficient c in Y = four + c x R x latch: only c = 1 (scan -2 to 2 in halves). Y without the hand product does not match (trivially: without the hand the left and right rows are equal, and that test also drops the conjugation).
- The lone node: any of the four gives the same multiset (all four choices are one net up to relabelling).

## Slips
- Prediction 6 (hand is a phase on a cycle, not a held state): wrong. With the chord as in run 696's code the E8 bit has two still states and basins 49:1; only the other starts end on all-off/all-on. Hand is a held bit as the tower says.
- Prediction 1's side remark gave Q counts loosely (my text said "6 at 2/3 against 3+3..."); the exact counts are above.
- The code's own check compares with a textbook list typed in the same file; I did not count that as a test.

## Limits
- Run 745 steps no gates; my run steps the memories but the charges are still weight tables on held states. The weights are not gate quantities.
- The hub reader reads two memories, which joins them one way; I did not recount held states of every joined placement (job 5, run 696's 12, 9, 10) here.
- Which 3+1 split: the symmetric four cannot make it. A reader wired to node 3 only reduces the symmetry from 24 to 6 (computed); that is what the net can do, but which node it is wired to is put in.
- Charges are textbook structure; no comparison with measurements.

## What it is and is not
It is: the exact count of what the tower's counters need. Gates give held-state counts (2, 4, 2; 16 for the unjoined product) and the S4 symmetry of the four. Balance plus symmetry plus the unit 1/2 plus 'the lone state's up member is neutral' force the weights 1/6 and -1/2 (a neutral state somewhere allows 1/6, -1/6, 1/2 and -1/2; of these only 1/6 gives MAT-055's table; corrected in the read of 28 Nov) (computed over the family, by hand for the linear algebra). It is not: a derivation of the unit, of the 3+1 split, of the product Y = four + R x latch (equivalently T3 = (1-R) x latch: "the right hand's latch is not isospin"), of the hand's role, or of charge as an amount on a link.
