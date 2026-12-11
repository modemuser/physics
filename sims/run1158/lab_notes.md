# Run 1158: the hop as a pair event

1/B^2 is "closer to what we found"; 1/B and 1/B^2 remind us of 1+1 and 3+1 at different zoom
levels; on my guess that a hop in space takes a pair.

## What paper one's pair rule is, and a conflict (by hand)
Paper one (Stage2, Stage8): nodes in a cell are born at a rate ~ (bits)^2 and die at a rate ~ (all things)^2 x
nodes; steady state n* ~ (eta/(tau + eta))^2 = omega^2: the ruler (2 omega)^2. A SHARE: if every count in the cell
grows by one factor, n* does not change.
Einstein's swelling world (runs 1153, 1154) has the ruler (2 eta)^2 with eta the COUNT: it grows as the budget
squared. So paper one's node rule, unchanged, gives a boosted world whose ruler does not swell (and that is not
Einstein's: it is a mass fading in fixed space). For the ruler to swell, the things the swelling makes must not
remove nodes. The same pattern as matter not marking the new ticks (run 1154).

## The hop as a pair: the handshake
A hop along a link from cell x to cell y happens with the chance 1/(B_x B_y): one over the budget at the sending
end times one over the budget at the receiving end.
 - Budget one everywhere: every thing hops every step: paper one.
 - Budgets alike: the pace is 1/B^2 (run 1157's second pace), now from two factors 1/B.
 - The same for x -> y and y -> x, so what flows along a link is (count_x - count_y)/(B_x B_y): with budgets alike
   the plain rule is kept.
 - Budgets not alike: the budget itself moves by  B' = B - (avg(1/B) - 1/B): one over the budget spreads. A bump
   of size delta on a budget B0 with the mean's factor c_q decays by 1 - (1 - c_q)/B0^2 a step.

## The local version (ours): node by node
A thing moves one node a step; a cell with ruler (2 eta)^2 holds that many nodes in a row; so a thing leaves its
cell with the chance 1/(2 eta)^2, different from cell to cell. Call what LEAVES a cell in a step its count (that
is what arrives next door, and what matter marks); what SITS in the cell is the count times (2 eta)^2. Then the
counts obey paper one's equations exactly, whatever the dwell, as long as ticks and bits dwell alike. So the
local version keeps paper one's statics. In a swelling world it fails by hand: the things that sit are boosted
with rapidity phi, so the clock moves with phi, but the count of bits goes as the cube root of what sits, so the
budget of the counts moves with phi/3. Clock and budget would need the same rapidity.

## Predictions
H1. Handshake hop, swelling by the boost (h = 0.005, 400 steps, budget grows 7.4 times), matter that marks the
    ticks that were there (run 1154's heat, scaled by what arrives): eta^2 - tau^2 kept in every cell to 1e-10 of its
    largest; clock on the formula to 1e-10.
H2. Same with matter that marks every tick that arrives: the field term of its heat is now right but the budget
    term is B^2 too large; eta^2 - tau^2 is not kept, and grows by more than 5 times.
H3. A bumpy budget, no matter, no swelling, closed box, bump 1% with one wave across 20 cells along each axis:
    it decays by the factor 1 - (1 - c_q)/B0^2 a step, within 1%, for B0 = 1 and B0 = 3 (nine times slower).
H4. Node by node, statics: started 5% off paper one's steady state at random, in the box with the far cells
    held, the counts (what leaves) return to paper one's steady state, the departure falling below 1e-6 of the
    field; what sits in the cells next to the matter exceeds the count by (2 eta)^2.

## Results (pair1158.py; PairHop.lean)
H1. Held: handshake hop with matter that marks the ticks that were there: budget grew 7.389 times; eta^2 - tau^2
    departs by at most 5.9e-14 of its largest; clock on the formula to 6.0e-15.
H2. Held: with matter that marks every tick that arrives it is not kept: 6.8 times its start near the matter,
    2.1 times at 9 to 12 cells (35 times its largest somewhere); clock off by 0.58.
H3. Held: a bump in the budget decays by 0.860239 a step on B0 = 1 and 0.984471 on B0 = 3; the formula gives
    the same six figures; the rates are as 1 : 1/9.
H4. Held: node by node, the counts return from a 5% random start to paper one's steady state: departure over
    the field 2e-1, 1.6e-6, 5e-9, 1.6e-11, 4.9e-14 at steps 0, 1000, ..., 4000. Next to the matter what sits is
    1.3230 times the count, and (2 eta)^2 there is 1.3230.
Lean: handshake_paper_one, handshake_alike, handshake_flow, budget_step, node_rule_is_a_share,
count_ruler_swells, dwell_keeps_shares, node_by_node_pace.

## What it means
The handshake makes 1/B^2 out of two factors 1/B, one at each end of a link, and it behaves: it is paper one at
budget one, it keeps the plain rule, it evens out a bumpy budget at the rate predicted, and the swelling world
comes out of it exactly. So the pace we called closer has a form in ticks and bits, as a pair.
It does not mend the matter: matter that marks every arriving tick still fails (H2), now only in the budget's
term. And it is not paper one's pair rule: that rule makes nodes from pairs of bits and removes them by pairs of
anything, which gives a share and a ruler that does not swell. The swelling world's ruler is the bit COUNT
squared. Three things now say the same: matter must not mark the new ticks, nodes must not be removed by the
new things, and (run 1154) the counts that matter is a steady state of are the unboosted ones. Matter and
nodes belong to the frame the world started in; space's coil is boosted against it.
The local version, a thing moving node by node, keeps paper one's statics exactly (H4), because ticks and bits
wait alike and shares do not see the wait. In a swelling world it fails by hand (clock moves with phi, the
count's budget with phi/3). Not run.
Limits: the handshake is one way to make a pair of 1/B; I have not shown it is the only one, nor derived it from
paper one's node rule. One lattice; statics and the boosted world only.
