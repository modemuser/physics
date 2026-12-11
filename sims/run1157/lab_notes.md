# Run 1157: fixing the transport: how fast may things hop in a world that swells

Run 1156: with paper one's hopping (every thing hops every step) the share of a
cell's new bits that arrive from matter is 1.5 c B, growing with the budget, and passes one at B = 2/(3c).

## By hand, before the run
Let a thing hop with the chance p in a step (the pace), the same in every cell; p = 1 is paper one.
Then the bits that arrive in an empty cell in a step are d = p x lap(eta)/2 (in run 1155's lattice terms,
d = p x lap(eta), lap being two steps of the mean less one), and those made on the spot are g = h tau - d.
FORCED. "A mark is not undone" is g >= 0 in every cell. In the world of matter alone lap(eta) = 48 eta^5 h^2 in
     the continuum's terms, so  p <= tau / (24 eta^5 h).  With eta = tau = B/2 and h = c/B^3:  p <= 2/(3 c B).
     The ceiling falls as one over the budget. p = 1 breaks it at B = 2/(3c). So the pace must slow.
NOT FORCED: how fast, below the ceiling. Two paces with a plain meaning:
     p = 1/B:   as many things leave a cell in a step as at budget one: the links carry what they carried, the
                cells fill up. The share from matter is then (3/2) c for ever: the one pace that keeps it fixed.
     p = 1/B^2: hopping keeps the speed of light as the far ruler measures it (clock over ruler far away is
                1/B^2). The share from matter is (3/2) c / B and dies away.
MUST NOT BREAK: paper one's steady states. With a pace alike in every cell and matter that marks the ticks that
     arrive (p k avg(tau) a step), the lazy step tau <- tau + p (avg(tau) - tau) - p k avg(tau) has the same
     fixed points as paper one's for every p not zero.
The pace does not change how the world of matter alone evolves (that is set by the sum, run 1155); it changes
only how a cell's new bits divide into arrived and made on the spot.

## Predictions (run 1155's states at budgets 1, 4, 16, 64, 128; c = 8.165e-3, 2/(3c) = 81.6)
T1. p = 1: least g/(h tau) over the empty cells is positive up to budget 64 and NEGATIVE at 128 (a mark undone);
    far-cell share 1.5 c B within 1%.
T2. p = 1/B: far-cell share (3/2) c = 1.2247% at every budget, within 1%; g positive in every cell at every budget.
T3. p = 1/B^2: far-cell share (3/2) c / B within 1%; g positive everywhere.
T4. Lean: the ceiling, the two shares, and that the lazy step keeps paper one's steady states.

## Results (pace1157.py; Transport.lean)
budget   p = 1: share, least made    p = 1/B: share, least made    p = 1/B^2: share, least made    ceiling 2/(3cB)
   1     1.2245%   0.9870            1.2245%   0.9870              1.2245%    0.9870               81.65
   4     4.8989%   0.9508            1.2247%   0.9877              0.3062%    0.9969               20.41
  16    19.5959%   0.8040            1.2247%   0.9877              0.0765%    0.9992                5.10
  64    78.3837%   0.2162            1.2247%   0.9878              0.0191%    0.9998                1.28
 128   156.7673%  -0.5677            1.2247%   0.9878              0.0096%    0.9999                0.64
("least made" = least of g/(h tau) over the empty cells.)
T1. Held: p = 1 positive to budget 64, negative at 128; share = 1.5 c B to 2e-4.
T2. Held: p = 1/B: share 1.2247% at every budget (1.5 c = 1.2247%); g positive in every cell.
T3. Held: p = 1/B^2: share = 1.5 c / B; g positive.
T4. Held: pace_ceiling, pace_ceiling_dust, paper_one_breaks, links_carry, share_links, share_light, lazy_steady.

## What it means
Forced: in a world of matter alone that swells, things cannot go on hopping every step. "A mark is not
undone" caps the pace at tau/(24 eta^5 h), which falls as one over the budget; paper one's pace of one breaks the
cap at B = 2/(3c) and from there on would need space to unmake bits.
Not forced: the pace below the cap. p = 1/B (the links carry what they carried; cells fill up) keeps the share
of a cell's new bits that came from matter fixed at (3/2) c for ever. p = 1/B^2 (far light's speed) lets it die.
Paper one's steady states are untouched by any pace alike in every cell, with matter marking what arrives.
The pace changes nothing about how the world swells; only the division of a cell's new bits.
So the transport is fixed in the sense that the fault is located and bounded; it is not fixed in the sense of
one pace being singled out. What would single it out is not known to me: it would have to be something that
can tell arrived bits from bits made on the spot.
Limits: the cap p <= 2/(3cB) depends on c, the matter's density; a pace that is a function of the budget alone
stays under it for dilute matter (1/B needs c <= 2/3) but not for any density whatever. States at instants
again, world of matter alone, one lattice.
