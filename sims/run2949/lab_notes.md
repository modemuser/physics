# Run 2949: a count over pairs of ticks

An equation chapter (test_pairs_of_ticks), new module observer.particles.pairs_of_ticks; day_of_sixty.step takes the turn from it.

## Searched first

The body matrix and its determinant: ONE-664. The path round the coil: ONE-666, corrected the same day. Even and odd ticks as two sides: ONE-247, ONE-248. No record writes the angle over pairs of ticks.

## Tested and why

Run 2930 gathered all ticks of one quarter before going round, and without the gathering the path does not turn by delta. The owner asked how even less odd was arrived at, and for a product of the two shares without an order.

## By hand

The step of tick t is g(t) J^t e. Two steps at the same or at opposite quarters span nothing, an even and an odd one the area g(t) g(t'). Squared and added over all pairs that is
(sum of the even squares)(sum of the odd squares). In general, for M = sum of s s^T, det M is the sum over pairs of (s x s')^2: Cauchy and Binet. The steps close after sixty ticks because g returns after thirty and J^30 = -1.

## Predicted before running

No mass moves: held. The count gives delta in any order: held (seen in a scratch script before the chapter was written).

## Results

In the record (ONE-685).

Checks: test_pairs_of_ticks 7 of 7, all red before the module was there. Of 74 dependent modules and guards 70 pass, and the four red are those red before the run (test_config, test_numbers, test_one_text,
test_order_in_use with 166 cached functions); none names the new module. Full suite not run.

## Slips

That run 2930 gathered the ticks was said to be nowhere in the notes; hub_ticks.py (run 2927) says that the two kinds of tick are summed first.

## Limits

The count of put-ins is the same. The path at least turned by an area, as Weyl's relation has it; that the turn is the areas' squares is put in.
