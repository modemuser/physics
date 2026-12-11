# Run 1471: the three mirrors on the body's walk, in places

## Searched first
As run 1470, and: WAL-087, WAL-088 (the mirror branch writes with the other sign; it is the rule with the clock
backward), WAL-086 (a body writes sin m cos k / sin E of its squares, the slope of its phase in the turn),
WAL-187 (`ReplayByQuarterTurn`), BOT-254 (conjugation is flipping the imaginary wire), QUA-127 (the cubic -2xyz
belongs to the order), `FixedOrderHand` and its hostile read `notes/nuts/second-read-fixed-order.json` (run
backwards the walk has the thirds reversed AND every hop reversed; the 24-of-48 table is for the law, not the
step), run 1283's lab notes ("chiral symmetry ... Gamma U_s Gamma = U_s^-1, because hand 2's move is the inverse
of hand 1's": the swap of the two χ reversing the step was SEEN there, for a slab in the symmetric frame),
WAL-166. Not found: the swap read as the walk's time mirror on any net with any turn field and link phases; a
table of what each mirror does to the order and to the writing; the product of the three.

## Tested
The map's walk (`DiracWalk.latticeStep`) on a torus 6 x 6 x 6, order of thirds s = + (x, y, z as it stands) and
s = - (reversed), with a flip angle that may differ from place to place, phases on links, a phase a tick at
each place (a potential). Three mirrors as maps on the amounts:
- Pi: every place to its opposite, amounts untouched;
- Gam: the pair's two χ exchanged, then the flip (a mirror of the pair's plane; it is its own inverse);
- Kj: every amount conjugated with its spin turned over (χ to χ j; a + j b to -conj(b) + j conj(a)).
T1. Gam U Gam = U undone, for a random turn field and random link phases; with a potential V, against the walk
    with -V. T2. Kj U Kj^-1 against Pi U' Pi with U' in the background moved to the opposite places, link
    phases and potential with either sign. T3. For the eight products of Pi, Gam, Kj (even turn field, no
    phases): is g U_s g^-1 equal to U_s, U_s undone, or U_(-s) or U_(-s) undone up to a fixed turn of the pair.
T4. The writing w = slope of the phase a tick in the turn (dE/dmu), on plane waves: its formula, and its sign
    after each of the eight products. T5. The law at p and at -p.
Random numbers only as settings (seed 1471).

## Predicted before (saved before the first run)
T1: exact to rounding for any turn field and any link phases; with a potential exact against -V and not
    against +V.
T2: exact for U' = the same order, turn field at the opposite places, link phases MINUS the carried-over ones,
    potential -V at the opposite places (the opposite charge in the inside-out background); the other three
    sign choices fail.
T3: two signs. s (order) is flipped by Pi and by Kj, kept by Gam. "Undone" (t) only by Gam. So: 1 and Pi Kj keep
    the step; Gam and Pi Kj Gam give the step undone; Pi, Kj give the other order; Pi Gam, Kj Gam the other
    order undone.
T4: w = sin(mu) r / sin(E) on the branch e^(-iE); w is flipped by Gam and by Kj and kept by Pi: so w flips for
    Gam, Kj, Pi Gam, Pi Kj and is kept by 1, Pi, Gam Kj, Pi Gam Kj.
    Then the only products that keep both the order and the writing are 1 and Pi Gam Kj: all three together.
T5: the phases at p and -p differ (QUA-127), so no single mirror that reverses every momentum is a symmetry.

## Results (computed; `results.json`, torus 6^3, three random starts, random turn field in (-1.2, 1.2), random link phases, random potential)
T1. Gam U Gam U = 1 to 1.3e-15 with a turn field and link phases, for both orders (1.8e-15). With a potential
    V: exact against the walk with -V (1.9e-15), not against +V (5.7). The bare exchange of the two χ without
    the flip does not do it (4.6). As predicted. (Also proven: `ThreeMirrors.gam_reverses`,
    `time_mirror_in_places`, without link phases and potential.)
T2. Kj U Kj^-1 = Pi U' Pi exactly (0.0) for U' = same order, turn field at the opposite places, link phases
    minus the carried-over ones, potential -V at the opposite places; the three other sign choices and the
    other order fail (5 to 7). As predicted. (Proven without phases: `ThreeMirrors.flipConj_latticeStep`.)
T3. The eight products (even turn field, no phases), g U g^-1 is:
    1: same order. Pi: other order (pair turned a quarter). Gam: same order, undone. Kj: other order (pair
    turned a quarter). Pi Gam: other order, undone. Pi Kj: same order. Gam Kj: other order, undone.
    Pi Gam Kj: same order, undone. As predicted.
T4. The writing is w = sin(mu) r / sin(E) (6e-16; against a finite difference of the phase in the turn 5e-7),
    and in places it is twice the imaginary part of the meeting of the pair's two χ, summed over places, over
    the squares (ratio 1.0). After a mirror: kept by 1, Pi, Gam Kj, Pi Gam Kj; reversed by Gam, Kj, Pi Gam,
    Pi Kj (four momenta, ratio +-1.0 to nine digits). As predicted.
T5. The phases at p and -p differ by up to 0.52 (mu = 0.6, |p_i| < 1); the phases at p equal those of the
    other order at -p (4e-16).

So two signs: the order s (flipped by Pi and by Kj) and the writing w (flipped by Gam and by Kj). Of the eight
products only 1 and Pi Gam Kj keep both.

## Failed predictions
None.

## Slips
None found. The exact 0.0 in T2 is because both sides do the same arithmetic in another order of places.

## Limits
One torus, one seed, three starts; identities checked as maps on random states, not for every state (the two
main ones are in Lean). The products are classified against a short list of candidates (same or other order,
done or undone, pair untouched, turned a quarter or exchanged). Nothing about quarter turns of the net or
diagonal mirrors at the level of the step (the 24-of-48 table is for the law only).

## What it is and is not
A check of operator identities on the borrowed walk. Calling Pi the hand, Gam time reversal and Kj the
antimatter mirror is naming. The walk and its order are put in (QUA-005, BOT-339).
