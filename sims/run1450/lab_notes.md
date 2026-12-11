# Run 1450: is the square the only share the event of two keeps, on whole counts? (top-down bridge, 28 Nov)

Part of the top-down attack on BOT-131 (notes/nuts/top-down-bridge-2026-11-28.md). The amounts
level says: a wire's share is its square (QUA-022, BOT-009, proven there for sums of powers and
polynomials of a real amount; "that what is counted is a sum of powers at all" is that record's
open debt). Here the same question on the bridge's own numbers: whole signed counts on bundles
of wires (TopDown/Bridge/SignedCounts), where the event of two is copies and a row of NOTs and the wires
double.

## Searched first

- `registry.py find`: "top down requirements", "Gleason share rule square", "view from inside
  homomorphism", "quadratic reading meeting", "squares forced", "square share kept", "pair grid",
  "fan-out clone", "exclusive mark one source", "saturated exclusive port", "place rule wiring
  bundles copies", "three doublings tick layers". `seen.py`: "squares forced", "requirements
  bridge", "parallelogram".
- Found: BOT-009 / QUA-022 (TopDown/Rule/SquaresForced: only the square among sums of powers and
  polynomials, real amounts); BOT-310 to BOT-313 (signed counts, the doubling, the pair grid, the
  two-slit count, whole-number turns); BOT-330, BOT-332 (marks; one mark for one source open);
  QUA-133 (no cloning, and fan-out with the grid clones). Nothing on the map states a list of
  requirements from the top, a share rule on whole counts without the polynomial assumption, or
  what a share may depend on besides the count.
- Names free: sims/run1450, sims/run1451, Physics/Bridge/TopDown*.lean, notes/nuts/top-down-bridge-*.

## Tested

A share rule s gives a number to a bundle. It is KEPT by the event of two if for all bundles A, B
of W wires: s(A) + s(B) = s(A ++ B) + s(A ++ NOT B) (the two outputs have 2W wires each).
NOTHING: a balanced bundle has share nought.

- Part A (the share depends on the bundle only through its count n and its number of wires W):
  unknowns s(n, W) for every count a bundle of W wires can hold (|n| ≤ W, n and W of one parity),
  W = W0·2^k, W0 = 1, 2, 3, k = 0..4. Exact rational linear algebra: the dimension of the space of
  kept rules, with and without NOTHING, and whether every kept rule is c·n²/W.
- Part B (the share may depend on the whole pattern, wire by wire, in order): unknowns s(pattern)
  for every pattern of W = 1, 2, 4, 8 wires (and from W0 = 2: 2, 4, 8). Dimension of the kept
  rules with NOTHING; the same projected on the levels below the top one (the top level is only
  constrained from below); then with the extra demand that s does not change when the wires of a
  bundle are reordered.

## Predicted before (saved before the first run)

- A: with NOTHING the kept rules are a line: s = c·n²/W, dimension 1, for each W0. Without
  NOTHING dimension 2 (the square and a fixed number). By hand before the run: m = 0 gives
  s(n, 2W) = s(n, W)/2, then the parallelogram law, which on whole numbers forces n². The run
  tests that the bundle's limits (|n| ≤ W, parity) do not open a gap in that argument. I am less
  sure at W0 = 1 and 3, where the lowest level has no balanced bundle.
- B: NOT a line. By hand: a quadratic form in the wires' signs is kept when its two diagonal
  blocks at 2W are half the form at W, and the cross block is free; NOTHING at W = 4 leaves
  two free numbers beside c: s = n²/4 + 2t(s1 s3 − s2 s4) + 2u(s1 s4 − s2 s3). So I predict the
  kept rules restricted to W ≤ 4 have dimension at least 3 (if they extend to W = 8; I guess
  they do), and that order-symmetry brings it back to 1.
- If B comes out as predicted, "the share is the square of the count" needs the bundle to be a
  bag (no order among a link's wires) as a named requirement.

## Results (computed, exact fractions; run.py, results.json)

Part A, the share a function of (count, wires), every count a bundle can hold, five levels:

| lowest level W0 | wires up to | unknowns | equations | kept rules with NOTHING | without NOTHING | n²/W kept |
|---|---|---|---|---|---|---|
| 1 | 16 | 36 | 123 / 119 | a line (dimension 1) | dimension 2 | yes |
| 2 | 32 | 67 | 409 / 404 | 1 | 2 | yes |
| 3 | 48 | 98 | 863 / 859 | 1 | 2 | yes |

So on the bundle's own limits the only kept share with nothing at nought is c·n²/W; without
NOTHING a fixed number may be added. As predicted. (Lean, for s on all whole numbers at every
level: `TopDown/Bridge/TopDownRequirements.share_is_square`.)

Part B, the share a function of the whole pattern in order:

| levels (wires) | order read? | unknowns | equations | kept rules | of them seen below the top level |
|---|---|---|---|---|---|
| 1, 2, 4 | yes | 22 | 28 | 5 | 1 |
| 1, 2, 4, 8 | yes | 278 | 354 | 79 | 3 |
| 2, 4, 8 | yes | 276 | 350 | 79 | 3 |
| 1, 2, 4 | no (a bag) | 10 | 15 | 1 | 1 |
| 1, 2, 4, 8 | no | 19 | 41 | 1 | 1 |
| 2, 4, 8 | no | 17 | 37 | 1 | 1 |

"Seen below the top": the top level is constrained only from below, so its freedom says little;
the number that counts is the dimension of the kept rules restricted to the lower levels. With the
order read it is 3 at wires up to 4 (inside a net going to 8): the square and two more, exactly
the two found by hand before the run, s = n²/4 + 2t(s1 s3 − s2 s4) + 2u(s1 s4 − s2 s3) (checked
for three choices of t, u: kept from W = 2, nought on all six balanced patterns; at t = 1/8, u = 0
never below nothing, least value 0). With the bundle a bag: 1, the square.

Predictions: A held. B held, and the "at least 3" came out as exactly 3.

## Slips

- The first version used sympy's rank on sparse matrices; it had not finished after five minutes
  and was stopped before printing anything. The rank is now an exact elimination over fractions
  written in run.py (7 seconds). No result had been seen before the change; one round.
- With levels 1, 2, 4 alone the two extra rules do not show below the top (they live at W = 4,
  the top there). They show once W = 8 is added. Not a failed prediction, but the table needs
  both rows to be read rightly.

## Limits

- Wires up to 48 (A) and 8 (B). B was not run to 16 wires (65536 unknowns): whether the three
  rules at W ≤ 4 all extend past 8, and how many there are at W = 8 inside a net to 16, is not
  counted. By hand the quadratic family extends to every level (the cross block is free).
- "Kept by one event of two for every pair of bundles" is the only demand; the place rule, turns
  and anything in time are not in the test.
- The share is taken to be a number with fractions for values; nothing here says a share is a
  frequency of marks.

## What it is and is not

It is: the small case of "the share must be the square" on the bridge's own numbers, with no
smoothness or polynomial form asked (BOT-009's open debt, closed for whole counts in this class),
and a counted example that the class matters: if a link's wires are read in order, other shares
are kept too. It is not: a derivation of Born's rule (that the share is what is seen), nor a
reason from the machine why a link's wires have no order.
