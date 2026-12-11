# Run 1331: the three thirds with quaternion amounts (BOT-339)

## Searched first
`registry.py find` (thirds, quaternion, order; rotor, hand, unit, turn) and `seen.py` (noncommuting, turns, thirds): nothing
on the map answers it. Related: BOT-339 (presumed fixed order), BOT-103 (a chi is a quaternion), QUA-127, QUA-129 (thirds
commute for amounts in a commutative ring, hostile read piece 3), TickAsRounds.rounds_commute (integers).

## Tested
The eight amounts of a place are quaternions (4 integers each). A round is the integer matrix of TickAsRounds (round1..3).
A third = a round, then a turn: multiply every wire on the left by a unit, on the right by a unit, or both.
Count how many distinct ticks (32x32 integer matrices) the six orders of the three thirds give.
Cases: (S0) no turns; (S1) left turns i,j,k; (S2) right i,j,k; (S3) conjugation by i,j,k (left u, right u^-1);
(S4) every mixed assignment of L/R and units from {i,j,k}; (S5) a different unit per wire (left), 300 draws, seed 1331.
i, j, k as the turns is a candidate put in, not the map's.

## Predicted before (saved before the first run)
S0: 1 tick (integer coefficients are central). S1: 2 ticks, the cyclic orders (kji=1) one, the others (ijk=-1) the other,
differing by the overall sign -1. S2: 2 ticks likewise. S3: 1 tick (+-1 invisible in a conjugation).
S4: 1 or 2 or more depending; to be read off. S5: generically 6 different ticks (turns on single wires do not commute
with rounds that mix wires).

## Results / Slips / Limits
See results.json and the end of this file (filled after the run).

## Results (computed, integer quaternions, 32x32 integer matrices, all six orders)
- S0 no turns: 1 tick. As predicted.
- S1 left i,j,k: 2 ticks. The cyclic orders (1,2,3; 2,3,1; 3,1,2: product kji = +1) are one tick; the others (ijk = -1) are one tick; the two differ by the overall sign -1.
- S2 right i,j,k: 2 ticks. S3 conjugation by i,j,k: 1 tick.
- S4 all 729 assignments (L, R or conjugation, unit i, j or k, per third): 141 give 1 tick, 588 give 2, none more. (Left only with the same unit three times: 1 tick; any two different units: 2.)
- S5 a different left unit (from +-1, +-i, +-j, +-k) on each wire, 300 draws, fixed seed 1331: all 300 give 6 different ticks.

## Slips
None in the run. (Lean: first compile had my own plumbing errors, fixed.)

## Limits
Uniform turns only for S1 to S4; the per-wire case is a sample, not a count of all assignments. i, j, k is a candidate put in.

## What it is and is not
It decides BOT-339's quaternion question for the place's rounds. It does not say which turn a third carries, nor relate to the body's walk (DiracWalk).
