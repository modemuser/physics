# Run 2944: one rule for the turn of one mirror and of two

An equation chapter (test_flipping_step), new module observer.particles.flipping_step; day_of_sixty.step and mirror_both_ways take the turn from it.

## Searched first

The turn as an area on the coil: ONE-655, body_matrix, one_plane, day_of_sixty. "Half a day takes a state to its weak partner" stands in one_plane.py (run 2929) and was used there for the
shares, not for the step. The mirror's turn delta: run 2940. The step's part on the clock of two, w^2 = 1/2: ONE-678. No record of a step that turns over on the way.

## Tested and why

At one scale all matter with one mirror between its halves is too heavy, the heaviest up quark with two is nearly right. The owner: "the clear pattern in what's left is both about
mirrors. So shouldn't we figure out both at the same time". So one rule for n mirrors was asked for, from the way delta is made.

## By hand

Fifteen ticks: 15 = 0 mod 3 and mod 5, 1 mod 2, so half a frame is the weak mirror. The coil's quarters are half a frame apart, so a step d stands there as d, d', d, d'. The four shifts close pair by
pair. The area is alpha omega <d, d'> in place of alpha omega <d, d>, <d, d'> = |d|^2 - 2 w^2 = 2n - 1.

## Predicted before running

(1) A generation's step keeps delta: held. (2) One mirror delta/2, two 3 delta/2, and additive: held. (3) Ratios inside electrons and down quarks unchanged, one-mirror masses about halved,
the heaviest up quark 6 per cent up: held.

## Results

In the record (ONE-680).

Checks: test_flipping_step 8 of 8; the 66 dependent modules and guards pass but for the four red as before the run (test_numbers, test_one_text, test_order_in_use with
166 cached functions, test_config); none names the new module. Five tests that stated a mirror's old turn were brought to the new one (mirror_both_ways, two_in_one_go, still_turns, own_halves,
mass_in_ticks). Full suite not run.

## Slips

Run 2940 took the turn of a generation's step for a mirror's because both are as long, without going back to how the turn is made.

## Limits

The half mirror in C still has no turn of its own; see the record's open point. The factor left on the electrons, 6 at 10^13 GeV, is one-loop running and a guide.
