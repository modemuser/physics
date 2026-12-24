# Run 2952: the day gives the angle, the second loop the height

An equation chapter (test_day_and_height) and a ratio chapter (test_day_and_height_ratios), new module observer.particles.day_and_height, new data module physics.data.quark_masses. Two rules beside the central equation; the equation is unchanged.

## Searched first

ONE-668 (the SU(4) of gluons and X, the tetrahedron), ONE-669 (the loops' plain sums), ONE-635 and ONE-641 (three to the power J), ONE-679 (a body is its own two halves), ONE-687 (colour at a third). No record turns the day by the X, uses a height on the up quarks, or extends Koide's relation to two mirrors.

## Tested and why

The owner: a third on the strange quark must be balanced by a three, and there is a three thirds as well; put it into code and tests, then look where it comes from.

## By hand

A turn along J only moves delta, and no delta changes the sum of the masses over the squared sum of their roots, 2/3 with one mirror each (measured on the down quarks 0.742). A direction added on reads the same J in all kinds and would spoil the leptons. A power h^(-J) is balanced by itself, J adding up to nought. The extended relation: T_k = 2 cos(delta + k/3 turn) add up to 0 and their squares to 6, so with x_k = a (stay_k + T_k) the sum of (x_k/a - stay_k)^2 is 6.

## Predicted before running

From the scratch scripts: 2/9, 2/9, 12/49; ratios 571, 265.5, 23.0, 50.5: held. That top to charm would hit: FAILED with the sharper value 271.3 +- 2.8. The extended relation on measured masses was not predicted.

## Results

In the record (ONE-688).

Checks: sixteen red before the module was there, then nine green in the first chapter, three green and five expected failures in the second. test_a_third_of_colour, test_one_formula, test_tetrahedron, test_whole_body, test_targets and test_sides green. The guards test_config, test_numbers, test_one_text, test_order_in_use, test_cache and test_numwatch are red as before the run; of them only test_numwatch names the new module, for its lists of put-ins, as it does for every module of the branch. Full suite: see the plan, run on the commit.

## Slips

Counting the angle from what electron and down quark share alone was tried first and gives 0.24 and 0.2496, not 2/9. The first value used for top to charm, 267, was a scratch number; the data module has a published one.

## Limits

Both rules were found with the measured ratios in sight. The errors of ratios are added in quadrature from the abstracts' and the table's printed errors, without their correlations. FLAG 2024 could not be read and is not used.
