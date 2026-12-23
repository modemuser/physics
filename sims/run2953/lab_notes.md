# Run 2953: matter's mass is a row of brackets of one kind

An equation chapter (test_row_of_brackets), new module observer.particles.row_of_brackets; the central equation computes C by it on charged matter (each_way_half, still_turns._table takes a C for each turn), day_and_height uses its closed form.

## Searched first

Run 2946 (C the mean of two cosines), run 2947 (polynomials in polynomials), run 2940 (the mirror there and back). No record or code has C as a product.

## Tested and why

The owner: the one equation is a nested polynomial; split it better, so that each layer says where it comes from and layers can go.

## By hand

2 cos x + 2 cos y = 4 cos((x + y)/2) cos((x - y)/2), with x the step's turn and y half the mirror's. On the matrices R Q = V^2 and R Q^-1 = s^2, if V and s commute. A step back done twice is a step on, three steps being none.

## Predicted before running

All nine masses as before: held, to 1e-15. That V and s commute for every turn: FAILED, they do for the turns that join a charged particle's own halves; for the neutrinos' they do not.

## Results

In the record (ONE-689). The equation's masses do not move; the first put-in is shorter; the neutrinos keep the sum.

Checks: nine red before the module was there, then nine green. The touched tests around the equation green. The guards test_config, test_numbers, test_one_text and test_order_in_use fail as before this run, test_numwatch too, which lists the new module's empty list of put-ins with all the others.

The full level 1 suite ran on 892f676c, the commit before: 443 modules, 425 green, 18 red, against 402 of 420 on 22 Dec with 18 red. One new red, test_second_join: a target lost on 22 Dec when quark masses came to be compared at one scale; now an expected failure, ONE-633 corrected. One red gone, test_layout_names.

## Slips

The inverse was first taken as the conjugate transpose; the bracket's basis is not orthonormal, and nothing agreed. The angle of what two mirrors leave was first off by 1e-8, the arc cosine near one; what nothing turns is now put at nought exactly. Run 2935 did not run test_second_join, which reads its window through two other modules.

## Limits

No put-in is gone: five as before. The form is new, the content the same.
