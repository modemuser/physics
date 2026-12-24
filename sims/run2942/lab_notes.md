# Run 2942: matter's mass in ticks, one formula for the nine

An equation chapter (test_mass_in_ticks), new module observer.particles.mass_in_ticks. The central equation is unchanged; this is its closed form for matter.

## Searched first

The halves stand one mirror apart on electron and down quark, two on the up quark: ONE-673. The factors sin(delta) and cos(2 delta): ONE-676. The mass count by the clocks,
for carriers: ONE-677. No record of the step between the halves by the clocks, nor of a closed formula for the nine.

## Tested and why

The owner: "We need to really pin down the mass equation in terms of ticks." What is a mass step on the clocks, and what is left of the mirrors in the formula?

## By hand

A mirror has N = 8 x 2 = 16. If d lies in the span of the twenty mirrors, N(d) = 8 |d|^2, and |d|^2 = 2 n for n mirrors at right angles.
A quarter turn with its delta, n times there and n times back: (z^n + z^-n)/2 = cos n(quarter + delta).
Half of n commuting mirrors there and back keeps 2 cos(45 degrees)^n of the state on itself; with S for the way over, X = S^1/2 + S^-1/2, the way over in (X + T) S (X + T) is 2 + 4 T cos^n + T^2.

## Predicted before running

(1) n is whole, 1, 1, 2: held. (2) One formula for all nine: held for eight at once, and for the ninth with cos(half a quarter)^2 and both empty places. (3) Equal charge and
colour just where the step is whole: held, 126 of 2016 pairs.

## Results

In the record (ONE-678).

Checks: test_mass_in_ticks 8 of 8; the 57 dependent modules and guards pass but for the four red as before the run (test_numbers, test_one_text, test_order_in_use with
166 cached functions, test_config); none names the new module. Full suite not run.

## Slips

None in the run. In talk before it: that the electron's mass has to come from which part of its N = 10 lands on its own half; the step alone decides, N of the halves does not enter.

## Limits

That the up quarks' two lighter ones go by one mirror is read off the equation's joins (two_in_one_go), not found by the formula. Ratios are not judged here.
