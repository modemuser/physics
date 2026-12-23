# Run 2936: the generation step picks the second loop's mirror, and half that loop joins the up quarks

An equation chapter (test_half_loop), built into the second loop (one_exchange, tick_brackets) and named in the central
equation's text (one_formula). No mass in the equation changes.

## Searched first

Which of the five mirrors comes in was open (ONE-660); the order picks neighbours and drops out (ONE-661). One up quark without
a mass at first order: CRY-1114, CRY-1168, ONE-624, ONE-643, ONE-671. A generation joined with itself by a lifted mirror: CRY-1632,
with sectors chosen by hand. None on half the second loop, or on the generation step deciding between the five.

## Tested and why

What acts leaves the generation step still: the equation's second put-in, so far asked of the eight turns only. Here it is asked
of the mirror that comes in as well. And: the lightest up quark has no join in the equation, so where in the machine is there one.

## By hand

In the span of the twenty mirrors (D5) a left up quark at the ring's place i is +e_i, its own right half -e_i, the generations at
i = 1, 2, 3. The neutrinos' mirrors stand in e_i + e_j, the steps of the generations in e_i - e_j.

A turn that moves only the three places and commutes with the generation step turns round (1, 1, 1), and that is the still mode:
no product of such turns takes it to its right half (checked in scratch, 20 random products, 2e-16). Through a place without a
generation it can be done: two of the eight that commute, sum (e_i - e_4)/sqrt3 and sum (e_i + e_4)/sqrt3, take the still mode over by
sin(t_1) sin(t_2), and only it.

The five mirrors that can come in are e_i + e_j for neighbours of the walk. The generation step fixes e_4 and e_5 only, so it leaves
e_4 + e_5 still and no other. The loop then goes e_1 -> e_3 -> -e_5 -> -e_2 -> -e_1 and e_4 -> -e_4; at twelve ticks colour's three
and the round of eight give e_i -> -e_i at four places, the three generations among them.

## Predicted before running

(1) One of the five commutes with the generation step, and it is the electron's own mirror: held. (2) The charge, the mirrors,
colour's ticks and all masses stay as they were: held. (3) At tick 12 all three modes of the up quark go over whole and the
generation step is left still: held. Not predicted, said to be unknown: where the left electron and down quark go.

## Results

In the record (ONE-672). The left electron and down quark go, at tick 12, to states of their own charge outside the three
generations. After sixty ticks the day is home and the second loop at its half. The empty places are neighbours in four of the eight
orders of the ring's mirrors, the package's among them.

Checks: 37 dependent test modules and test_targets, test_sides, test_introductions, test_ansatze pass. Red as before the run:
test_numbers, test_one_text, test_order_in_use (cached functions not keyed by the tick: 167, was 168).

## Slips

The package had taken the first of the five, which is not the one the step leaves still; no result rested on which.

## Limits

How the equation counts a turn that comes once in a loop is not said. At full strength the join would make this quark the
heaviest, so a size is owed; whole turns give no small angle. Every up quark has a mass (measured 2.16 MeV) stands as an expected
failure. That the weak mirror is the one exchanged is still put in.
