# Run 1232: two unequal bodies at rest: do their pulls on each other cancel?



**Searched first.** `ForcedSource` (17 Nov, proven): for point bodies the pulls add to nothing for every arrangement exactly when what a body writes is in fixed proportion to how its energy changes with the field. `WriteAndTick` (the rules for what a body writes). Runs 1049, 1225 (two bodies with a field in time; alike bodies). No run of unequal bodies under different rules of writing.

**Tested.** Eight links, box 56. Two packets of width 4, 16 apart, at rest, a heavy one (A) and a light one (B). The field at rest that fits what they write, for four rules: the static cell μ(1 − u); far mass by mass times clock μ/(1 + u); one mark a bounce μ(1 − u)/(1 + u); the forced amount μ/(1 + u)². The pull on a body: its mass times the clock's slope across it (a body at rest has energy mass times clock). Two measures of that slope: by steps of the clock across links; by the clock's slope in the field at the place times the field's step.

**Predicted before.** (1) Equal bodies: cancel under all four. (2) Forced: cancel, up to the net's coarseness. (3) One mark a bounce: do NOT cancel; second order in the field; a few per cent at a field of 0.2. (4) Static and far mass: miss at first order.

**Results** (sum of the two pulls over their mean size).
| | field at A, B | static | far mass | one mark a bounce | forced |
|---|---|---|---|---|---|
| equal (control) | 0.020, 0.020 | 0 | 0 | 0 | 0 |
| weak | 0.0066, 0.0025 | −0.0024 | −0.0024 | +0.00002 | −5e-11 |
| medium | 0.031, 0.012 | −0.011 | −0.011 | +0.00047 | −8e-11 |
| strong | 0.069, 0.026 | −0.023 | −0.026 | +0.0023 | −9e-11 |
(second measure; the control cancels to 1e-16.)

By steps of the clock across links the forced amount leaves +0.0002, +0.0009, +0.0019: the net's coarseness for a packet four wide (it goes as the field, and is there for every rule). The second measure takes it out.

**All four predictions held.** One mark a bounce misses by the square of the field (×22 for ×4.7 in field, ×4.8 for ×2.2). My figure by hand, (1 − u_B²)/(1 − u_A²) − 1 with the packets' mean fields, is about twice the measured one (0.0041 against 0.0023): right order, not the size. The fields reached are smaller than I meant (0.07, not 0.2): the packets are wide.

**What came out besides** (`WriteAndTick.one_mark_is_forced_in_rapidity`, `rate_is_exponential_of_what_adds`). The rate and the forced amount differ by 1 − u², which is the step of the field u for a step of the rapidity φ (u = tanh φ, clock e^{−2φ}). So one mark a bounce keeps momentum exactly if, and only if, what the marks add up to is the rapidity, not the field u.

**Slip.** The first go used only the first measure and so showed the forced amount missing by 0.2%; one corrected go added the second measure.

**Limits.** At rest only, at the first instant (the field has not begun to move); one distance, one width; the pull taken from "energy is mass times clock", not from a body's own steps.
