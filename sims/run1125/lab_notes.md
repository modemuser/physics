# Run 1125: the rule in field times flow in time, and its balance of momentum (2026-11-20; probing)



By hand. One energy shared by the field U and the three offsets F:
   E = (1/8g) sum over cells of U x [ (15/8) sum_ij (D_j F_i)^2 - (7/4) ( sum_ij D_iF_j D_jF_i - (sum_i D_iF_i)^2 ) ],
D the difference over two cells either way. Rules in time, each field with its own strength:
   U(t+1) + U(t-1) = 2 avg U + 2 g  (-dE/dU),          F_i(t+1) + F_i(t-1) = 2 avg F_i + 2 g_F (-dE/dF_i),
g_F = -4g. At rest and to second order the F rule is run 1124's
   lap F - (15/4)(g.grad)F + (7/2) g_j d_i F_j - (7/2) g_i div F = 0
(plus a term U lap F, of third order at rest: the flow's own waves read U through their links).
What the flow writes into the field: -dE/dU = -(1/8g)[(15/8)|grad F|^2 - (7/4)(d_iF_j d_jF_i - (div F)^2)]:
a flow that varies from place to place is a source of the field.
Momentum of a field X with strength g_X is -(1/2g_X) sum X(t+1) dX(t); with sources -dE/dX for all of
them the total changes by the sum over cells of d(E's density) = 0.

## Predictions (64^3, g = 0.3, a moving lump of U of height 0.3, three smooth lumps of F of height 0.05, 40 steps)
K1. Momentum of U alone and of F alone each change by more than 1e-6 of U's momentum; their sum is constant
    to 1e-10 of it (not to rounding: the energy's differences are over two cells, the momentum's slopes are
    taken through the box's waves).
K2. With what the flow writes into U left out: the sum changes by about as much as F's momentum does.
K3. Nothing blows up in 40 steps (the flow's strength is negative; the coupling is small).

## Results (changes over 40 steps, as a fraction of U's largest momentum, 1.498; x, y, z)
   with what the flow writes into the field:
      U alone 5.3e-3, 4.3e-3, 1.3e-3;   the flow alone 5.3e-3, 4.3e-3, 1.3e-3;   the sum 5e-15, 1e-14, 1.5e-15
   without it:
      U alone 1e-15 (it is free);        the flow alone 5.3e-3, 4.3e-3, 1.3e-3;   the sum 5.3e-3, 4.3e-3, 1.3e-3
K1. Held, better than said: the sum is constant to rounding, on all three axes (no body here, so no special
    axis), while each part changes by half a per cent.
K2. Held: without what the flow writes into U the sum changes by exactly what the flow's momentum does.
K3. Held: largest field value 0.278 after 40 steps (0.3 at the start); nothing grows.
(The script's printout rounded the per-part changes to 0.01, 0, 0; figures above are from the saved results.)

## What it means
The term in field times flow has a rule in time with a closed account: one shared energy, each field moved
by its own strength times minus the energy's slope in it, and momentum of field plus flow kept to rounding.
The flow's slopes are then a source of the field, with nothing left to choose once the energy is fixed.
What is fixed and what is not: the energy's two numbers (15/8 and 7/4 over 8g) come from the two exact
one-body fields; that the coupling IS an energy of this form is by hand (it is the simplest that gives the
rule; other energies differing by terms that vanish at rest for one body are not excluded).
Not done: energy itself (the flow's strength is negative); bodies in it; whether the field written by the
flow's slopes is right (in general relativity the flow's own energy does weigh, with a definite number).
