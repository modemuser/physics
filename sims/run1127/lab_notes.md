# Run 1127: the exact form of the flow in a field, on the lattice (2026-11-20; probing)



Exact, for a steady field (run 1126, `turning_exact`): d_j[w (d_jF_i - d_iF_j)] = 0, w = N^3/L = (1-u)^3/(1+u)^5,
u = U/2. The lattice's rule for the flow is the plain wave rule for each component, whose energy is that of
the curl plus (div F)^2/2, a choice of labelling. So the exact form is one added energy,
   E = -(1/32g) sum over cells of (w(U) - 1) sum_jk (D_jF_k - D_kF_j)^2,        D over two cells either way,
with the rules  F_i(t+1) + F_i(t-1) = 2 avg F_i + 2 g_F (-dE/dF_i),  U(t+1) + U(t-1) = 2 avg U + 2 g (-dE/dU),
g_F = -4g. At rest: lap F_i + sum_j D_j[(w - 1)(D_jF_i - D_iF_j)] = source. What the flow writes into the
field is (1/32g) w'(U) sum_jk (curl part)^2: nothing to choose.

## Predictions
E1. In time (64^3, g = 0.3, a moving lump of U of height 0.3, three lumps of F of height 0.05, 40 steps, no
    body): momentum of U and of F each change by more than 1e-4 of U's; their sum is constant to 1e-12;
    without what the flow writes into U the sum fails by what F's momentum changes.
E2. At rest (the turning lump of run 1124, M = 1, U from 0.08 to 0.2 between 5 and 13 cells): solved in full
    by iteration. Exact offsets are F_1 / (1 - U/2)^2 with F_1 the first order. Fitting F - F_1 against
    [1/(1 - U/2)^2 - 1] F_1, allowing a part of F_1 for the lump's inside: 1 within 5%.
E3. With the fitted rule of run 1124 at second order the same fit gave 0.98 of U F_1; here the fit is to the
    exact form, all orders: scatter about the fit below 5%.

## Results
E1. Held: over 40 steps U's momentum and the flow's each change by 1.8e-3, 1.7e-3, 7.7e-4 of U's; their sum
    by 1.5e-15, 8.3e-15, 2.5e-15. Without what the flow writes into U the sum fails by those same amounts.
E2. FAILED as posed (1.108, with scatter 11%), and the same fit in other shells gives -1.1 to 2.4. My fit was
    wrong, twice over. (1) This lump is strong inside (U about 0.5 at its centre, where the weight is 0.14),
    and its inside raises the strength of the WHOLE flow outside, by a factor 2.14, not by a small part of
    the first-order shape as I assumed. (2) So the exact form outside is A x F_1/(1 - U/2)^2 with one
    strength A, not F_1 + [..] F_1.
    Read that way (shells1127.py): fitting one strength shell by shell,
        with the exact shape F_1/(1 - U/2)^2:   2.10 (5-9 cells), 2.147, 2.146, 2.142, 2.139 (14-20 cells)
        with the first-order shape F_1:          2.47, 2.42, 2.35, 2.31, 2.28
    From 7 cells out the exact shape gives ONE strength to 0.4% while 1/(1 - U/2)^2 itself changes by 6%; the
    first-order shape drifts by 6%. Within a single shell the two fit equally well (scatter 2 to 7%, from the
    lattice's coarseness), so this is the evidence there is: the trend across shells, not a fit in one.
E3. FAILED: scatter 11%, not below 5%.

## What it means
The exact form runs on the lattice with a closed account of momentum: one energy, the curl of the offsets
squared times (N^3/L - 1); the flow's curl writes into the field; nothing chosen. In time it is exact.
At rest it reproduces the exact turning body's shape outside a lump as far as this lattice can tell, to
about a tenth of the effect.
Also seen: a lump with a strong field inside has the strength of its flow outside changed by its inside
(here doubled). That is the strength of the sources again, and it is large when the body is compact.
Run 1125's build (the fitted energy) is superseded by this one.
Not done: a weaker, wider lump where the at-rest test would be clean; the moving body's terms in the field's
change in time; bodies in it; the energy itself.
