# Run 1113: the recipe's four sign choices and the spin-dependent part (2026-11-20; probing)



Run 1106: v_a = +-sqrt(T_aa); four patterns of signs (up to an overall sign), all exact on uniform tables,
differing in how much goes to the tilts. Run 1112: the spin states are turned apart when the tilts' and the
direction's turnings oppose.
Here: two base tables (a random positive one; one with a single dominant part t t^T plus a small random
part), each with the four patterns; three waves of the table (three random symmetric A), 1 and 2 waves in
64 cells along y. Read: apart (two singular values of the turning block); the sum of the three tilts'
sizes; the slope of the energy split into the tilts' share and the direction's.

## Predictions
V1. For the table with one dominant part, the pattern with the signs of t needs the least tilt (near none)
    and turns the spin states least apart, by a factor 3 or more against the worst pattern.
V2. Across all cases: apart is small where the tilts' and the direction's shares of the slope have the
    same sign or one of them is small, and large where they oppose with similar sizes.
V3. A rule "take the pattern with the least tilt" picks the least apart in at least 5 of the 6 (table, wave)
    cases. Unsure.

## Results (apart at 1 wave in 64 cells; slope from tilts, from the direction)
Random table:
   (1,1,1)    tilt sum 0.056:  wave 0: +0.13, -0.39 -> 0.0067;  wave 1: -0.23, +0.30 -> 0.418;  wave 2: +0.03, +0.47 -> 0.0077
   (1,1,-1)   tilt sum 0.051:  wave 0: -0.28, +0.12 -> 0.104;   wave 1: -0.04, -0.02 -> 0.022;  wave 2: +0.46, -0.12 -> 0.048
   (1,-1,1)   tilt sum 0.085:  wave 0: -0.18, -0.05 -> 0.035;   wave 1: -0.09, +0.13 -> 0.233;  wave 2: +0.33, +0.13 -> 0.014
   (-1,1,1)   tilt sum 0.085:  wave 0: +0.05, -0.23 -> 0.138;   wave 1: -0.02, -0.05 -> 0.156;  wave 2: +0.21, +0.14 -> 0.031
One dominant part t = (0.28, -0.2, 0.24):
   (1,1,1)    tilt sum 0.228:  0.0048, 0.217, 0.0059
   (1,1,-1)   tilt sum 0.267:  0.037, 0.023, 0.023
   (1,-1,1)   tilt sum 0.024:  0.026, 0.204, 0.0091      (the signs of t: least tilt, as said)
   (-1,1,1)   tilt sum 0.256:  0.089, 0.144, 0.016
V1. FAILED. The pattern with the signs of t does need the least tilt (0.024 against 0.23 to 0.27), but it
    does not turn the spin states least apart: (1,1,1) is better on two waves of three, (1,1,-1) on the third.
    The slope from the tilts is as large with small tilts as with large ones: what counts is how the tilts
    CHANGE with the table, not how big they are.
V2. Held as a tendency, with exceptions: the largest values (0.42, 0.23, 0.22, 0.20) are all cases where the
    two shares oppose with similar sizes; but (-1,1,1) wave 1 is 0.16 with both shares of one sign (both
    small, net small), and (1,1,1) wave 0 is 0.007 with shares opposed 1 to 3.
V3. FAILED: "least tilt" picks the least apart in 1 case of 6.

## What it means
No choice of signs is good for every wave of the table: each pattern has waves for which the spin states
are turned 15 to 40% apart at a wavelength of 64 cells, and waves for which it is under 1%. So the signs
are not fixed by this, and the spin-dependent part cannot be chosen away. It belongs to sharing one table
between two mechanisms that act at different places in the step. It is proportional to the table's wave
number with a length of about a cell (run 1112), so it fades for tables that change over many cells;
at 64 cells it can still be tens of per cent for an unlucky wave.
