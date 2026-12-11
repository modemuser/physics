# Run 1110: the body's reading without packets or rays (2026-11-20; probing)



On a uniform table a plane wave of the body with momentum p stays in the eight numbers (four parts, at p
and at p + pi along x). The lattice step is then an 8 x 8 matrix, got by letting the real step of run 1107
act on the eight plane waves (64^3). Its phases are exact.

Part 1. The formula used for all rays (run 1107's `law`, the proven law with the recipe's frame and
direction) against those phases, on uniform tables.
Part 2. A table T0 + eps A cos(q y), the recipe at every cell. The plane wave k is turned into k + q with
some strength; summed over the two spin states it should tend, as q -> 0, to (eps/2 x slope of the
uniform-table phase in the table along A)^2.

## Predictions
Z1. Formula against lattice phase: 1e-9 or better for: no table; tilts only; a direction only; both; the
    recipe of a random positive table. (If this fails, the rays of runs 1107 and 1109 were wrong at the
    root, and that is the cause of the gap.)
Z2. Turning strength over the limit: within 1% of one for q = 2 pi/64 and 4 pi/64, departing for shorter
    waves of the table.

## Results
Z1. Held, exactly: formula against lattice phase 0 to 1e-16 in five cases (no table; tilts; a direction along
    z, along x; direction askew with tilts; the recipe of a random table). The body's lattice step with tilts
    and a direction obeys the law exactly on uniform tables. The rays' energy was right.
Z2. FAILED outright. Slopes agree (lattice -0.07165235, formula -0.07165235), but the turning strength over
    its long-wave limit, for the two spin states:
       wave along y:  1 wave in 64 cells 2.40, 2.50;  2: 4.50, 5.02;  4: 11.1, 14.1;  8: 45, 63;  16: 389, 431
       wave along z:  1: 0.56, 0.57;  2: 0.51, 0.50;  4: 2.02, 1.58;  8: 20, 15;  16: 326, 317
    So the body is turned by the SLOPE of the table, beyond the slope of its energy, by an amount that
    matters until the table's wave is much longer than about twelve cells; and not alike for the two spin
    states. This, not the packet's size, is behind the gaps of runs 1107 and 1109.

## Third part: which ingredient? (prediction)
Uniform cell = the recipe of the same random table. Then ONE ingredient is given a wave along y:
(a) one tilt; (b) the direction's size; (c) the direction's pointing (turned about an axis across it).
Z3. (a) tilt: turning strength within 5% of its limit at 1 and 2 waves in 64 cells.
Z4. (b) size: also near its limit (within 20%).
Z5. (c) pointing: far above its limit (the limit itself is small, the energy depends on the pointing only
    through the direction's small effect), and this is what Z2 saw.

## Third part: results (split1110.py), and what explains them (check1110.py)
Z3. FAILED as said: one tilt: 1.258, 1.477, 1.781 of its limit at 1, 2, 4 waves in 64 cells.
Z4. FAILED: the direction's size: 1.337, 1.745, 2.867.
Z5. FAILED, the other way round: the pointing is the one nearest its limit (0.951, 0.975, 1.308).
So no ingredient is the culprit; all are off "the limit", the plainest ones too.
The explanation (formula alone, no lattice): my "limit" took the slope of the energy at the starting
momentum k. But the body's momentum (0.2, 0.3, 0.3) is not large against the table's wave numbers (0.1 to
1.6), and the slope depends strongly on the momentum (it goes as momentum squared). With the slope taken at
the momentum midway between k and k + q:
   one tilt:            measured 1.258, 1.477, 1.781   midway 1.270, 1.529, 1.981
   direction's size:    measured 1.337, 1.745, 2.867   midway 1.334, 1.721, 2.665
   recipe, wave along y: measured 2.45, 4.76, 12.6, 54, 410   midway 2.38, 4.49, 11.2, 37, 167
   recipe, wave along z: measured 0.56, 0.51, 1.80, 17.7, 322  midway 0.45, 0.11, 0.19, 4.7, 50
At the longest wave: within 1% (tilt), 0.2% (size), 3% (recipe along y). Along z the recipe's slope passes
through zero between k and k + q (it is a difference of two larger parts), and no single slope stands for it.

## What it means
- On uniform tables the body reads the table exactly (1e-16).
- In a table that changes from place to place the body is turned as the law's slope says, taken at the
  momentum midway, to 0.2-3% for the longest waves run. No extra coupling to the table's slope is needed
  to explain the numbers.
- Runs 1107 and 1109 compared a body whose own wavelength was about 20 cells with lumps 7 to 20 cells
  wide. Rays need the body's wavelength to be short against the table. That, not the packet's width and
  not the reading, was wrong with the comparison. A fair ray test needs a much larger lattice; not run.
Housekeeping: scripts that load run 1107's code had their folder name overwritten and wrote result files
into run1104 (one file there overwritten; restored from git). Result files moved to the right folders;
run 1109's first-look json is lost, its numbers are in its notes.
