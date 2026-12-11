# Run 1107: a body with mass on the lattice reads the table two lumps lay down (2026-11-20; probing)



## The build (64^3)
Body's step: three tilted parts of the move (run 1090), half mass flip, direction's turn, dwell, direction's
turn, half mass flip. Tilts, direction and its size differ from cell to cell. Dwell uniform.
Table: two lumps of field at rest lay down the six entries h = 4 chi (run 1104; lumps' height raised so the
entries reach about 0.1). T = -h + c0, c0 a constant that makes T positive everywhere with a margin (in a
box that closes on itself the table is fixed only up to a constant; a constant alike in all directions
only slows everything alike).
Recipe per cell (run 1106), signs all +: v_a = sqrt(T_aa); tilts from n_a.n_b = -T_ab + v_a v_b; direction
b = N^-1 v. With all T_aa >= c0 > 0 the direction never passes through zero and changes smoothly.
Prediction of the force: the law's energy E(p; table at x), its slope in x, averaged over the packet's
places and momenta (rays).

## Predictions
A1. Uniform table (a random positive T, entries about 0.05): the packet's phase per step equals the law's
    energy averaged over its momenta to 2e-4; the same with the table off.
A2. The part of the energy that the table adds (against no table) agrees with the law's to 2%.
B1. Two lumps: over 24 steps the packet's momentum along y and z changes as the rays say, within 15%
    (rays were good to 5-10% in run 1089). Along x not compared (the special axis).
B2. With the lengths left out of the table (tilts only) the rays' prediction differs from the full one by
    more than that 15%, so the test tells the two apart. (If not, the test cannot show the lengths.)

## Results
A1/A2 as first run: FAILED (the table's effect twice the law's). Cause found (diag1107.py, diag2_1107.py):
    not the step. The starting packet is built for the bare step; with a direction on it holds a little of
    the wrong branch of energies, and that shifts the measured phase at the same order (size squared) as the
    direction's own effect. With the packet cleaned first (sum over 12 pairs of steps with the law's phase
    taken out): what the table adds, lattice over law: tilts only 0.967, direction along x 0.972, along z
    0.993, both with the direction askew 0.963. The cleaning also narrows the packet's momenta (it keeps
    0.87 of it; bare phase 0.5423 against 0.5452), which my average does not follow: the 1 to 4% left.
    So A2 holds to 4% (bound 2%: narrowly failed); A1's 2e-4 holds only without cleaning and without table.
B1. First run VOID (uncleaned packet). Rerun cleaned, at three places (lumps1107.py), 24 steps, measured
    gain over the rays' for the whole table:
       place (32,26,36): y 1.30 (small: -0.0025 against -0.0019), z 0.905
       place (30,38,26): y 0.862, z 1.15 (small: -0.0033 against -0.0029)
       place (34,32,40): y 0.855, z 0.804
    The four large components: 0.80 to 0.91, all right in sign, all somewhat below the rays. Within my 15%
    for three of them, not for the fourth (20%). Not a precise agreement.
B2. Held clearly: rays with the lengths left out give 0.02 to 0.07 of the full prediction on the large
    components, or the wrong sign. The body's gain follows the whole table, not the tilts alone.
Along x the momentum jumps by 0.1 in the first steps (the special axis; not compared).

## What it means
A body with mass, reading the two lumps' table at each cell through dwell, one direction and tilts, is
pushed the way the repaired ruler says and by 80 to 90% of what rays predict; the lengths are needed.
Open: why 10 to 20% low (packet's momenta after cleaning? rays? the recipe's large uniform part: constant
0.05 added, direction's size 0.3 to 0.6?); the x axis; an exact balance like run 1089's instead of rays.
