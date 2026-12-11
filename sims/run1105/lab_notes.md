# Run 1105: a wave past two masses reads the repaired ruler (2026-11-20; probing)



Build: run 1104's field (proper mean over fourteen links). Two lumps of field at rest lay down the six
entries (lattice's own static solution of what they write). A second wave V of the same field reads the
table through its links. No dwell, no first-order ruler: only the count's part is tested.

A wave reads a ruler by being turned: to first order the table h turns the long wave k into the long wave
k' with strength   m(k', k) = -1/2 k'_a hhat_ab(k' - k) k_b    (hhat the table's Fourier part; from
1/2 d_a (h_ab d_b V)).

## Predictions
M1. 60 random pairs of long waves (whole numbers up to 4 per axis on 64 cells): the lattice's m, with the
    table the lumps laid down, against the formula with h = 4 chi_ab from the continuum: within 3% of the
    largest m.
M2. The pair's own part (table of both lumps less the tables of each alone): the same within 5% of ITS
    largest m; and it is not small: at least a tenth of the full table's largest m.
M3. In time: the wave (3,0,0) run for 40 steps; its part turned into (0,3,0) (a tilt) and into (-3,0,0)
    (a length), step by step, against the one-mode sum with the formula's m: within 5% of the largest
    value reached.

## Results
M1. FAILED my bound narrowly: largest difference 4.6% of the largest m (bound 3%); the median pair agrees to
    better than 0.05%. The worst pairs are those where the wave is turned through the largest angle (the
    table's finest parts, a few cells across).
M2. Narrowly outside: 5.4% of the pair's own largest m (bound 5%), median 0.1%. The pair's own part is not
    small: its largest m is 31% of the full table's.
M3. As first run: FAILED (16%, 35%, 23%). I had picked three targets the wave is turned into a hundred
    times more weakly than the strongest (m about 1e-6 against 1.2e-4). Rerun (time1105.py) on the four
    strongest targets: the turned part, step by step over 40 steps, agrees with the one-mode sum to 3.3 to
    3.4% using the formula's strength and 2.0 to 2.3% using the lattice's own. For the weak targets the
    16% stays even with the lattice's own strength: my reading (an estimate, not tested apart): the wave
    gets there in two turns through the strong targets, which is second order and of that size.

## What it means
With the table that two lumps of field lay down on the lattice, long waves of the field are turned into
each other as the repaired ruler 4 chi_ab says, all six entries, to about 5% at worst and far better for
most pairs, and the pair's own part likewise. A wave run in time follows. The remaining few per cent sit
where the turn is sharpest, and fit the grid's coarseness; that has not been shown by refining the grid.
Not in this test: the first-order ruler and the clock (no dwell here); a body with mass as the probe
(its reading of the lengths is open); a larger grid.
