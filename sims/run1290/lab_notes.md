# run1290: nine points, reading back, E8's grids (lead BOT-262)

## Searched first
`registry.py find nine points period`: BOT-262 (the lead), BOT-212. `seen.py "evenly spaced"`, `seen.py 2/9 nine`, `find Coxeter A8`.
On the map: BOT-126 (angle moves by alpha*omega a tick), BOT-262 (nine points; condition 2e7 generic vs 1.19 even, runs 440, 446, 515,
rates put in by hand), MAT-127 (clock h = 30 of E8), MAT-130 (path A8: 120 patterns, 36 positive roots), BOT-248/250.
Nothing on the map yet about the A8 Coxeter element acting on E8's 240 roots, nor on the general period rule.
Tower code run446.py (Krylov rank of a holon, rotate-and-add with a bit written each step) read as DATA: my reading-back model in (b) is the same
shape (z <- U z + bit * v, read the last N bits from z), written afresh.

## Tested
(a) every alpha = p/q in lowest terms, q <= 12: step p(q-p)/q^2 of a turn; points visited, period, even spacing (exact Fractions).
(b) rotate-and-add store: channel j (j = 0..N-1) turns j times the step; z_j = sum_k b_k exp(2 pi i j s k), k = age. Exact side: rank by counting
    distinct nodes (Vandermonde determinant is nonzero exactly then). Condition number by mpmath SVD at 40 digits, for steps 2/9, 1/4, 3/16, 4/25, 6/25,
    1111/5000 and sqrt(2)-1 (not a fraction; a stand-in for "generic", a put-in guide).
(c) steps on the grid of 30; E8 roots from the Cartan matrix; A8 sub-system from the extended diagram (alpha_0 = - highest root, drop node 2);
    Coxeter element of A8 as an exact integer 8x8 matrix: order, characteristic polynomial, orbits on the 240 roots, eigen-angles; sampled element orders of W(E8).

## Predicted before (saved before the first run)
(a) nine only at a third; general rule holds; (b) any reduced d gives d exact slots, nine not special; (c) nothing of step form on grid of 30; A8 Coxeter element
has order 9, eigen-angles k/9 for k = 1..8, no reason to prefer k = 2.
Mine, extra: (a) the reduced denominator is exactly q^2 (gcd(p(q-p), q) = 1), so the period is q^2 and EVERY lowest-terms alpha visits evenly spaced points:
"evenly spread" does not single out nine. (b) at N = d the read-back matrix is a permuted DFT, condition exactly 1; for N > d exact rank stays d (singular);
1111/5000 is fine at N = 9 (near 1) and blows up just past it. (c) A8 Coxeter orbits on the 240 roots: 26 of size 9 and 2 of size 3
(72 = 8x9 in A8; 84 = 3-subsets of Z9 = 9x9 + 3, and the same for 84bar); the six roots of size-3 orbits form an A2 on the k = 3, 6 eigenplane.
E8's c of order 30: no power has order 9 (9 does not divide 30).

## Results (results.json; all computed unless marked)
(a) 45 alphas p/q in lowest terms, q = 2..12: points visited = period = reduced denominator = q^2 in every case; all evenly spaced (computed; Lean
    for any p, r: `NinePoints.step_lowest_terms`, `period_first_return`, `points_distinct`). Shortest periods: 4 (alpha 1/2, step 1/4), then 9 (1/3, 2/3), 16 (1/4, 3/4: step 3/16), 25, 36 ...
    Nine at alpha 1/3 and 2/3 only (Lean: `nine`). Rule proven: the denominator is exactly (p+r)^2, not just "the denominator of ... in lowest terms".
(b) Rotate-and-add store, channels 0..N-1, last N bits. Exact (by hand + integer count): rank = number of distinct nodes among ages 0..N-1 = min(N, d); so d slots for
    every reduced denominator d, nine not special. Computed: at N = d the matrix is a permuted DFT, condition 1 (2/9 N=9: 1; 1/4 N=4: 1; 3/16 N=16: 1; 4/25 and 6/25 N=25: 1),
    and exactly singular above d (2/9 at N=10, 1/4 at N=5, ...). Sympy: M M* = 9 I exactly for N = 9. Below d the condition is above 1 and depends on the step
    (2/9: 2.73 at N=3, 1.58 at N=4, 3 at N=8; 3/16: 8.9 at N=8; 4/25: 16.7 at N=9). 1111/5000: same as 2/9 to 3 digits up to N=9 (condition 1 at N=9), then 844 at N=10, 3e5 at N=25:
    exact rank is 5000 slots in principle but the readable window is about nine. This is the one place nine looks special: a step near 2/9 reads nine slots well.
    A single badly approximable step (sqrt2 - 1, not a fraction, a put-in guide) with harmonic channels has condition 2 to 10 for N up to 60. Random node sets (fixed seed): median 6e2 at N=9, 4e5 at N=18, 6e5 at N=26, max 4e8.
(c) Steps on the grid of 30: none (by hand: q^2 | 30 p(q-p), coprime, so q^2 | 30, only q = 1; Lean `not_on_grid_30`). Nor do periods 4, 9, 16, 25 divide 30 (period q^2, 9 does not divide 30).
    A8 from the extended diagram (alpha_0 = - highest root = -(2,3,4,6,5,4,3,2), drop node 2): Gram matrix is the A8 path (computed). Coxeter element c = product of the 8 reflections, exact integer matrix:
    order 9, char poly (x^2+x+1)(x^6+x^3+1), eigen-angles k/9 for k = 1..8 (k = 3, 6 are thirds). Orbits on the 240 roots: 26 of size 9, 2 of size 3 (predicted; 72 roots of A8 in 8 orbits). The 6 roots fixed by c^3 span a plane (rank 2): an A2 on the eigenplane k = 3, 6.
    c^2 has the same orbit structure (2 is coprime to 9). E8's own Coxeter element: order 30, powers of order 1, 2, 3, 5, 6, 10, 15, 30: no order 9. Sampled orders of W(E8) in short random words: 1-10, 12, 14, 15, 18, 20, 24, 30 (sample only, not complete). Projection rings of the roots on each eigenplane: 7 distinct radii on k = 1, 2, 4, 5, 7, 8; 2 on k = 3, 6.

## Slips
- Predicted a generic step would read badly; a single irrational step with harmonic channels reads well (cond <= 10 up to N = 60). The tower's 2e7 comes from independent random rates (random nodes here give 1e5 to 1e8 at N = 18 to 26), not from "any step that is not a short fraction". Reported, not chased.
- First draft of the Lean proof used a name that does not exist (`Nat.Coprime.mul`); fixed.

## Limits
Read-back model is rotate-and-add of one real bit a tick, my own, same shape as run446's Krylov; not the holon code. Channel set is j = 0..N-1 only. Condition numbers are over the complex field. The 2/9 versus E8 link is only counts and a Coxeter element; no mechanism connecting alpha*omega = 2/9 to c acting on the k = 2 eigenplane was tested or excluded.
Sample of W(E8) orders is not complete. NinePoints.lean not yet registered in Physics.lean or premises.py (not mine to edit).

## What it is and is not
Computed plus a small proven number-theory core (Lean, MATH). Not a derivation of the angle; BOT-126 is adopted. Not a test of the holon's hand-set grid against E8's principal element (that needs run 459's code; not done).
