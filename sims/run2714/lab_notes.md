# Run 2714: how closely the icosian counts reach a phase

## Searched first

- registry.py find icosian; find Z phi ring E8; seen.py the same (the brief's search, two sets of words).
- Found: CRY-1127 (E8 as an exact associative ring over Z[phi] under the clock of five's derived group; norms 1 and
  2 - phi; physics.e8.icosian, run 2341), CRY-1118 (Lean: the 120 of the binary icosahedral group from the commutator
  words of the clocks of five), CRY-1102 (the two turns' clocks braid), CRY-1176 (Lean: the closed lists are the
  generated groups), CRY-2027 (what the event of two reaches exactly: rational weights from P3's halves).
- No record on: density of icosian words in SU(2), the rate at which they approach a point, the Ramanujan bound for
  the icosian Hecke operators, the golden gates, the cost of a precision, a clock's precision as a target.

New relative to CRY-1127: the ring's elements of norm pi^l (pi a prime of Z[phi]) as points of SU(2) on the screen
half (the Galois half where Phi acts as phi), and how they cover SU(2) as l grows.

## What is tested, and why

The package's amplitudes, if counts in Z[phi], reach a phase only as closely as the size of the counts allows. The
published theorems on exactly this (integer quaternions, icosians) are the targets:

1. Parzanchevski and Sarnak, Adv. Math. 327, 869 (2018), doi:10.1016/j.aim.2017.06.022 (arXiv:1704.02106, read):
   (1.1) the icosahedral golden gates C60 + T60, T60 = (2 + phi) i + j + k of norm 7 + 5 phi (prime, norm 59): the
   circuits of T-count t are distinct, N(t) = |C|^2 (|C| - 1)^(t - 1); section 3: the Hecke operators of the icosian
   points S(m) obey Ramanujan (Deligne; [HT01] for the number field), W_S(m) <= N((m))^(1/2) sum_(a|(m)) 1 / |S(m)|;
   Proposition 3.1, mu(L \ union B s) <= W^2 / mu(B); (3.9) almost all balls of volume mu(B) with
   mu(B) |S(m)| / d((m)) -> infinity hold a point: the almost-covering exponent is 1 (radius ~ |S|^(-1/3) on the
   three-sphere); Corollary 3.2: every ball of radius 2r with mu(B_r) > W holds one (worst case, volume exponent
   -1/2 from the bound; holes of volume |S|^(-3/4) exist for sums of four squares over Z).
2. Lubotzky, Phillips and Sarnak, Comm. Pure Appl. Math. 39, S149 (1986), doi:10.1002/cpa.3160390710, and 40, 401
   (1987), doi:10.1002/cpa.3160400402: the Hecke operator of the q + 1 elements of norm p has norm at most 2 sqrt(q)
   off the constants (DOIs checked at api.crossref.org; the papers not opened, the bound read through PS section 3).
3. Kliuchnikov, Bocharov and Svore, PRL 112, 140504 (2014), doi:10.1103/PhysRevLett.112.140504 (arXiv:1310.4150,
   read): Fibonacci braids over Z[omega_10] compile to depth O(log(1/eps)), asymptotically optimal. Its ring
   Z[omega_10] contains Z[phi] but its group is not the icosians' unit group: cited as a relative, not a test.
4. Brewer et al., PRL 123, 033201 (2019), doi:10.1103/PhysRevLett.123.033201 (arXiv:1902.07694, read): the 27Al+
   clock, systematic uncertainty 9.4e-19, stability 1.2e-15 / sqrt(tau), the clock line at 267 nm.

The package's counts: the icosian ring of physics.e8.icosian (E8 with the unit root as 1). The letters: the event of
two, 1 + u with u a unit of trace zero (a sum of two orthogonal roots of the first orbit), of norm 2 (2 is prime in
Z[phi], N(2) = 4, five classes); and PS's T60 for the golden gates (q = 59). S(2^l): all icosians of norm 2^l, each a
word of l letters (each letter one event of two, with a unit of the 120 between) up to a unit. Points in SU(2): the
screen-half projection of x, normalised.

## Predictions (before computing)

- T60 = (2 + phi) i + j + k lies in the package's ring for a frame (1, i, j, k) of its units in which (1 + i + j + k)/2
  and (i + j/phi + phi k)/2 are units; its norm is 7 + 5 phi; the T-count-t words are distinct: 3600, 212 400 for
  t = 1, 2 (PS (1.1)). Green.
- Ramanujan: the Hecke eigenvalues mu_d on the 2I-invariant harmonics of degree d (first at d = 12, 20, 24, 30, ...)
  satisfy |mu_d| <= 2 sqrt(q) for q = 4 (the event of two) and q = 59 (T60), and mu_0 = q + 1. Green (a theorem).
- Almost covering: the ball volume holding the median random target, mu(B_1/2), times |S~| (points in PU(2)) stays
  near ln 2 = 0.69 (Poisson-like) for l = 2 to 7; the slope of log mu(B_1/2) against log |S~| is -1.00 +- 0.03, so
  the median distance falls as |S~|^(-1/3) (the radius exponent -1/3).
- Phases (targets on the circle through 1 and a unit i of the ring): the same exponent, with a larger constant
  (the circle passes through units, near which the points are repelled); slope -1 within 0.1.
- Worst case among 4000 random targets and the units' neighbourhoods: below Corollary 3.2's 2 r_W; the measured
  worst volume exponent between -3/4 and -1/2.
- Cost of a phase to 1e-18 of a turn (eps = 2 pi 1e-18 rad): mu(B_eps) = (2 eps - sin 2 eps)/(2 pi) ~ 1e-52, so
  |S~| ~ ln2/1e-52 ~ 7e51 points: l ~ 83 events of two (q = 4), t ~ 29 T60 letters (q = 59); the counts (E8
  coordinates) of size 2^(l/2) ~ 3e12 (about 42 bits) for q = 4.
- The clock: the package fixes no ticks per second (no Setting); expected failure stating that. If one letter is one
  tick, nine to ten ticks (eps ~ 1e-3 turn, the clock's 9.4e-19 x nu x 1 s) would reach the clock's precision.

## Results (physics.e8.reach; tests/e8/test_phase_reach.py: 6 ok, 4 expected failures; probe.py, out.txt to l = 8)

The frame: the first pair (i, j) of trace-zero units with k = i j a unit and (1 + i + j + k)/2, (i + j/phi + phi k)/2
units; s(xy) = s(x) s(y) checked. T60 = (2 + phi) i + j + k is in the ring, trace 0, norm 7 + 5 phi (N = 59).

1. PS (1.1), REACHED: the circuits c0 T c1 ... T ct are N(1) = 3600 and N(2) = 212 400 distinct PU(2) elements,
   |C|^2 (|C| - 1)^(t - 1) with |C| = 60: the group <C60, T60> is C * Z/2 on these lengths.
2. Ramanujan, REACHED: Hecke eigenvalues on the unit-invariant harmonics (degree d; the first are 12, 20, 24, 30)
       q = 4  (event of two): mu_0 = 5; mu_12 = -1.5625, mu_20 = 2.4219, mu_24 = -1.2842, mu_30 = -3.053,
              mu_44 = -3.6716 (the largest to d = 60), all |mu| <= 2 sqrt4 = 4
       q = 59 (T60):          mu_0 = 60; mu_12 = -7.017, mu_20 = -8.031, mu_24 = 10.745, mu_54 = 13.452 (largest),
              all |mu| <= 2 sqrt59 = 15.36
   So |E_l| <= (l + 1) q^(l/2) on every harmonic and W(S(2^l)) <= 120 (l + 1) 2^l / |S(2^l)|.
3. The rate (median of 4000 Haar targets; |S~| = 60 (4^(l+1) - 1)/3 points of PU(2)):

       l      |S~|     mu(B_1/2)|S~|  phase mu|S~|   uncovered at mu|S~| = 1, 2, 4    max coord / 2^(l/2)
       1       300        0.274          0.314           0.092 0.012 0.000                6.36
       2      1260        0.252          0.451           0.013 0.000 0.000                7.00
       3      5100        0.297          0.553           0.053 0.001 0.000                7.07
       4     20460        0.308          0.787           0.125 0.043 0.002                7.25
       5     81900        0.340          0.974           0.137 0.023 0.006                7.42
       6    327660        0.356          0.601           0.152 0.027 0.004                7.38
       7   1310700        0.369          0.567           0.134 0.025 0.000                7.42
       8   5242860        0.348          1.210           0.149 0.028 0.002                7.50

   slope of log mu(B_1/2) on log |S~|: -0.960 (l >= 2), -0.977 (l >= 4), -1.009 (l >= 6): the almost-covering
   volume exponent -1 (PS (3.9)), radius ~ |S~|^(-1/3); the constant settles near 0.36, below Poisson's ln 2 = 0.69
   (the points spread more evenly than random ones). At mu|S~| = 4 at most 0.6 per cent of targets are missed
   (Poisson: e^(-4) = 1.8 per cent).
   Phases: slope -0.93 (l >= 2), -0.98 (l >= 4), -0.75 (l >= 6); the constant 0.3 to 1.2, irregular: phases are
   reached at the same exponent within the noise over l = 2 .. 8, at two to three times the volume; a slowly growing
   factor (like Landau-Ramanujan's 1/sqrt(log) for norms from Z[phi][i]) is not excluded.
   Worst case (4000 random targets and eight points near each of the 120 units): mu|S~| between 1.7 and 28; the worst
   volume falls as |S~|^(-0.84) (l >= 2), |S~|^(-1.1) (l >= 4); every sampled target lies within PS Corollary 3.2's
   2 r_W. Near the units, for odd l (the units are not in S(2^l)), the hole has mu|S~| = 3.6, 1.7, 27.8, 6.5: no
   |S~|^(-3/4) hole is seen at these sizes (sampled points only: a lower estimate of the covering radius).
4. The cost, from 3 (exponent by the theorem, constant c = 0.357 measured at l = 4 .. 8):
       |S~(2^l)| >= c / mu(B_eps),   mu(B_eps) = (2 eps - sin 2 eps)/turn ~ (2/(3 pi)) eps^3
   eps = 1e-18 turn = 2 pi 1e-18 rad: l = 83 events of two (3 log_4(1/eps) = 85.7); T-count 29 with the golden gates
   (3 log_59(1/eps) = 29.1). The counts: |sigma_1(x)| = |sigma_2(x)| = 2^(l/2) = 3.1e12, E8 coordinates up to
   7.5 x 2^(l/2) = 2.3e13 (about 45 bits). Reading: one letter (one event of two, with a unit of the 120 between
   letters) a tick, so 83 ticks; the units' own words in the clocks of five are not counted.
5. The clock (Brewer 2019): Delta nu/nu = 9.4e-19 over one second at nu = c/267 nm = 1.12e15 Hz asks for the
   phase to 9.4e-19 x 1.12e15 = 1.06e-3 turn; nine events of two reach 6.9e-4 turn. The package fixes no tick length
   (no Setting; the text of spacetime.echoes and quantum.gravity_entangles reads "a tick the Planck time", but no
   setting carries it), so the test stays an expected failure stating the missing tick_seconds. With the Planck-time
   reading one second is 1.9e43 ticks and the target would be reached by forty orders of magnitude.

Settings needed (config not edited): tick_seconds (interpretation; how long a tick is), and as numerics the sample
sizes and seed (now function defaults: random_targets(n = 1000, seed = 2714), 4000 in the probe).

Not reached, not built: navigation to a given phase (PS's diagonal algorithm, a norm equation in Z[phi][i]): the
1e-18 cost is from the rate law, no word of 83 letters was constructed.

## Slips, limits

- Failed predictions (kept failed in their tests): the median constant near ln 2 with slope -1.00 +- 0.03 over
  l = 2 .. 6 (0.25 to 0.36, slope -0.94; the slope is -1.009 only over l = 6 .. 8); the E8 coordinates 1 to 4 times
  2^(l/2) (6.4 to 7.5: the units' simple-root coordinates reach 6, the highest root's); the worst-case volume
  exponent between -3/4 and -1/2 (measured -0.84 to -1.1 at sampled points); a finite proxy of (3.9) with its divisor
  factor, written after the median's miss, failed at its first run (the 90 per cent volume rose 13 per cent at
  l = 4, beyond the 5 per cent allowed).
- Held: (1.1) distinct circuits; Ramanujan; phases at the same exponent within 0.1 over l = 2 .. 6; Corollary 3.2.
- Slip: the probe was first run by path without PYTHONPATH and imported the other checkout's package (ImportError,
  nothing computed); rerun with PYTHONPATH set. Wait loops with pgrep -f matched their own command lines and hung; killed.
- Slip: two bare numbers (120 and the bisection's 200) and a typed 1j flagged by test_numbers: now
  len(binary_icosahedral()), a numerics default, alphabet.i().
- Limits: the worst case is a lower estimate (sampled targets); the rate's constant is measured, the exponent is the
  theorem's; the Ramanujan check runs to degree 60 only; KBS 2014 is a relative (Z[omega_10], not the icosians).

## Slips (16 Dec)
- The one-round driver `probe.py` (it only called `physics.e8.reach` for l = 1 to 8 and wrote `out.txt`) was removed: a run folder keeps lab notes and small outputs; the numbers it printed are the functions of `e8/reach.py`, tested in `tests/e8/test_phase_reach.py`.
