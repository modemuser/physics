# Run 2444: the sum over ways with the observer's phases (E12's form, the stretch divided out)

Searched first: CRY-169 (double slit in Lean, generic amplitudes), CRY-095 (Feynman sum, phases put in), CRY-296 (Tits
signs), runs 2439 to 2441 (phases put in: i per turn, quarter turns; sparse and erratic), CRY-NEW-236 to 238 (the full
tick; one tick, three forms; the observer's phases never return).

Built: `physics.spacetime.ways`, tests in `tests/spacetime/test_ways.py`. A way is a choice of link at each of n ticks
(4^n ways); a chronon starts as a root at place 0; after a way it is v_w = T_(j_n) ... T_(j_1) v_0 (full tick). The
observer's clock is the full tick over one period of the default order, P (8 ticks): its eigenvalues on the circle are
the observer's phases. The amplitude of a way is a_w = l . v_w / |l . v_w|, l a left eigenvector of P for one circle
eigenvalue: projecting on l removes the stretch's directions, keeping the phase only removes growth on the circle.
Ways are grouped by their place (the link part of v_w); at a place S = sum a_w, visibility I = |S|^2 / n.

Choices made (readings, not forced): the clock is the default period; which circle eigenvalue (all three are reported:
0.3680, 0.1738 and 1/3 of a turn); phase only.

Predictions:
- P1 control, the modem's tick: every way to a place has the same E8 part W^n alpha, so the same phase: I = n
  everywhere (fully in phase, no fringes).
- P2 the full tick: ways to one place carry different E8 parts and so different phases; I lies between 0 and n with
  places of near cancellation (I < 0.01 n).
- P3 null, random phases per way: sum |S|^2 / sum n near 1. The full tick's ratio differs from it (structure), I do
  not know in which direction.

## Results (one round; 20 roots, every 12th; n = 6, 8, 10 ticks)

Slip: I first read sum|S|^2 / sum n against the mean n; the coherent value is sum n^2 / sum n. Measure used since:
coherence = sum|S|^2 / sum n^2 (1 all in phase; about 1 / ways per place for random phases).

| n | full, phase 0.174 | 1/3 | 0.368 | restricted | random |
|---|---|---|---|---|---|
| 6 | 0.712 (min 0.205) | 0.637 (0.212) | 0.509 (0.057) | 1 | 0.00195 |
| 8 | 0.471 (0.137) | 0.534 (0.097) | 0.450 (0.097) | 1 | 0.00025 |
| 10 | 0.478 (0.046) | 0.484 (0.054) | 0.414 (0.056) | 1 | 0.00005 |

Root 0, n = 10, phase 0.368, 206 places: |S|/n by place in bins [0,.1,.3,.5,.7,.9,.99,1]: 0, 5, 16, 33, 64, 59, 29.

- P1 held: the modem's tick puts every way to a place in phase (coherence 1 exactly).
- P2 failed: no place cancels; the least |S|/n is above 0.1. No dark fringe.
- P3 held: the full tick is far from random phases (about 10^4 times at n = 10) and well below 1: ways to one place are
  about half in phase, falling from n = 6 to n = 8 and then flat.

Reading: read with E12's form the ways to one place partly dephase, smoothly, place by place; interference shows as
uneven brightness, not as dark fringes. Not looked at: fringes along a line of places, a source spread over roots, sizes
beyond n = 10 (4^n ways).

Also (asked during the run): the four fixed directions of the balanced order (x - 1)^4 span a space of E12 signature
(4, 0), not (3, 1); they mix E8 and the links and are absent in t mod 4. The period-3 plane (x^2 + x + 1, P^3 = 1 on it)
has signature (2, 0); Phi_3 divides E12's Coxeter polynomial in either order and is E12's alone among E10 to E13
(CRY-281). Stale: modem/durations.py still describes the t mod 4 order.
