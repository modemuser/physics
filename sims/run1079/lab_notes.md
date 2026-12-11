# Run 1079: the step with the pair against what was run with the adopted step (2026-11-19, night)

(the question was: shall I test the step with the pair against what was run with the
present one.)

The step tested (run 1078, B): the move; half the mass flip by mu = m N (N the clock); a turn of the spin
on ONE sign of the mass flip only, by the angle A with cos(A/2) = N/L, about an axis n, with the sign of the
parity of the site; half the mass flip. No dwell flip. Law on waves (`Direction.pair_law`):
sin^2 E = sin^2(m N) r^2 + (N/L)^2 |q|^2. The amount written is, as for the adopted step, minus the slope of
each angle in the field times the mean of its generator at the site:
   + m/(1+u)^2 (o1 + o2)/2  +  2 sg cl'(U) <P+ sigma.n> / sin(A/2),   u = U/2.
Every test is run twice in the same script, once with the adopted step and once with this one, so that the two
are compared like for like.

Two things are new in this step and are watched in every test:
- it needs an axis n at every site, which the law on waves does not show. Axes used: z, x, (1,1,1)/sqrt 3;
  in one dimension along the line and across it.
- its angle is still an angle whose cosine is clock over ruler: A = 2 theta, about 4 sqrt U.

Tests and predictions, written before the runs.
T0. Single waves on the lattice code: the phase per step is the pair law to rounding; a packet in a uniform
    field writes in total the forced amount of the law averaged over its momenta, to 1e-3.
T1. One dimension (four numbers per site), the body bound in a well given from outside, the step solved as a
    matrix, against Dirac's equation of the field (run 1071's three wells).
    P1a. "own law" (rest energy and speed read off the step's law): 1e-5 or better in the gentle well, as the
         adopted step (1e-6).
    P1b. "plain" (M = m N, c = N/L): much closer than for the adopted step (4%), since the rest energy is now
         m N exactly: below 0.5% in the gentle well.
    P1c. The two spin states, alike on every wave, are NOT alike in a field that changes from place to place:
         the bound levels come in pairs that differ, by less than 1e-4 of the binding energy in the gentle
         well. I do not know whether the axis along the line gives none.
    P1d. A bound body writes a positive amount at every site through a site with its neighbours (as adopted),
         at backgrounds 0.002 and 1e-5.
T2. Three dimensions, 128^3, body on both sublattices joined to its own field through a site with its eight
    neighbours, a bump of the field beside it (run 1073's setup), 80 steps.
    P2a. Momentum of body and field constant to 1e-11 of what the body gains, for every axis (it follows from
         writing the single amount at every step, whatever the step).
    P2b. What the body gains in momentum is the same for the three axes to 1e-3, and within 2% of the adopted
         step's (same law at long waves and small masses; m = 0.3).
    P2c. Taken back: at bare sites of the order of the total or more (the square root is still in it);
         through a site with its neighbours within a factor 10 of the adopted step's 3e-4. It depends on the
         angle between the spin and the axis.
    P2d. The energy counted at one instant: constant to the adopted step's order (2e-4 of what moves).

## Results (`pair1079.py`, `joined1079.py`, `dirac1079.py`; `out_*.txt`, `res_*.json`)

T0 held. 300 waves, three axes: the lattice code obeys the pair law to 4e-16, both spin states alike. Over two
steps a wave writes the forced amount (0.449714 against 0.449714). But step by step it writes -10.6 and +11.5
(axis z; -5.6 and +6.5 for x) where the adopted step writes 0.4648 at both: the pair's turn writes in
proportion to the spin along its axis on one sign of the mass flip, with the sign of the step, over sin(A/2).

T1, one dimension, lowest state (binding of the lattice state over each equation's, minus one):

| well | adopted: Dirac own law | pair: own law | adopted: plain | pair: plain | pair: spin states differ | pair: taken back through the box |
|---|---|---|---|---|---|---|
| gentle | +1.1e-6 | +0.97% | +4.0% | +1.5% | 1e-12 | none (5e-4 at a background of 1e-5) |
| medium | +2.1e-4 | +1.7% | +19% | +4.9% | 3e-9 | 6e-3 |
| steep | +0.34% | +12% | +26% | +22% | 2e-3 (first excited: 6%) | 5e-2 to 6e-2 |

The adopted step, in the same code with four numbers per site: spin states alike to 1e-12 in every well, nothing
taken back through the box (1e-27; 2e-8 for one excited state). The numbers of run 1071 are given back.
- P1a FAILED: the pair is 1% off Dirac's equation of the field in the gentle well, ten thousand times worse
  than the adopted step. The rest energy and the speed read off its law on waves do not give its bound state.
- P1b FAILED as written (1.5%, I said below 0.5%); the plain form is closer than for the adopted step (4%).
- P1c held in kind: in a field that changes from place to place the two spin states of the pair are not alike.
  Nothing in the gentle well, 2e-3 of the binding in the steep one, 6% for its excited state. Both axes give
  the same levels.
- P1d FAILED: the bound body with the pair takes back through a site with its neighbours in the medium and
  steep wells (0.6% to 10%), and at bare sites 2.5 to 54 times what it writes.

T2, three dimensions, 128^3, joined to its own field, 80 steps:

| | adopted | pair, axis z (along the spin) | pair, axis x (across) | pair, axis (1,1,1) |
|---|---|---|---|---|
| total momentum, of what the body gains | 3.5e-13 | 4.1e-13 | 4.0e-13 | 6.0e-13 |
| largest gain of the body | 5.090e-5 | 5.572e-5 | 5.559e-5 | 5.565e-5 |
| written per step, mean | 0.3889 | 0.3718 | 0.3717 | 0.3717 |
| taken back through the box, mean (late) | 2.2e-4 (6.5e-5) | 5.9e-2 (2.8e-2) | 1.2e-2 (1.5e-2) | 3.0e-2 (2.0e-2) |
| taken back at bare sites, over the total | 2.5 | 49 | 0.016 | 28 |
| energy counted at one instant, of what moves | 1.9e-4 | 4.5e-4 | 4.8e-4 | 4.7e-4 |

- P2a held: momentum is exact with the pair, about any axis.
- P2b FAILED: the gains differ between the axes by 0.2% (I said 1e-3) and from the adopted step by 9% (I said
  2%).
- P2c FAILED: through the box the pair takes back 50 to 300 times what the adopted step does. At bare sites
  it is the spin along the axis that decides: 49 times the total with the axis along the spin, 0.016 with the
  axis across it (the adopted step: 2.5), but there the box does not help (0.012).
- P2d held: the energy count is of the same order (4.5e-4 against 1.9e-4).

## Reading

The pair keeps what follows from writing the single amount at every step: exact momentum, and the energy count.
It does worse on the other two requirements. A bit is erased 50 to 300 times more through the box, and a bound
body, which with the adopted step erases nothing, erases with the pair. And in a field that changes from place
to place it is not Dirac's equation of that field to better than 1% (adopted: 1e-6), its two spin states come
apart, and what single sites write depends on an axis that the law on waves does not show.
So the step with the pair, as it stands, does not replace the dwell flip. The pair stays what run 1078 found:
the way a site can hold a whole ruler by direction on waves. Not looked at: whether a pair varying in space
with a rule of its own, or the axis tied to the body's spin, mends any of this.
Not checked: the medium and steep wells give the same numbers for the two axes to all digits printed; I take
it for a symmetry of the line and have not shown it.
