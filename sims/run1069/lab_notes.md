# Run 1069: a bound body (19 Nov 2026)

Why: we chose "a bound body" as the next step towards the Schrodinger equation. Run 1061: what a body still
takes back is the change of its shape; run 1068: a free body spreads as Schrodinger's equation says. A body
bound in a field keeps its shape: Schrodinger's stationary state.

Setup: one dimension, the adopted step, m = 0.2, a field given from outside, U(x) = U0 + A exp(-x^2 / (2 s^2)),
A = 0.02, s = 30, U0 = 0.002 and 1e-5, on 1024 sites. One beat (the step with +theta, then with -theta) is built
as a matrix on the 2048 amplitudes and diagonalised. Bound states: states with phase E per step between 0 and
the rest energy far from the well, and 90% of their weight within 4 s of the centre.
Schrodinger: H = V(x) + p (1/(2 M(x))) p on the same sites, with V(x) the step's own energy at rest in the local
field, arcsin((N/L) sin(m L)), and 1/M(x) the second slope of the step's own law at p = 0 in the local field.
Binding energy = rest energy far away minus E.
Amounts: for each bound state, the two amounts of a beat added at each site (as in run 1060); negative share.

Predictions, before the run:
- B1. One or two bound states.
- B2. Binding energies within 5% of Schrodinger's.
- B3. The weight of the lowest state matches Schrodinger's lowest state: summed difference below 2%.
- B4. Negative share of what a bound state writes per beat: zero to rounding (below 1e-10), at U0 = 0.002 and at
  U0 = 1e-5.

## First attempt (`bound1069.py`): the energy holds, my amounts were set up wrongly

- B1: the lattice beat has the bound level twice, once on each sublattice (binding 2.2597e-3 both, width 30.5).
  Schrodinger has two levels, 2.2396e-3 and 2.3e-5; the shallow one is not among the lattice states I selected
  (90% of the weight within 4 s).
- B2 for the lowest level: +0.90% (U0 = 0.002) and +0.90% (U0 = 1e-5). Held.
- B3 as computed is void: a state on one sublattice against a smooth profile differs by 1.0 by construction.
- B4 as computed is void: I added the two amounts of a beat at the same site, but a state on one sublattice
  writes with +theta on even sites and with -theta on odd sites; nothing meets. (126% and 203%.)
Second attempt (`body1069.py`): the body of ticking.tex itself: the dwell sign is the parity of the site, one
step T the same at every tick, on all sites; its states of one phase per step; amounts per single step, bare
and through a site with its two neighbours, C s = s/2 + (s(x-1) + s(x+1))/4; weights compared after the same C.
Predictions B2, B3, B4 unchanged, B4 for the amounts through C.

## Results, second attempt (`body1069.py`): the body on both sublattices, bound in the well

| background | binding, lattice | binding, Schrodinger | off by | weight differs by | written per step | negative share, bare | through the box | least amount through the box |
|---|---|---|---|---|---|---|---|---|
| 0.002 | 2.25968e-3 | 2.23958e-3 | +0.90% | 0.64% | 0.20405 | 1.26 | 0 | +1.7e-15 |
| 1e-5 | 2.26155e-3 | 2.24137e-3 | +0.90% | 0.64% | 0.20448 | 2.03 | 0 | +1.8e-15 |
| 1e-8 | 2.26156e-3 | 2.24137e-3 | +0.90% | 0.64% | 0.20448 | 3.00 | 2.7e-4 | -2.7e-6 |

- B1: one bound state of the step (not two: with the sign by site the two sublattices belong to one body);
  Schrodinger has a second, very shallow level (2.3e-5) that is not among the lattice states selected.
- B2 held: +0.90%. B3 held: 0.64%. Weight on the even sites exactly 0.500000.
- The bound body writes the same total at every step (0.20405, 0.20405), and through the box the pattern at the
  sites is the same from one step to the next to 1e-13.
- B4 held: through a site with its two neighbours the bound body writes a positive amount at every site, at
  backgrounds of 0.002 and 1e-5. At bare sites one sublattice takes back against the other (1.3 and 2.0 times
  the total).
- Beyond the prediction: at a background of 1e-8 the box of three sites leaves 2.7e-4 negative (least amount
  -2.7e-6). Not looked into: whether a wider box removes it, or where in the body it sits.

So a body bound in a well of the field is Schrodinger's bound state to 0.9% in energy and 0.6% in shape, it
keeps its shape, writes a steady amount, and read over a site with its neighbours it erases nothing at
backgrounds down to 1e-5. One dimension; a field given from outside (the body's own field is not joined); one
well; one mass.
