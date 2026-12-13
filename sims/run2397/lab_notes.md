# run2397: the alpha-alpha bond by folding two helium-4 units on the raster

## Searched first
registry: no alpha-alpha or folding record on the new map (CRY-158, old map, an FCC bond saturation, not this).
matter.nucleus: the chart counts helium-4 units with chart_pair = 5.28 MeV a touching pair of units (fitted, priced
measured in config since shake 2). seesaws.pair_energy: 2 (day product) x (spin exchange) as a spin-isospin operator.
CRY-NEW-181: best point s = 0.2398, kappa/w = 39.39 at kappa = m c^2/ℸ.
## The idea (13 Dec: each level hands up a few numbers; no sweeps over the level below)
Two helium-4 units, each frozen in its own ground state (few_body, A = 4, R2 = 16), placed on the raster. A nucleon of
one unit and a nucleon of the other are distinguishable and each unit is spin-isospin saturated (one nucleon of each
of the four spin-isospin states), so a cross pair feels the pair operator averaged over its 16 spin-isospin states:
the trace. With day = (6b - 9/2) + 30 t.t' and exchange = 1/2 + 2 s.s', Tr(2 day exchange)/16 = 6b - 9/2: the cross
pull is the scalar part only, 9/2 - 6b w per touching pair (b the places the two slots share).
Folding: sample both units' configurations from their ground states, shift the second by raster vectors, reject any
sample with two nucleons on one place (the hard core), count touching cross pairs (|a - b|^2 = 2) and the light
between protons (two of four in each unit, chosen at random). Bin by the distance between the units' centres.
## Predictions
F1 (exact): the cross pull is 9/2 - 6b w per touching pair; with the slots chosen best it is at most 9/2 w, against
   30.5 w inside a unit: the machine saturates (closed spin-isospin units barely pull on each other).
F2: the frozen bond, -min over distance of (pull + light), is of the order of the 2.4 MeV per bond of cluster counting
   (C-12: 7.27/3, O-16: 14.44/6), within a factor 2. The chart's 5.28 MeV is in the chart's own convention (other
   terms absorb part of it); compared, not matched.
F3: at the minimum the hard core rejects a large share of samples: the frozen units overlap, so antisymmetry
   (missing here beyond the hard core) matters; a limit, not a result.
## Results (out.txt)
Raster unit: kappa = m c^2/ℸ = 3 hbar^2/(2 m u^2) gives u = sqrt(45) hbar/(m c) = 1.410 fm; touching = sqrt2 u = 2.0 fm.
F1 HELD (exact, now seesaws.cross_pull, test_closed_units_barely_pull_on_each_other): between two closed helium-4
   units the pull per touching cross pair is the scalar part only, 3/4 w at best and 3/8 w at worst over the slot
   choices, against 30.1 w inside a unit (40 times weaker). The spin-isospin parts trace out on a closed unit.
F2 FAILED at the physical distance. Direct fold, best slots, w = kappa/39.39 = 0.795 MeV:
   centres 2.5-3.0 u (3.5-4.2 fm, where two alphas touch): pull -0.72, light +1.48, total +0.75 MeV (repelled);
   centres 2.0-2.5 u: -1.59 + 1.74 = +0.15; the only attraction is at centres below 2 u (2.8 fm), where the
   two units overlap: -2.37 MeV at 0.5-1.0 u (264 samples). That overlap is the region antisymmetry forbids
   (eight nucleons in one s-shell); the number's nearness to the 2.42 MeV a bond of cluster counting is NOT
   counted as a hit. No bond of frozen units at touching distance.
F3: the hard core rejects samples only at the smallest shifts (acceptance min 0.545, median 1.000).
## Reading
Closed units barely pull on each other through the direct term: the machine's pull saturates, as nuclear forces
do. Two alphas are not bound in nature either (beryllium-8 is 0.092 MeV above two alphas), so a repulsive frozen
fold at touching distance is not wrong; but carbon-12 (7.27 MeV below three alphas) needs attraction the direct
term does not have. What the fold leaves out is the exchange term between the units (antisymmetry across them):
for a pull that is mostly exchange, as this one is (the day product and the spin exchange), the cross attraction
lives there. Next round: the fold's exchange term (one nucleon of each unit traded), then the alpha-alpha curve,
then beryllium-8 and carbon-12 on it.
## Limits
Frozen units (no polarisation); no exchange term; light between protons at random choice of two per unit;
Monte Carlo 4000 samples a shift; best slots for the cross pull (worst halves it).
## Addendum (13 Dec, asked: why helium, when it is the deuterons that crystallize?)
Two deuteron units (slots of ground_pull(2, 1), b = 0 inside) on four distinct slots: seesaws.cross_pull(2, 1) gives
the scalar part 0 w at best and -1.5 w at worst per touching cross pair. In a product of two deuterons the isospin
term averages to zero (isospin 0) and the spin term multiplies by 1 + 4<s>.<s'> (2 aligned, 1 at m = 0, 0 anti), so
whatever the spins, two frozen deuterons do not pull either. No frozen unit sticks by the direct term: what binds
grains is exchange, nucleons shared between them. Helium-4's six relations (1,1,0,0,1,1) are two disjoint pairs and
four cross pairs that share a place, pulling only because the state is shared: helium-4 is the first deuteron crystal.
