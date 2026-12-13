# run2398: the deuteron crystal: k deuterons, one a pixel, bonded by exchange

## Searched first
registry: no deuteron-crystal record. CRY-NEW-132 (a linked deuteron core sorts the slots, closures 8 and 20),
CRY-1934/1935 (old: deuteron chains along tick orbits; flat to A = 5). Run 2397 (CRY-NEW-185 and its addendum): frozen
alphas pull 3/4 w a touching pair, frozen deuterons 0; helium-4's relations (1,1,0,0,1,1) are two deuterons and four
shared cross pairs: helium-4 is the first deuteron crystal (13 Dec). In code: seesaws.deuteron(k, l) = (proton(k),
neutron(l)), the two roots add to one place (the e^c root), its seesaw opposite the right electron (electron = -proton,
neutrino = -neutron).
## The abstraction
A deuteron is one grain on one pixel; grains on touching pixels have all their nucleons neighbours. Up to four grains
can all touch (a point, a pair, a triangle, a tetrahedron), so the crystal of k <= 4 deuterons is exactly the machine's
ground pull of A = 2k nucleons, Z = k, every pair neighbours, on distinct slots: seesaws.ground_pull(2k, k), built
sparse here (the dense build is 4^A square). Totals: P(k) = (pairs) x pull per pair, in w; the gain of the k-th
deuteron G(k) = P(k) - P(k - 1).
## Predictions
D1 (check): the sparse build gives 54 (k = 1) and 30.524174696 (A = 3, 4), as the dense one.
D2: the gains alternate as deuterons pair: G(3) well below G(2) and G(4) (ratio G(3)/G(2) < 1/2). Measured
   (guide, not a result): binding added per deuteron 2.22, 26.07, 3.70, 24.51 MeV (d, He-4, Li-6, Be-8).
D3: the ground state's total spin is 1 for k odd and 0 for k even (d 1+, He-4 0+, Li-6 1+, Be-8 0+).
D4: at most five deuterons fit on ten distinct slots; the slots run out at k = 5 (neon-10 is no nucleus; the next
   shell needs two a slot, CRY-NEW-132): a limit of the slot picture, to be stated.
## Results (out.txt; seesaws.crystal, test_the_deuteron_crystal_alternates_in_spin)
| k | A | pull a pair (w) | total P(k) | gain G(k) | spin S | degeneracy |
| 1 | 2 | 54             | 54.000     | 54.000    | 1      | 3 |
| 2 | 4 | 30.524174696   | 183.145    | 129.145   | 0      | 1 |
| 3 | 6 | 16.779860852   | 251.698    | 68.553    | 1      | 3 |
| 4 | 8 | 14.144373656   | 396.042    | 144.345   | 0      | 1 |
D1 HELD: the sparse build gives the dense values (54, 30.524174696).
D3 HELD (exact): spin 1, 0, 1, 0 for one to four deuterons, a single multiplet each (degeneracy 3, 1, 3, 1), as the
   deuteron (1+), helium-4 (0+), lithium-6 (1+) and beryllium-8 (0+). Deuterons pair their spins. In Wigner's SU(4)
   limit lithium-6's lowest supermultiplet holds (S, T) = (1, 0) and (0, 1) together; the machine's spin split picks
   S = 1 (T not computed). Spin from the machine, no orbital motion in it: lithium-6's J = 1 is mostly S = 1, L = 0.
D2 HALF: the gains alternate (129, 69, 144: the third deuteron gains less than the second and the fourth), but the
   third gains 0.53 of the second, not under 1/2; measured (guide) 3.70/26.07 = 0.14. The pull a pair saturates
   (54, 30.5, 16.8, 14.1): the machine's spin-isospin part saturates and alternates.
Honest limit: with the spin share s = 0.24 the pull a pair is 30 (1 - s) + s X; the SU(4) mean 30 a pair grows with
   the number of pairs (1, 6, 15, 28 all touching) and the totals then grow without alternation (gains 35.8, 145.0,
   221.7, 331.1 w). The alternation lives in the spin split; physical binding needs the walk (the kinetic cost of the
   grains) and the touching count of real geometry, not all pairs neighbours.
D4: the ten slots hold five deuterons at most (k = 5 uses every slot, one choice; dim 258048 in its sector, to build
   in the sector directly); beyond, two a slot (CRY-NEW-132).
## Next
The grains on the walk: k deuterons as grains on the raster with the machine's bonds between touching grains, the
kinetic cost of each grain, the light; scored on the binding gains 2.22, 26.07, 3.70, 24.51 MeV.

## Lithium-7 (asked next, 13 Dec): three deuterons and a spare neutron, four grains all touching: touching(7, 3)
L1: spin S = 1/2 (lithium-7 is 3/2-, mostly S = 1/2 with L = 1; no orbital motion in the machine here, so 1/2 is
    the right answer and 3/2 would be wrong).
L2: the spare neutron gains less than the third deuteron (68.55 w). Measured (guide): neutron onto lithium-6 7.25 MeV.
## Lithium-7 results (out_lithium7.txt; seesaws.touching, test_lithium7_and_the_gap_at_five)
| nucleus | A, Z | pull a pair | total (w) | spin |
| triton, helium-3 | 3, 1 / 3, 2 | 30.524174696 | 91.573 | 1/2 |
| helium-5, lithium-5 | 5, 2 / 5, 3 | 19.555470499 | 195.555 | 1/2 |
| lithium-6 | 6, 3 | 16.779860852 | 251.698 | 1 |
| lithium-7, beryllium-7 | 7, 3 / 7, 4 | 14.391844489 | 302.229 | 1/2 |
L1 HELD: lithium-7's spin is 1/2 (one doublet); with L = 1 it makes the measured 3/2-, which the machine does not
   reach (no orbital motion here). Helium-5 the same (measured 3/2-: S = 1/2, L = 1).
L2 HELD: the neutron onto lithium-6 gains 50.53 w, less than the third deuteron's 68.55.
Mirrors exactly equal (triton = helium-3, helium-5 = lithium-5, lithium-7 = beryllium-7): the machine is charge
   symmetric (CRY-NEW-184); their differences are the light and the quark masses.
Not predicted, found: the neutron's gain onto the triton 91.57 w, onto helium-4 12.41 w, onto lithium-6 50.53 w.
   Helium-4 is closed: a fifth nucleon gains a seventh of what the fourth did. Measured neutron separations (guide):
   20.58 (helium-4), -0.73 (helium-5, unbound), 7.25 (lithium-7) MeV: the same order, smallest at five. The gap at
   mass five (no bound nucleus of five) shows in the machine's pull before any walk.
