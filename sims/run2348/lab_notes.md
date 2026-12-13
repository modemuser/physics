# run2348: the neutrino-layer lead put into code, piece by piece; the framework fills the shells

## Searched first
registry find "slot disjoint layer", "Petersen Kneser", "filling order nucleon shell gap", "separation energy
closure": 0 records. Found by reading: CRY-1627 (the ten neutral lepton-doublet roots sit on the ten pairs of the five
places; root a is the Higgs-type root for b exactly when their pairs are disjoint; disjoint roots have product 0),
CRY-1898 (nucleon products: same kind +1 sharing a place, 0 disjoint; p with n +1 same slot, 0 one shared place,
-1 disjoint), CRY-1884 (on eight places, closed fours hold 8, 14, 20, 28 of a kind), CRY-1868, CRY-1883 (the two
series as exact counts), CRY-1993 (the swap point needs r_v in [0.80, 0.85], scanned). The lead itself is from 8 Dec,
by hand, never a record: ten neutrino slots, layers from one slot 1, 3, 6 by disjointness, two a slot: 2, 8, 20,
the count ending at 20 where the measured numbers leave the oscillator.

## Pieces put in, one at a time (package: matter.slots)
1. A root's slot: the pair of places it sits on, read from the roots (no table typed in).
2. Disjointness of slots read from products of the roots.
3. The layers from one slot under 'disjoint' (by hand: the Petersen graph K(5,2), layers 1, 3, 6).
4. Two a slot: each nucleon root may be taken twice (a multiplicity put in, as for spin).
5. The framework's own cost of a set: |S|^2 = sum of all products <a, b> of its members (the pair form of the bracket,
   CRY-1898); and, second, the overlap of the members' days (CRY-1910). Lowest cost for n nucleons of one kind, exact
   over all 3^10 multisets; closures read from the second difference E(n+1) - 2E(n) + E(n-1), as the measured drops.

## Predictions (before computing)
L1. Slots, disjointness and layers come out of the roots: 10 slots, product 0 exactly on disjoint pairs, layers 1, 3, 6.
L2. The lowest cost does NOT follow the layers: the three slots disjoint from one slot share places among themselves
    (the Petersen graph has no triangle), so at most two slots are mutually disjoint. With two a slot I expect the
    clearest closure at 4 of a kind (two disjoint slots, doubled), not at 8; closures at 2, 8 and 20 together:
    probability about 15 per cent.
L3. The day overlap orders sets of one kind as |S|^2 does (for one kind it differs by constants), so the same closures.
L4. Whatever the costs give, nothing continues past 20 of a kind: ten slots, twice, is the end.

## Piece 6, added after the first results (prediction by hand before computing)
A hop between disjoint slots is the Higgs-type relation (CRY-1627). Let a nucleon hop between the slots of one kind
along it, amplitude the bracket's sign of the step (b = a + (b - a) is not a root for disjoint same-kind roots, product 0;
the hop is read as the swap through the neutrino on the fifth place: eps of the two steps), and read the levels.
Predicted by hand for the unsigned graph (Petersen): levels 3, 1, -2 with multiplicities 1, 5, 4; twice: 2, 10, 8, so
closures at 2, 12, 20 (from the top) or 8, 18, 20 (from the bottom); not 2, 8, 20. Signs could change it.

## Results (out.txt, results.json; exact)
1-3 (L1 HELD): every proton, neutron and neutrino root sits on its own pair of the five places, read from the roots;
  product 0 exactly on disjoint pairs, +1 when sharing one place (all three kinds); proton with neutron -1 disjoint,
  0 sharing one place, +1 same slot. Layers from one root under 'product 0': 1, 3, 6 for neutrinos and protons alike;
  running 1, 4, 10; twice 2, 8, 20. The lead's counts are the roots' own structure (the Petersen graph K(5,2)).
4-5 (L2 FAILED in the detail, held in the main): the lowest |S|^2 for n of one kind, each root up to twice, has its
  largest second differences at n = 5, 10, 15 (the five places: the cheapest fill spreads evenly over the places),
  smaller steps at 2, 3, 7, 8, 12, 13; not 4 as predicted, and not 2, 8, 20. L3 HELD: the day overlap gives the same
  closures (second differences 6, 18, 18, 6, 30, ...). The pair form does not fill by layers.
6: the hop between disjoint slots through the place outside both, with the bracket's signs, on the proton roots:
  symmetric, 30 entries, levels -3 (1), -1 (5), 2 (4), exactly minus the Petersen spectrum (predicted by hand for the
  unsigned graph: 3, 1, -2 with 1, 5, 4: held). Filled from the bottom, two a slot: closures 2, 12, 20. The neutrino
  roots have no such route (neutrino minus a place is never a root): their hop is not this one (not pursued).

## Reading
- Proven by computation: the counts 2, 8, 20 are the layers of disjointness among the ten slots, in the roots.
- Neither of the framework's two fills tried gives them as closures: the pair form closes every five (the places),
  the hop through a place closes at 2, 12, 20. The layers are a distance (how many disjoint hops from a starting slot),
  and neither a pair cost nor a hop's levels is that distance.
- What would turn distance into order is a centre: filling outward from one slot, nearest first. That is the shell
  model's mean field; the framework would have to say what the centre is (a first slot, the deuteron, the core of
  crystallised deuterons). Not tried here; one round.

## Slip
- slot() first read the lowest place-charge; neutrino roots carry the opposite sign (+3/5 on their two places), so it
  failed its own check; fixed to 'the two places that differ from the other three'.
Ported 13 Dec: the logic now lives in physics.matter.slots.hop_sign, hop_matrix, hop_levels (step 6) (tests in tests/test_slots.py).
