# run2347: the bracket as the coupling between holons; the lightest nuclei as the lowest levels of the swap operator

## Searched first
CRY-1888 (the bracket is the raster's connection; its open question: a coupling of pixels whose step is the bracket
along edges), CRY-1927 (only places, movers and +-changer close a triangle with two nucleon roots in adjacent
pixels), CRY-1904 (two-body Casimir summed over all pairs inside one E8: 1 : 1.4 : 1.93, bounded by 30 A),
CRY-1905 (inside one E8 every invariant sees d, t, closed four as one root times sqrt A), CRY-1900, CRY-1928 (counts
across holons, pairwise), CRY-NEW-129 (the carriers between nucleon roots: 20 movers, the changer pair),
CRY-NEW-130 (pair kernels: helium-4 1.28 of 21 counts). No record of a swap operator on clusters of holons.

## The operator (put in: one nucleon root a holon; what passes along an edge is the edge's own step)
Holons sit at points of E8's root lattice; a cluster is A mutually adjacent holons (all differences roots). Holon i
carries a nucleon root a_i. Along the edge i -> j with step r = x_j - x_i the quantum v = +-r passes:
  |.. a_i .. a_j ..>  ->  eps(-v, a_i) eps(v, a_j) |.. a_i - v .. a_j + v ..>   when both are nucleon roots,
eps the bracket's sign ([E_a, E_b] = eps(a, b) E_(a+b), physics.particles.feynman.eps). This is the term
(ad E_-v)_i (ad E_v)_j of the two-body Casimir, kept only for the carrier that is the edge itself: the geometry of
the cluster decides what passes where. The sum S = sum a_i is kept. Gain = the largest |eigenvalue| in the sector of
Z protons; the nucleus takes the cluster shape that gains most. Ratios only (no scale): t/d, He-3/d, He-4/d against
measured 3.813, 3.469, 12.720 (registry/data/iaea_ground_states.csv).

## Predictions (before computing)
R1. Only the 22 kind-keeping or kind-changing carriers act (movers, +-changer; a place never leaves both nucleon
    roots). The deuteron's gain is 1 or 2 (a block of two or three states).
R2. Triton over deuteron 2 to 3.5; helium-4 over deuteron 4 to 8: the loops add (Jacobi makes the signs consistent),
    more than pairs, but not the measured 12.7.
R3. Movers keep the kind, so two protons or two neutrons gain as much as a proton and a neutron: pp and nn "bound"
    like the deuteron. Predicted failure against nature.
R4. The spectrum is symmetric about 0 (the sign of the operator is a convention); the matrix is symmetric.
R5. The best clusters are holons at the five places' points (all differences movers), up to five holons.

## Results, one nucleon root a holon (out.txt)
22 carriers act (R1 held). Best gains: deuteron 1, pp 1, nn 1, triton and helium-3 sqrt3 = 1.732, helium-4
2 sqrt2 = 2.828; matrices symmetric, spectra symmetric (R4 held). Ratios t/d 1.732 (3.813), He-3/d 1.732 (3.469),
He-4/d 2.828 (12.720). R2 FAILED: the loops add less than pairs (sqrt of the channels, like hopping on a star), not
more. R3 held (pp and nn gain as the deuteron). R5 not read out.

## Part 2 (asked mid-run): a holon may hold a deuteron
What fits in one E8 is one nucleon root or a deuteron: a proton and a neutron root whose sum is a root (the joined
root, p + n = a place; 30 such pairs), as on 8 Dec. A carrier acts on a holon holding two roots as the bracket says,
as a derivation: ad E_v (E_a E_b) = [E_v, E_a] E_b + E_a [E_v, E_b]; a result that is not one nucleon root or a
linked p-n pair is dropped (projection). A nucleus of A with k deuteron holons sits on A - k mutually adjacent holons.
A single deuteron holon has no edge and gains nothing here: its own worth is inside the holon, not in this operator.
Predictions (before computing): P2a helium-4 as two deuteron holons gains about 2 (more channels on one edge), less
than as four singles (2.83); P2b the triton as a deuteron holon and a single gains about sqrt2; P2c so in this operator
deuteron holons are worth less than singles: more holons, more edges, more gain.
- Slip (part 2, first pass): only v = +r was passed for each ordered pair, so moves had no reverse (36 asymmetric entries; caught by the symmetry check, no numbers read). Fixed to v = +-r over unordered pairs, as in part 1.
- Slip (part 2, second pass): run under a 50-minute limit with buffered output; the limit stopped it in lithium-6 or
  A = 5 (up to 20^6 contents stepped in pure Python) and nothing was written, not even the light nuclei. Third pass:
  the light nuclei only (deuteron, triton, helium-3, helium-4), unbuffered, no limit; lithium-6 and A = 5 not run.

## Results, part 2 (out2.txt; third pass)
Gain (largest |eigenvalue|) by the number k of deuteron holons:
  deuteron  k=0: 1        k=1: 0
  triton    k=0: sqrt3    k=1: 1
  helium-3  k=0: sqrt3    k=1: 1
  helium-4  k=0: 2sqrt2   k=1: sqrt3   k=2: 1
The gain depends only on the number of holons H = A - k (H = 2: 1, 3: sqrt3, 4: 2sqrt2), never on what they hold: in
this operator a deuteron holon acts as one nucleon, and folding a pair into one holon loses exactly one holon's worth.
P2a FAILED (helium-4 as two deuteron holons gains 1, not about 2). P2b FAILED (triton with one deuteron holon gains 1,
not about sqrt2). P2c HELD (deuteron holons are worth less than singles).
Reading: the carrier moving one member of a linked pair breaks the link (p + n no longer a place) unless the partner
moves too, so the pair's channels are dropped by the projection; whatever holds a deuteron together sits inside the
holon, out of reach of this operator, as said before computing for the lone deuteron. Lithium-6 and A = 5 not run.
Ported 13 Dec: the logic now lives in physics.matter.nucleon_force.carrier_roots, clusters, swap_operator, swap_spectrum, cluster_gain, deuteron_pairs, holon_operator, holon_gain (tests in tests/test_nucleon_force.py).
