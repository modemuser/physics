# Run 2571: angular momentum on the holon and through the modem

Code: `src/python/physics/modem/angular_momentum.py`; tests: `src/python/physics/tests/modem/test_angular_momentum.py`
(13 tests). Exploring: the guide comparisons below are guides, marked so.

## The question

Three gaps across the package (run 2567, CRY-NEW-382; run 2568, CRY-NEW-381): no mixing law, no meson masses, no Higgs
potential; no 2+ excitations, no J = 1 photon operator, no orbital part or parity on clusters. All three are rotations:
angular momentum generates rotations, a mixing matrix is a rotation between families, the first 2+ states of even-even
nuclei are a rotor band E_J = J(J+1)/(2I). Build angular momentum on the holon first, then read it through the modem.

## Searched first

`registry.py find` with "angular momentum", "spin curl", "rotation generator", "Casimir", "Cabibbo", "rotor":
- CRY-1975 (run 2186): the walk's link current has Gordon's spin curl with g = 2 on the 16-component pair step. Its
  code is in the run, not in the package; the package's spin generators of the walk are in `quantum/spin.py`
  (`_spin_generators_16`, run 2265).
- CRY-1569: hydrogen's shells with angular momentum on the net (`atoms/on_the_net.py`): orbital l of a walker.
- CRY-823, CRY-1592: L as a constant of geodesic motion on the shares' metric (orbits, Lean).
- CRY-154, CRY-630: a chiral su(2) from the Chevalley shift of node 2 on the sixteen roots of copy 1 (old labels).
- CRY-725, CRY-809: the family triangle; the turn of three P = s_7 s_8 on the generations.
- CRY-350, CRY-157: the CKM summit, open.
- `modem/screening.py` and `modem/unification.py` give spin by name (gauge roots spin 1, family roots spin 1/2): a
  label, not a generator.
Nothing in the package had a rotation generator on the 248 or a Casimir.

## What is new

1. E8's Lie algebra built from its roots (a sign per pair of roots, epsilon(a, b) = (-1)^B(a,b), B the upper half of
   the Cartan matrix): Jacobi holds on every triple of the 24 generators and on 2000 random triples.
2. Three su(2)s and their Casimirs on the 248, and the theorem that no su(2) inside E8 gives the families' roots
   half-whole spin.
3. A root's angular momentum on the screen over a year, and its exact form on the tick's clocks.

## Predictions (written before computing)

- A root's su(2): e8 = e7 + (56, 2) + (1, 3); J3(b) = <b, c>/2 (from the root strings of a simply laced algebra).
- The principal su(2): spins = E8's exponents (Kostant), whole only.
- Half-whole j sets: 112 or 128 roots only (E8/2E8 has 120 classes of roots and 135 of norm-4 vectors); the 200
  family roots of the SU(5) x SU(5) labels can not be one of them, because 2 does not divide the index 5 of
  A4 x A4 in E8.
- Screen loop: the 28 roots of the tick's clocks (W, gluons, ring), which do not move in space (run 2435), carry no
  angular momentum; the families' roots carry some. FAILED (below).
- Family turn: a third of a turn; far from a Cabibbo-sized angle.

## Results

On the holon (exact):
- A root c's su(2) (e = E_c, f = -E_-c, h = c): J3(b) = <b, c>/2, so a root's eight labels p_k = <b, a_k> are twice
  its J3 under the simple roots' su(2)s. 4J^2 spectrum {0: 133, 3: 112, 8: 3}: 133 singlets, 56 doublets (j = 1/2),
  one triplet. The 112 doublet roots are those that meet c (<b, c> = +-1, a hand-over partner).
- E9's node theta (s_0 = s_theta): J3(b) = b_8/2. j = 0 exactly on the 126 roots of the storey E7, j = 1/2 on the
  112 with b_8 = +-1, j = 1 on +-theta. The last slab, 114 = 2 x 56 + 2, is spin: 56 doublets and theta's triplet.
- Two orthogonal roots (a_1 and theta): {0: 78, 3: 128, 8: 42}, i.e. 78 + 14 x 3 + 64 x 2, so(16) + 128 seen by
  so(3) x so(13).
- Principal (h = 2 rho, J3 = height): j = 1, 7, 11, 13, 17, 19, 23, 29, 4J^2 = 4j(j+1) with multiplicity 2j + 1.
  Kostant's link to the Coxeter element s_1 ... s_8 holds (its angles are the exponents in thirtieths of a turn); the
  tick's angles are 0, +-6, +-10, +-12, 15 thirtieths: the steady line, the clocks of five (1/5, 2/5 turn), three
  and two. The tick is a different element and is not the principal rotation.
- The pair as x ^ p: |a ^ b|^2 = 4 - <a, b>^2 = 3 for a meeting pair (s_a s_b a third of a turn), 4 for an
  orthogonal pair (half a turn).
- Owed, a theorem: over all 256 classes h/2 in E8/2E8 the half-whole sets have 0 (1 class), 112 (120) or 128 (135)
  roots; the families' roots are 200; best mismatch 88 roots. Spin 1/2 of the families is no rotation inside E8.
  Spin has to come from above the holon (E9 and up), as the screen's own rotation.

Through the modem (exact, default link order):
- Every root's screen path closes over a year: L = sum_t x_t x p_t has no orbital part, it is internal, and it
  points along one screen axis (x) for all 240 roots; L(-a) = L(a).
- sigma(a) = L_x(a)/YEAR (links' spatial units) is a quadratic form commuting with the tick:
      sigma(a) = sum_c kappa_c |a_c|^2/|a|^2,
      kappa_three = +1/2, kappa_two = -1/2, kappa_steady = 0,
      kappa_five(1/5 turn) = (3 phi - 4)/10, kappa_five(2/5 turn) = -(1 + 3 phi)/10.
  Gluons sigma = +1/2, W sigma = -1/2; the families: Q -7/120, u 1/15, d 1/6 and -2/15, L -1/8 and -17/40,
  e -1/10; X 1/24; ring -2/5 and -1/10. Sum over the 240 roots: -15 a tick (half a day).
- The prediction failed: the clocks' roots do not move but they turn the most (+-1/2).
- Spin and orbital: on the screen a lone root (and so every body, since the net move is linear in the summed root
  and zero on every root, run 2435) has internal angular momentum only; orbital angular momentum is the net walker's
  x x k (CRY-1569), a different carrier. Whether sigma is the walk's spin (CRY-1975) needs a map from roots to the
  walk's 16 components, which the package does not have: owed.

Guides (marked as guides):
- Rotor: E(4+)/E(2+) = 10/3, E(6+)/E(2+) = 7 from any su(2) Casimir; Sym^2 of j = 1 is J = 0, 2 and Sym^4 is
  J = 0, 2, 4: identical spin-1 bosons give an even band. No comparison: `nuclei.measured` reads ground states only.
  Needed: `nuclei.measured.levels(Z, N)` from registry/data/iaea_levels.csv (columns energy, jp, jp_order), then the
  first 2+ and 4+ of each even-even nuclide.
- Family rotation: P = s_7 s_8 turns the a_7, a_8 plane by 1/3 of a turn (principal su(2) of that A2; the
  families a j = 1 triplet). As a mixing angle it misses the Cabibbo angle by far. The holon's smallest turn is the
  Coxeter element's thirtieth, sin(2 pi/30) = 0.208, against |V_us| about 0.22 (PDG review; not in the package's
  data): a guide only, with no mechanism that makes a mixing angle of it. `particles.measured` has S052 (|V_cb|,
  |V_ub|) and no |V_us|: a reader (the PDG's |V_us| listing in fetch_pdg.py) is owed.

## Put-ins

None. Read: the link order (config `link_order`'s default in `modem.links`). The sign convention epsilon of the
bracket is a choice of basis; every spectrum above is independent of it.

## Slips

- A scratch prototype (outside the package) came before the tests; the package's tests were then written first and
  seen red (ImportError). The x ^ p test was added after the module and was not seen red.
- The first test draft had the holon's total screen spin as -60 a tick (forgot the factor 4 of the doubled corners);
  it is -15.

## Limits

- One link order (the default); under 't mod 4' roots drift and L depends on the origin.
- The so(3) of the screen's space (E12's complement) is not built here; the su(2)s are inside E8.
- The su(2) whose half-whole roots are the families' does not exist in E8; which rotation above E8 gives it is open.

## Tests

`PYTHONPATH=. python -m physics.tests.modem.test_angular_momentum`: 13 ok (4 s). test_sides, test_config,
test_numbers: ok (the new module has no bare number).
