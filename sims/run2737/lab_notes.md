# Run 2737: the tick's own screen, E8 on the plane where the day turns (a 30-fold screen)

Test-driven physics: the targets come first as tests (src/python/physics/tests/modem/test_tick_screen.py), seen red,
then the physics goes into the package (physics.modem.tick_screen; the screen is the modem's). No scripts here; the
tests are the run. Record CRY-NEW-533.

## Searched first

The coordinator's brief: `registry.py find` and `seen.py` with `Coxeter plane Petrie projection` and `cyclotomic model
set thirty fold`, this repository and the private tree. Found: CRY-NEW-526 (run 2730, Boyle, Dickens and Flicker's
conformal quasicrystals on the Coxeter groups), CRY-1434 (quaternion turns of E8 give four planes), CRY-1759 (the turn
of E_k returning at E_(k+h)), CRY-563 and H-091 (c's eight rings in its Coxeter plane at the Perron-Frobenius radii,
physics.e8.lattice.coxeter_orbit_radii, physics.machine.two_ticks.coxeter_radii), the island records CRY-681..688
(Z[zeta_n] modules on the pocket ladder), HL-75. Read also: run 2729 (CRY-NEW-525, the layered screen: the tick's
five-fold plane, A4*'s five classes, Penrose), run 2734 (CRY-NEW-530, {3,5,3} in E10; its lead: a flat pattern with
both five- and three-fold centres needs a Z[zeta_15]-module of rank 8), run 2597/2599 (two_ticks: w and c').
None builds the cut-and-project set of E8 on a Coxeter plane, its window, its inflation, its layer classes, or relates it
to the layered screen. New here: all of that.

## A slip in the brief, found before writing a test

The brief says the tick has eigenvalues zeta_30^m for E8's exponents. The package's tick (config tick_element =
'nine reflections', the default) is w = s_0 s_1 ... s_8, E9's Coxeter element; on E8 it is 1 + w_2 + w_3 + w_5 on
1 + 1 + 2 + 4 directions (class A4 + A2 + A1, two_ticks' docstring, run 2597): characteristic polynomial
(x - 1)(x + 1) Phi_3 Phi_5, not Phi_30. The element with Phi_30 is c' = s_theta w, E9's node taken back (config
tick_element = 'eight reflections', E8's own Coxeter element in the tick's order). So target 1 is written for the
tick as config gives it, and the screen is built on c' (the day's fused element, the only Coxeter element the package
derives from the tick); all Coxeter elements are conjugate in W(E8) (Humphreys 1990 sec. 3.16), so the screen does not
depend on which up to an isometry.

## Tested, and why (the targets, each a test)

Sources checked at Crossref: Zamolodchikov 1989, Int. J. Mod. Phys. A 4, 4235, doi 10.1142/S0217751X8900176X; Baake
and Grimm, Aperiodic Order vol. 1 (CUP 2013), doi 10.1017/CBO9781139025256; Humphreys, Reflection Groups and Coxeter
Groups (CUP 1990), doi 10.1017/CBO9780511623646; Masley and Montgomery 1976, J. reine angew. Math. 286/287, 248,
doi 10.1515/crll.1976.286-287.248; Washington, Introduction to Cyclotomic Fields (GTM 83), doi 10.1007/978-1-4612-1934-7.
Coxeter, Regular Polytopes (3rd ed., Dover 1973), no DOI.

1. E8 is a Z[zeta_30]-module of rank 1 under the tick: Phi_30(tick) = 0 on E8 and one vector g with g, tick g, ...,
   tick^7 g a Z-basis (Q(zeta_30) = Q(zeta_15) has class number 1, Masley and Montgomery, so every torsion-free
   rank-1 module is free). Under c' (the same target for the fused element) and under the tick as config gives it.
2. Petrie (Coxeter 1973, the 4_21 polytope's Petrie projection; Zamolodchikov 1989's masses): c' has exponents
   1, 7, 11, 13, 17, 19, 23, 29 (Humphreys 3.16-3.19); the 240 roots project onto c's first plane as eight regular
   30-gons, radii m_1 = 1, m_2 = 2 cos(pi/5), m_3 = 2 cos(pi/30), m_4 = 2 m_2 cos(7 pi/30), m_5 = 2 m_2 cos(2 pi/15),
   m_6 = 2 m_2 cos(pi/30), m_7 = 4 m_2 cos(pi/5) cos(7 pi/30), m_8 = 4 m_2 cos(pi/5) cos(2 pi/15).
3. Baake and Grimm ch. 7 (cyclotomic model sets): the projection onto the four planes P_1, P_7, P_11, P_13 is the
   Minkowski embedding: pi_m(x) = sigma_m(xi_x) pi_m(g), xi_x in Z[zeta_30] the coordinate of x; the physical plane
   P_1, internal space P_7 + P_11 + P_13 (R^6), the window the internal shadow of E8's Voronoi cell (no radius put
   in: V = {x : <x, r> <= 1 for every root}); the model set is invariant under the turn by 1/30 about its centre
   (so under 1/2, 1/3, 1/5: each tested); its inflation: a unit lambda of the real subfield Z[2 cos(pi/15)] (degree
   4) that is Pisot-Vijayaraghavan for P_1 (|sigma_1| > 1, |sigma_7|, |sigma_11|, |sigma_13| < 1); lambda Lambda in
   Lambda.
4. Run 2734's {3,5,3} boundary (12 five-fold, 20 three-fold, 30 two-fold centres a seed) against the tick screen:
   which turn orders the screen admits (2, 3, 5: target), and the target that the seed's local group is the screen's.
5. Run 2729's layered screen against the tick screen: same plane? a sub-pattern? a projection? Each as a test.
6. The tick screen's layer classes: E8 / (1 - c'^6) E8, E8 / (1 - c'^10) E8, E8 / (1 - c'^15) E8 (the primes of
   Z[zeta_30] above 5, 3, 2; 1 - zeta_30 itself is a unit since 30 is not a prime power, so no class from it), and
   the dictionary's numbers: 6Y mod 5 (run 2729's depth), triality, 2 T3 mod 2.

## Predictions (written before any computation of this run)

1. Under the tick as config gives it (w): Phi_30(w) != 0: the target is not reached: EXPECTED FAILURE (it turns
   green under tick_element = 'eight reflections'). Under c': Phi_30(c') = 0 and a root g with
   |det[g, c' g, ..., c'^7 g]| = 1 exists (I expect among the 240 roots; if not, among the norm-4 vectors).
2. Held: exponents as listed; eight rings of 30 points each a regular 30-gon; radii equal to the closed forms to 1e-12.
3. Minkowski: holds to 1e-9 on all roots. Window: the Voronoi cell has inradius 1/sqrt2 and circumradius 1 (the deep
   holes, E8's covering radius), so the window W lies between the internal balls of radii 1/sqrt2 and 1. Symmetry: the
   model set within radius R (I take R^2 = 6, a few hundred points) is kept by c' exactly, hence by c'^15, c'^10, c'^6.
   PV units: one exists in Z[2 cos(pi/15)]; I do not know its size; guess about 4 to 8 on the screen. If all three
   internal conjugates are below 1/sqrt2 in size, lambda W is inside the inner ball, inside W: inflation proved by the
   sandwich; otherwise check by the window's own test and, failing, by a power of lambda.
4. Turns: 2, 3, 5 (and 6, 10, 15, 30) admitted; 4 not (zeta_4 not in Q(zeta_30)). So every kind of centre the {3,5,3}
   boundary has appears in the tick screen (green), where run 2729's screen lacked the three-fold. But the local group:
   [3,5]'s rotations (A5, order 60, largest element order 5) against the screen centre's group (cyclic of order 30, with
   reflections dihedral of order 60, D30): A5 is no subgroup of O(2): the target "the {3,5,3} boundary has the tick
   screen's local symmetry" stays an EXPECTED FAILURE; the two groups share only their order 60 (with the reflections:
   the bipartite Coxeter element's halves A and B are involutions keeping its plane).
5. The layered screen's plane P_(5,1)(w) is not the Coxeter plane: its shadow of E8 has rank 4 (kernel A4' of rank 4),
   the Coxeter plane's rank 8 (injective). Module: E8 = L5 + c'^10 L5 with L5 = Z[c'^6] g (Z[zeta_15] = Z[zeta_5] +
   zeta_3 Z[zeta_5]); the shadow of L5 is a Z[zeta_5]-module of rank 4, similar to the layered screen's module:
   GREEN (the tick screen's module is two layered-screen modules a third of a turn apart). But the Penrose point set is
   NOT a sub-pattern: sigma_11 fixes Q(zeta_5), so on L5 the internal P_11 shadow equals the screen shadow up to one
   scale; a bounded window keeps only finitely many points of L5: EXPECTED FAILURE (target "the layered screen is a
   sub-pattern of the tick screen"). Projection: c'^6 is of class 2A4 (Phi_5^2), w^6 of class A4 (Phi_5 (x - 1)^4):
   different classes of order 5; no projection of one screen onto the other: EXPECTED FAILURE as a target.
6. Classes: E8 / (1 - c'^6) E8 = (Z/5)^2 (F_25, residue field of the one prime above 5, e = 4, f = 2); E8 / (1 - c'^10) E8
   = (Z/3)^4 (F_81, e = 2, f = 4); E8 / 2 E8 = (Z/2)^8 (two primes of norm 16). No root in class 0 (min norms of the
   sublattices 2.76 x 2 and 6 > 2). Roots spread evenly: 10 in each of the 24 nonzero classes mod 5, 3 in each of the 80
   mod 3. The dictionary: 6Y mod 5 a function of the class mod (1 - c'^6): I predict NO (theta, which c' = s_theta w
   adds, is a Q root, 6Y(theta) = -1, not 0 mod 5; a random Z/5 functional has chance 1/5^6 to vanish there); triality
   a function of the class mod (1 - c'^10): NO (triality(theta) = -1); 2 T3 mod 2 a function of the class mod 2: YES,
   but trivially (any whole linear label is): a guard, not a finding. The two misses stay EXPECTED FAILURES.

## Red first

The tests were written first (tests/modem/test_tick_screen.py, 26 tests) and run against an empty
physics.modem.tick_screen: 20 FAIL (every target and fact that needs the module) and 6 xfail (the six marked targets,
red on the missing module; all six marks written with the tests, before any computation).

## Results (computed; exact integers and sympy where it matters, floats to 1e-9 to 1e-12 for shadows)

26 tests: 20 ok, 6 expected failures. Module physics.modem.tick_screen (modem side: reads e8, machine.tick,
machine.two_ticks, modem.screen).

1. The tick w: clock_parts (x - 1)(x + 1) Phi_3 Phi_5; Phi_30(w) != 0; no generator. EXPECTED FAILURE as predicted
   (and under PHYSICS_SET="tick_element=eight reflections" the target is reached: checked, it reports REACHED).
   The fused tick c' = s_theta w: Phi_30(c') = 0, exponents 1, 7, 11, 13, 17, 19, 23, 29. TARGET REACHED: E8 is a free
   Z[zeta_30]-module of rank one, and EVERY one of the 240 roots generates it (det[g, c' g, ..., c'^7 g] = +-1 for all);
   so nothing is chosen: g = -theta, E9's own node, the package's first root. Not predicted: all roots generate.
2. TARGET REACHED: eight regular 30-gons (pi_1(c' x) = zeta_30 pi_1(x) to 1e-12 along each ring), radii over the
   smallest equal to the closed forms m_2 = 2 cos(pi/5), m_3 = 2 cos(pi/30), m_4 = 2 m_2 cos(7 pi/30),
   m_5 = 2 m_2 cos(2 pi/15), m_6 = 2 m_2 cos(pi/30), m_7 = 4 m_2 cos(pi/5) cos(7 pi/30), m_8 = 4 m_2 cos(pi/5) cos(2 pi/15)
   to 1e-12. Squared radii of the root rings on the screen (|root|^2 = 2): 0.05676, 0.14859, 0.22454, 0.32824, 0.49603,
   0.58786, 0.85935, 1.29862.
3. Guard: sum_m |pi_m x|^2 = 2 on every root, pi_m(c' x) = zeta^m pi_m(x). TARGET REACHED (Minkowski): pi_m(x) =
   sigma_m(xi_x) pi_m(g) on all 240 roots and all four planes to 1e-10, coordinates round-trip. The window: 19440
   vertices (2160 deep, 17280 shallow), inradius 1/sqrt2, circumradius 1, checked on lattice points. The model set on
   |pi_1 x|^2 <= 12: 121 points = the centre and four rings of thirty at |pi_1 x|^2 = 1.29862, 3.39979, 7.51043,
   11.34957; the first is the heaviest root ring m_8 (internal norm 2 - 1.29862 = 0.70138, inside); the other seven
   root rings have internal norm above 1 and are not shown. No point on the window's boundary (no singular point,
   unlike run 2729's closed windows). TARGET REACHED: the patch is kept by c', c'^15, c'^10, c'^6 (30-, 2-, 3-, 5-fold).
   THE INFLATION: the smallest PV unit of Z[t], t = 2 cos(pi/15), is
       lambda = t^2 + t - 1 = 1 + 2 cos(pi/15) + 2 cos(2 pi/15) = 4.78339,
       minimal polynomial x^4 - 4 x^3 - 4 x^2 + x + 1, conjugates -0.74724 (P_7), -0.54732 (P_11), 0.51117 (P_13);
   its matrix (c' + c'^-1)^2 + (c' + c'^-1) - 1 is whole, det 1, and stretches P_m by sigma_m(lambda) (to 1e-9). The
   sandwich does NOT decide it (0.74724 > 1/sqrt2 = 0.70711, a slip of my prediction's hope); checked instead at every
   vertex of the Voronoi cell (one per orbit of c' and -1): lambda* W inside W. TARGET REACHED: lambda Lambda inside
   Lambda (the patch |pi_1 x|^2 <= 12/lambda^2 inflated lies in the screen).
4. TARGET REACHED: the tick screen admits turns of orders 1, 2, 3, 5, 6, 10, 15, 30 (the divisors of the day), so every
   kind of centre of the {3,5,3} boundary (5, 3, 2) is there; no quarter turn. The bipartite Coxeter element A B
   (A = s_1 s_4 s_6 s_8, B = s_2 s_3 s_5 s_7, each four commuting reflections) has A and B acting on its plane as
   mirrors; <A, B> acts as the dihedral group of order 60. EXPECTED FAILURE as predicted: the seed's local group (A5,
   order 60, largest turn 5, centres at 62 points of the sphere) is not the screen's (largest turn 30, all centres at
   one point; A5 is no subgroup of O(2)). They share the turn orders 2, 3, 5 and the order 60.
5. The layered screen's plane kills the 20 roots of A4' (rank-4 shadow); the tick screen kills none (rank 8, Phi_30
   irreducible). Principal angles between the two planes: 50.976 and 84.774 degrees. Module: with L5 = Z[c'^6] g,
   E8 = L5 + c'^10 L5 (det +-1): the tick screen's module is two layered-screen modules a third of a turn apart
   (Z[zeta_15] = Z[zeta_5] + zeta_3 Z[zeta_5]); the shadows of L5 are a Z[zeta_5]-module similar to run 2729's (s_1/s_0
   a fifth of a turn). EXPECTED FAILURE as predicted: the Penrose set is not a sub-pattern: on L5, |pi_11 x|/|pi_1 x| =
   0.33826 for every point (sigma_11 fixes Q(zeta_5)), so the window keeps a finite part only: of 346 layered points
   within radius 6, 13 lie in the tick screen (all within screen radius 1.84), either orientation. EXPECTED FAILURE as
   predicted: no projection of one onto the other: c'^6 is 2A4 (Phi_5^2), w^6 is A4 (Phi_5 (x - 1)^4), the planes differ.
6. TARGET REACHED: E8/(1 - c'^6)E8 = (Z/5)^2, E8/(1 - c'^10)E8 = (Z/3)^4, E8/2E8 = (Z/2)^8, 1 - c' unimodular.
   As predicted, no root in class 0, ten roots in each of the 24 classes mod (1 - zeta_5), three in each of the 80 mod
   (1 - zeta_3), a pair +-r in each of 120 classes mod 2. EXPECTED FAILURES as predicted: 6Y mod 5 (run 2729's depth)
   is mixed in all 24 classes mod (1 - c'^6), and for none of the 128 Coxeter elements of the package's words is it a
   class function; triality is mixed in 54 of the 80 classes mod (1 - c'^10). 2 T3 mod 2 is a class mod 2 (trivial
   guard, as predicted).

## Predictions against results

Held: 1 (the tick w misses, c' reaches; a root generates), 2, 3 (Minkowski, symmetry, a PV unit and lambda Lambda in
Lambda), 4 (turn orders, A5 against D30), 5 (rank 4 against 8, the module sum, not a sub-pattern, not a projection),
6 (the residue rings, the even spread, 6Y and triality miss, T3 trivial). Failed: my hope that the PV unit's hidden
conjugates fall below 1/sqrt2 (the largest is 0.747); the window's vertex test decided it instead. Not predicted:
every root generates the module; only the heaviest root ring (m_8) is on the screen; no point of the screen on the
window's boundary.

## Slips

- The brief's premise that the tick has eigenvalues zeta_30^m: true of c' = s_theta w, not of the default tick w;
  caught before the tests were written and made target 1's expected failure.
- sigma_m first raised zeta^m to the power m j (zeta^(m^2 j)); the Minkowski test caught it; fixed to (zeta^m)^j.

## Limits

The window is the canonical one (Voronoi), one choice of Baake and Grimm's; other windows give other model sets of
the same module. The inflation's minimality is over coefficients in [-4, 4] on the power basis of t. The symmetry and
inflation are checked on a patch (|pi_1 x|^2 <= 12) and at the window's vertices; their full statements follow from
c' in W(E8) and from lambda* W in W. No diffraction, no tiling drawn, no local centres beyond the origin counted. The
layer classes against the dictionary use particles' Y, T3, triality (labels.py, being renamed, not read). No Lean, no
hostile read.

## Touched tests

test_tick_screen 20 ok, 6 xfail; test_sides, test_config, test_numbers ok. test_turn's guards caught a library pi, 2j
and sqrt(5) in the new module and pi in its tests (now alphabet.turn, spiral, half_turn, 2 phi - 1); its remaining
failure is another run's file (tests/spacetime/test_fluid.py). test_targets and test_procedure each fail on other
runs' untracked files (test_three_sides.py, atoms/test_many_electron.py), none of this run's.
