# run 1679: the two light cones (CRY-655): E12's null links (speed sqrt3/2) against the walk's light (speed 1/2)

## Searched first
registry.py find "null links interval", "axis-step unit light speed", "Lorentz bound speed limit walk": 0 records each; seen.py "c is a half" -> CRY-655, CRY-579 only; "zig-zag speed", "isotropy second order": 0. Read in full from the registry: CRY-531, 541, 549, 565, 566, 574, 579, 585, 595, 599, 607, 611, 645, 652, 653, 655 and CRY-639/640/651 (the working rules). Read lab notes of run 1611 (not the walk law's origin: an E10 walk), run 1677 in full. The walk law itself is CRY-565/585/607 (cos w = (1/4) sum cos p_i, p_i = k.s_i - nu, phase k.x - nu T with T = sum v_i the lattice's own time, w the frequency in the TICK t: the records say "tick = coordinate time, lattice time = proper time" as a READING, CRY-566).
Nothing in the registry states the relation Q_W = Q_E + T^2/2, nor the general-d law c = |s|/sqrt(d), nor that t (tick) and T (lattice time) are different coordinates so that the two cones are cones on different spaces.

## Units
Cube side 1 unless said; tick t; s_i = (1/2) eps_i, |s|^2 = 3/4; n_i = (T=1; s_i) in M; a = (a_1..a_4), T = sum a_i, x = sum a_i s_i.

## What is tested
1. Q_E and Q_W exactly in (T, x); Gram matrices; relation; S.
2. General d (q = d+1 links): c = |s|/sqrt(d) from omega(k), checked d = 1, 2, 3.
3. Walk: max |v_g| over the whole zone; the hull of the steps and the reach set after t ticks; inradius, circumradius; group velocity in the 16-cell (L1) by Jensen; real-space 4D run to see the front.
4. Which direction of M a body moving along a link has; E12's null cone against body speeds.
5. The pairs of links, 1+1 worlds.

## Predictions (BEFORE any probe)
P1 Q_E = |x|^2 - (3/4) T^2, Q_W = |x|^2 - (1/4) T^2 (T = sum a_i), Q_W = Q_E + T^2/2, G_W = 1 - J/2 = -S, G_W^2 = 1; v_E = sqrt3/2, c = 1/2.
P2 c = |s|/sqrt(d) for every d; d = 1 the two cones coincide.
P3 max |v_g| over the zone = 1/2 exactly (reached), never sqrt3/2. Support after t ticks: cube conv{+-t s_i} (circumradius sqrt3/2 t, inradius t/2); the tetrahedron conv{t s_i} (inradius sqrt3/6 t) only if hops are forward only.
P4 the walk's c = 1/2 equals the cube's inradius. (Coordinator's expectation; I expect it to hold in d = 3 and d = 1 but to fail for d = 2, so the equality is not the general theorem.)
P5 In a hop the lattice time T and the tick t are different coordinates; I EXPECT (reading from CRY-607 phase k.x - nu T and frequency w) that the walk is the wave equation of the Euclidean 4-space R^4 = M (Gram 1, link basis orthonormal) at speed 1/2 = 1/sqrt(4) (a CFL law with d = 4), so neither Q_E nor Q_W is the walk's causal cone: E12's cone would be on M, the light cone on (t, x).
P6 pairs: n_i + n_j is null in Q_W (T = 2, |x| = 1); but the plane of a pair is degenerate in Q_W (rank 1), not a 1+1 world: the coordinator's pair statement will need the projection onto the axis and then both links of a pair project to the SAME null direction.

## Code and data
run.py (sympy exact for part 1; numpy/scipy for the rest; one pass, about a minute), results.json. All in <local-path> Not Lean. No comparison with measurement except the target H-085 (light and gravitational waves arrive together), named as a target.

## Results

### 1 The two forms (exact, sympy; identities hold with residual 0)
With T = sum a_i, x = sum a_i s_i (cube sides, ticks): sum_i s_i = 0, sum_i s_i s_i^T = 1 (3x3), s_i.s_j = 3/4 (i=j), -1/4 (i != j).
  |x|^2 = sum a_i^2 - T^2/4, i.e. sum a_i^2 = |x|^2 + (T/2)^2 (the link basis is ORTHONORMAL for the Euclidean form (T/2, x)).
  Q_E(a) = a^T (1-J) a = sum a_i^2 - T^2 = |x|^2 - (3/4) T^2. Isotropic, lambda = 1, speed v_E = sqrt3/2 cube sides per unit T (= |s|, the link). det G_E = -3.
  Q_W(a) = |x|^2 - (1/4) T^2 = a^T (1 - J/2) a = sum a_i^2 - T^2/2. c = 1/2. G_W = 1 - J/2, det -1.
  Relations: Q_W = Q_E + T^2/2 = (1/2) Q_E + (1/2) sum a_i^2; G_W = (1/2) G_E + (1/2) 1; G_W = -S (S = J/2 - 1); G_W^2 = 1; S is an isometry of G_E (CRY-531) AND of G_W and of the Euclid 1 (S commutes with J, S^2 = 1). Euclid = Q_E + T^2 = Q_E + (x.w)^2/9 (x.w = -3T): the Euclid form is E12's with the time part reversed in sign and divided by 3.
  Ratio of speeds sqrt3. Confirmed P1.

### 2 General d (q = d+1 links, simplex directions, numerics 1e-8 of the exact)
Walk cos w = (1/q) sum cos(k.s_i): w^2 = (sigma/d)|k|^2 at small k (sum s s^T = (q sigma/d) 1, isotropy residual 1e-16), so c = |s|/sqrt(d), E_{9+d}'s null cone has speed |s|: ratio sqrt(d).
  d=1: |s| = c = 1, the cones COINCIDE (checked 0.9999999999922). d=2: ratio 1.41421358. d=3: 1.7320508. d=4, 5 also sqrt(d). (With unit-length links, |s|^2 = d/(d+1), so c = 1/sqrt(d+1) and the link speed sqrt(d/(d+1)); d=3: sqrt3/2 and 1/2.) Confirmed P2.
  Equivalent form: the walk is the wave equation of the (d+1)-dimensional Euclidean space M (orthonormal link basis) with step length 1 and speed 1/sqrt(q): a CFL law with q = d+1 = 4 for d=3. In the x-projection the factor is sqrt(d) because the T-direction takes the 1/q.

### 3 The walk's group velocity, the hull, the reach
v_g = grad_k w = sum_i (sin p_i /(q sin w)) s_i; u = dw/dnu = -sum sin p_i/(q sin w). Two facts, proofs in two lines each:
 (a) Jensen: g(c) = sqrt(1-c^2) is concave, so mean_i |sin p_i| = mean g(cos p_i) <= g(mean cos p_i) = sin w. Hence sum_i |dw/dp_i| <= 1: the group velocity (in link coordinates) lies in the 16-cell conv{+-e_i}; its x-part lies in conv{+-s_i} = the cube; this holds for every d and every k.
 (b) variance: sum_i (dw/dp_i)^2 = (1/q) mean(sin^2 p)/sin^2 w <= 1/q since mean sin^2 <= 1 - (mean cos)^2 (CRY-566's I <= 1). So |v_g|_Euclid <= 1/sqrt(q) = 1/2, and the x-speed |v| <= 1/2.
 Numbers: 2e6 random points of the zone: max |v_x| = 0.499963 (optimiser: 0.5000000000448), max L1 = 0.99998, max u = 0.99998; zero points above 1/2; Jensen violations 0. It is attained along an axis at EVERY k (axis k=(0.7,0,0): v = 0.49999999999999983, exact). So no packet of the walk ever goes faster than 1/2, though a hop is sqrt3/2.
 Reach set after t ticks (steps +-s_i, exact integer enumeration t=6, 343 points): hull = the cube with vertices (+-1/2,+-1/2,+-1/2) t: circumradius sqrt3/2 t (0.8660254), inradius t/2 (0.5). With forward steps only: the tetrahedron conv{t s_i}: inradius sqrt3/6 t = 0.288675, circumradius sqrt3/2 t. 16-cell in R^4: inradius 1/2, circumradius 1.
 Real-space 4D leapfrog p(t+1) = 2*mean_8nbrs - p(t-1) from a delta on Z^4 (t up to 21): 99-percent radius over t falls 0.707, 0.62, 0.58, 0.55, 0.54, 0.534, 0.528 (towards 1/2, Euclid |a|); the part of the weight beyond 0.55 t is 0.2 percent at t = 21; the rms of x per axis (0.3320 t/sqrt3... ) and of T/2 agree: rms |x|^2/3 = 0.03673 t^2 and rms (T/2)^2 = 0.03673 t^2 at t = 21: the spreading is isotropic in (T/2, x), the Euclid geometry, not in E12's or Q_W's. The front is at 1/2 not sqrt3/2 (circumradius).
 Is "c = the inradius of the hull" a theorem? Only c <= inradius (a sphere of v_g inside the hull) is general, from (a). Equality holds for the cube (d=3: 0.5 = 0.5), d=1 and d=5, but NOT for d=2 (c 0.7071 < inradius 0.8660) nor d=4 simplex links (0.5 < 0.559). So the coordinator's "inradius" statement is true for d=3 and a near-coincidence there; the general law is c = |s|/sqrt(d), and for the orthogonal steps +-e_i of Z^q the 16-cell-type hull has inradius 1/sqrt(q) = c always. Partly failed P4 (predicted fail for d=2: yes).

### 4 What kind of thing sits along a link (body, not light)
The wave is cos(w t) cos(k.x - nu T + phi): w conjugate to the TICK t, nu to the lattice time T. In (T, x) the walk is a wave in the Euclidean space (T/2, x) at speed 1/2 in the time t (see 3, isotropic spreading). The group velocity (dT/dt, dx/dt) = (u, v), u^2 + 4|v|^2 <= 1.
  At rest: w = nu, u = 1, v = 0 (T = t: the body's T runs with the tick: T is its proper time).
  Family k = 2 nu (1,1,1) (I = 1 exactly): v = (1/4)(1,1,1) = s_1/2, u = 1/2 exactly for nu = 0.05..0.4 (to 1e-15). So (dT, dx) per tick = (1/2) (1, s_1) = (1/2) n_1: a body can move exactly ALONG a link of M at half a link per tick; its beta = |v|/c = sqrt3/2, gamma = 2 (u = 1/gamma). On shell dT^2 = dt^2 - 4 dx^2 (proper time, c = 1/2) so Q_E on a free body's worldline per tick^2 = 4|v|^2 - 3/4: zero at |v| = sqrt3/4, i.e. exactly the speed beta = sqrt3/2: E12's null cone for bodies is a frame-dependent speed (not Lorentz invariant: T is invariant under boosts of (t,x) and x is not). Q_E is not an interval of the walk's (t; x).
  Angles from the T axis in Euclid (T/2, x): link 60 degrees = E12's null cone (60); Q_W's null cone 45; the walk's light (T = 0) 90.

### 5 Pairs of links
For the pair (i,j): n_i + n_j = (T=2; x = s_i + s_j = a cube axis of length 1): Q_E = -2 (timelike), Q_W = 0 (NULL; |x| = 1 = T/2); n_i - n_j = (0; (0,1,1)-type, length sqrt2): Q_E = Q_W = 2. Gram of the pair: det_E = -1 (a genuine 1+1 plane, links the null rays: E10's world), det_W = 0: DEGENERATE (rank 1), so in the walk's Q_W the plane of a pair is not a 1+1 world. Projecting onto (T, x_axis): each link has T = 1, x_a = +-1/2: null for c = 1/2, but the two links with the same sign of x_a (e.g. 1 and 2 for x) project to the SAME ray; left movers are the other pair (3, 4): the axis 1+1 world has right-movers {1,2} and left-movers {3,4} (axes y: {1,3} vs {2,4}; z: {1,4} vs {2,3}), consistent across all six pairs and three axes. The zig-zag +e_1 +e_2 -e_3 -e_4 (T net 0, x net (2,0,0) in 4 ticks) goes at exactly 1/2: that IS the walk's light speed on an axis, along the Euclidean (T/2, x) path of speed 1/2 in the 4D picture, with T = 0: the T=0 cut (90 degrees from the T axis). A zig-zag of two links alone (+e_i, +e_j) advances T by 1 a tick (it is a body of u = 1, not light).
 So the coordinator's reconciliation 'light is null in the 1+1 world of a pair of links' holds only as: the x_a-projection of the links is null for c=1/2 in (T, x_a); but that cone is in (T,x), where T is proper time, and its slope (T = 2|x|) is not light (T = 0). Failed as a reconciliation.

## Predictions scored
P1 confirmed. P2 confirmed. P3 confirmed (max 1/2 exact, reach cube). P4 confirmed for d = 3 but it is NOT general (fails d = 2, 4): the general statement is c <= inradius by Jensen, and c = |s|/sqrt(d). P5 confirmed and stronger: the walk is isotropic in the Euclidean (T/2, x), numerics of the 4D run. P6 confirmed (Q_W(n_i+n_j) = 0, pair plane degenerate); the coordinator's pair-1+1 reconciliation failed in the form stated (both links of a pair project to one ray, and the cone is not light).
Task 2's 'tacking' with S's amplitudes (straight on / back): NOT done as stated: the walk of CRY-565/585 is the neighbour-mean leapfrog over eight neighbours, there is no coin and no S in the update (S appears in the Gram relation G_W = -S only). The CFL form of the argument is given instead (section 2).

## Slips
None numerically. A first thought that the support of the walk is the tetrahedron was wrong for the symmetric rule (both signs: the cube); the tetrahedron is for forward steps only. A first expectation that T equals the tick (the coordinator's brief, hop = one tick of T) is contradicted by the walk law in the records (frequency w in the tick, phase with nu T): T and t differ.

## Limits
Reading, not derived, from CRY-566/607: that the tick t is coordinate time and the lattice time T proper time (T = t at rest shown here, dT^2 = dt^2 - 4 dx^2 shown on the family I = 1 and at rest; on shell in general I < 1 by Var cos p_i). Hull and Jensen arguments are for the free rule on a lattice; no source, no curvature. The real-space check is one delta start in 4D, t <= 21. Not tested: what the framework's third rule does with c; that gravitational waves are carried by the pair counts at all (run 1677: dynamics missing). No Lean, no hostile read. The two cones differ on the full 5D picture (t; T, x) which was not in the earlier records' wording.

## Verdict word
TWO CONES, THE WALK'S IS PHYSICAL: but they are cones on different spaces, so there is no clash. E12's null cone (speed sqrt3/2 per unit T, 60 degrees from the T axis) lives on M = (T, x) where T is proper time; it picks out bodies of beta = sqrt3/2 (gamma = 2), not light. Light and every wave of the rule go at c = 1/2 in (t; x) (T = 0). The factor sqrt3 is sqrt(d), the dimension; the cones agree only for d = 1.
