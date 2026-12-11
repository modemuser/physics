# run 2243: C-03, the doublers of the walk (Nielsen and Ninomiya): heavy, decoupled, identified, or forced to stay

Brief (10 Dec): squash, narrow or confirm the objection C-03 of `notes/open-source/CHALLENGES.md`: the tick's
walk has doublers (CRY-636, H-004 not evaded), and since the net is not a regulator they would be light species.
No registry, papers or spine edited; draft record in `draft_record.json`. No Lean run (a build is running elsewhere).

## Searched first (before any computation)
- `registry.py find`: Nielsen, doubler, Wilson, "Weyl point", "BCC walk", "corner chirality"; `seen.py`: doubler, Nielsen.
- Found, new crystal: CRY-636 (run 1662: forward block = published BCC Weyl walk; V_L net chirality 0 at each
  quasi-energy; at omega = 0: k = 0 two Weyl cones chi = -1 each, seven classes of three-band linear nodes, |chi| = 2;
  the pair V_L + V_R has chi = 0 at every node); CRY-765 (Lean: where the tick's bands touch; a three-form hand
  -cos 2p_1, a neighbour of NN, not the hand); CRY-108 (top-down Wilson-gap target on hand-written objects, not earned);
  CRY-422 (put-in reading); CRY-623, CRY-726 (Lean: the mass meeting W = (cos m - sin m K) U obeys
  W + W^T = cos m (U + U^T), so cos omega = cos m cos phi band by band); CRY-1026, CRY-1104, CRY-1122, CRY-1130,
  CRY-1165 (the combined step on the 23 rings of the turn, the day operator D(q) = prod_t M(m) diag(U_L(g_t q), S8 U_R(g_t q) S8),
  rest frequency 30 m a day on every ring, isotropic first-order cones at |f|/30 and |A-B|/30 of light);
  CRY-1399 (no-Wilson entropy coefficient; a regulator number).
- Found, old map (not built on, only read): MAT-106/119/120/121 (the old walk doubles with the same mass), MAT-108
  (a disagreement count as a Wilson term, put in as an amplitude share), MAT-122 (Kaplan slab, W put in), WAL-165
  (a Wilson shift needs a k-dependent flip term; no k-independent change of angle does it), QUA-130/131 (palindromic
  step with angles mu + theta, mu - theta: particle 2 mu, doublers 2 theta; "whether theta is the doublers' mass by
  force or by choice" open).
- Established: H-004 (not evaded), H-077 (Bakircioglu, Arnault, Arrighi, arXiv:2505.07900, hollow). Read the abstract
  and the HTML body today (WebFetch): the cure staggers FLAVOUR, not chirality: a covering map (p, E) -> (p/2, E/2)
  per axis (an eight-covering in 3+1 D), the eight sheets labelled by three flavour qubits (Z2^3), flavoured
  translations S^f_x = S_x (x) (sigma_x (x) 1 (x) 1), T^f = T (x) (sigma_x)^(x3); the doublers are not removed but
  REINTERPRETED as flavours; the neutrino is a single flavour and chirality populated by the initial state and kept
  by the dynamics; "7 distinct spurious neighbourhoods" in 3+1 D.
- Code reused: `src/python/physics/walk.py` (tick, pair_tick, K_swap, mass_tick: the project's step), `sims/run1662/lib62.py`
  (V_L, V_R), `sims/batch13/TheLagBetweenTheHands/run.py` setup (the 23 rings, gains, the lagged day). No new step written.

New relative to earlier records: CRY-636 counted the nodes of the massless one-hand tick. Not yet done anywhere: what
the mass meeting does to each doubler class; whether the day of a ring (the tick's order-30 structure) gaps them;
whether moving the meeting inside the tick acts as a Wilson term; the spin content of the doubler nodes; the
comparison with the covering-map cure on the tick itself.

## What is tested, and predictions (written BEFORE running)
T1 Mass at the place (core.mass_tick). P1: every node class of U = V_L + V_R at phi = 0 (the k = 0 cone and all
   seven corner classes) gets rest quasi-energy exactly m; at phi = pi, pi - m; the three-band touchings at
   phi = +-pi/2 stay massless at omega = +-pi/2 for every m (cos m * 0 = 0). Confident: it is CRY-623/726 read at the nodes.
   So the mass meeting does not make the doublers heavy: they weigh exactly what the particle weighs.
T2 Net chirality redone. P2a: for the 2-band forward block (the published walk) the net chirality at omega = 0 and at
   omega = pi each equals the degree of W: T^3 -> SU(2) = S^3, and that degree is 0 (W is a product of three
   one-parameter subgroups, Euler angles: by hand). P2b: per hand and per quasi-energy net 0 (CRY-636 reproduced at
   single points with fresh code); the full pair pointwise 0. P2c: no Floquet escape (net at omega = 0 balanced
   by omega = pi): the counts at 0 and pi are separately 0.
T3 Spin of the doublers. P3: at a corner node the three-band block has velocity matrices that form spin 1
   (Casimir s(s+1) = 2 after normalising), H = +-(1/2) q . S, speed 1/2 (light's), isotropic to first order:
   one helicity of a Riemann-Silberstein (Maxwell) field per hand; the pair gives both helicities.
T4 The meeting moved inside the tick (seams between the hop stages, before or after Rev): P4: one meeting anywhere
   gives every node |mass| = m (perhaps a sign flip at corners, since T1 maps L_a to -R_a); a Wilson-like split
   (origin light, corners heavy) needs two meetings with different angles, a second number not forced (QUA-130's theta).
T5 The day. P5a: W^30 (thirty equal ticks) keeps every node (phases times 30): proven by hand, trivially.
   P5b: the day of a ring (gains g_t in a cycle of the turn): at the corners each tick is V(0) or V(+-k0) (or V(2k0));
   these do not commute, so I predict the corner nodes of the day are GAPPED or MOVED on rings whose gains mix
   even and odd values, and kept on rings whose gains are all odd (ring 22, gains +1, -1). Weak guess. Net chirality
   per hand stays 0.
T6 Covering map. P6: BAA's eight sheets match our 1 + 7 classes at omega = 0 in number, but our seven are not
   copies of the k = 0 cone (multiplicity 3 against 5, spin 1 against spin 1/2), so no symmetry of the tick maps
   origin to corner and the flavour reinterpretation does not apply as stated.

## Scripts (all in <local-path>)
t1.py (T1, T3; out_t1.txt, results_t1.json), t2.py (T2 degree; out_t2.txt), t4.py and t4b.py (T4; out_t4*.txt,
results_t4*.json), ringsetup.py (the 23 rings and the lagged day, copied from sims/batch13/TheLagBetweenTheHands/run.py),
t5.py, t5b.py, t5c.py, t5d.py (T5; out_t5*.txt, results_t5*.json). Floats, single k points checked to 1e-12 unless said.

## Results
T1 (computed, single points; it is CRY-623/726 read at the nodes). Massive pair W = (cos m - sin m K) U, m = 0.1, 0.3:
  at every one of the eight omega = 0 classes the multiplicity at 0 of U (10 at k = 0, 6 at each corner class, both hands)
  goes over whole to omega = m (smallest |omega| = m to 1e-12); the pi classes to pi - m. The doublers weigh exactly what
  the particle weighs: m_doubler = m. The law cos w = cos m cos phi at 20 random k: 7e-16. The touchings at phi = +-pi/2
  (e.g. k = (pi, 0, 0)) stay at omega = +-pi/2 for m = 0.3 and 1.0 and stay linear (cos m * 0 = 0): a mass never gaps them;
  they sit at quasi-energy pi/2 a tick, i.e. at lattice-scale energy, not low energy. P1 held.
T2 (computed + by hand). Degree of the forward block W: T^3 -> SU(2) on the 4 pi torus: -3e-11, i.e. 0. Nodes at omega = 0:
  8, chiralities +1 x 4, -1 x 4. For any two-band SU(2) walk the nodes at omega = 0 are the preimages of 1 and those at pi the
  preimages of -1, each with local degree = chirality, so net chirality at 0 = net at pi = deg W (by hand, textbook degree
  theory): the published walk cannot use the Floquet escape (net at 0 balanced by pi); its zero is forced by deg = 0 (a product
  of three one-parameter subgroups, Euler angles). Per hand and per quasi-energy, V_L net 0 (CRY-636) confirmed by the
  commutator signs below; the pair is 0 at every node. P2 held.
T3 (computed). Velocity matrices G_a on the degenerate group at each omega = 0 class of V_L (V(k0 + q) ~ V(k0)(1 - i q.G)):
  k = 0: five states, eigenvalues of u.G = -1/2, -1/2, 0, 1/2, 1/2 for every unit u, Casimir 3/4 on four, [G0, G1] = -i G2:
  two spin-1/2 Weyl cones of one hand plus the flat state. Each of the seven corner classes: three states, u.G = -1/2, 0, 1/2,
  Casimir 1/2 = (1/4) * 2, [G0, G1] = +-(i/2) G2: G_a = (1/2) S_a with S spin-1: H = +-(1/2) q . S, isotropic, at light's
  speed (1/2 cube a tick). Signs: -, for (0,0,2), (1,0,1), (1,0,3); + for (0,1,1), (0,1,3), (1,1,0), (1,1,2): Berry charge
  -2, -2, -2, +2 x 4, sum +2, cancelling the -2 of the origin's two cones. With V_R (opposite signs at the same k) each class
  carries both signs: the first-order equation at a corner is the Riemann-Silberstein form of Maxwell's equations,
  i d_t F = (c) S.p F, for F and its partner, one helicity each, plus the longitudinal (u.G = 0) state that Maxwell's
  constraint removes and the walk does not. P3 held.
T4 (computed). The meeting at each of the five seams of the tick Rev H3 H2 H1 S8 (H_j the hop stages):
  front, Rev|H3, H1|S: every class m (the mass law holds, 3e-16). Inside the hops (H3|H2, H2|H1): the four classes with
  k_y = pi (the middle hop is a turn there) become EXACTLY massless while the particle keeps m (law broken by 2e-2 at generic k):
  the opposite of a Wilson term. Two meetings, angles mu, nu, all 15 seam pairs, 2250 random angle pairs in (-pi/2, pi/2):
  the lightest corner class is never heavier than the k = 0 cone (best ratio 1.000); no case has all seven at twice the
  particle's mass. At mu = -nu = pi/4 (front plus an inner seam): k = 0 massless, four classes at 0.335 a tick, three
  classes ((0,0,2), (1,0,1), (1,0,3)) massless. P4 partly wrong: the sign-flip guess was wrong (inner meetings make doublers
  lighter, not sign-flipped), the conclusion held: one meeting gives no Wilson split, two give at most four of seven, with a
  second angle.
T5 (computed). W^30 of one tick keeps every node (phases times 30; by hand). The lagged combined step on the 23 rings
  (CRY-1104), the day D_30 = D_L^(30/L): on the eight A != B rings other than ring 22 (rings 2, 3, 6, 7, 13, 14, 16, 18)
  every corner class leaves zero: at m = 0 one hand's day has all eight phases at exactly +-pi/2 at (0,1,1), (0,1,3),
  (1,0,1), (1,0,3), (1,1,0), (1,1,2), and pi at (0,0,2); with m = 0.01 the corner rest is 1.2708 a day against the
  particle's 30 m = 0.3. On the A = B rings and ring 22 the corner nodes stay at zero with the particle's rest 30 m
  (dispersive bands touching zero: 8 or 12 at the corners). BUT the day is no cure: on every ring tested its multi-tick
  cycle has zero quasi-energy on SURFACES at generic momenta (share of momenta with a phase below eps grows like eps^1.0
  to eps^1.25; random lines through the 4 pi torus cross zero 1 to 9 times each, minima 1e-4 to 1e-6), with the mass on
  as well (rings 2, 6, 13, 16, 0, 12, 22). Read as one tick of the walk with its label carried (a time-independent step on
  position x link x label), a zero of D_L is a zero of the tick: the day trades the seven corner points for whole surfaces
  of zero-quasi-energy states, by folding the quasi-energy by 2 pi / L. The A = B rings and ring 22 also have exactly flat
  bands at zero at m = 0 (share 1 at every eps). P5b: right that the corners are gapped on mixed rings and kept on ring 22;
  wrong in what it buys.
T6 (computed + by hand). The covering-map cure (arXiv:2505.07900) relabels doublers as flavours, which needs them to be
  copies of the physical node under a symmetry of the step. Here the eight omega = 0 classes are 1 + 7, the same count as
  BAA's eight sheets and "seven spurious neighbourhoods", but the one is two spin-1/2 cones (multiplicity 5) and the seven
  are spin-1 triple points (multiplicity 3): no unitary symmetry of the tick maps the one to the seven. The tick already
  uses the covering it has (V(k + 2 pi e_a) = -V(k): the eight points {0, 2 pi}^3 are one class). P6 held.
Decoupled? (by hand, textbook Ward identity) With a gauge field as a phase on the links (run 1658's link phase), the
  charge is the walker number, the same at every node; the current at q -> 0 couples to each corner node with the walker's
  charge, and the axial-anomaly sum over nodes, sum chi Q^2, is 0 per hand. Contact meetings also allow
  (k ~ 0, k ~ 0) -> (k0, -k0) at zero energy. So the doublers are not decoupled.

## Verdict on C-03
Stands, narrowed. What is now known of the doublers: seven classes per hand at zero quasi-energy, each a spin-1 triple point
(H = +-(1/2) q.S, light's speed, Berry charge +-2), the same charge as the walker, and with the mass meeting exactly the
particle's mass m (forced by the Lean law plus the node multiplicities). None of the tick's own means lifts them: the
meeting at the place gives m; moved inside the hops it makes four of them massless; two meetings with a second angle lift
at most four of seven, never all; the day lifts all seven off zero on eight rings but leaves zero-quasi-energy surfaces.
They are not identified: seven classes do not match one photon, three weak bosons or eight gluons, and they are quanta of
the walker's own field (its statistics and its charge), not gauge fields. A forced no is proven only for the meeting at the
place (all placements of one or two meetings: computed, not proven).

## Slips
t4.py first run: a parenthesis put [0] inside np.sort (AxisError); fixed. t5.py raised D_L to 30/L, which folds phases;
t5c.py reports both the own cycle and the day. The 'f odd/even' split I first wrote for the rings is wrong (my sum of gains
is not the records' f); the split that holds is A != B against A = B, as in CRY-1086.
## Limits
Floats; Berry charges not recomputed on spheres (commutator signs used, agreeing with CRY-636). The day was taken in the
lagged reading (CRY-1104) only. The meeting scan covers one or two meetings of the swap K at the five seams, not a
k-dependent meeting of another form, not meetings inside a single hop. Whether the label-Fourier sectors of the day are
physical, and the nature of the flat zero bands of the A = B rings with the mass on, are open. No Lean.
