# Glossary: the project's words and their standard names

For the headlines (`registry/headlines.json`), which use standard nomenclature (2 Dec). Talk and
records keep the project's own words; this table says what each word is mathematically. Each row gives
the project's word, the standard term (or a short plain description where none exists), the record or
Lean file that supports the identification, and the status: **shown** (a record or Lean file states it),
**textbook** (a hostile read or record calls the identification textbook), or **reading** (only a
naming; no record proves the identification).

Node numbering throughout: Bourbaki's order for E8 (`Physics/E8/Ground.lean`: node 3 hangs on
node 1, node 4 on node 3, node 2 on node 4, then 5, 6, 7, 8 in a row; this is Mathlib's
`CartanMatrix.E 8`, index i -> node i + 1). No conversion to Bourbaki is needed: the project's order
is Bourbaki's. The marks of the highest root are 2, 3, 4, 6, 5, 4, 3, 2 (`Physics/E8/Roof.lean`).

## Named whole numbers (13 Dec)

| term | standard meaning | where | status |
|---|---|---|---|
| ℵ (aleph), the tick | one step of time: one turn of the nine reflections of affine E8; empty or carrying a bit | `physics.machine.tick` | named; in set theory ℵ is a cardinal, not here |
| ℸ (daleth), the day | the pure count ℸ = 30 ticks; a day lasts ℸ ℵ and leaves one frame (a holon ρ, one level of the stack) | `machine.tick.DAY` | named; equal to E8's Coxeter number, but the day's element is a different element of the same order |
| ℶ (beth), the year | the pure count ℶ = 4ℸ = 120 ticks: four days, one frame on each of E12's four links, the links come round once (C4 has order 4); the sum of E9's squared marks. What lives a year is a body, δ: E9's null root, one frame step, ℶ units of the mark-weighted count | `machine.tick.YEAR` (= `BODY`) | named 13 Dec (was 'the body'); δ for the body named 13 Dec |
| ℷ (gimel), the hour | a third of a day, ℷ = ℸ/3 = 10 ticks; a day is three hours, and the three hours show a quark's three colours in turn (`modem.windows.hour_colours`). Its pair of Greek letters μ and ξ, the middle of the alphabet as α and ω are its ends (ν is left to the neutrino); they are the two coordinates of a root on the tick's carrier of three, which is its colour exactly (CRY-NEW-197); `labels.hour_pair`, basis one gluon root and its tick image | `machine.tick.HOUR` | named 13 Dec; μ, ξ named 13 Dec (colour on the carrier of three) |

## The diagram and its roots

| Project word | Standard term | Support | Status |
|---|---|---|---|
| the tower | the chain of Dynkin sub-diagrams E1 ⊂ E2 ⊂ ... ⊂ E8 (and E_n above, see below) | MAT-046, `Physics/E8/Ground.lean` | shown |
| storey E_n (n ≤ 8) | the sub-diagram of E8 on the first n nodes (Bourbaki order) and its root system: A1, A1+A1, A2+A1, A4, D5, E6, E7, E8, with 0, 2, 4, 8, 20, 40, 72, 126, 240 roots | `Physics/E8/Ground.lean` (`chain`), `Physics/E8/Storeys.lean` (`storey_eq_E`, `type_E4`, `type_E5`), MAT-046 | shown |
| storey E_n (n > 8), the storeys above E8 | the Kac-Moody diagram T_(2,3,n-3) continuing E8's chain: E9 affine E8, E10 hyperbolic, E11 and up Lorentzian | CRY-531 (E12 as a chain of eleven nodes with one node on the third), CRY-341 (signature (n-1,1), det -(n-9)) | shown |
| E0, the One | the empty diagram | the working rules naming | reading |
| slab n | the roots of E_n not in E_(n-1), i.e. the roots of E8 with nonzero coefficient on node n and zero coefficient on nodes above n; sizes 2, 2, 4, 12, 20, 32, 54, 114 | `Physics/E8/Ground.lean` (`mem_slab_iff`, `chain`) | shown |
| ceiling n | the coefficient of a root on node n + 1 (pairing with that node's fundamental coweight) | `Physics/E8/Ground.lean` (`ceiling`; header: "textbook: the fundamental coweight of the new node") | shown |
| the roof | E8 itself (storey 8) | `Physics/E8/Roof.lean` | shown |
| the hub | node 4, the trivalent node of E8 (neighbours 2, 3, 5) | CRY-027 (node 4 is the hub), `Physics/E8/Ground.lean` (order) | shown |
| hub level | the coefficient of a root on node 4 | `Physics/Particles/ThreeAndTheFourth.lean` header (`HubArms.hubLevel`) | shown |
| the hub's three arms | the sub-diagrams A1, A2, A4 left when node 4 is removed from E8 (removed from affine E8 it leaves A1 + A2 + A5) | CRY-063 | shown |
| the closing node | the extended (affine) node alpha_0 = -theta, hanging on node 8 | `Physics/E8/Roof.lean` (`closing`), CRY-034 | shown |
| the top root, theta | the highest root of E8 | CRY-034, CRY-679 | shown |
| the latch, the triangle, the hub (floor), the four, the sixteen, the families | the floors E2 = A1+A1, E3 = A2+A1, E4 = A4, E5 = D5, E6, E7 | the working rules naming; types from `Physics/E8/Storeys.lean` | the types are shown; the names are a reading |
| a four (in CRY-123: "the four's 24") | D4 (24 roots); "the extended diagram of a four" = affine D4 | CRY-123 (textbook remark) | textbook |
| the two fours | D4 × D4 inside E8; the three blocks of 64 are (8v,8v), (8s,8s), (8c,8c) | CRY-122 open (textbook) | textbook |
| the fork | the two end nodes 2 and 5 of D5 (its two spinor nodes) | CRY-232 | shown; "the fork is a hand" is a reading |
| χ (chi), chronon (in the root setting) | a root line: a root with its negative (120 in E8) | CRY-036, CRY-062 | shown as a definition; the name is a reading (CRY-037 open) |
| meeting (of two χ / roots) | two roots of inner product -1, combined to their sum (completion of two root lines to the A2 they span) | CRY-040, CRY-062 (textbook A2 hexagons) | shown |
| ρ (rho), the holon | the whole of E8, one frame on E9 (use $r$ for isotropic radius and $\lambda_n \to \lambda_\infty$ for $E_n$ stretch) | CRY-037 open ("calling the roof a ρ is the reading"); the working rules | reading |
| the sixteen | the 16 roots of E6 with coefficient +1 on node 6: the spinor 16 of SO(10) = D5 in E6 ⊃ SO(10) × U(1); the 16 with -1 are its conjugate 16bar | CRY-013, CRY-625 (Lean), CRY-013 open ("Textbook SO(10): one 16 and its conjugate") | shown / textbook |
| five slots, five signs | the five orthonormal coordinates of D5; members of the 16 are (±1/2)^5 with an even number of plus signs (so an odd number of minus signs) | CRY-193, CRY-625 | shown |
| copies (four copies of the sixteen) | the four 16s of one chirality in E8 ⊃ SO(10) × SU(4): the (16,4); their mirrors are the (16bar,4bar) | CRY-054 (Lean) and its hostile read ("textbook: E8 over SO(10) x SU(4)"), CRY-122, MAT-146, CRY-633 | textbook |
| the three and the fourth (copy 4) | the copies with coefficient 1 on node 6 (three) and 3 (one), at hub levels 0..3 and -6..-3 | CRY-216, CRY-231 (Lean) | shown |
| carriers (between copies) | the twelve roots mapping one copy onto another: the roots of the SU(4) = A3, the (1,15) part | CRY-216 (Lean), CRY-122 open (textbook) | shown / textbook |
| carriers (of forces) | the gauge roots: colour's 6 and weak's 2 (roots of storeys 3 and 2) | CRY-231, CRY-213 | shown with the node assignment put in (CRY-027) |
| the tens | the (10,6) part: six sets of ten roots | CRY-215, CRY-644 | textbook |
| Higgs-shaped roots | the 24 colourless weak-doublet roots inside the tens | CRY-231 | the count is shown; the name is a reading |
| the room (the forces leave alone) | the 20 roots orthogonal to colour, weak isospin and hypercharge: an A4 = SU(5) commuting with the standard-model group (E8 ⊃ SU(5) × SU(5)) | `Physics/E8/Roof.lean` (`leftover_*`), CRY-213, CRY-216 | shown (the SU(5) × SU(5) naming textbook) |
| the forces (colour, weak, hypercharge, B - L nodes) | node assignment: colour on nodes 1 and 3, weak isospin on node 2, hypercharge from node 4, B - L on node 5 | CRY-027 (put-in) | reading (put in) |
| left-handed convention | all members of the 16 taken left-handed, right-handed fields as conjugates | CRY-205 (put-in) | reading (put in) |
| the seam | the 114 roots with nonzero pairing with the highest root (56 + 56 + ±theta) | CRY-254 | shown |
| the twenty | the 20 roots a mass between copies would need | CRY-216 | shown |

## The Coxeter element, the affine and hyperbolic levels

| Project word | Standard term | Support | Status |
|---|---|---|---|
| the turn (of E8), Mt | the Coxeter element of E8 (order 30) | CRY-080 (`Physics/Stack/Turn.order_thirty`), CRY-563 | shown |
| T_N, the turn of E_N | the Coxeter element of E_N in bipartite order, T_N = G F | CRY-552, CRY-774 | shown |
| cut, orientation (the 256 cuts) | a choice of order of the simple reflections (orientation of the diagram's edges), giving conjugate Coxeter elements | CRY-246, CRY-298, CRY-552 | shown |
| the nine-turn | the affine Coxeter element: the product of the nine simple reflections of affine E8 (E9) | CRY-063, CRY-252 | shown |
| the day, the day of thirty | thirty steps of the affine Coxeter element: a translation along the null root, an Eichler transformation x -> x - (x.b) delta, b.b = 30; also the Coxeter number h = 30 of E8 | CRY-034, CRY-552, CRY-265 (`WebMotion.day9_action`) | shown (Eichler naming textbook, CRY-552) |
| the straight, delta | the null (imaginary) root of affine E8, delta = sum n_i alpha_i over the nine nodes | CRY-034, CRY-552 | shown |
| frame, frame number | the coefficient n of delta in an affine root alpha + n delta | CRY-034 (`frame_card`, `frame_move`) | shown |
| the stack | the root system of affine E8 (E9): E8 roots plus whole multiples of delta | CRY-034, CRY-123 (textbook affine reflections) | shown |
| the web | the hyperbolic Kac-Moody diagram E10 and its root lattice II_(9,1) | `Physics/Stack/PlaceIsARoot.lean`, CRY-265, CRY-325 | shown |
| level (in the web) | the E10 coordinate along the tenth node (`Ten.level`); not used for the coefficient of delta in E9 (say "the coefficient of delta" or "frame number" there) | `Physics/Stack/PlaceIsARoot.lean` | shown |
| place (in the stack and the web) | a vector x of E8's lattice lifted to the level-one root mk x 1 (x.x/2 - 1) of E10 | `Physics/Stack/PlaceIsARoot.lean` (header: "the explorer's reading") | the lift is shown; calling it a place is a reading |
| place with four arms | a root at the centre of an extended D4 diagram; the four arm reflections send h to -h + 4 delta | CRY-123, CRY-774 | shown |
| the turn of 24 | the product of D5's Coxeter element (order 8) and s_7 s_8 (order 3) | CRY-217 | shown |
| the family three-cycle P | s_7 s_8 (order 3), equal to A78^2 | CRY-679, CRY-809 | shown |
| the helix (of the families) | the affine map T x = P x + theta, whose cube is the translation by the fundamental weight omega_6 (a screw motion) | CRY-679 | shown; "helix" is a picture |
| the arrow | used three ways: (a) the non-returning Coxeter element from E9 on, read as the arrow of time (CRY-080: "exhibited, not explained"); (b) the direction of omega_6 in the family step (CRY-708, "along the arrow"); (c) the affine direction in M^2 (CRY-568) | CRY-080, CRY-708, CRY-568 | reading; avoid in headlines |
| along / across the arrow (2/3, 1/3) | the parts of theta along omega_6 and orthogonal to it: squared lengths 4/3 and 2/3 | CRY-708 | shown |
| the day's links, rho_k | the orbit c^k theta of the highest root under E8's Coxeter element (rho_(k+15) = -rho_k) | CRY-704, CRY-716 | shown |
| volume (of the day), Vp_k | det(C sum_(j<k) rho_j rho_j^T); for k ≥ 8 the number of bases among the first k orbit vectors (the zonotope volume) | CRY-716 (Lean values), CRY-704 (count of bases: computed) | shown (the count of bases computed, not proven) |
| the coil, the 30-tick coil | the order-30 orbit of the Coxeter element acting on the 120 root lines | CRY-627 | shown |
| eight rings, orbits of thirty | the eight Coxeter orbits of 30 roots in E8 | CRY-563 | shown |
| the stretch, lambda ($\lambda_n \to \lambda_\infty$) | the largest eigenvalue (a Salem number) of the Coxeter element of $E_n$, $n \ge 10$: Lehmer's number at $E_{10}$, tending to the plastic number 1.32472 ($\lambda_\infty$; written $\lambda_n$ in the papers to avoid colliding with the holon $\rho$) | CRY-781, CRY-265, CRY-774 | shown (computed) |
| islands, (turning) pockets | finite-order (cyclotomic) invariant subspaces of the Coxeter element of E_n, e.g. E13's Phi_8 subspace | CRY-284, CRY-685, CRY-774 | shown (computed) |
| the chain of unification (of the islands) | SU(5) < SO(10) < E6 < E7 < E8 | CRY-685 | reading |
| the tenth mirror | the simple reflection of node 10 of E10 | CRY-265 | shown |
| M^2, the E8 mass matrix | 30 - sum n_i s_(alpha_i) over the nine affine nodes; square roots of its eigenvalues are Zamolodchikov's E8 (affine Toda) mass ratios | CRY-568, CRY-563, CRY-642 | shown (computed); the Toda naming textbook |

## The lattice and the walk

| Project word | Standard term | Support | Status |
|---|---|---|---|
| links (above E8) | the four null vectors n_1..n_4 of the lattice orthogonal to E8 in E12, with n_i.n_j = -1 (Gram 1 - J, signature (3,1)); null for E12's form |x|^2 - (3/4) T^2 only, a link is a body's path at sqrt3/2 of light's speed (CRY-656, CRY-665) | CRY-531, CRY-130, CRY-541 | shown |
| links (of the net) | edges of the lattice graph; their space parts (1/2)(±1,±1,±1) with even signs, forward and backward, are the eight nearest-neighbour steps of the body-centred cubic (BCC) lattice | CRY-532 (d = 3), CRY-826, CRY-829 | shown |
| the net, the tower's net | the BCC lattice graph (eight links a vertex), as the lattice Z^4 of the four links both ways | CRY-829, CRY-572 | shown |
| place (of the net) | a vertex (site) of the lattice | CRY-829 | shown |
| cube side, axis step | units: the side of the BCC conventional cube; an axis step | CRY-582, CRY-636 | shown |
| the tick | one step of the discrete-time quantum walk (a real orthogonal or complex unitary operator) | CRY-608, `Physics/SpaceTime/CombinedTick.lean`, CRY-093 | shown |
| tick count t, lattice time T | coordinate time t (number of steps) and the lattice's own time T = sum of the link coordinates, read as proper time | CRY-656, CRY-541 open | the forms are shown; the reading of T as proper time is a reading (CRY-566, CRY-607) |
| the place rule, scattering S, S8 | the coin S = (2/q)J - 1 on q links, the Grover diffusion; on eight links S8 = J/4 - 1; minus the reflection in the time vector | CRY-541, BOT-333 (Grover, textbook), `Physics/SpaceTime/CombinedTick.lean` | shown |
| Rev | the block exchange of forward and backward links | `Physics/SpaceTime/CombinedTick.lean` | shown |
| the combined tick V* | V* = Rev diag(A, B) S8, with A = F_z F_y F_x, B = F_x F_y F_z | `Physics/SpaceTime/CombinedTick.lean` | shown |
| the hop F_a | the axis step F_a = c_a - s_a L_a (a rotation by a left quaternion unit) | `Physics/SpaceTime/CombinedTick.lean`, CRY-171 | shown |
| the three thirds (of a tick) | the three axis-step factors of the forward block, in a fixed order (z, y, x) | `Physics/SpaceTime/CombinedTick.lean`, QUA-127, BOT-339 | shown; "thirds of a tick" is a reading |
| the rule in time (old rule) | the second-order recurrence p(t+1) + p(t-1) = 2 (mean of the neighbours): a discrete wave equation | CRY-585, CRY-089 | shown |
| the walk's law (of the plain scattering walk's rule in time) | the dispersion relation cos w = (1/4) sum cos p_i | CRY-565, CRY-585 | shown for the rule; that the model's walk has it is computed (CRY-561) |
| the combined step | the tick V* = Rev diag(A, B) S8 of the combined walk, whose axis steps are quaternion rotations (left turns exp(-k_a L_a/2)) in the hops; the rotation in place of the net's own adjoint move is put in | `Physics/SpaceTime/CombinedTick.lean`, CRY-613 | shown for its spectrum (computed, CRY-613); the replacement is a put-in |
| the shell | the mass shell (dispersion relation) | CRY-617, CRY-734 | shown |
| the body's law | cos E = cos theta cos E0 | CRY-555, CRY-560 | the implication is shown; that the walk obeys it is computed (CRY-551) |
| mass angle m, nu | the rest frequency per step (mass in lattice units; lattice mass tan nu) | CRY-734, CRY-743 | shown |
| χ (chi), in the walk | a quaternion-valued (four-component) walker, one Weyl-type half of a pair | the working rules (adopted), CRY-608 | reading (adopted) |
| hand, the two hands | chirality; the left- and right-handed walkers V_L, V_R | CRY-617, CRY-726, CRY-608 (product of the three signs labels the hand) | shown as two walks; the name chirality is the standard term |
| the hand Z | Z = diag(1, -1), the chirality operator on the pair | CRY-812 | shown |
| the meeting (in the walk), Kp, X | the chirality-flipping coupling K (K^2 = -1, K U = U^-1 K) or the swap X with X U X = U^-1: the Dirac mass term coupling the two Weyl components | CRY-617, CRY-726, CRY-734 | shown |
| dealing, dealt at the clock | the assumption that the mass coupling acts only at advancing steps, at the lapse's frequency | CRY-779, CRY-732 | reading (put in) |
| the second two | the SU(2) of right multiplications R_a on the quaternion (commuting with the left multiplications L_a): a second doublet index | CRY-785, CRY-608 | shown |
| L_a, R_a, the turns | left and right multiplications by the quaternion units on the four links | CRY-608 | shown |
| helicity turns J_L, J_R | helicity generators on the eight links | CRY-735, CRY-724 | shown |
| light pair | a pair of Weyl walkers (the published picture of the photon as two Weyl walkers) | CRY-622, CRY-650; established result H-004 | reading |
| the photon band | the band of V* with S8 = -1, helicity ±1, transverse | CRY-820, CRY-805 | the band is shown; "is light" is a reading |
| event of two | a 2 x 2 mixing by sum and difference over sqrt2 (a Hadamard step), possibly with a phase | BOT-351, CRY-664, BOT-397 | shown |
| hop share p | the mixing probability p = sin^2 theta_B of a 2 x 2 mixing | CRY-725 | shown (computed) |
| the family triangle | the 3 x 3 sum of three 2 x 2 mixings round a 3-cycle (circulant 1 + (uP + conj(u) P^-1)/sqrt2) | CRY-664 | shown |

## Gravity

| Project word | Standard term | Support | Status |
|---|---|---|---|
| shares alpha, omega | two complementary fractions at each point, alpha + omega = 1, with alpha = (1 - U/2)/2, omega = (1 + U/2)/2 | CRY-651, CRY-775 | shown (as definitions) |
| the clock N | the lapse N = alpha/omega = (1 - U/2)/(1 + U/2) of the static metric -N^2 dt^2 + psi^4 dx^2 | CRY-651 (`N_isotropic`) | shown |
| the ruler psi^2 | the spatial conformal factor: g_ij = psi^4 delta_ij with psi = 2 omega = 1 + U/2 (isotropic coordinates) | CRY-651 (`psi_isotropic`) | shown |
| the two working rules | the assumption that the lapse is alpha/omega and the spatial factor (2 omega)^2 | CRY-640 (adopted) | reading (put in) |
| excess U | U = 2(omega - alpha); for one body U = M/rho, so N = 1 - U + O(U^2): U is minus the Newtonian potential (G = c = 1), not twice it | CRY-572, CRY-736 (\|N - (1 - U)\| ≤ U^2/2), CRY-775 | shown |
| rho, r (in gravity) | the isotropic radial coordinate; R = rho psi^2 is the areal radius | CRY-651 | shown |
| the tower's Hamiltonian, towerH | the point-particle Hamiltonian of the static isotropic metric, H = N sqrt(m^2 + \|p\|^2/psi^4) (the static-metric Hamiltonian) | CRY-776, CRY-788 | shown (its use for the walk is put in) |
| counts | occupation numbers (densities) of two species of random walkers on the lattice | CRY-572 | shown |
| steady counts | the lattice Green function of the BCC random walk (visit counts); at the origin Gamma(1/4)^4/(4 pi^3) = 1.3932, Watson's integral for the BCC lattice | CRY-826, CRY-829, CRY-582 (G_0) | the value is shown; the name "Watson's integral" is textbook (G. N. Watson, 1939; to be checked when references are added) |
| G_0 | the BCC lattice Green function at the origin, Gamma(1/4)^4/(4 pi^3) | CRY-582, CRY-826 | shown |
| K_4 | the cubic harmonic sum u_i^4 - 3/5 | CRY-826 | shown |
| mark, marking | absorption: the body turns an arriving walker of one species into the other with chance q | CRY-572 | shown (in the run's set-up) |
| marking weight W, total count T | the body's absorbing weight and the total walker density per vertex | CRY-604, CRY-597 | shown |
| the heaviest body | one vertex absorbing at every step | CRY-582, WAL-058 | reading (adopted) |
| dark hole, very dark not black | the lapse vanishes only in the limit U -> 2 (rho -> M/2) of the formula; at finite occupation numbers alpha > 0, so no horizon at finite counts | CRY-739 (the limit in Lean; finite counts by hand) | shown in part |
| horizon (on the map) | the boundary of any region (any box's wall), not the Schwarzschild horizon | CRY-739, the working rules | reading |
| surface gravity as a limit | lim N a = 1/(4M) as rho -> M/2 | CRY-791 | shown |
| W and R (horizon entropy) | W: a Boltzmann weight given as a ratio of microstate counts; R: the reader's weight at the horizon, carrying 2 pi | WAL-050, WAL-051 | reading (assumed) |
| the stress two bodies need, J_ij | N psi^2 G_ij, the weighted spatial Einstein tensor (the strut of the static two-body metric) | CRY-818, CRY-822, CRY-793 | shown |
| one link a tick, light speed 1/2 | light moves half a cube side a step in (t, space); a link is the path of a body at sqrt3/2 of the lattice form's light speed | CRY-656, CRY-541 open | shown (computed) |

## Quantum and counting

| Project word | Standard term | Support | Status |
|---|---|---|---|
| amounts | real amplitudes on the links | CRY-169, CRY-817 | shown |
| the wall (two slits) | a screen: the state cut to a set of links at one step | CRY-817 | shown |
| the ring | a periodic lattice of n sites (a circle) | CRY-821 | shown |
| bases (Kochen-Specker) | orthonormal bases of eight root lines | CRY-635, CRY-627 | shown |
| the observer's angle | a rotation by alpha omega of a turn per step | BOT-126 (adopted), BOT-273 | reading (adopted) |
| whole counts | integer occupation numbers; at the bottom of the model, counts of the two kinds of digit | BOT-343, BOT-116 | origin story: keep out of the headlines |
| gates, NOR, NAND | Boolean logic gates of the earlier construction | the working rules (parked) | origin story: keep out of the headlines |

## The project's own bookkeeping

| Project word | Meaning |
|---|---|
| old map, earlier layer | the earlier formalisation (records BOT, STA, EIN, QUA, WAL, MAT; Lean outside `Physics/Storeys/` and `Physics/Attach/`), archived 28 Nov and still citable |
| new map, present layer | the formalisation since 28 Nov (records CRY; Lean in `Physics/Storeys/` and `Physics/Attach/`) |
| Bridge/ | Lean bridges from the present layer to the earlier one, not to be built on |
| Targets/ | Lean statements of target laws, not yet extracted into the present layer |
| put-in | an assumption counted once in the ledger (CRY-207) |
| established result (drawn as a diamond) | a published or measured result listed before testing (`registry/established.json`) |
| target hit | the walk or E8 reproduces a published result |
| a guide | a comparison with a measured value, used to steer the search and not counted as a result |

## Identifications not supported by a record (readings only)

- ρ as the holon (the whole of E8) and E0 as the One: names, no theorem.
- χ in the walk as "one half of a pair" and light as a pair of χ: adopted pictures.
- "Hand" read from s_3 s_4 on the 16 (CRY-827): the model has not located chirality there.
- Colour, weak, hypercharge and B - L as the nodes 1, 3 / 2 / 4 / 5: put in (CRY-027).
- The three copies as the three generations, the fourth copy as a heavy fourth generation: readings (CRY-216, CRY-229).
- The chain of unification groups for the finite-order subspaces: a reading (CRY-685).
- The arrow (all three senses), the helix as a picture, the frames as rendered frames of time: readings.
- The lattice time T as proper time and the tick count t as coordinate time: readings (CRY-566, CRY-607).
- The horizon entropy's W and R; the heaviest body; the dealing of the mass coupling at the lapse's rate: assumptions.
- The photon band as light (CRY-820), and the BCC lattice Green function at the origin named Watson's integral (a textbook value; the records give the closed form but not the name).

- **the modem** (7 Dec 2026; replaces wall, hinge, membrane in the papers): what stands at E9 between what is counted and what is measured. The one word covers what wall, hinge and membrane each named in part. It is a mathematical device, not a literal one. It has two parts, each read both ways: a *modulation* (the thirty whole bits of a day carried on a steady part and three carriers of period 2, 3 and 5) with its *demodulation* (the bits read back from the wave); and the *projection* of Mercator, $u = \sin\theta = \tanh\varphi$, read up (counts to a rapidity) and down (this projection works in both directions, where a projection usually does not). Older text, records and file names that say wall or hinge (`src/python/physics/hinge.py`, `wall.html`, the key `the-hinge`) mean the modem.

- **the modem's parts, as computed** (12 Dec 2026; `src/python/physics/membrane.py`, runs 2290-2299). The tick's
  *steady part* (the day vector $b$; a root's share there is $f^2/30$) and its three *sub-screens*, the parts of period
  2, 3 and 5 (ranks 1, 2, 4), each the day averaged with Ramanujan's sums, $P_d = \tfrac{1}{30}\sum_t c_d(t)W^t$: the
  demodulation as a Fourier sum. A root's period is the lcm of the sub-screens it lights (shown, all 240). What was
  called the screen until 12 Dec (`physics.machine.holons`'s screen and hidden planes) is the five-sub-screen. A *beat*: a
  mixed carrier (6, 10, 15, 30). The *lens*: Maxwell's fish-eye, which is Mercator's projection read through the
  exponential, $r = R e^{-y}$ (by hand, run 2290); its *focal circle* is the window's edge, $y = 0$. *Depth*: the
  Mercator row $y$, $\tanh y = u$. Each carrier's lowest wave on the lens has $m_d = 2d$ and fades with depth as
  $\operatorname{sech}^{m_d} y$ (shown in tests). Pictures for the whole device (a camera, a receiver tuned by depth):
  readings, kept in run 2299's notes.

## standing roots (12 Dec 2026)
The roots the tick keeps standing for every meeting to borrow from: a line (a root that ticks) turns into another by
meeting a standing root h at a corner (a + h = b, <a, h> = -1). Machine side; what they look like through the modem is
the Higgs field. In the code: the argument of `physics.particles.feynman.corner_matrix`. Replaces "vacuum" in the
code and notes, which is a word for space, not for the machine.
