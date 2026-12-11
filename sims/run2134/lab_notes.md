# run2134: a body built from the light machine (7 Dec, discussion; exploration, one round)

So the body is built FROM the light machine, not beside it.

## Searched first
`registry.py find` (walk Dirac Weyl BCC; scattering walk Grover; body bounce mass phase; box of light; bag tension von
Laue; four chi meeting body): no record holds half of those words together; single words: `walk` 766 records.
`seen.py` (Grover; von Laue; bag; and the four phrases above). What was found:
- **The light machine** (HL-48 on MAP.md): the *scattering walk* on the eight links of the body-centred cubic net,
  Grover coin S_8 = J/4 - 1 then one link a step (CRY-575, Lean: keeps total and squares, runs backwards). Its
  dispersion with the coin turned, C_chi = 1 + (e^{i chi} - 1) J/8 (CRY-1050, run 1852; factorisation Lean CRY-1101):
  cos Omega = cos m prod_a cos(q_a/2), m = (pi - chi)/2, six flat bands.
- **The body's one extra part, already on the map:** BOD-015 (Lean, TopDown/Dynamics/Body/MassLaw) "a phase on what bounces is
  a mass": cos E = cos(D/2) cos nu_0; at D = pi everything bounces and nothing moves. BOD-014 (TURN, put in: angle =
  mass x clock). CRY-551 (four-link alternating walk with a turned reflection). WAL-057 (heaviest body at a quarter turn).
- The four forward links alone (run 1852's E1, no reversal): no Lorentz shell (CRY-1050 part 1).
- The field being explained: CRY-1795 (run 2125: D^4 on eight links gives h_0i = -4UV; four forward links leave a cubic
  h_xy), CRY-1801 (run 2129: only the exact D = 1/(gamma(1 - V.s)) carries 1PN), CRY-1797, CRY-1803 (runs 2128, 2132).
- Virial / von Laue: EIN-101 (debt: the virial holds for the model's bodies, by hand), EIN-095. No record on a bag, a
  box of light, or a split of a body's energy between links and meetings. **New relative to CRY-1050 and BOD-015:**
  those give the walk's dispersion; nothing on file measures how a walk body's weight sits on the eight links at rest
  and moving, nor the stress its meetings carry.
- Code reused: the conventions and operators of `sims/run1852/run.py` (Rev = kron(X, I4), S8 = J/4 - 1, coin C_chi;
  run 1852 imports them from `sims/run1660/lib1659.py`), rewritten in `walklib.py` (20 lines) so this run imports
  nothing from other runs. Checked: eigenphases of U8 against cos Omega = cos m prod cos(q_a/2) to 9e-16 (100 random
  q, m).

## Tested
Body = chi walking on the walk's own links, met at every place by the walk's own coin; the only extra part is the
phase on what bounces (BOD-015), m = 0 the light machine, m = pi/2 'everything bounces' (coin -1).
Variants by inputs: (i) 2 links on one line (the 1D walk), (ii) 4 links one way (tetrahedron, no reversal),
(iii) 8 links both ways (the scattering walk).
1. **At rest**, two bodies: (a) the walk's own massive body, the q = 0 state of the moving band (phase m at every
   meeting); (b) a box of light: the light machine (m = 0) inside a ball, the bounce coin (m = pi/2) at the places
   just outside: the walk's own family, the wall's place is the run's choice. Measured: the link stress
   T_L^{ij} = omega sum_j t_j s^i s^j (t_j the count crossing link direction j a tick, summed over places), its trace
   in E12's form (links null) and in the walk's own cone, isotropy, and the meetings' stress measured directly as the
   virial of the bounce forces, T_M^{ij} = sum_x x^i F^j(x); von Laue T_L + T_M = 0 is an identity for an eigenstate.
2. **Moving**: the walk's own way to move a body, a momentum phase e^{i q.x} (the eigenvector of the moving band at
   q; no boost of an internal state is available on fixed links). Measured: t_j(q), the group velocity V, the exact
   Doppler factors D_j = 1/(gamma(1 - V.s_j)) (with c the link speed, and with c the walk's own cone), fit of
   t_j proportional to D_j^k.

## Predicted (coordinator's, verbatim)
(a) mass needs 2 inputs; an isotropic body needs at least 4 directions; a body whose moving field is right through
1PN needs the 8 links (4 inputs both ways);
(b) the chi on the links are traceless and carry 3/4 of a bound body's energy when its total stress is zero, the
meetings 1/4 with tension equal to the gas pressure, IF the walk's confinement behaves as a bag; not predicted with
confidence for the walk;
(c) the per-link count of a moving body goes as D^4 only if the share between links shifts as D^2 (aberration); on
fixed links that shift must come from the walk's internal state; low confidence.

**Mine, by hand, before running** (written here before any number): in any walk eigenstate the current is the group
velocity (Hellmann-Feynman: d omega/dq = sum_j t_j s_j), and every chi of an eigenstate carries the same omega. So the
links carry the whole momentum, omega V, and if they also carry the whole energy, a first-order dipole
t_j = (1/n)(1 + k V.s_hat_j) on a 2-design of n directions has sum t s_hat = k V/d, so k = d: **k = 3 in three
dimensions with c the link speed (k = sqrt3 in the walk's own cone, k = 1 in 1D), not 4.** In general
k f = d at first order, f the links' share of the energy: k = 4 is the same statement as f = 3/4. So I expect (c) to
fail for the walk's eigenstates and (b) to fail as stated (meetings carry tension but, being instantaneous, no
energy: a box of mirrors, not a bag). Also by hand: the walk's cone is 1/sqrt3 of the link speed, so in the walk's own
cone the links are not null and the link stress is not traceless.

## Addition given after launch (coordinator, on our question how to define momentum as an integer count)
"By hand, T^{0i} = (rho + p) gamma^2 V^i. In the bag split the links carry rho + p = 3/4 M + 1/4 M = M, and the steady
part carries rho + p = 1/4 M - 1/4 M = 0. So all of a moving body's momentum should ride on its chi on the links, and
none on the meetings. For your moving body, measure the momentum carried by the chi on the links,
P = sum over lines (n_plus - n_minus) s_line in chi units, against the body's total (gamma m V in the smooth reading).
Report whether the meetings carry any momentum." Measured in `moving.py` (section 'momentum'); result in Results 4.

## Results
Runtime: `moving.py` 0.9 s; `box.py` probe (R = 1.5, 2) 1 s; the run R = 2.5, 3, 3.5 in the background, 35 s
(dense eigendecomposition, dim 3968 at R = 3.5 in 21 s; I had extrapolated N^3 from the probe to about 3 min, it took
less). Files: `moving.out/.json`, `box_1.5_2.0.out/.json`, `box_2.5_3.0_3.5.out/.json`, `second_order.out`.

**0. The light machine reproduced** (computed, digits): eigenphases of U8 = Rev D(q) (-C_chi) against
cos Omega = cos m prod cos(q_a/2) (CRY-1050), 100 random (q, m): 9e-16. With my sign conventions the moving bands are
omega = m +- Omega, the flat ones at 0 and pi.

**1. A closed form for how a walk body's weight sits on the eight links** (new to us; by hand from the eigen-equation,
checked to 3e-15 on 200 random (q, m) over all non-flat bands). Writing phi = C psi for what leaves a place,
the eigen-equation pairs each link with its reverse and gives phi_j proportional to (lambda - e^{i theta_j}), so

  t_j = |phi_j|^2 proportional to 1 - cos(omega + q.s_j) = 2 sin^2((omega + q.s_j)/2).

At rest (q = 0) every link carries 1/8: the share is decided by the walk, not chosen.

**2. At rest** (q = 0; m = 0.2; `moving.out` 1a). Stress per unit energy, sum_j t_j s^_i s^_j, links null for E12's form:

| variant | counts | link stress | third moment | trace, E12 form | in the walk's own cone |
|---|---|---|---|---|---|
| (i) 2 links, one line | 1/2, 1/2 | diag(1, 0, 0) | 0 | 0 | walk cone = link speed: same |
| (ii) 4 links one way | 1/4 each | (1/3) delta | 0.19 (max entry) | 0 | (no shell, CRY-1050) |
| (iii) 8 links both ways | 1/8 each | (1/3) delta | 0 | 0 | links at sqrt3 c_walk: trace -1 + 3 = 2, p/rho = 1 |

All three have a rest frame and a rest frequency 2m (mass m): (i) already has mass with 2 inputs. Isotropy needs the
four directions. Traceless is automatic in E12's form (each link is null); in the walk's own cone (1/2 cube side a
tick, CRY-1080's put-in ratio) a link runs at sqrt3 times light and the link stress has p = rho, not rho/3.

**3. Box of light** (light machine inside a ball, the bounce coin -1 at the places just outside; `box.py`). Lowest
moving state (a singlet; flat frozen states at omega = 0, pi, CRY-897, are 84 % of the spectrum and left out):

| R (cube sides) | dim | omega | omega R | link stress / energy (eigenvalues) | meetings' virial (diag) | of it at the walls | T_L + T_M | share leaving a wall place |
|---|---|---|---|---|---|---|---|---|
| 1.5 | 416 | 0.8797 | 1.320 | 1/3, 1/3, 1/3 | -1/3 | -0.248 | 2e-15 | 0.223 |
| 2.0 | 1056 | 0.6736 | 1.347 | 1/3 x3 | -1/3 | -0.277 | 2e-15 | 0.186 |
| 2.5 | 1728 | 0.5572 | 1.393 | 1/3 x3 | -1/3 | -0.213 | 2e-15 | 0.127 |
| 3.0 | 3184 | 0.4602 | 1.381 | 1/3 x3 | -1/3 | -0.211 | 8e-15 | 0.105 |
| 3.5 | 3968 | 0.4194 | 1.468 | 1/3 x3 | -1/3 | -0.227 | 1e-14 | 0.100 |

1D box (i): link stress diag(1, 0, 0) per energy, meetings -1 along the line, all of it at the two walls,
omega L -> 3.07 (L = 40). Higher multiplets in 3D: link stress eigenvalues spread 0.32 to 0.34 (only the multiplet
average is isotropic).
Readings: (a) the link stress of the ground state is exactly the radiation gas, (1/3) delta per energy (for a singlet
in a cube-symmetric box any rank-2 tensor is proportional to delta, so this is symmetry, not dynamics); (b) the
meetings' stress, measured as the virial of the momentum turned at each meeting, is -1/3 delta per energy: tension
equal to the gas pressure, von Laue to 1e-14. This is an identity for any eigenstate (the time average of
sum_x x^i P^j is constant), so it checks the bookkeeping, not the physics; (c) the tension is not all at the walls:
the walls carry 0.21 to 0.28 of the 1/3, the Grover meetings inside the rest; (d) omega R is roughly constant
(1.32 to 1.47; the ball is ragged on the net): the energy goes as 1/R, as for massless quanta in a cavity.
**Energy split:** a meeting takes no tick (the chi is on a link every tick), so with energy = count x omega the links
carry all of it and the meetings none. The meetings carry the tension ρ/3 with zero energy: **a box of mirrors, not
a bag.** For a bag split (meetings' stress proportional to eta) they would need an energy omega/3 that the walk does
not give.

**4. Moving: the walk's own body at momentum q** (eigenvector of the massive band; `moving.out` 2).
- Dipole exact at every speed: n t_j - 1 projected on V.s^_j gives a = 3 (8 links and 4 links) and a = 1 (one line)
  to all digits. This is Hellmann-Feynman (sum t_j s_j = d omega/dq, checked to 1e-5 against finite differences) on a
  2-design: **k = d at first order** (3 in 3D, 1 in 1D), with c the link speed. With c the walk's own cone the same
  count gives k = sqrt3 = 1.732 (1.7323 to 1.7325 at m = 0.5).
- Small-V fits of t_j ~ D_j^k (c = link speed), |V| about 0.03: k = 3.003 (8 links, all four directions), 3.000 to 3.04
  (4 links one way, which barely moves: |V| below 0.01 to 0.1 at |q| up to 2.25), 1.0000 exactly (one line: t_+- =
  D_+-/(2 gamma) at every speed).
- Second order (`second_order.out`): 8 t_j = A(1 + 3x + b x^2), x = V.s^_j; by hand from the closed form
  b = (9/4)(1 - tan^2 m), measured 2.246, 2.159, 1.579 at m = 0.05, 0.2, 0.5 (by hand 2.244, 2.158, 1.579). A Doppler
  power gives b = k(k+1)/2 = 6 (k = 3) or 10 (k = 4). So beyond first order the walk's share is not a Doppler power at
  all: at small m it is (1 + (3/2)x)^2, the square of an amplitude linear in the link phase. The fitted k drifts with
  speed (3.28 at |V| = 0.30, 5.5 to 10 near the walk's top speed 1/sqrt3) and on rays off the axes the log fit leaves
  residuals up to 0.3 to 3 in log t.
- Cubic term: with V along z, T^{xy} per energy = 0.5774 V_z on the four one-way links (by hand 1/sqrt3), 0 on the
  eight. The four one-way links give the cubic h_xy of run 2125 here too; the eight do not.
- **Momentum (the addition).** P_links per chi = sum_lines (n_+ - n_-) s_line = sum_j t_j s_j = V exactly (Hellmann-
  Feynman). At a meeting of a moving eigenstate the in and out counts by direction are equal (every place alike), so
  **the meetings turn no net momentum and carry none; all the momentum flow is on the links**. Its size in units of the
  body depends on which cone turns energy into momentum:
  - links null for E12's form (a chi of energy Omega has momentum Omega s^): P_links = Omega V/u_L^2 = gamma m V of the
    smooth reading with c = u_L, to 1e-3 at |q| = 0.02 (0.00658 against 0.00657 at m = 0.2). But the walk's own
    momentum, the translation phase q, is q = 3 (tan m)/m x P_links (3.0025, 3.0407, 3.2778 at m = 0.05, 0.2, 0.5; by
    hand u_L^2/c_w^2 = 3 tan m/m, c_w^2 = m cot m/4). In that reading two thirds of the walk's own momentum is on no link;
  - the walk's own cone (c_w^2 = m cot m/4): q = Omega V/c_w^2 to 1.0000 on the axes at small q (1.04 on the diagonal at
    |q| = 0.8): the links carry all of q. In this reading the links are not null (they run at sqrt3 c_w).

## Against the predictions
(a) "mass needs 2 inputs": **held** (one line, two links: a rest frame, rest frequency 2m, k = 1 exactly).
"an isotropic body needs at least 4 directions": **held** (the tetrahedron is a 2-design: (1/3) delta at rest).
"a body whose moving field is right through 1PN needs the 8 links": **held in part**: the four one-way links give the
cubic T^{xy} = V_z/sqrt3 (the h_xy of run 2125), the eight give none. But the walk's eight-link body does not give
the D^4 weighting either (below), so the eight links are necessary here, not shown sufficient.
(b) "traceless ... 3/4 of a bound body's energy ... meetings 1/4 with tension equal to the gas pressure, IF the walk's
confinement behaves as a bag": **traceless held** in E12's form (trivially, null links; fails in the walk's own
cone); **tension equal to the gas pressure held** (an identity, von Laue, to 1e-14); **the 3/4 to 1/4 split failed**:
the links carry all the energy and the meetings none. The walk's confinement is a box of mirrors, not a bag.
(c) "the per-link count of a moving body goes as D^4 only if the share between links shifts as D^2": **failed for the
walk**: the count goes as D^3 at first order (k = d, forced by the current) and is not a Doppler power at second
order. In the walk, rate and energy per chi are the same on every link (one link a tick, one omega per eigenstate);
the whole first-order shift is in the share, and it is 3, not 2 + 2. My own by-hand prediction (k = 3, mirrors not a
bag) held.

**What ties (b) and (c) together** (by hand, a reading): if the meetings carry no momentum, the links carry
f M of the energy and all of the momentum M V, then at first order k f = d. The field of runs 2125 to 2132 (k = 4)
is the same statement as f = 3/4: the eight-link field needs a quarter of the body's energy off the links with no
momentum and a tension equal to the gas pressure. The walk's own body has f = 1, k = 3. What would supply the
missing quarter is not found here: not in the walk's eigenstates and not in its bounce walls.

## Slips
- The first run of `moving.py` stored -omega as omega in the band tracking, so the Hellmann-Feynman check read 0.5 to 1
  off; fixed (sign), now 1e-5 to 4e-8.
- The first closed-form check picked the band nearest 2m at random q, sometimes a flat band (where the form does not
  apply): 0.5 off; restricted to the moving bands, 3e-15.
- On the axes D takes only two values on the eight links, so the log fit there is exact by construction (residual
  1e-15 means nothing); the off-axis residuals and the second-order coefficient are the real test.
- 'a = 3.000' printed for the dipole at every speed is Hellmann-Feynman, not a finding at each speed.

## Limits
- Run chose: the wall's place (the places just outside a ball) and that the wall is the same family's m = pi/2; the
  ball's raggedness on the net (omega R wobbles 1.32 to 1.47). The energy accounting 'count x omega' (a meeting takes
  no tick) is the run's reading; the walk's step could also be split by its generator (hop against the phase on the
  bounce: at rest that puts all the energy at the meetings), which gives yet another split; neither gives 3/4.
- The moving body is a plane wave of the walk's massive band (the walk's own way to move); a moving box (walls in
  motion) is not something the walk's rules make, so no moving bag was tested. No boost of an internal state exists
  on fixed links.
- The four-link one-way walk has no bounce in its coin family (-C_0 = -1 with no reversal passes straight on), so no
  box was built for (ii); its massive band barely moves (|V| < 0.1 of the link speed).
- Which cone turns energy into momentum (E12's null links, or the walk's own c_w = 1/sqrt3 of a link a tick) is open;
  the two readings give momentum on the links of 1/3 (tan m)/m of the walk's q or all of it.
- Computed, not Lean. The closed form t_j ~ 1 - cos(omega + q.s_j) is a short Lean target.
