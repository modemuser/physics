# Run 1749: closers for Dirac and Bell on the tower's own pair

Exploration + Lean (1 Dec 2026). Numerics `check_dirac.py`, `check_bell.py` (floating point, 1e-15 / 1e-7 for finite-difference derivatives); Lean files `Physics/SpaceTime/DiracOnThePair.lean`, `Physics/SpaceTime/BellOnThePair.lean` (not added to `Physics.lean`). Nothing in registry/, MAP, map.html, the working rules, PREMISES.md edited; no git; nothing published. `sims/run1749/` and both Lean names were free (ls).

## Searched first
`registry.py find CRY-088` (old Dirac on a put-in 1D walk W_8d, Physics/Particles/SpinorAndDirac), `find CRY-617` (run 1657: Dirac algebra computed on the tower's tick, alpha_a = 2 G_a on 8 spin-1/2 states, beta = -P X P), `find CRY-650`, `find Bell CHSH` (CRY-097, 100 old Lean `Physics/SpaceTime/BellAndSpeedLimit`, local bound `chsh_lhv_bound`; CRY-650 run 1676 four-walker 256-dim lattice, not Lean), run 1741 lab notes (real rebits, K = XZ, helicity J_h = Rev k.L). Read in Lean: RealMeeting, CombinedTick, RightHandIsBackward (headers and statements). I did not read MeetingGivesMass, LinksAreAQuaternion beyond the header.

## Predictions (written before the runs)
P1 the whole-space Clifford relations hold for the first-order generators of U(k) (they come from the quaternion relations of L_a, R_a and S8^2 = 1) but K anticommutes with them only on a subspace.
P2 that subspace is the 8-dim spin-1/2 octet (the "ten-state +1 cluster" of run 1657 minus the two flat states).
P3 along a cube axis U(k) = U0 exp(k Gamma/2) exactly.
P4 sin^2 omega = sin^2 m + cos^2 m (1 - Pi)/2 on the quartet band, Pi = cos kx cos ky cos kz.
P5 (Bell) real rebits with sigma_z = forward-minus-backward sign, J = Rev k.L give E = cos 2(a-b), S = 2 sqrt 2.
Coordinator's: both files land; the Clifford relations hold exactly on a subspace.

## Results
### Numerics (check_dirac.py, check_bell.py)
* U0 = U(0) = diag(Rev S8, Rev S8) is a symmetric involution, K U0 = U0 K, rank of the +1 eigenspace P = 10 (octet 8 + 2 flat).
* dU/dk_a U0^-1 = Gamma_a / 2 with Gamma_a = diag(-S8 D2(L_a) S8, -S8 D2(R_a) S8) (finite difference, 1e-7): real antisymmetric. Gamma_a Gamma_b + Gamma_b Gamma_a = -2 delta_ab on the WHOLE space. K Gamma_a + Gamma_a K != 0 on the whole space; = 0 after projection with Q = diag(q, q), q = (1 - Rev)/2 (rank 8). Q commutes with K and Gamma_a; U0 Q = Q. The ten-state projector P (U0 = +1) does NOT give the clean relations (P Gamma P squares to -P only after dropping the two flat states): the octet, not the +1 cluster, is the right subspace. (Slip in my first reading: I expected P.)
* Along an axis U(t e_a) = U0 (cos(t/2) + sin(t/2) Gamma_a) to 1e-15 (all three axes).
* Q (-mK + sum g_a Gamma_a)^2 = -(m^2 + |g|^2) Q to 1e-15. gamma^0 = iK, gamma^a = -K Gamma_a (REAL) satisfy Q{gamma^mu, gamma^nu} = 2 eta Q for all 16 pairs.
* sin^2 omega of the 16 eigenphases of W_R at random (k, m): four of them equal sin^2 m + cos^2 m (1 - Pi)/2 (0.16049 vs 0.1605 predicted, 6 digits), the other bands differ at O(k^4).
* Bell: J_L = Rev D2(L_x, L_x), J_R = Rev D2(R_x, R_x) are real antisymmetric with square -1; Z = diag(1, -1) on (forward, backward) blocks anticommutes with both; e0 = first forward link vector, J e0 = J_R e0 = e_5 (first backward... second link); psi = (e0 x e0 + e1 x e1)/sqrt 2: E(a, b) = cos 2(a - b) (1e-15), S = 2.8284271 at (0, pi/4, pi/8, -pi/8), (J_L x 1 + 1 x J_R) psi = 0, A(a) = R(a) Z R(-a). (First try with Z = D2(L_y R_z) and an unnormalised e0 gave the wrong overall sign eta = -1 for the right hand: Z f0 = -f0; replaced by the simple Z.)

### Lean (both `lake build Physics.Storeys.<Name>` pass; axioms only propext, Classical.choice, Quot.sound; no sorry, no native_decide)
DiracOnThePair: Gam_all (whole-space Clifford), Qp_K_all (octet anticommutation with K), tick_expand + axis_exact + W_on_octet (first-order generator), Gen_sq, cl13/dirac_cl13 (Cl(1,3) over C), pp_cos, sin_sq_shell, sin_sq_dispersion, one_sub_Pik_bounds, dispersion_sandwich, light_speed_half, band_law (from annihilator_one), tower_dispersion (with tower_real_shell), dirac_on_the_pair.
BellOnThePair: abstract Rebit, bil_table, obs_sq, obs_rotation, corr_ebit, corr_ebit_obs (E = cos 2(a-b)), chsh_two_sqrt_two, total_J_zero, forced_state, tower instance (Jh, Zfb, e0v, rebitL, rebitR), bell_on_the_pair.

### Predictions vs results
P1 true; P2 true but the subspace is the octet (Rev = -1 vectors (v,-v)), not P (the 10-state cluster); P3 true (exact, no remainder); P4 true; P5 true after fixing Z. Coordinator's guess true.

## Slips
* First Lean attempts: simp-set mistakes in the Rebit table (fixed). Section-variable scoping error (fixed).
* In check_bell the first Z choice gave eta = -1 (see above).
* Not done: ω^2 = m^2 + |k|^2/4 + O(4) in ω itself (only the sin^2 sandwich); band law for V_R and for the pair (only V*); no HasDerivAt statement of the first-order generator (an exact polynomial remainder instead).

## Limits / what is shown / NOT shown
### DiracOnThePair
Shown: whole-space Gamma_a^2 = -1, anticommutation; K^2 = -1; K Gamma_a = -Gamma_a K on the octet Q; U(c,s) = U0 Lin + Rem exactly, Rem = terms with >= 2 s_a; exact on an axis; W_R on the octet; Q G^2 = -(m^2+|k|^2/4) Q; Cl(1,3) over C on the octet; exact sin^2 shell on the quartet band, sandwich for |k_a| <= 1, light speed 1/2 in sine form; band_law for V*.
NOT shown: pair of hands, T1, m put in (Dirac's own free mass); octet = physical spin-1/2 not shown; position-space Dirac equation, continuous-time limit, Lorentz covariance beyond the algebra; band law for the pair; the limit in omega.
### BellOnThePair
Shown: for any rebit (J, Z, e0): table, A(a)^2 = 1, A(a) = R(a) Z R(-a), E = cos 2(a-b), S = 2 sqrt 2; J-neutrality and (rebit) forced state by J = 0 and exchange symmetry; tower instance with J_L, J_R = Rev D2(L_x/R_x), Z = forward-minus-backward.
NOT shown: the source (the pair state is put in; run 1676 forces it on 256 dims, not Lean); that Z and e0 are the photon's polarisation analyser and basis (a choice); Born rule; local bound not reproved (cited: Physics/SpaceTime/BellAndSpeedLimit chsh_lhv_bound, CRY-097/100); off-axis deficit; no-signalling.
