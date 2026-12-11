# run 1657: the second hand and Dirac's mass (pair of chi with a meeting)

## Searched first
registry find "chirality right-handed Dirac mass": CRY-615 (run 1655: nu gives only the scalar pair mass; both doublets left; no beta).
registry find "Majorana pairing meeting mass shell": 0; seen.py "meeting two chi Dirac beta", "parity inversion pair left right": 0.
Read run1653/1654/1655 libs and notes. Reused lib (copied lib.py from run1655).

## Setup
V_L(k) = Rev diag(A(k), A(-k)^dag) S8, A=F_z F_y F_x with L-turns. V_R: same with R_a in F_a (F^R_a = cos - sin R_a).
U0 = V_L (+) V_R (16x16). U_m = exp(-i m X) U0, X = [[0,W^dag],[W,0]], W unitary 8x8.
Key algebra (to be checked): if X U0(k) X = U0(k)^{-1} then {X, generator} = 0 and cos w = cos m cos theta (Dirac type);
if X commutes with U0(k) it is only a phase shift (chemical potential, like S_theta in run 1655).

## Predictions (written BEFORE running the probes)
P1 V_R spin-1/2 states have alpha_x alpha_y alpha_z = -i (both doublets right-handed).
P2 plain C on each tetrahedron is NOT the intertwiner (C does not commute with S8 = J/4 - 1); an intertwiner V_L(k) -> V_R(-k) exists (k -> -k flips the volume element), maybe a link permutation/sign matrix; probably not at the same k.
P3 With X from an intertwiner to the INVERSE of V_R (X U0 X = U0^-1) the spin-1/2 bands obey cos w = cos m cos theta, w^2 ~ m^2 + k^2/4.
P4 The same X also gaps the spin-1 triplets (light gets a mass) unless X is restricted to the spin-1/2 sector.
P5 A k-independent parity P exists for L (+) R only if the intertwiner V_L(-k)->V_R(k) exists (P2).

## Probes already run before the next predictions (honest order)
t1 (chirality of V_R), t2 (intertwiner search: X A = B X over L(k)->R(+-k), plain/inverse, linear/antilinear), t3-t5 (identify), t6 (spectra of 5 candidate X), t7 (cos-law check), t8 (Dirac matrices), t9 (sympy charpoly). Results are below, written after the probes.
More predictions, written before the symmetry / nu / Majorana probes:
P6 parity P = swap(T2) is a k-independent parity of U0 and commutes with swap(T1), so also of U_m.
P7 no k-independent LINEAR reversal-type Z with Z U_m(-k) Z^-1 = U_m(k)^-1 (it would need S M S = U0^-1 M^-1 U0, k-dependent).
P8 nu and m stay independent numbers (no relation) when both are added.
P9 Majorana inside one chi: the inverse-type Xi exists (from the reversal law: Xi = S) but is symmetric, not antisymmetric, so it is not an allowed fermionic pairing.

## Results (all in results.json; run.py reproduces; probes t1..t17 are the exploration)
Notation: V_L = V*, V_R = right-turn tick, U0 = V_L (+) V_R, X = swap(W) = [[0,W^T],[W,0]], U_m = exp(-imX) U0, c = 1/2.
V_L is a REAL orthogonal matrix (F_a real), so complex conjugation does nothing to it.

### 1. Chirality and the intertwiner
- V_R first order on +1 cluster: Casimir 3/4 x4 (+ one flat state), alpha_x alpha_y alpha_z = -i on all four (V_L: +i). P1 confirmed. -1 cluster: spin-1 triplet (Casimir 1/2... sum G^2 = 1/2 each), both.
- The spectra of V_L and V_R agree (4e-16). Intertwiners W with W V_L(k) W^-1 = V_R(...) (linear; antilinear gives the same real matrix), dimension of the solution space:
  to V_R(+k): 0 (no parity-free same-k map: opposite hands) | to V_R(-k): 1 | to V_R(k)^-1: 1 | to V_R(-k)^-1: 0.
- T2 (to V_R(-k)): T2 = (L_wbar C) on each tetrahedron, wbar = (1 - e_x - e_y - e_z)/2, i.e. quaternion C composed with a fixed left turn (err 9e-16). Plain C is NOT it (|C V_L(-k) C - V_R(k)| = 0.65): P2 half right (an intertwiner to V_R(-k) exists; the plain C is not it, because of S8 = J/4 - 1 and the fixed turn).
- T1 (to V_R(k)^-1): T1 = -S8 T2 (1e-15); real, orthogonal, commutes with Rev and S8, [T1,T2] = 0. Unique up to a phase.
  So V_R(k) = T2 V_L(-k) T2^-1 and V_R(k) = T1 V_L(k)^-1 T1^-1 (the latter is the reversal law composed with T2).
### 2. The meeting
X1 = swap(T1) satisfies X1 U0(k) X1 = U0(k)^-1 EXACTLY (8e-16, any k). Consequence (algebra, and checked):
  cos w = cos m cos phi_j(k),   phi_j in the 8 phases of V_L:  {0, pi, +-w_s, +-th, +-(pi-th)},
  cos w_s = cos(kx/2) cos(ky/2) cos(kz/2),   cos 2th = cos kx cos ky cos kz   (generic k, 6e-16)
  16 bands, 80 random (k,m): max deviation 2e-15. Sympy exact rational charpoly on an axis, in a coordinate plane and at generic xyz (angles with cos = 3/5, 5/13, 8/17; cos m = 8/17):
  charpoly = (z^2 - 2cm z + 1)(z^2 + 2cm z + 1)(z^2 - 2cm c_s z + 1)^2 [(z^2+1)^2 - 4 cm^2 cth^2 z^2]^2, c_s = prod cos(k_a/2), cth^2 = (1 + prod cos k_a)/2: identical, True in all three (t9).
  Bands: spin-1/2 (8 states): cos w = cos m cos w_s (4) and cos m cos th (4); the flat pair: w = +-m (k-independent); light (the two triplets): pi -+ w_th(m), and pi -+ m: cos w = -cos m cos th.
  Expansion: w^2 = m^2 + |k|^2/4 + O(4); at O(k^4): (w^2 - k^2/4)/k^4 at m = 0 equals 0 on (100), -1/192 (110), -1/144 (111) for w_s and 0, -1/48, -1/36 for w_th: isotropic at order k^2, cubic at k^4 (the splitting of the two doublets). Max group speed over 3000 random (k,m): 0.4977 < c = 1/2 (bound proof: sin^2 w = sin^2 m + cos^2 m sin^2 phi gives |dw/dphi| <= 1, and |grad phi| <= 1/2).
  LIGHT GETS A MASS (P4 confirmed): the triplets get the same m. Universality: every band is massive, one m.
- Other candidates (table in results.json, m = .2): swap(T2) first-order Dirac algebra identical to swap(T1) (T1 = T2 on the sum-zero sectors) but cos-law dev 2e-4 at k=.06, 7e-3 at k=.37: not exact; swap(C) first-order anticommutes but gives flat/light the wrong masses (w = 0.0945 for the flat pair, cos-law dev 0.1); plain swap(1) and swap(Rev) commute with part of the generators ({alpha,beta} = 1.74: split m +- k/2, no Dirac); 
- Restricted to the spin-1/2 sector (M = 1 - Pi0 + Pi0 e^{-imX1} Pi0, Pi0 the k=0 projector; Pi0 commutes with X1): light unshifted at k=0 and to 1e-8 at |k| = .06, 1.5e-5 at .37, 2.5e-3 at |k| = 1.3; spin-1/2 bands 0.20233 x8 at k = .06 (exact law there) but at k=.37 they split (0.27225..0.27323 vs law 0.27226/0.27282): the shell is approximate (O(k^2) relative) and no cos law: a choice, not forced.
### 3. Dirac test (X1, first order H = k.G - m X on the 10-state +1 cluster)
- The cluster = 8 spin-1/2 states (Casimir 3/4) + 2 flat; X1 maps the spin-1/2 states into themselves (leak 1e-15) and the two flat states into each other.
- alpha_a = 2 G_a on the 8: {alpha_a, alpha_b} = 2 delta_ab (4e-12), beta = -P X P: hermitian, beta^2 = 1 (1.3e-15), {alpha_a, beta} = 0 (1.4e-15), gamma5 = -i alpha_x alpha_y alpha_z has eigenvalues +1 x4 (L) and -1 x4 (R), {gamma5, beta} = 0, [gamma5, alpha] = 0: the chiral Dirac representation alpha = diag(sigma, -sigma) (x) 1_2, beta = offdiag(1,1) (x) 1_2. 8 states = TWO Dirac 4-spinors (each with eigen +-sqrt(m^2 + k^2/4)); H^2 = m^2 + k^2/4 (2e-13). The two Dirac copies are not tied apart at first order; they split at O(k^3) into the w_s and th doublets.
### 4. Requirements
- R1 exact inversion (cos law): W = T1 only (nullspace dimension 1).
- R2 reversal law: S8 V_L(k) S8 = V_L(-k)^-1 (4e-16); U_m obeys it with a k-independent Z = S16 Y M^-1 (S16 = S8 (+) S8, Y = diag(1,-1) on the two copies, M = e^{-imX}; dev 8e-16), valid whenever S X S = X (true for T1, T2, 1, Rev; fails for C) and Y X Y = -X (true for every swap). P7 (no such Z) FAILED: found Z numerically (dim 1, fresh-k 3e-15) then identified it.
- R3 parity: P = swap(T2) obeys P U0(-k) P = U0(k) (2e-15), commutes with swap(T1), hence P U_m(-k) P = U_m(k) for X1 (2e-15) and for swap(T2). V_L alone has NO parity (dim 0). Plain swap(1), swap(C), swap(Rev): no parity (dim 0). P5, P6 confirmed. So the pair with the meeting restores true inversion symmetry, k-independent.
- R4 cubic: signed permutations of the axes with a k-independent linear intertwiner: V_L 8 of 48, U0 16, U_m(T1) 16; the cyclic permutation of the axes is NOT a symmetry of V* (nor of U0, U_m): the fixed order z y x of the three turns breaks the 3-fold (consistent with BOT-339's hand). Same set for U0 and U_m: X1 loses no symmetry.
- X meeting R1 + R2 + R3 + R4 and first-order Dirac: swap(T1) only (T2 fails R1: higher-order deviation; plain swap/Rev fail first-order Dirac and parity; C fails parity and reversal). The overall phase of W (relative phase of the two chi) is free and gauge.
### 5. nu and the meeting rate
- With the block phase nu added to both copies, X1 still inverts: |X1 U0nu X1 - U0nu^-1| = 2e-15 and cos w = cos m cos phi_j(V_nu) to 2e-15 (30 random). At k=0 the scalar sector (ones coupled by nu: 4 of the 16 states) gets cos W = cos m cos nu, W ~ sqrt(m^2 + nu^2); all other states get m exactly. m and nu stay two independent numbers: the spin-1/2 mass is m alone, nu only lifts part of the doublets away from it (it breaks the 2-Dirac degeneracy). Setting nu = m would give W = arccos(cos^2 m) ~ sqrt2 m, not equal either. P8 confirmed. Once the meeting is on, the scalar pair of V* is just part of the spin-1/2 doublets (w_s), so nu is superfluous for a Dirac mass.
- Meeting rate: at rest U_m = exp(-imX) on the cluster, so P(R after n ticks | start L) = sin^2(n m) exactly (6e-15). Full L<->R exchanges occur every pi/(2m) ticks: rate 2m/pi per tick (the same form as the bounce rate 2 nu/pi of run 1646), mean meeting probability per tick sin^2 m ~ m^2. Reading 'mass = how rarely the two chi meet' holds in this sense: small m = rare. (Reading only; m = nu not shown.)
### 6. Majorana-type inside one chi (one round)
Nambu doubling V_L(k) (+) V_L(-k)^* (V_L real, so = V_L(-k)). Intertwiners Xi V_L(k) Xi^-1 = V_L(-k)^*: dim 0; to its inverse: dim 1, Xi = -S8, SYMMETRIC (antisym dev 1.5). With it exp(-imX) gives the exact cos law cos w = cos m cos phi_j (1.7e-14), so a symmetric pairing reproduces the shell. But a fermion pairing needs antisymmetric Xi (particle-hole constraint Xi^* = -Xi^dag): fails by 1.5; the only intertwiner is symmetric. So not allowed for fermions. The Nambu space counts every mode twice, so it is one Majorana worth of states (half). P9 confirmed.

## Slips and limits
- Probes t1-t8 ran after P1-P5 were written, but P6-P9 were written after t1-t9 had run (said so above).
- P7 was wrong (see R2). P2: plain C is not the intertwiner.
- 'Spin-1/2 restricted' meeting is a choice; only first-order and k=0 exact.
- Single net: the (k) here is the k-space of a regular net; no real-space packets. Meeting taken k-independent, hence local. Complex-conjugation variants gave the same real matrices. T1's uniqueness is within linear k-independent 8x8 maps from V_L to V_R^-1 (nullspace from 4-5 random k, tol 1e-7; fresh k verified residuals ~1e-15).
- Light getting the same mass is the cost of the exact law; not a failure but the photon is then not in this 16.
- No Lean, registry, git. No workers left.
