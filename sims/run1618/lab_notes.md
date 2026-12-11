# run1618: front-speed bound and the light speed on the tetrahedral net

## Searched first
registry find "light cone group velocity", "inradius front speed" (hits: CRY-380/382 Lieb-Robinson style c = 1/5, A3 isotropic cones put in, CRY-417 strict cones, BOD-033/034);
seen.py "inradius front speed". Read run1615, run1613 notes. Nothing found that states the support-function / inradius bound or searches isotropic cones for a tetra walk.

## Conventions
Step set V (space parts per tick), D(k)=diag(exp(-i k.v_j)) (packet shifts by +v), U = D C, eigenphase e^{i theta}, omega = -theta, v_g = grad omega.
Tetra T = {s_i}, s_i=(1/2)(e1,e2,e3), e1e2e3=+1, |s|=sqrt3/2. Mirror T' = {-s_i}. Cube = T u T'.

## Predictions (before running)
1. Theorem: U=D C (C unitary on links x internal) gives v_g = sum_j |(C psi)_j|^2 v_j exactly (Hellmann-Feynman), in conv(V). Prediction: all numerics obey it to 1e-9.
2. Cube: min support = 1/2 (axis); old eight-link rule: v_g -> 1/2 at k->0 in every direction; BZ max speed below sqrt3/2 (it is only approached, since the vertex needs all weight on one corner), probably near the body diagonal.
3. Tetra: inradius sqrt3/6 = |s|/3. My expectation going in: symmetric C (aI+bJ) fails; a generic search finds NO isotropic cone (I expect nonexistence). [Hand computation before running, see below, suggests otherwise.]
   Hand derivation done while writing: at k0=0 with C having a 2-dim fixed space W (C w = w), degenerate first order matrix M_a = W^dag V_a W = sum_j s_ja rho_j, rho_j = w_j w_j^dag. Choose |w_j|^2=1/2 with Bloch vector u_j = s_j/|s|: then M_a = (sqrt3/6) sigma_a. So prediction REVISED: an isotropic Weyl cone with c = sqrt3/6 exactly exists, saturating the bound, with C = W W^dag + e^{i phi}(1-W W^dag) (not tetra-permutation-symmetric in the plain sense: it commutes with permutations only up to SU(2) double cover phases).
4. Alternating walk: Minkowski sum (T+T')/2 = cuboctahedron with vertices (1/2,1/2,0) perms, inradius 1/2 (square faces). Bound c<=1/2. Mirror forces the k=0 fixed-vector matrix to vanish (V- = -V+), so cone needs eigenvalue-pairs of C; prediction: Grover C=J/2-I is not isotropic; a general C may reach c<=1/2, unsure whether = 1/2.
5. Simplex tables: c_max/|s| = 1/d for one simplex; with mirror: half the minimal width of the simplex: 1/sqrt d (d odd), (d+1)/(d sqrt(d+2)) (d even); equals 1 only at d=1.

## Results (run.py -> run_output.txt, results.json; run_b.py -> results_b.json)
THEOREM (proved by hand, checked): U(k)=D(k)C, D=diag(e^{-ik.v_j}) over (link x internal), C unitary k-independent. Then U^dag dU/dk_a = -i C^dag V_a C, so for an eigenvector U psi = e^{i theta} psi:
  v_g = -d theta/dk = sum_j |(C psi)_j|^2 v_j  (a convex combination), so v_g in conv V, h-bound n.v_g <= h_V(n) = max_j n.v_j.
General (no D C form): U=sum_v e^{-ik.v}A_v: after t ticks support within t conv V, so a packet's centre velocity (grad omega) lies in conv V.
Isotropic cone omega = c|k| has v_g = c n for all n, so c n in conv V for all n: c <= inradius(conv V) (for a polytope containing 0: min facet distance).
Numerics: random C in U(4), tetra: |v_g - sum|C psi|^2 v| <= 7e-10 (120 bands); max(n.v_g - h(n)) <= 0 in all runs. 1615 walks (Grover4, old 8-link, spin walk): all inside the hulls (max violation negative).
Inradii: tetra sqrt3/6 = 0.288675 (|s|/3); cube 1/2; (T+T')/2 = cuboctahedron, vertices (1/2,1/2,0) perms, inradius 1/2 (square faces; triangle faces 1/sqrt3).
2. Old 8-link rule: v_g -> 1/2 (0.499999..0.5000002) at k=1e-3 in all 20 directions. SURPRISE (prediction 2 failed): max |v_g| over the whole BZ is exactly 1/2, not sqrt3/2. Proof: cos w = prod cos(k_a/2); with x_a=sin^2(k_a/2): |grad w|^2 = (1/4) sum_a x_a prod_{b!=a}(1-x_b) / (1 - prod(1-x_b)) = (1/4) P(exactly one event)/P(at least one) <= 1/4, equality iff two of the x_a vanish (k on an axis: w=|k_a|/2 exactly). Sampled max 0.5000000000000018 on grid; sup along (111) = 0.5. So the front along body diagonals never runs at the link speed sqrt3/2 for the scalar bands; the cube's vertices are not reached; c = 1/2 is both the small-k speed and the top speed.
   (Other 6 bands flat, speed 0.) The 4-link Grover walk reaches 1/sqrt3 = 0.577 along the diagonal (sampled 0.5605).
3. Tetra. (a) symmetric C = aI+bJ: not isotropic (run 1615; reconfirmed bands speeds 0..0.577 depending on direction). (b) Exact construction: C = W W^dag + e^{i phi}(1 - W W^dag), W rows w_j = spinor(u_j)/sqrt2, u_j=s_j/|s|. Then W^dag W = 1 (2e-16) and the first-order matrix M_a = W^dag V_a W = (sqrt3/6) sigma_a: eigenvalues +-0.288675 for all n (spread 7e-16). Directly on U(k): |omega|/|k| = 0.28865..0.28870 over 40 directions, for BOTH pairs of bands (near 0 and near phi). So an exactly isotropic Weyl cone exists with c = sqrt3/6 = inradius: the bound is attained. PREDICTION 3 (nonexistence) FAILED. Search over W in Stiefel(4,m) with C fixing W: m=2: 12/12 starts reached isotropic c=0.2887; m=1: none; m=3: none (best std 0.12). Internal 2-dim (N=8): m=2,3,4 isotropic found, c up to 0.2887, never above the bound.
   Caveat: C is permutation-covariant only up to SU(2) double-cover phases; not the plain Grover family. Searched only k0=0 cones (degenerate eigen-cluster of C), not other k0.
4. Alternating, U2 = D_-(k) C D_+(k) C, V_- = -V_+. Hand: at k0=0 with U2(0)=1 (C involution) first-order M(n) = C V C - V. For C = 2P - 1 (P = |e><e|, e = (1,1,1,1)/2, i.e. Grover J/2 - I): P V P = 0 (sum s_j = 0), so M = -2(|e><Ve| + |Ve><e|), eigenvalues +-2|Ve| = +-sqrt(sum_j (n.s_j)^2) = +-1 since sum_j s_j s_j^T = 1 (tight frame), 0, 0: ISOTROPIC, per tick c = 1/2, equal to the bound. PREDICTION 4 (Grover not isotropic) FAILED. Checked: eigenphases of U2(k)/2 at |k|=1e-4: -0.5, 0, 0, +0.5 times |k| in all 40 directions (1e-10). Two flat bands at leading order. Full dispersion is NOT the old law (my test of phases 0,0,+-2w with cos w = prod cos(k/2) failed, err 2.4, so it is a different band structure); sampled max band speed per tick 0.4985 <= 1/2.
   General C: search over (Q,C_e) with cluster m=4 reached isotropic c up to 0.5000; m=2: 0.27, m=3: 0.35.
5. Simplex tables (units: |s|^2 = d/(d+1), link speed |s|). Single simplex: inradius = |s|/d (numeric confirmed d=1..8). Simplex+mirror: c_max = half the minimal width of the simplex, in units of |s|: 1/sqrt d (d odd), (d+1)/(d sqrt(d+2)) (d even) (checked by explicit split-vertices direction d=1..8; the first numerical minimiser in run.py got stuck for d>=6, slip, reported numbers in results.json for d=6..8 mirror column are too high; run_b / explicit check supersede). In absolute units odd d: c_max = 1/sqrt(d+1).
   Grover alternation (C = 2P - 1) in d dims: M eigenvalues +-2/sqrt(d+1) per two ticks: c = 1/sqrt(d+1), isotropic for every d; equals the bound for ODD d (d=1,3,5,7: ratio 1.0000), below it for even d (0.943, 0.980, 0.990, 0.994 for d=2,4,6,8).
   Only d=1 has c = link speed (c/|s| = 1 for mirror; and for single simplex).

## Slips / failures
- Predictions 3 and 4 wrong (see above); prediction 2 wrong in that BZ max speed is 1/2, not sqrt3/2.
- run.py's even-d mirror minimiser (Nelder-Mead on a nonsmooth function) got stuck for d>=6; closed forms verified by explicit direction instead.
- run.py's quick 'old8_diag_speed_sup' line has a redundant formula first (harmless).
## Limits
Cones only at k0=0 (degenerate cluster) with k-independent C; no check of k0 != 0 or of C depending on tick beyond the alternating pair. Whether the exact Weyl C of item 3 can come from M's structure is open (it is a put-in of W). Lean not touched. No registry change.
