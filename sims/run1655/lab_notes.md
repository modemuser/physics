# Run 1655: the Dirac box on V* (does the tower's nu give a mass, is it Dirac's?)

Files: lib.py (V*, nu, S_theta), run.py -> results.json (effective theory, Dirac test), t10.py -> results2.json (exact checks),
t0..t9.py probes, sym2.py/sym2.out (sympy charpoly, on-axis exact; xy and xyz killed, too slow). Units: cube side 1, c = 1/2.

## Searched first
`registry.py find "mass shell"` (19 records; EIN-129, CRY-565/607/612 etc.), `find "Dirac mass"` (0 records), `seen.py Dirac mass spinor`.
Nothing on a Dirac mass for V*. Read run1653/run1654 notes and code (lib.py, lib54.py).

## Setup
V*(k) = Rev . diag(A(k), B(k)) . S8, A = F_z F_y F_x, B = F_x F_y F_z, F_a = cos(k_a/2) - sin(k_a/2) L_a, S8 = 2uu^T - 1, u = (1..1)/sqrt8.
Net: N(k,nu) = Rev . D(k) . diag(e^{-i nu} on f, e^{+i nu} on b) . S8, with D(k) = diag(e^{i k.s_i/2}); verified (200 random points, 9e-16)
that its eigenphase is cos w = (1/4) sum_f cos p_i, p_i = k.s_i/2 - nu  (so w^2 ~ nu^2 + |k|^2/4).
Candidate A (nu as the net does it): V_nu = Rev . diag(e^{-i nu} A, e^{+i nu} B) . S8  (phase = a scalar on each block; only possible form, since
the net's phase is the same on all four forward links). Candidate B (body's turn): S8 -> S_th = e^{-i th} P_u - e^{i th}(1 - P_u),
P_u = uu^T (the net's time mode; th = 0 is S8, and S_th = body turn of CRY-555: net gives cos E = cos th cos E0, verified 8e-16).
(My first try put S_th on the 4-dim quaternion index with the real part as time; at th = 0 that is NOT V*, a slip; redone as above.)

## Predictions (written after a first quick probe of A at k=0, honest: the first probe was run before this section)
P1 nu gives the scalar pair its mass w^2 ~ nu^2 + k^2/4 (CRY-565). P2 the Weyl and spin-1 bands also feel nu (expected a shared gap: FAILED, see below).
P3 no Dirac beta exists. (Predicted from: [G_a, G_b] = i eps G_c and G = sigma/2 x 1, which is one chirality.) P4 S_th shifts, not gaps.

## Results
### A. nu as block phase (exact)
- k=0, exact: the 6 states with sum-zero on f and on b see nu only through tau_x e^{-i nu tau_z} = a gauge transform of tau_x: eigenvalues 0 (x3) and pi (x3)
  for all nu. Only the span{u_f, u_b} moves: eigenphases +-nu. So at k=0 the spectrum is {0 (x3), +-nu, pi (x3)}.
- In a coordinate plane (k_z = 0 or any permutation), EXACT (100 random points, 3e-15): the spectrum is
  {0, pi, +-w, +-th, +-(pi-th)}, with cos w = cos nu . cos(k_x/2) cos(k_y/2) cos(k_z/2) and cos 2 th = cos k_x cos k_y cos k_z.
  Sympy charpoly on the k_x axis: z^8 - 2c cn z^7 - 2cos(k) z^6 + 2cn c(4c^2-1) z^5 - ... = (z^2-1) z^3 (w - 2 c cos nu)(w^2 - 4 c^2), w = z+1/z, c = cos(k/2).
  So: ONE factor, the scalar pair, carries nu; the Weyl pair +-th and the spin-1 triplet pi -+ th, pi are EXACTLY nu-independent for generic k (60 points, 3e-15).
- Generic k: tr V = 2(C cos nu + i S3 sin nu), C = prod cos(k_a/2), S3 = prod sin(k_a/2) (100 pts, 3e-16): a nu-odd, handed, cubic term. The pair +-w is no
  longer symmetric and the flat state (E=0) is pushed to ~3e-4 at k=0.1, ~1e-3 at k=0.2 (k along (1,2,3), nu = .05..0.2); zero in coordinate planes. Not closed-formed (xy, xyz sympy too slow).
- Small k, nu: w^2 = nu^2 + |k|^2/4 + O(k^4), O(nu^2 k^2): numerics at k=.01,.03, nu .02..0.1 agree with the exact-net law to ~1e-7; the other bands stay at +-k/2.
- First-order effective theory on the +1 cluster (5 states): V ~ 1 + i(k.G + nu M). G_a = sigma_a/2 (x) 1_2 on 4 states (basis built from G_z, G_-, dev 3e-11) plus 1 flat state f.
  M_nu = |f><w| + h.c., eigenvalues {+1,-1,0,0,0}; M restricted to the 4 Weyl states: 5e-11 (zero), to f: 3e-12 (zero), Weyl<->f coupling norm 1.0.
  w has spin reduced density 1/2 (<sigma> = 0, 1e-11) AND copy reduced density 1/2: w is a maximally entangled (singlet-like) vector in spin x doublet-copy.
  H5 = k.G + nu M eigenvalues {0, +-sqrt(nu^2+k^2/4), +-k/2 (x1 each... the second doublet)}: matches the exact numerics to 1e-6 in 4 directions.
  Reason for isotropy: E(E^2 - k^2/4) = nu^2 (E + k.<sigma>_w/2) and <sigma>_w = 0.
  So nu does NOT couple the two Weyl doublets to each other (Weyl-Weyl block of M is 0); it couples a spin-singlet combination of the two to the flat state: a scalar mass (KG first-order), 1 of the 6 moving bands.
- -1 sector (spin-1 triplet): first-order M_nu = 2e-16: no mass. sum G^2 = 1/2 (spin-1).
- Universality: FAILS. Scalar pair massive (nu), theta Weyl pair massless (E = +-k/2 exactly), spin-1 triplet massless. Speed limit c = 1/2 holds for all.

### Dirac test (item 3), on the 4 spin-1/2 states
alpha_a = 2 G_a = sigma_a (x) 1_2: {alpha_a, alpha_b} = 2 delta_ab to 2e-10 (they DO anticommute among themselves), alpha_x alpha_y alpha_z = +i . 1_4 (all four states, one chirality; Dirac needs +-i, i.e. gamma5 non-central).
Search of hermitian beta (4x4, 16 real parameters) with {alpha_a, beta} = 0 for all a: smallest singular values of the constraint map 2,2,2 -> nullspace dimension 0. NO beta exists (proof: beta alpha_x alpha_y alpha_z = -alpha_x alpha_y alpha_z beta by three anticommutations, but the product is i . 1, so beta = -beta = 0).
Also in the 5-dim cluster (with the flat state) the exact reason: H^2 = ... cannot equal m^2 + k^2/4 for the Weyl states, since a hermitian M obeying H^2 = m^2 + k^2/4 needs M^2 = m^2 and {k.alpha/2, M} = 0.
The two Weyl doublets are BOTH left (positive frequency has helicity +1/2 for +w and +th). A Dirac mass couples L to R (or to the charge conjugate of the other L, which is antilinear: a Majorana-type psi^T eps chi pairing, coupling k to -k: not a unitary map on the k-space). The mass that nu gives is not it, and it is not tied to Rev (Rev is a gauge-removable sign in the sum-zero sector).
Dirac's beta is therefore not in the V* algebra at this level. The alpha matrices exist (they ARE Pauli matrices x 1), so Dirac's alpha part is right, the beta is the missing piece.

### B. Body turn S_th instead of S8
- Net: cos E = cos th cos E0 verified. At k=0 net: {+th (x4), -th, pi + th (x3)}.
- V*: first-order on +1 cluster: M_th = diag(+1 on the 4 Weyl states, -1 on the flat state), no Weyl<->flat coupling (6e-11); commutes with G on the Weyl block (1e-15). On the -1 cluster M = -1 x 1_3 (commutes with G).
  So bands E = th + (+-)k/2 for the Weyl pairs (both pairs: th +- E0, E0 = w, theta_weyl, exactly equal to 1e-6 at k = 0.02, 0.1) and the spin-1 triplet shifts by th: (pi+th) + {+-k/2, 0}. The flat state -> -th.
  This is a uniform rest-frequency shift (a global phase e^{-i th} per tick on the whole sector, = a chemical potential), NOT a gap: no cos E = cos th cos E0 law, scalar pair E = th +- k/2 (not +-sqrt(th^2+k^2/4)).
  Verified exact vs effective for 3 directions to 1e-6; finite k=(.3,.2,.1), th=.3: bands .114, .114, .486, .486 = th -+ (.1868, .1860).
- Dirac: M commutes with G (does not anticommute): no.

### Verdict
NO. On V* the tower's nu gives a Klein-Gordon mass to ONE moving band-pair (the scalar), w^2 = nu^2 + k^2/4 (exact cos w = cos nu prod cos(k_a/2) in coordinate planes; generic k adds a handed cubic term i S3 sin nu), leaves the other Weyl pair and the spin-1 triplet massless at exactly E = +-k/2 and pi -+ th, and cannot give Dirac: alpha_a = sigma_a x 1 exist but there is no beta (volume element alpha_x alpha_y alpha_z = i 1). The body's turn gives only a uniform shift.
Put in: V* (order, left turns), nu as block phase, the identification of the net's time mode u with the coin S_th.
Next: (1) a second chirality: a right-handed Weyl with alpha = -sigma^* needs a walk that makes the b block opposite-handed; in run1653 right turns on b gave anisotropic speeds 0.47/0.16: test turns with L on f and a different left-type combination (e.g. F with k -> -k and reversed order = already tried: pair lost) or a coupling that is antilinear; (2) test the pairing form: a real-linear mass m (psi_1^T eps psi_2) between the two Weyl pairs (BdG doubling of V*, k with -k), asking whether it is a real orthogonal perturbation of V*; (3) the spin-1 sector with a flat partner for Proca (needs 4 comps; here the triplet is 3-dim).

## Slips and limits
- First S_th placement used the 4-dim quaternion index with real part = time; at th=0 it is not V*. Discarded.
- The ordering of nu on f/b (e^{-i nu} f, e^{+i nu} b) is the only 'as the net does it'; a same-sign phase (= global phase) is the S_th result. Other places for nu (inside the F_a turns) not tried: the Weyl bands could gap if nu enters the turn generators, not as a phase.
- Closed forms: exact in coordinate planes (numerics + sympy on an axis); generic k only the trace and numerics; no sympy for xy, xyz (killed after ~15 min).
- Antilinear mass not constructed (only argued). Spin-1 (3 states) Proca not tested beyond first order. No packets, no Lean, no registry, no git. No workers left running.
