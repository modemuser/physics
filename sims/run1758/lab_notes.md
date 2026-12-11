# Run 1758: Einstein's equations at rest with a source, general excess U

## Searched first
- `registry.py find Einstein constraint source conformally flat`: 7 records; CRY-069 (static 3D
  conformally flat Einstein constraints, G_00 = -4N^2/psi^5 lap psi; demoted to open, a top-down
  target in Targets/), CRY-143 (ADM constraints, 3+1), CRY-518/500 parked archives.
- `seen.py Hamiltonian constraint psi^5`: same CRY-069/143 hits; nothing on the tower's own TR.psi/TR.N
  with a general source. The Night file (EinsteinAtRestFromTheShares) has only vacuum, U = M/r.

## Tested (Lean, Mixed/Gravity/EinsteinAtRestWithSource.lean; curvature reused from the Night file)
For U arbitrary with derivative witnesses dU, ddU on an open W, -2 < U < 2; psi = TR.psi(U) = 1+U/2,
N = TR.N(U) = (2-U)/(2+U) = 2/psi - 1.
1. R3[psi^4 delta] = -8 lap(psi)/psi^5 = -4 lap(U)/psi^5 (scalarCurv3_psi, from scalarCurv3_conf3).
2. R3 = 16 pi rho  iff  lap U = -4 pi rho psi^5 (iff lap psi = -2 pi rho psi^5), rho arbitrary.
3. 4D static metric diag(-N^2, psi^4 delta): R4 = 2 lapU (2 psi-3)/(psi^5 (2-psi));
   G_00 = N^2 R3/2; so G_00 = 8 pi rho N^2 iff the same Poisson equation; G_0i = G_i0 = 0.
4. G_ij = 2[ U(U_ij - delta_ij lapU) - 3 U_i U_j + delta_ij |grad U|^2 ]/(4 - U^2).
   Trace = -4 U lapU/(4-U^2). If all G_ij = 0 at a point then U lapU = 0 (no static dust).
Axioms: propext, Classical.choice, Quot.sound.

## Predictions and results
- Predicted G_00 = N^2 R3/2 and Poisson with psi^5: confirmed. The spatial G_ij was predicted
  nonzero when lapU != 0; the formula above was derived by hand, checked with sympy (algebra only,
  all 6 independent components and R4 agree), then proved in Lean.
- Reading: G_ij is second order in U (O(U^2)), so at the Newtonian order there is no pressure;
  at second order the shares imply a stress: field gradient terms (-3U_iU_j + delta|gradU|^2) plus
  a term U(U_ij - delta lapU), which is proportional to rho*U on the source. So the shares with
  N = 2/psi - 1 are not a dust solution; they need pressure/stress of order rho*U. Not matched to
  a matter model here. The conservation law for this stress (Bianchi) is not checked here.

## Slips
- First tries at field_simp left inverses of (2-U), (2+U): needed explicit nonzero facts for those
  forms (and N_form' instead of N = 2/psi-1 inside the final identity). No mathematical slips.

## Limits
- U arbitrary and given with derivative witnesses (HasDerivAt of coordinate slices), not derived
  from ContDiff; ddU symmetry at the point is a hypothesis.
- Nothing says which U the tower's counts select; only that for any U the law holds as stated.
- Not shown: stress tensor identification, conservation, dynamics, existence of solutions.
