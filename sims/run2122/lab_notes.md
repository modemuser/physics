# run2122: two bodies held still in the modem metric (7 Dec, working session)

Metric: ds² = −N² dt² + ψ⁴ dx², N = (1−u)/(1+u), ψ = 1+u, u = Σ m_k/(2 r_k) (superposed excess).

**Searched first:** CRY-793 (Lean: two held bodies are not a vacuum solution; midpoint stress; open: the midplane flux equals Newton's M1M2/d² "at leading order"), CRY-069, CRY-758, EIN-047, EIN-071 (Weyl held pair, the gap on the line is the force), CRY-1263, CRY-1273.

## Earlier probes this session (run in the cloud workspace, scripts not kept here)
- E1: symbolic Ricci (sympy), timed out at 600 s; dropped.
- E2: numeric Ricci (mpmath, 40 digits). One body: max|R_μν| = 1e-15 (control). Two bodies m = ½ at z = ±2, point (0.7, 0.3, 0.5): R_zz = 0.236, R_tt ≈ 0. Agrees with CRY-793.
- E3: analytic Ricci (`modem_metric.py`, same formulas). |Ric| ∝ m1·m2 for small masses (ratio ≈ 0.2 at that point): a pure cross term. R_tt = 0 and Ricci scalar = 0 everywhere: effective energy density 0, traceless stress, compression along the axis (S_zz > 0, S_xx = S_yy = −S_zz/2), largest between the bodies, far field faster than 1/r⁴.
- E4: midplane flux of √−g T^z_z = m1 m2/d², ratio 1.0000 for (m, d) = (0.01, 4), (0.1, 4), (0.01, 2), (0.05, 8).

## This run: `flux.py`
**Tested:** is the flux exact (not only leading order), for unequal masses, strong field, and any plane between the bodies?
**Predicted:** exactly m1 m2/d² everywhere.
**Result:** flux/(m1 m2/d²) = 1.000004 ± 0.000005 (quadrature error) for (m1, m2, d) = (0.1, 0.1, 4), (0.2, 0.05, 4), (0.5, 0.5, 4), (1.0, 0.2, 6), (0.01, 0.01, 4) and planes z = 0, 0.6, −0.9, 1.5. Plane-independent and exact at all strengths tried, including (m1+m2)/d = 0.25. Prediction held.
**Why plane-independent (by hand):** T^t_t = 0 and T^i_i = 0, so the source term ½√−g T^{ab}∂_z g_ab in ∂_j(√−g T^j_z) vanishes: the flux is exactly conserved.
**New relative to CRY-793:** closes its open item numerically and goes past it (exact, not leading order). Lean owed: the divergence identity plus the flux at infinity.
**Reading:** the residual stress is exactly the support needed to hold two bodies at rest. GR also needs a support (a strut on the axis, EIN-071); here it is spread through space with zero energy density, which fails the dominant energy condition, so it is bookkeeping for the forced static set-up, not matter. Static two-body is no test of the rule; motion is (run2123).
**Limits:** coordinate masses and coordinate d; axisymmetric quadrature to r = 3000.

## Addendum: where the force passes (`where.py`)
**Tested (our reading, 7 Dec: the strut is the body itself, four links that cannot collapse):** does the support sit at the bodies or in the space between them?
**Predicted:** spread over the gap, on the scale of d, not near either body.
**Result:** share of the midplane flux inside cylinder radius R, for (m, d) = (0.1, 4) and (0.01, 40), identical in units of d: 2% inside each body's limit-sphere scale (2m, first case), 7.6% inside 0.1 d, 75% inside 0.5 d, 96% inside d, 99.7% inside 2 d. The profile scales with d and not with m. Prediction held: the support lives in the empty space between the bodies, so it cannot be either body's own structure.

## Slip (found while filing, 7 Dec)
The search before this run missed CRY-818, CRY-822 and CRY-833: the exact flux M1 M2/d² through every plane, for any masses, is already computed (run 1768) and proven in Lean, with the reason (J has no trace and no divergence). "New relative to CRY-793" above is withdrawn; this run reproduces them. What is new here is only where the stress lies (addendum), filed as CRY-1793.
