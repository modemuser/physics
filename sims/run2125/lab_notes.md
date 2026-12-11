# run2125: the moving source read through the links' Doppler factors (7 Dec, working session)

**Searched first:** EIN-076 (old map: a flow as a phase offset on each link, weight −4; "the 4 is taken from the dynamic rule, not forced"), EIN-022 (how a link reads a ruler by direction; open, "needs the bottom picture of a moving body on links"), STA-055 (moving matter cuts its field off ahead; old picture, superseded), CRY-087 (γ = β = 1), runs 2123 to 2124.

**Rule tested (a reading, put in):** each of the eight links (four forward, four back) carries the moving source's excess weighted by D_i^k, D_i = γ(1 + V·ŝ_i); h = (3U/8) Σ_i D_i^k n_i n_i + U η (static calibration exact). To all orders the dynamics are taken as: each body rides the other's static modem field Lorentz-boosted with the other's instantaneous velocity (uniform-motion boost, instantaneous position).

**Predicted (sent to us before running):** (1) k = 4 and eight links needed; (2) binary precession 1 − (5/3)ν; (3) test-mass limit kept.

## Results
1. `links.py`: h_0i matches GR's −4UV_i only at k = 4 (k = 0…6 give 0, 1/4, 1/2, 3/4, 1, 5/4, 3/2 of it); residual at k = 4 is O(V²) (1.3e-3 of U at |V| ≈ 0.013). With the four forward links only, a term h_xy = −1.6 U V_z appears that GR does not have (cubic anisotropy of the tetrahedron). Predictions (1) held.
2. `boosted.py` (model B), precession ÷ GR: q = 1e-4: 1.033 (as the static rule; the 3% is higher order); q = 0.25: 1.359; q = 1: 1.548. **Prediction (2) failed, and it carried a sign slip:** by my own hand reasoning a missing repulsive 1/r³ term gives MORE precession, about 1 + (5/3)ν, not 1 − (5/3)ν. Observed about 1 + 2.1ν (2.04ν and 2.06ν after taking off the test-mass 1.033); the hand estimate 1.67ν is also short. The deficit flipped sign relative to the static rule (1 − 2.66ν, run2123).
3. `guide.py` (GUIDE, not a result): model B plus the one EIH term it lacks, put in by hand as a rescaled source strength m_j → m_j(1 − 5 m_i/r) (that is m_j(1 − 10 u_i(x_j)) at this order): q = 0.25: 1.003; q = 1: 0.986, against EIH's 0.997 and 0.993. **The whole remaining deficit is that one term.**

## Reading
The Doppler-weighted links with k = 4 on eight links supply the velocity part of the field (gravitomagnetism, the −4 of EIN-076, here forced by matching the boost rather than taken from a rule). What is still missing is how strongly a source writes when it sits in another body's excess: its strength must drop by 10u of the other's excess at its place, at leading order. In the shares 1 − 10u is N⁵, or N⁴/ψ², or other combinations at this order: which one is not decided by this run. That is the next lead: a source writes its bits at its own clock, which runs slow in the other's field.

## Slips
- The sign of prediction (2) (written 1 − (5/3)ν; my own argument gives +).
- `boosted.py` holds a dead placeholder line (`G = ...*0`); harmless.

## Limits
Uniform-motion boost of the instantaneous field: source accelerations and retardation beyond the boost are not modelled. Linear check only for the link sums; the all-order rule is the boost, not the link sum. One M/a, one e. The 5 m1 m2/r³ in the guide is EIH's, not derived.
