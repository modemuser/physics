# run2128: the links obeyed in time: the source's acceleration (7 Dec, working session)

**Searched first:** nothing on the source's acceleration; CRY-087 (β = γ = 1), STA-069 (forced source 1 − 2u), runs 2125 to 2127; literature: PPN N-body EOM, m_A m_B/r³ coefficient 2γ + 2β + 1.
**Tested:** model D = run2127's rule B plus the term the Doppler-link field gives when the source's velocity changes: the link weights carry h_0i = −4UV, so a geodesic picks up −∂_t h_0i ∋ +4 U_j A_j, A_j = m_i (x_i − x_j)/r³ (Newtonian), a repulsive 4 m_i m_j/r³ (added at leading order, explicit term). Then scan the source factor 1 − c u.
**Predicted (sent first):** c* = 2.00 (= 2(2β − 1)) at every e and q; 1 − 2u is STA-069's forced source μ/ψ² and the clock N.
**Grid:** M/a ∈ {0.01, 0.005, 0.0025}, e ∈ {0.1, 0.5}, q ∈ {0.25, 1}; models EIH, D(c = 0), D(c = 4); c* by linear interpolation, extrapolated to M/a → 0.

## Results (4 min 17 s, one core)
c* by M/a = 0.01, 0.005, 0.0025: e = 0.1, q = 0.25: 2.423, 2.222, 2.114; q = 1: 2.157, 2.081, 2.042; e = 0.5, q = 0.25: 2.573, 2.299, 2.153; q = 1: 2.225, 2.116, 2.059.
Extrapolated to M/a → 0 (quadratic over three; linear over the two smallest in brackets): 2.001 (2.006), 2.000 (2.002), 2.001 (2.007), 2.001 (2.002). **c* → 2.000 ± 0.002 at every e and q. Prediction held.**
Without the source factor (c = 0) the time-dependent links leave the precession 6 to 13% above EIH; 1 − 2u removes it.

## Reading
The ten splits exactly as the PPN coefficient does: 8 = 2(2γ + 2) from the Doppler-link field obeyed in time (the gravitomagnetic term changing as the source accelerates), 2 = 2(2β − 1) from how strongly a source writes inside the other's excess, 1 − 2u. With both, the two-body motion is Einstein's at first post-Newtonian order for every eccentricity and mass ratio tried.
1 − 2u is the old map's forced source μ/(2ω)² = μ/ψ² (STA-069, "all of it in time"; STA-050: with the total count and momentum kept, a body writes its own rate over the ruler), and also the clock N; the two differ only at the next order. Run2126 killed 1 − 2u as the whole rule only because the source's acceleration was missing.
STA-069's debt ("they agree for a held pair only if the holder writes its stress") meets run2122: the stress that holds two bodies still carries exactly Newton's force. Lead, not checked.
## Limits
The −∂_t h_0i term is added at leading order as an explicit term, not by a geodesic in the full time-dependent metric; EIH stands in for GR at 1PN; the reading of the dynamics (each body rides the other's field) is put in.
