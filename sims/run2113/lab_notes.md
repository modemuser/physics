# Run 2113: Live PDG 2026 API & Error-Bound Audit

Date: 2026-12-07
Inputs: Live PDG 2026 API (`https://pdgapi.lbl.gov/`, edition `2026`, data release `2026-05-30`, cached in `sims/run2113/pdg2026/` including `pdg-2026.0.sqlite`, 15 summary JSONs, `S066MNS` listing, and RPP 2026 Ch. 1, 9, 10, 12 PDFs).

## Predictions (logged before running)
1. Under `E_infty` `rho` (`rho^3 - rho - 1 = 0`) and exact `kappa_0 = 3/5`, all 6 quark masses and same-scale ratios land near `0.1-2 sigma` once `alpha_s(M_Z) = 0.1180 +- 0.0009` uncertainty is propagated, with `m_b` and `m_b/m_c` tightest. -> **HELD on absolute quark masses (all 6 within `0.82 sigma` combined; `m_b = 4.1643` vs `4.186 +- 0.006` GeV is `-3.62s` raw -> `-0.71s` combined), and FAILED/EXCEEDED on FLAG ratios `m_b/m_c` (`-9.5s`) and `m_b/m_s` (`-10.8s`), partly because PDG 2026's own separate `m_b, m_c, m_s` run in 3L QCD give `4.503` and `53.22` rather than `4.58` and `53.88`.**
2. Charged lepton masses `(m_e, m_mu, m_tau)` show `-0.7%` overall offset (`-29s` to `-38s` combined, millions raw), `m_mu/m_e` and `m_tau/m_mu` lie within `0.05%`, `Q_L` within `0.003%`. -> **HELD.**
3. Neutrinos vs PDG 2026 `S067`: `sin^2(th23) = 0.533+-0.018` gives `+1.21 sigma` (slightly better than our `+1.6` guess), `r_21` is `-0.61 sigma`, `delta_CP` is `+1.82 sigma`, and `sum(m_nu) = 59.98 meV` sits below DESI DR2 (`< 64 meV`). -> **HELD.**

## Main Results (`sims/run2113/out.txt`, `results.json`)
- **Zero circularity (`10^16` GeV boundary):** Pass 1 (PDG 2026 fermion inputs) and Pass 2 (feeding our model's predicted `M_t` Yukawas back to `10^16` GeV) yield identical `(g_1, g_2, g_3) = (0.577173, 0.524935, 0.528321)`, shifting `m_t` by `0.0002` GeV and `m_b` by `0.0000` GeV.
- **37 distinct lab-scale PDG 2026 observables (`E_infty` `rho`, zero free parameters):**
  - Raw PDG 2026 error only (`z_exp`): **`19/37` <= `1 sigma`**, **`29/37` <= `2 sigma`**, **`30/37` <= `3 sigma`**.
  - Combined with PDG 2026 input propagation (`alpha_s, M_t, M_Z, sin^2 th_W, alpha_em, v_H`; `z_comb`): **`21/37` <= `1 sigma`**, **`30/37` <= `2 sigma`**, **`31/37` <= `3 sigma`**.
- **By sector (`z_comb`, `rho`):**
  - **CKM (14/14 within `2 sigma`):** `|V_ud| (-1.35s)`, `|V_us| (+1.38s)`, `|V_ub| (-0.93s)`, `|V_cd| (+1.39s)`, `|V_cs| (-1.44s)`, `|V_cb| (+0.35s)`, `|V_td| (+0.24s)`, `|V_ts| (+0.34s)`, `|V_tb| (-0.34s)`, `J (-0.46s)`, `delta_CKM = 65.35 deg (-0.54s)`, `sin 2beta = 0.697 (-1.15s)`, `rhobar = 0.1574 (-0.03s)`, `etabar = 0.3423 (-1.93s)`.
  - **Neutrinos (all 7 within `1.82 sigma`):** `s2_12 (-0.25s)`, `s2_23 (+1.21s)`, `s2_13 (+0.12s)`, `r_21 (-0.61s)`, `dm2_21 (-0.67s)`, `delta_CP (+1.82s)`, `N_nu = 3 (+0.50s vs 2.9963+-0.0074)`; `sum m_nu = 59.98 meV < 64 meV` (DESI DR2), `m_beta = 8.850 meV < 450 meV`, `|m_bb| = 0` (Dirac).
  - **Absolute quark masses (`kappa_0 = 3/5`, all within `0.82 sigma` combined):** `m_t = 172.574 GeV (-0.05s)`, `m_b = 4.1643 GeV (-3.62s raw, -0.71s comb)`, `m_c = 1.2703 GeV (-0.15s)`, `m_s = 93.38 MeV (+0.34s)`, `m_d = 4.777 MeV (+0.82s)`, `m_u = 2.139 MeV (-0.28s)`, `mbar = 3.458 MeV (-0.39s)`.
  - **Real tensions (`|z_comb| > 2.0`):** `m_e (-0.68%, -29.4s)`, `m_mu (-0.73%, -32.1s)`, `m_tau (-0.74%, -38.3s)`, `m_mu/m_e (-0.053%, -144.8s)` (ultra-precise QED observables hitting our `~0.1-0.7%` missing 2L QED/1L EW finite threshold matching ceiling; `m_tau/m_mu = -0.009%` is `-1.30s` comb), `m_b/m_c (-2.10%, -9.5s)`, `m_b/m_s (-2.37%, -10.8s)`, `m_s/mbar (-1.19%, -2.32s)`.
- **`10^16` GeV 17-observable `chi^2` with PDG 2026 inputs:** `10.150` (`rho`) / `10.593` (`lam38`) under `SIGMA17_PDG`; `44.217` under exact PDG26 errors + `0.05%` QED floor (`b/s` at `-5.37s`); `13.243` (`rho`) / `13.741` (`lam38`) when combined with PDG26 input uncertainties.
