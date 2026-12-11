# Run 2102 Lab Notes — Track 3A (Stage-4 N_nu=3, Anti-Hermitian Theorem, Mode-8 Tadpole)
- Pre-run predictions: P1 (Lag A -> M_AA), P2 (Lag B exact), P5 (M_ss^dag=-M_ss => Me^dag=-Me) PASSED; P3 (Lag C N_nu=3), P4 (Lag D (B0 R, Mss) N_nu=3), P6 (Mode-8 tadpole dominance) FAILED/REFINED.
- Baseline: B=10.024081, c25=0.539062, M1=1175.2241, 0p chi2=7.3759, PMNS=0.4508, M_AA PMNS=13328.0.
- Lag A (37x37): LamD=1e4,1e6 gives N_nu=3 (m4/m3=568.3, 1.014e5; cond=6.79e5, 3.80e7) but converges to M_AA (PMNS=13318.2, 13328.0), NOT G_nu (0.4508).
- Lag B (K_L=diag(I_3, k^-2 I_17)): k=1e2,1e4,1e6,1e11 gives N_nu=3 (m4/m3=3.301*k = 33.04..3.301e10), PMNS=0.4508 exact invariant; bare G10 gives chi2_0p=7.3759 simultaneously.
- Lag C (40x40 at k=1e4,1e8): C1 sym gives 34 heavy + 6 light (N_nu=5, m4/m3=3.78, blk->M_nu PMNS=1460.77); C2 asym gives 17 heavy + 23 light (N_nu=8, m4/m3=1.40, blk->G_nu PMNS=0.4508). FAILED P3 N_nu=3.
- Lag D (S_20 scaling): (B0 R, R Mss R) cancels identically (PMNS=0.4508, N_nu=6); (B0, R Mss R) sends 17 light to 0; (B0 R, Mss) fails N_nu=3 (m4/m3=1.07 const / 3.07 ramp).
- Test 2 Theorem: H_nu^dag=H_nu (||M-M^H||/||M||=1.07e-14) + eps antisym + sgm sym => M_ss^dag=-M_ss (4.00e-15) => M_eff^dag=-M_eff (1.16e-14) for ANY B_0. (||B0[L0,:]-conj(B0[LB0,:])||/||B0||=1.00).
- Test 3 (FAILED P6): 1st-order tadpole dv_f[k] is 99.95%-99.98% dominated by k=1 in ALL sectors (u,d,ell; raw & Stage-3); |dv_d[8]|=2.32e-6 (raw) / 4.08e-7 (Stage-3) vs |-1/M1|=8.51e-4.
- c25 sweep [0.40..0.70]: lam_0(G10) falls (1.256e-3 -> 3.13e-4) while 1/M1 rises (3.86e-4 -> 1.700e-3), crossing between c25=0.500 (+1.28e-4) and 0.550 (-2.39e-4), near 0.517.
