# Run 2069 Lab Notes: Two-Scale Ordering M_ss >> Lam_4X >> M_Z (N_nu = 3)
- Verdict: FAILED. Two-scale M_low = eps*M_eff + Lam_4X*M_4X_20 (Lam_4X/eps = 1e6, 1e12) breaks 5p_A PMNS (chi2_PMNS = 1554.2 at 1e6, 1405.3 at 1e12) and leaves 8 light singular values (not 3), because Pcp+P0 has 4+4=8 states with zero M_4X_20 support.
- M_4X_20 support verified: Fro norm 280.638, rank 12 (svs 52.8336, 54.9529, 117.8057 x4), strictly 0 on Pcp+P0, L0-L0, and LB0-LB0.
- M_eff Fro norms: Me[Pcp,Pcp]=9.865, Me[Pcp,LB0_Pcp]=10.406, Me[Pcp,P0]=63.728, Me[Pcp,CR]=177.552.
- G20i[Pcp,Pcp]^-1 (Lam=0): s2_12=0.304305, s2_23=0.554294, s2_13=0.021880, r21=0.029877, chi2_PMNS=0.488, chi2_5pA=2.714 (max|pull|=1.04).
- Direct M_eff[Pcp,Pcp]: s2_12=0.160036, s2_23=0.965251, s2_13=0.001135, r21=0.024319, chi2_PMNS=13449.51, chi2_5pA=13451.89 (max|pull|=112.78); |Unu_G^H Unu_M| diag=[0.797, 0.687, 0.846].
- M_low (Lam_4X/eps=1e6): sv[:8]=[0.0200, 0.3775, 0.8367, 1.0175, 11.726, 33.963, 235.56, 774.26], sv[8:]=[5.283e7..1.178e8]; exact match to Meff[Pcp+P0,Pcp+P0] (chi2_PMNS=1554.34); 1e12 hits float64 cond~4e15 noise on smallest sv (0.0278).
- Failed prediction: H_nu = H_38 + c25*H_25 + c18*H_18 scan on [-2,2]^2 fails chi2_PMNS<10 and chi2_5pA<20 on both Meff[Pcp,Pcp] (grid best 216.20/218.39; 6p opt 192.30/194.56) and Meff[Pcp+P0,Pcp+P0] (grid best 322.21/324.38; 6p opt 110.95/113.29).
- Physics reason: G20i[Pcp,Pcp]^-1 relies on Pcp<->CR (Fro 177.55) and Pcp<->P0 (63.73) Schur couplings; Lam_4X*M_4X_20 suppresses CR exchange by eps/Lam_4X.
- Next: If N_nu=3 requires lifting CR while keeping Me[Pcp,CR] Schur physics, CR must decouple via M_ss (or a rank-5/P0 mechanism), not Lam_4X >> eps in M_low.
