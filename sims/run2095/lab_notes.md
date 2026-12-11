# Run 2095 Lab Notes — Physical Hierarchy M_ss >> Lam_4X, mu_P0 >> m_nu (c25 = 0.539057 locked)
- Baseline `run2092` (`G20i[Pcp,Pcp]^-1` without lifting `CR, P0`): `PMNS chi2 = 0.4507`, `pm = [0.30397, 0.55464, 0.02181, 0.02972]`.
- `Me = -B0 Mss^-1 B0^H` (`20x20`) has rank 20, `||Me||_2 = 12418.84`, `cond = 6.58e5`; `sv(Me[Pcp20]) = [0.376..16.06]` vs `sv(Me[Perp14]) = [4.36..12407.6]`.
- **20x20 post-seesaw** (`fac=10..1000`, `cond=3.38e5..3.31e7 < 1e8`): BOTH `Dirac L0<->LB0` and `Diag Maj P0` lift 14 states (`12 CR + 2 P0`), leaving **6** light singular values (`N_nu=6`, `m4/m3=2.19`, `m7/m6=3231..3.47e5`, 50% `L0_Pcp` + 50% `LB0_Pcp`).
- On `L0-10x10` (no `Pcp` truncation): `N_nu=3`, `m4/m3=274.4..27430`, `w3(Pcp)=1.00000`, **FAILED PMNS**: `chi2_PMNS = 7055.97` (`Dirac`) / `7055.79` (`Diag Maj`), `pm = [0.1425, 0.5776, 0.1278, 0.1223]`.
- **40x40 simultaneous** (`Ass=30, 100`, `cond=4.18e6..5.00e7 < 1e8`): `Ass=100, rel=0.01` gives `a_L0LB0_only` `N_nu(full)=6`, `N_nu(L0)=3`, `m4/m3=403.8`, `chi2_PMNS=7066.01`; `b_full40` gives `6615.80` (`rel=0.001`: `7151.34` / `7116.41`). (`Ass=1000` has `cond=4.86e9 > 1e8`).
- **Failed predictions**: (1) `N_nu=3` in full `20x20` failed (`N_nu=6` because `\bar{L}^0_{Pcp}` is unlifted); (2) Honest `M_ss >> Lam_4X, mu_P0 >> m_nu` **kills** `run2092`'s `chi2_PMNS = 0.45 -> 7056` because `neu_lib`'s `0.45` relies on un-lifted `Me[Pcp, Perp] Me[Perp, Perp]^-1 Me[Perp, Pcp]` cross-terms!
- **Runtime**: 0.15s (`float64`, `schur_from_svd` avoids `cond^2` squaring).
