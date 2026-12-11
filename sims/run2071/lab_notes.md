# Run 2071 Lab Notes: True P_0={4,X} Higgs VEV + Honest N_nu=3 (6x6 P_cp PMNS)
- Verdict: FAILED (all candidates fail `chi2 < 30`; best is `12,417.05` and it abandons `P_0` to `wP0=0.0003`).
- Critical finding on `run2066`: honest `6x6` `P_{cp}` (`H_nu=(H_38+0.371H_25-0.381H_18)^*`) gives `pmns=[0.00242, 0.51714, 0.02194, 0.08355]`, `chi2_pmns=16527.14` (not `11.46`); `run2066`'s `11.46` came from zero-padded `8x8` `Me8` where `sv8[6]=2.68e-18` injected `1/sv8[6]^2 ~ 1.39e35 * (3.15e-16)^2` SVD noise into `G8i[:3,:3]`.
- Test 1 (Pure `e_{P0}`): `sv(U5)=[15.8362, 1.2915, 0, 0, 0]`, `|U32|=|U33|=|D37|=|L37|=0`, `U_c=0` identically (`chi2=42500.0`).
- Test 2 (`G10_5pA` `U10[:,k]`): only `k=0` (`wP0=0.0003, wCR=0.0241`) fits charged (`chi2_chg=13.39`, `16540.53` total); `k=6` (`wP0=0.4150`) fails at `chi2_5pA=1.506e6` (`6p_fit=164,922.80`, `chg=152,402.23`), best `k>=1` is `k=1` (`52,311.32`).
- Test 2 (`G10_Hnu` `U10[:,k]`): `k=0` (`wP0=0.0003`) gives `6p_fit=12,740.67` (`chg=442.54, pm=12,298.13`); `k=7` (`wP0=0.5348`) fails at `1,009,248.44` (`chg=996,100.86`).
- Test 3 (`P_0` resolvent `e_{P0}+eps*v_pert`): `Meff@eP0` fails (`opt7=1.696e6` for `5pA_H`, `443,696.96` for `Hnu`).
- `G10^-1@eP0` only reaches `opt7=16,332.88` (`5pA_H`, `eps=26.17`, `wP0=0.0006`) and `12,417.05` (`Hnu`, `eps=0.5876`, `wP0=0.0003`) by flowing onto `k=0`.
- Failed predictions: neither honest `6x6` `P_{cp}` PMNS nor any `P_0`-anchored `v_H` (`e_{P0}`, `k=6/7`, or `Meff@eP0`) survives `chi2 < 30` (both `chi2_chg > 1.5e5` for `P_0`-heavy `v_H` and `chi2_pmns > 1.2e4` fail).
- Next: `6x6` `P_{cp}` decoupling (`Lam_4X >> M_ss`) + `P_0`-anchored `v_H` are mutually incompatible in the current `E_8` Yukawa/seesaw map; investigate why `U32,U33,D37,L37` require `k=0` (`P_{cp}`-dominated) and why `run2066`'s `11.46` depended on `P_0` zero-mode SVD mixing.
