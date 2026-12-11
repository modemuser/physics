# Run 2083 Lab Notes (runtime 14.76s, 139 lines, all cond <= 58 < 1e8)
- Anchor: `5p_A` `chi2=2.714, max17=1.0124x` (`cond=16.1`); zero-phase `(a_f=0)` baseline `chi2=126617.6, max17=8.73x`.
- Vanishing check: NO `B2_{MN}` vanishes (`van=NONE`); `B_{12}` vanishes on `L` (`|L|=3.33e-14`) vs `|U|=0.506, |D|=17.142`.
- Test 1a (single `B2_{MN}`, `a_f=0`): ALL 10 fail in `3H` & `full` (`chi2 >= 98823.7`, `max17 >= 7.69x`).
- Test 1b (3-pair `{13*18,13*25,18*25}`): fails (`3H` `chi2=28922.82`, `full` `chi2=15608.92` at `xi` free).
- Test 1b (10-pair): `3H` `chi2=2148.89` (`xi=1`, `dof=7`) / `343.06` (`xi=10.80`, `dof=6`, `1.43x`); `full` `chi2=378.50` (`1.36x`, `dof=7/6`).
- Prediction check (T1): Predicted 10-pair would hit `chi2<=10` if phases span `5p_A`; FAILED — stalls at `chi2>=343` (`ind_a/pi=(-0.366,+0.317,-0.159)`).
- Test 2 (`s_{dc}=1`, baseline `chi2=364934.4`): `D5-only` `chi2=3795.57` (`dof=11`) / `2512.83` (`dof=8`, `b/s +33.0s`); `Shared` `chi2=74926.63` / `14076.91`.
- Test 3 (single shared 15-term `H_poly`, `s_{dc}=1, a_f=0, xi_u=1`): `M1,M2` fixed `chi2=8155.76` (`dof_nom=2, dof_eff=3`, `5.23x`); free `chi2=7203.60` (`dof_nom=0, dof_eff=1`, `5.23x`).
- Verdict: FAIL across all 3 tests — neither `B2_{MN}` 2-hop Schur, quark-only `E_{12}/E_{13}`, nor 15-term shared `H_poly` replaces `5p_A`'s `a_f`, `s_{d^c}`, and sector split.
