# Run 2092 Lab Notes: Round-Number Hypothesis (B0=10, Phi0=pi/2) + Single Observer Shift
- Winner (1p, dof=16): `Std/lam38/Gauge-1.389` Lorentz tilt `chi2=7.3704` (`chi2/16=0.4607`), `max17=1.0178x`, worst `Vus(+1.65s)`, `delta=+0.069471 rad (+3.9804 deg)`, `v_obs=+0.069415`, `B=10.02418`, `c25=0.539057`, `Mt_pole=173.448 GeV`, `v_H=248.11 GeV`, `QL_pole=0.666644`.
- Runner-up (1p, dof=16): `E18/lam38/Gauge-1.389` Lorentz `chi2=11.5520` (`chi2/16=0.7220`), `max17=1.0197x`, worst `mu/e(+2.44s)`, `delta=+0.066212 rad (+3.7937 deg)`, `B=10.02196`, `Mt=173.405`, `vH=248.02`, `QL=0.666644`.
- Tilt laws (1a Lorentz `7.3704`, 1b Hyperb `7.4031`, 1c B-13 `7.3716`) are indistinguishable at `O(delta^4)`; `lam38` beats `lam25` (`7.37` vs `64.30`) and `Gauge-1.389` beats `E8-4:3` (`7.37` vs `18.24`).
- Test 2 (`mu_obs` in `log10(mu) in [15.5, 16.5]`): `1p` (`delta=0`) FAILS (`chi2=912.02..1184.50`, pegged at `15.5`); `2p (delta, mu_obs)` keeps `log10(mu)=15.9758` (`chi2=7.3470` for `Std/lam38/Gauge`), confirming `10^16 GeV` is optimal to `~0.024 dex`.
- Test 3 (`u_obs` modem boost in Part 3a at `B=10, Phi=pi/2`): uniform chiral cancels identically (`|diff|=1.81e-6` from `eigh` floor); asymmetric/one-sided shifts FAIL (`chi2=957.24..957.32` vs `957.34` at `0p`).
- Test 4 (50-trial `+-15%` scrambled-universe null control, `seed=42`, `max_nfev=30`, `dof=16`): `0/50` hits on both `chi2` and `max17` for both top winners (`Std/lam38/Gauge` null `min=889.16, med=48661.50`; `E18/lam38/Gauge` null `min=931.56, med=45847.99`).
- Failed predictions: predicted `chi2 ~ 1.5-3.5` (actual `7.3704` because `B_0=10` couples `B` and `Phi`) and `Mt_pole ~ 172.5-173.0, vH ~ 246` (actual `173.448, 248.11`).
- Files: `sims/run2092/run.py` (148 lines, 6.89s), `sims/run2092/out.txt`.
