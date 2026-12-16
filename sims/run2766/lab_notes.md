# Run 2766: Why the modem reads at u = -1/4 and where 1/alpha(0) = 137.058 vs 137.036 sits

Question A: Can `reading_share = "unified weak angle"` (`omega = 3/8`, `u = -1/4`) in `config.py` become forced by E8, E9, the tick, or the modem's geometry, or does it remain an identification (`ansatz`)?
Question B: Where does the `+0.0218` (`1.6e-4`) tension between `1/alpha(0) = 137.058` and CODATA's `137.036` come from (anchor at `M_Z`, screening/hadronic/order breakdown, reading scale, or `S = 2/3`)?

## Searched first

- `scripts/registry.py find reading share omega 128` -> `CRY-NEW-549` (run 2753: `u = -1/4 = 2 omega - 1` with `omega = 3/8` three ways on E8's roots; `reading_share` put in `config.py`; open: why bit share `omega` equals weak angle `3/8`, lead `W_3 = sin theta_W A + cos theta_W Z` with shares `3/8, 5/8`); `CRY-NEW-524`, `CRY-1312`.
- `scripts/registry.py find alpha screening hadronic codata` -> `CRY-NEW-554` (run 2763: `S = 2/3` excluded on the electron's line at two loops by sign `+pi/3` vs `-0.328`, so `S = 2/3` is what the proton/gravity reads), `CRY-NEW-552` (run 2761: `H0` from proton's `alpha_G`), `CRY-NEW-358` (run 2538: `1/128` at `M_Z` with W antiscreening gives `137.058`, scale `84.8 GeV` gives `137.036`, slope `17/(18 pi)`), `CRY-NEW-158` (run 2373: `alpha_em = alpha omega / 30 = (1 - u^2)/120`), `CRY-NEW-345` / `CRY-346` (`alpha_G = 2^-127` vs CODATA's `2^-126.993`, `0.49%` owed).
- `scripts/seen.py reading_share 137.058` -> `CRY-NEW-549`.
- Read whole: `sims/run2760/lab_notes.md`, `sims/run2763/lab_notes.md`, `sims/run2753/lab_notes.md`, `sims/run2538/lab_notes.md`; `src/python/physics/modem/projection/reading_point.py`, `__init__.py`, `lens.py`, `screen_turns.py`; `src/python/physics/modem/translation/screening.py`, `unification.py`, `condensate.py`, `families_from_the_side.py`; `src/python/physics/modem/modulation/tick_laws.py`, `__init__.py`; `src/python/physics/modem/demodulation/two_pairs.py`, `root_reading.py`; `src/python/physics/math/alphabet.py`, `counts.py`, `kind/__init__.py`, `kind/invariants.py`, `e8/icosian.py`; `src/python/physics/observer/light/__init__.py`, `dictionary.py`, `data/pdg.py`, `data/codata.py`, `sides.py`, `config.py`; `src/python/physics/tests/modem/projection/test_reading_point.py`, `test_screening_targets.py`, `test_condensate.py`, `test_unification.py`, `test_alpha_from_the_hinge.py`, `test_numbers.py`, `targets.py`.

## Tested

- `src/python/physics/tests/modem/projection/test_reading_point.py`: candidate structural tests for Part A (`W_3` share on `(A, Z)` and 240 roots, E8/family/tick counts at `omega = 3/8`, power-of-two uniqueness for `1/alpha_em`, and whether `reading_share` can be forced).
- `src/python/physics/tests/modem/projection/test_screening_targets.py`: Part B target/guard and tension-budget decomposition tests (`1/alpha-hat^(5)(M_Z)` anchor offset, one-place hadronic vs PDG `delta_alpha_had5_mz` MS-bar conversion, 1-loop vs higher-order/QCD remainder, `mu_0` between `M_W` and `M_Z`, and `S = 2/3` exclusion from the EM tension).

## Predictions (before computing)

Part A (why `u = -1/4`, `omega = 3/8`):
1. `W_3` share: `|h_T3|^2 = 1/2`, `|h_Y|^2 = 5/6`, `<h_T3, h_Y> = 0`, so `|h_Q|^2 = 4/3`, `|h_Z|^2 = 5/16`, and `W_3_hat = sqrt(3/8) A_hat + sqrt(5/8) Z_hat` has exact squared shares `(3/8, 5/8)` on `(A, Z)`. On the 240 roots, `Tr T3^2 / Tr Q^2 = 30/80 = 3/8` and `Tr Z^2 / Tr Q^2 = (75/4)/80 = 15/64`. Equating the modem's bit share `omega` to `W_3`'s photon share `3/8` remains an identification (`ansatz`): `W_3` is a gauge Cartan direction (`ker(w-1) + ker(w+1)`), while `omega` is a tick-share coordinate on `[-1, 1]`, and at `omega = 3/8` the modem's `sin^2 theta_W` is `alpha * omega = 15/64`, not `3/8`.
2. E8 / family / tick counts:
   - `1 - u^2 = 15/16`: 15 left-handed SM Weyl roots per family out of `SO(10)`'s 16 (`15 + nu_R`), giving `1/alpha_em = 120 / (15/16) = 128 = 2^7`. Also `10/16 = 5/8 = alpha` and `(5+1)/16 = 3/8 = omega`.
   - `240 * 3/8 = 90` vs `150`; `120 * 3/8 = 45` vs `75`; `30 * 3/8 = 45/4` (not whole, so NO single root in E8 has tick share `omega = Q/30 = 3/8`).
   - No E8, E9, tick, or clock-fusion equation forces `omega = 3/8` without choosing `3/8` (or `128 = 2^7`).
3. Power-of-two uniqueness: `120 / (1 - u^2) = 2^k` with rational `u` in `(-1, 1)` reduces to `x^2 - y^2 = 15`, which has ONLY two solutions: `u = +-1/4` (`k = 7`, `1/alpha_em = 128`, `alpha_G = 2^-127`) and `u = +-7/8` (`k = 9`, `1/alpha_em = 512`, `alpha_G = 2^-129`). Thus `-1/4` is the unique rational point with `|u| <= 1/2` giving a power of two.
4. Verdict: `reading_share` cannot become forced now; it remains an `ansatz` in `config.py`.

Part B (`1/alpha(0) = 137.058` vs CODATA `137.036`, `+0.0218`):
1. Anchor at `M_Z`: `1/alpha_em(-1/4) = 128.000` vs PDG 2024 `1/alpha-hat^(5)(M_Z) = 127.930(8)` gives `+0.070` (`+8.75 sigma` of `0.008`); vs PDG 2022 `127.951(9)` gives `+0.049`.
2. Screening breakdown (`M_Z -> 0`): PDG total shift is `137.0360 - 127.9300 = +9.1060`, while the package's one-loop modem screening shift is `137.0578 - 128.0000 = +9.0578`, a screening difference of `-0.0482`.
   - Leptons `(e, mu, tau)` at one loop (`~4.836` in `1/alpha`) vs on-shell + 2-loop QED + MS-bar `5/3` (`~4.847`): higher-loop QED accounts for `~ -0.011`.
   - Five light quarks `(u, d, s, c, b)` at one place `(m_p + m_n)/6` with weight `11/3` (`~4.415`) vs PDG `delta_alpha_had5_mz = 0.02783` converted to MS-bar (`137.036 * 0.02783 + 55/(27 pi) ~ 4.462`, plus QCD/scheme terms): hadronic/one-place difference is `~ -0.047` (or `~ -0.04` to `-0.05`).
   - Thus `+0.070` (anchor) `- 0.048` (one-place hadronic + one-loop screening) `= +0.022`!
3. Scale sensitivity & `S = 2/3`: `slope = 17/(18 pi) = 0.3006`, so `mu_0 ~ 84.8 GeV` (`M_W < mu_0 < M_Z`) closes `+0.022`; `S = 2/3` (`0.667`) is 30x larger than `+0.022` and excluded on the electron by sign (`+pi/3` vs `-0.328`), so neither explains the tension.
4. Target status: `test_the_screened_alpha_at_zero_is_codatas_within_the_measured_runnings_error` stays `@expected_failure` with its reason sharpened to state the `+0.070 - 0.048 = +0.022` decomposition.

## Results

### RED then GREEN
- RED (`test_reading_point`): 3 FAIL (`AttributeError: w3_photon_z_shares`, `AttributeError: reading_point_counts`, `AttributeError: rational_power_of_two_points`) and 1 new `xfail` (`test_the_reading_share_is_forced_without_an_ansatz`) alongside 8 ok, 4 existing xfail.
- RED (`test_screening_targets`): 1 FAIL (`AttributeError: module 'physics.modem.translation.screening' has no attribute 'screening_tension_breakdown'`), 1 ok, 1 xfail.
- GREEN (`test_reading_point`): 11 ok, 5 xfail, 0 FAIL (`w3_photon_z_shares`, `root_charge_trace_shares`, `reading_point_counts`, `rational_power_of_two_points` added to `modem/projection/reading_point.py`).
- GREEN (`test_screening_targets`): 2 ok, 1 xfail (`test_the_screened_alpha_at_zero_is_codatas_within_the_measured_runnings_error` kept `@expected_failure` with sharpened reason; `screening_tension_breakdown` added to `modem/translation/screening.py`).

### Part A: Why `u = -1/4` (`omega = 3/8`) — all predictions HELD
1. `W_3` photon-Z share (`w3_photon_z_shares()`, `root_charge_trace_shares()`):
   - Cartan form: `<h_T3, h_Y> = 0`, `<h_Q, h_Z> = 0`, `|h_T3|^2 = 1/2`, `|h_Y|^2 = 5/6`, `|h_Q|^2 = 4/3`, `|h_Z|^2 = 5/16`.
   - Squared projection shares of `W_3` on `(A, Z)`: `(3/8, 5/8)`.
   - Trace ratios on all 240 roots: `Tr T3^2 / Tr Q^2 = 3/8`, `Tr Y^2 / Tr Q^2 = 5/8`, `Tr Z^2 / Tr Q^2 = 15/64`.
   - Honest check: equating `omega` (tick bit share) to `W_3`'s photon share `3/8` remains an identification (`ansatz`), not a forced derivation (`W_3` sits in the gauge Cartan while `omega` sits on `[-1, 1]`, and at `omega = 3/8` the modem's weak mixing is `alpha * omega = 15/64`, not `3/8`).
2. E8 / family / tick counts (`reading_point_counts()`):
   - `1 - u^2 = 15/16` (`15` SM Weyl roots in `unification.family(1)` out of `SO(10)`'s `16`); `1/alpha_em = 128 = 2^7`; `alpha_W * alpha * omega = 1/128`.
   - `120 * (5/8, 3/8) = (75, 45)`; `240 * (5/8, 3/8) = (150, 90)`.
   - `30 * 3/8 = 45/4` (not an integer): `0` roots in E8 have tick share `omega = 3/8`, `0` roots have side share `sigma_e = 3/8`, and `0` roots have side share `sigma_o = 5/8`.
3. Power-of-two uniqueness (`rational_power_of_two_points()`):
   - Factoring `YEAR = 120 = 2^3 * 15` gives `(2^j)^2 - y^2 = 15`, whose only solutions over ALL rational `u` in `(-1, 0]` are `u = -1/4` (`k = 7`, `1/alpha_em = 128`, `alpha_G = 2^-127`) and `u = -7/8` (`k = 9`, `1/alpha_em = 512`, `alpha_G = 2^-129`).
4. Verdict: `reading_share` cannot become forced now; it remains an `ansatz` in `config.py`.

### Part B: `1/alpha(0) = 137.058` vs CODATA `137.036` — all predictions HELD
- `inv_pkg_mz = 128.000000`, `inv_pkg_0 = 137.057788`, `inv0_codata = 137.035999`, total tension `+0.021789` (`1.59e-4` relative).
- Anchor at `M_Z`: vs PDG 2024 `1/alpha-hat^(5)(M_Z) = 127.930(8)` -> `anchor_offset = +0.070000` (`+8.75 sigma`); vs PDG 2022 `127.951(9)` -> `+0.049000`.
- Screening breakdown (`M_Z -> 0`): `pkg_total_shift = 9.057788` vs `pdg_total_shift = 9.105999` -> `screening_offset = -0.048211`, partitioned exactly as:
  - `had5_diff = -0.046797`: one-place quarks `(m_p + m_n)/6` (`4.415324`) vs PDG `delta_alpha_had5_mz = 0.02783` converted to 1-loop MS-bar (`3.813712 + 0.648409 = 4.462121`).
  - `lep_order_diff = -0.010769`: 1-loop on-shell leptons (`4.305548`) vs PDG-implied leptons (`4.316317`, higher-order QED).
  - `scheme_conversion_diff = +0.009355`: 1-loop conversion (`0.985326`, including W running `-0.140792` and W matching `-0.053052`) vs PDG `delta_alpha_msbar_minus_onshell = 0.007122` (`0.975970` in `1/alpha`); `O(alpha_s/pi)` on the hadronic `5/3` conversion is `+0.024355`.
  - `top_active = 0.0` (`m_t > M_Z`).
  - Exact identity: `+0.070000 + (-0.046797 - 0.010769 + 0.009355) = +0.070000 - 0.048211 = +0.021789`.
- Scale & `S = 2/3`: `mu_0 = 84.8125 GeV` (`M_W = 80.3625 < mu_0 < M_Z = 91.1879`) with slope `17/(18 pi) = 0.300626`; `S = 2/3` is `30.6x` larger than `0.021789` and excluded on the electron by sign (`run 2763`).

## Slips and limits

- Initial edit of `test_screening_targets.py` omitted `import math` and `from physics import config`; added before running the RED check.
- `test_reading_point.py` added `roots_with_side_omega == 0 and roots_with_side_alpha == 0` after verifying the exact count across all 240 roots.
- No new `Setting` added (`config.py` untouched); candidate explanations are tested in `reading_point.py` / `screening.py` with `reading_share` kept as an `ansatz` and `test_the_screened_alpha_at_zero_is_codatas_within_the_measured_runnings_error` kept `@expected_failure`.
- The PDG decomposition uses `delta_alpha_had5_mz` and `delta_alpha_msbar_minus_onshell` passed from tests into `modem.translation.screening.screening_tension_breakdown`; splitting `scheme_conversion_diff` into exact 2-loop QED vs perturbative QCD + `m_Z^2/m_t^2` decoupling is not modelled separately in `screening.py`.

