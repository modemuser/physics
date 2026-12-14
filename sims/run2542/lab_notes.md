# Run 2542: Layer holes across the six layers (holon, holons, waves, projection, screen, lens)

## Search log

Searched before starting:
- Checked existing tests in `physics/tests/modem/test_seesaw.py`, `physics/tests/modem/test_modem.py`, `physics/tests/modem/test_views.py`, `physics/tests/modem/test_momentum_lens.py`, `physics/tests/thermo/test_temperature.py`, `physics/tests/thermo/test_entropy.py`, `physics/tests/spacetime/test_gravity.py`, `physics/tests/spacetime/test_cosmos.py`, `physics/tests/test_alphabet.py`, `physics/tests/test_labels.py`.
- Checked `physics/alphabet.py`, `physics/modem/tick_laws.py`, `physics/modem/projection.py`, `physics/modem/lens.py`, `physics/modem/screening.py`, `physics/modem/modulation.py`, `physics/modem/places.py`, `physics/observer.py`, `physics/codata.py`, `physics/spacetime/measured.py`.

What is new:
- Filling every remaining layer cell (`holon`, `holons`, `waves`, `projection`, `screen`, `lens`) in the alphabet, shares, tick-laws, rates, and couplings groups with exact tests in `physics/tests/test_layers_sheet.py` and helper functions in `physics/storeys.py`, including CODATA 2022 / Planck 2018 comparisons wherever a measured value is referenced.

## Predictions (written before running)

1. **Alphabet across the six layers:**
   - `\aleph` (`\alpha,\omega,\chi`):
     - `holon`: `\alpha = E_o/B, \omega = E_e/B`, 7 classes `(E_e, E_o)`.
     - `holons`: pair sides add (`E_e = E_e^a + E_e^b`, `E_o = E_o^a + E_o^b`), mediant shares `(E_o^a+E_o^b)/(B_a+B_b)` and `(E_e^a+E_e^b)/(B_a+B_b)` preserved by recoil.
     - `waves`: `\alpha = (1 - f s_2 / (15 E))/2`, `\omega = (1 + f s_2 / (15 E))/2`.
     - `projection`: `\alpha = (1 - \tanh\varphi)/2`, `\omega = (1 + \tanh\varphi)/2`, `\alpha + \omega = 1`.
     - `screen`: `\aleph = 1` tick steps one link `n_{\ell(t)}`; `'t mod 4'` gives `\alpha = (c_0+c_2)/\sum c_j`, `\omega = (c_1+c_3)/\sum c_j`; default order over `\beth` gives `\alpha = \omega = 1/2`.
     - `lens`: `\alpha = 1/(1 + e^{2y})`, `\omega = 1/(1 + e^{-2y})`, `\chi` lifted at depth `y`.
   - `\gimel` (`\mu,\xi`):
     - `holons`: `(\mu,\xi)` adds over roots; colourless nucleon/hadron has `(\mu,\xi) = (0,0)` (`b_3 = 0`).
     - `waves`: `b_3 = |P_3 a|^2 = 2(\mu^2 - \mu\xi + \xi^2)` on all 240 roots (`0`, `2/3`, `2`).
     - `projection`: `\mu,\xi` carried in `V_3` orthogonal to `b, u_2`; no `u` dependence (colourless).
     - `screen`: clock of 3 cancels over the year `\beth` (`\sum_{\text{year}} P_3 a = 0` on every link).
     - `lens`: colour weight `w_3(y) = \operatorname{sech}^6 y = (1 - u^2)^3`.
   - `\daleth` (`\rho`):
     - `holons`: pair clock period `lcm(n_a, n_b) | \daleth`.
     - `waves`: `\daleth = lcm(2, 3, 5) = 30`, steady + clocks 2, 3, 5.
     - `screen`: `\beth / \daleth = 4` days; each link sees every one of the `\daleth` ticks once in `\beth`.
     - `lens`: `D_{\text{obs}}(y) = \sum_{d|\daleth} w_d(y) D_d`.
   - `\beth` (`\delta`):
     - `holons`: two holons over a year move `(f_a + f_b)(1,1,1,1)` along time.
     - `waves`: clocks 2, 3, 5 cancel over `\beth` (`120` ticks), leaving steady `f` only.
     - `screen`: `\beth = lcm(\daleth, 8) = 4\daleth = 120`.
     - `lens`: `2^{-\beth}` gravity halving per tick of `\beth` (`\alpha_G`).
2. **Shares across the six layers:**
   - Screen `'t mod 4'` over 60 ticks gives `c_0 + c_2 = 2 E_o`, `c_1 + c_3 = 2 E_e` (and default order over `\beth` gives `c_j = f`, `c_0+c_2 = c_1+c_3 = 2f`), so:
     - `u = ((c_1+c_3) - (c_0+c_2)) / \sum c` (`0` over `\beth`),
     - `N = (c_0+c_2)/(c_1+c_3)` (`1` over `\beth`),
     - `4\alpha\omega = 4(c_0+c_2)(c_1+c_3)/(\sum c)^2` (`1` over `\beth`),
     - `1/T = \ln((c_0+c_2)/(c_1+c_3))` (`0` over `\beth`),
     - `\psi = 2(c_1+c_3)/\sum c` (`1` over `\beth`).
   - `waves`: `u = f s_2 / (15 E)`, `N = (15 E - f s_2)/(15 E + f s_2)`, `4\alpha\omega = 1 - (f s_2/(15 E))^2`, `\psi = 1 + f s_2/(15 E)`, `B = b_1 + 15 b_2 + 10 b_3 + 6 b_5`.
   - `holons`: `u = (E_e^a - E_o^a + E_e^b - E_o^b)/B`, `N = (E_o^a + E_o^b)/(E_e^a + E_e^b)`, `4\alpha\omega = m^2 / B^2`, `\psi = 2(E_e^a + E_e^b)/B`, `B = B_a + B_b`.
   - `holon`: `\psi = 2 E_e / B` takes `{2/3, 4/5, 18/19, 1, 20/19, 6/5, 4/3}`.
   - `lens`: `4\alpha\omega = \operatorname{sech}^2 y = w_2(y)`, `1/T = -2y`, `\psi = e^y \operatorname{sech} y = 1 + \tanh y`, `\chi` boosted `(E', p')` with `B' = E' = m\cosh(\varphi+y)`.
3. **Tick laws, rates, and couplings across the six layers (with CODATA 2022 / Planck 2018):**
   - `E_k = m c^2 \daleth / k`: on `holon` (`E_\daleth = E_e + E_o`), `holons` (`E = E_a + E_b`), `waves` (`E = b_1 + 15 b_2 + 10 b_3 + 6 b_5`), `screen` (`E_\beth = m c^2 / 4 = \frac14 \sum c_j`), `lens` (`E_k(y) = m c^2 \cosh y \, \daleth / k`).
   - `\kappa = m c^2 / \daleth`: `holon` (`E/\daleth` in `{1/5, 2/5, 7/15, 1/2, 19/30, 2/3, 1}`), `holons` (`(E_a + E_b)/\daleth`), `waves` (`(b_1 + 15 b_2 + 10 b_3 + 6 b_5)/\daleth`), `projection` (`B/\daleth`), `lens` (`m c^2 \cosh y / \daleth`).
   - `\alpha_{em}` and `\alpha`: at `u = 0` (`1/120`), at hinge `u = -1/4` (`1/128`, vs CODATA `alpha(0) = 1/137.035999...`, miss ~7.0% at hinge and ~14.2% at `u = 0`), on `waves` (`(1 - (f s_2/(15E))^2)/\beth`), `lens` (`\operatorname{sech}^2 y / \beth` bare, screened to `\alpha(0)`).
   - `\sin^2\theta_W`: `holons` (`Tr T3^2/Tr Q^2 = 3/8` across full family), `waves` (`(1 - (f s_2/(15E))^2)/4`), `screen` (`15/64 = 0.234375` at hinge vs CODATA `weak mixing angle = 0.22305 +- 0.00023`, miss ~5.08% or ~49 sigma; and `3/8 = 0.375` at `u=0`), `lens` (`\frac14 \operatorname{sech}^2 y`).
   - `\alpha_W = 1/\daleth`, `\alpha_s = 1/\gimel`: `\alpha_W = \alpha_{em}/\sin^2\theta_W = 1/\daleth` invariant across `u` and `y`; `1/\alpha_s` runs linearly in Mercator `y` at the `lens`.
   - `\alpha_G = \alpha_{em} 2^{-\beth}` and `$G$`: `2^{-127}` at hinge vs CODATA `G m_p^2 / (\hbar c)` (miss ~0.49%, ratio ~1.0049), `2^{-120}/120` at `u = 0`, `\operatorname{sech}^2 y / (\beth 2^\beth)` at `lens`.
   - `N\alpha_G^2 = 16\beth`: `1920 = 8 \times 240 = 16 \times 120 = |W(D_5)|` vs Planck 2018 `H_0 = 67.66 +- 0.42` (`1919.8 +- 11.9` with CODATA `\alpha_G`, `66.99` with `2^{-127}`).
   - `$c$` (`holons, waves, lens`), `$k_B$` (`holons, waves, projection, screen, lens` reading `config.get("k_B") = 1.0`).

## Results

Added layer helpers (`pair_mediant_shares`, `sum_hour_pair`, `wave_shares`, `screen_shares`, `lens_tick_laws`) to `src/python/physics/storeys.py` and wrote `src/python/physics/tests/test_layers_sheet.py` (registered in `run_all.py`).

Commands run:
- `cd src/python && PYTHONPATH=. ../../.venv/bin/python -m physics.tests.test_layers_sheet` (red first with `AttributeError`; after implementing helpers and fixing the opposite-root vs tick-shifted-root assertion below, all 4 tests pass).
- `test_sides`, `test_alphabet`, `test_config`: all passed.

Observed exact data comparisons:
- `alpha_em` (`1/128` at hinge) vs CODATA `alpha`: `+7.06%` (`128` vs `137.036`: `-6.59%`); at `u = 0` (`1/120`): `+14.20%`.
- `sin^2 theta_W` (`15/64 = 0.234375` at hinge) vs CODATA `weak mixing angle` (`0.22305 +- 0.00023`): `+5.08%` (`+49.2 sigma`); vs PDG `S044SEF` (`0.23148`): `+1.25%`.
- `alpha_G` (`2^-127` at hinge) vs CODATA `G m_p^2 / (hbar c)`: `-0.486%`.
- `N alpha_G^2 = 16 beth = 1920` vs Planck 2018 `H0`: within `0.05 sigma` using CODATA `alpha_G`.

Slips:
- In the first draft of `test_rates_and_couplings_through_the_six_layers`, used `(a, -a)` expecting `u = 0`, forgetting `reflect.sides(-a) == reflect.sides(a)` whereas `(a, W a)` swaps `(E_e, E_o)` to `(E_o, E_e)` and gives `u = 0`. Fixed to test `(a, W a)`.

