# Run 2541: Storeys above E9 (E10, E11, E13..E16)

## Search log

Searched before starting:
- `python3 scripts/seen.py Ehrenfest Tangherlini` (0 lines).
- `python3 scripts/seen.py Tangherlini Ehrensfest Salem` (0 lines).
- Checked `physics/spacetime/__init__.py`, `physics/spacetime/stretch.py`, `physics/e8/series.py`, `physics/observer.py`, `physics/modem/tick_laws.py`.

What is new relative to `spacetime/__init__.py` and `e8/series.py`:
- `spacetime/__init__.py` already holds `null_links(n)`, `link_gram(n)` (`I_k - J_k`, `k = n - 8`), `signature(n) = (d, 1)` (`d = n - 9`), `observer_time(n)` (`<w,w> = -k(k-1)`), `hurwitz_radon(k)`, `turns_available(k)`, `has_step(k)` (`k = 1, 2, 4, 8`), `stages_of_our_kind(8, 4) = 70`, and `link_reading(counts, n)`.
- `e8/series.py` already holds `stretch_exact(n)` (`lambda_n`), `salem_factor(n)`, and `clocks(n)`.
- `physics/spacetime/higher.py` generalises the screen's kinematics, sphere area `Omega_{d-1}`, Green's function fall-off `r^{-(d-2)}`, Tangherlini black hole `N^2 = 1 - mu/R^{d-2}`, Coxeter-boost shares, and `d = 3` / `k = 4` uniqueness bounds across `n = 10..16` (pure `space-time` side; imports only `math`, `e8`, `alphabet`, `spacetime`, `modem`, `config`, `bus`).

## Predictions (written before running)

1. **Links and kinematics (`n = 10..16`, `k = n - 8`, `d = n - 9`):**
   - For any `k`-link vector `c = (c_1, ..., c_k)`, Minkowski mass squared `m^2 = (sum c_j)^2 - sum c_j^2` decomposes orthogonally as `T^2 - |p|^2` with `T^2 = ((k - 1)/k) (sum c_j)^2` and `|p|^2 = sum (c_j - E)^2` (`E = (sum c_j)/k`).
   - Rest body `c = (E, ..., E)` has `|p|^2 = 0`, `m^2 = k(k - 1) E^2`. Single link `e_i` has `m^2 = 0`, `|p|/T = 1`.
   - Tight-frame simplex vectors `v_1, ..., v_k` in `R^d` (`sum v_j = 0`, `<v_i, v_j> = delta_{ij} - 1/k`) satisfy `sum v_j v_j^T = I_d`, giving scalar walk symbol `P_d(q) = (1/k) sum cos(q . v_j)` with `1 - P_d(q) = |q|^2/(2k) + O(q^4)` and walk light speed `1/sqrt(k)` (`1/sqrt(2), 1/sqrt(3), 1/2, 1/sqrt(5), 1/sqrt(6), 1/sqrt(7), 1/sqrt(8)`).
   - Hurwitz-Radon spinor step (`turns_available >= k - 1`): holds for `k = 2, 4, 8` (`E10, E12, E16`) and fails for `k = 3, 5, 6, 7` (`E11, E13, E14, E15`).
2. **Sphere area and Green's function fall-off (`d = 1..7`):**
   - `Omega_{d-1} = 2 pi^{d/2} / Gamma(d/2)`: `2` (`d=1`), `2 pi` (`d=2`), `4 pi` (`d=3`), `2 pi^2` (`d=4`), `(8/3) pi^2` (`d=5`), `pi^3` (`d=6`), `(16/15) pi^3` (`d=7`).
   - Laplacian Green's function: `d = 1` linear `-r/2` (grows, no decay); `d = 2` logarithmic `-ln(r)/(2 pi)` (grows, no decay); `d >= 3` decays as `r^{-(d-2)} / ((d - 2) Omega_{d-1})`.
3. **Tangherlini metric from the modem's shares (`d >= 3`, i.e., `E12..E16`):**
   - With `u = mu / (4 rho^{d-2})`, `N = (1 - u)/(1 + u)`, `psi^2 = (1 + u)^2`, `R^{d-2} = rho^{d-2} psi^2`, the exact identity `N^2 = 1 - mu / R^{d-2}` holds over `Fraction`s for every `d >= 3`!
   - Horizon at `u = 1` (`R_H^{d-2} = mu`), surface gravity `kappa = (d - 2)/(2 R_H)`, Hawking temperature `T_H = (d - 2)/(4 pi R_H)`, area `A_H = Omega_{d-1} R_H^{d-1}`, and `dM = T_H dS` integrates to `S = A_H / 4` (with `M = (d - 2) Omega_{d-1} mu / (16 pi)`).
   - For `d = 1, 2` (`E10, E11`): `G(r)` does not decay (`r` or `\ln r`), so no asymptotically flat `u -> 0` Tangherlini horizon exists (`---` for Tangherlini black hole).
4. **`d = 3` / `k = 4` uniqueness (cannot-be tests for `E10, E11, E13..E16`):**
   - Stable Kepler/Coulomb bound orbits (`V ~ -r^{-(d-2)}` vs centrifugal `r^{-2}`): requires `d > 2` and `4 - d > 0`, holding ONLY at `d = 3` (`E12`).
   - Dimensionless gauge couplings (`\alpha, \alpha_{em}, \alpha_W, \alpha_s, \sin^2\theta_W`): `[g^2] = L^{d-3}` is dimensionless ONLY at `d = 3` (`E12`).
   - Four-link year `\beth = 4\daleth = 120`: `k \daleth = \beth` holds ONLY at `k = 4` (`E12`); `E16` has `k = 8`, `8\daleth = 2\beth` with `C(8,4) = 70` four-link stages; `E10, E11, E13, E14, E15` cannot hold `\beth`.
   - `\alpha_G = \alpha_{em} 2^{-\beth}` and `N\alpha_G^2 = 16\beth`: both require `d = 3` and `k = 4`, so cannot exist at `E10, E11, E13..E16`.
5. **Coxeter boost shares, entropy, temperature, and clocks (`n = 10..16`):**
   - Each `E_n` (`n >= 10`) has Salem stretch `lambda_n > 1`, giving boost depth `y = \ln lambda_n`, `u = tanh y`, `N = lambda_n^{-2}`, `4\alpha\omega = \operatorname{sech}^2 y`, `1/T = -2\ln lambda_n`, `\psi = 2\omega = 1 + \tanh y`, `\chi` counts `E:Q = 1:\lambda_n^2`, `h(y) = \ln(2\cosh y) - y\tanh y`, `k_B = 1`, link info `\log_2(n - 8)` bits, and topological entropy `\ln \lambda_n`.
   - `\gimel` (clock 3 `\Phi_3` in `E_n`'s Coxeter polynomial): present ONLY at `E12` (`\Phi_3`) and `E15` (`\Phi_2\Phi_3`), absent (`---`) at `E10, E11, E13, E14, E16`.
   - `E_{k\daleth} = mc^2/(n-8)` on `k = n - 8` links; `\kappa` walk unit `\sqrt{d \daleth / 2}` (at `d=3`, `3\sqrt{5}`).

## Results

Implemented `src/python/physics/spacetime/higher.py` and `src/python/physics/tests/spacetime/test_higher.py` (registered in `run_all.py`).

Commands run:
- `cd src/python && PYTHONPATH=. ../../.venv/bin/python -m physics.tests.spacetime.test_higher` (red first with `ImportError`; after implementing `higher.py` and fixing the ADM prefactor slip below, all 5 tests pass).
- `spacetime.test_stretch`, `test_sides`, `test_alphabet`, `test_config`: all passed.

Slips / failed predictions:
- Prediction 3 wrote `M = (d - 2) Omega_{d-1} mu / (16 pi)` in the pre-run note; the symbolic Bekenstein-Hawking test `dM/T_H = d(A_H/4)` caught that Tangherlini's ADM mass has prefactor `(d - 1)` (i.e. `D - 2`), not `(d - 2)`. Fixed in `test_higher.py`.
- All other predictions confirmed (`N^2 = 1 - mu/R^{d-2}` exact over `Fraction`s for `d = 3..7`, `sum v_j v_j^T = I_d`, walk light speed `1/sqrt(k)`, Hurwitz-Radon steps at `E10, E12, E16`, `\Phi_3` clock at `E12, E15` only, `d = 3` / `k = 4` uniqueness).

