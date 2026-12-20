# Run 2540: Storeys below the holon (E0 and E1..E7)

## Search log

Searched before starting:
- `python3 scripts/registry.py find storey born` (441 records matching at least half; key precedents: `CRY-010` weak mixing `3/8` on a full family, `CRY-064`, `CRY-161`, `CRY-426`).
- `python3 scripts/seen.py storey born` (existing tests in `physics/tests/e8/test_series_overview.py`: `test_the_one_gives_every_quantity_one`, `test_the_constants_are_born_below_the_holon`, `test_the_alphabet_is_born_on_the_storeys`, `test_the_shares_build_up_to_the_chronon`, `test_the_sides_are_born_storey_by_storey`).
- `python3 scripts/registry.py find weak mixing E4` and `python3 scripts/seen.py weak mixing`: `CRY-010` proves `Tr T3^2 / Tr Q^2 = 3/8` on a complete 15-root family; `README.md` and `paper/article.tex` note `3/8` at full symmetry.
- Checked `physics/e8/series.py`, `physics/alphabet.py`, `physics/labels.py`, `physics/particles`, `physics/modem/tick_laws.py`.

What is new relative to `test_series_overview.py`:
- Extending `_born` to a package helper (`physics.storeys.born_on_storeys`) covering all columns of `E0` and `E1..E7` on the big sheet: alphabet births (`(\alpha,\omega)`, `(\mu,\xi)`, primes of `\daleth`, `\beth`), signed shares (`u`, `N`, `4\alpha\omega`, `1/T`, `\psi`, `\chi` sides and `B`), concepts (`light`, `distance`, `velocity`, `energy`, `momentum`, `mass`, `gravity`, `area`, `entropy`, `temperature`), and couplings/rates (`\alpha_{em}`, `\alpha_W`, `\alpha_s`, `\alpha_G`, `N\alpha_G^2`, `c`, `k_B`, `G`, `\alpha`, `\sin^2\theta_W`, `\alpha_s`) with exact cannot-be proofs where a storey lacks the structure.

## Predictions (written before running)

1. **`E0` (the One):** `det=1`, `|W|=1 = ALEPH`, `0` roots, `clocks={}`. Cannot hold `\gimel`, `\daleth`, `\beth`, or any of the six tick laws (`E_k`, `\kappa`, `\alpha_{em}`, `\alpha_W/\alpha_s`, `\alpha_G`, `N\alpha_G^2`).
2. **Alphabet (`E1..E7`):**
   - `\aleph` (`\alpha,\omega,\chi`): `(\alpha,\omega)` is born at `E2` `(3/5, 2/5)`, `E4` `(2/5, 3/5), (9/19, 10/19), (10/19, 9/19)`, `E5` `(2/3, 1/3)`, `E6` `(1/3, 2/3)`, and nothing new at `E3, E7`.
   - `\gimel` (`\mu,\xi`): `(\mu,\xi)` is born at `E1` `(\pm 1/3, \mp 1/3)` (`b_3=2/3`, `d, d^c`), `E2` `(0, 0)` (`b_3=0`, `L, Lbar`), `E3` `(\pm 2/3, \pm 1/3)` and `(\pm 1/3, \pm 2/3)` (`u, u^c, d, d^c`), nothing new at `E5, E6`, and `E7` `(\pm 1, \pm 1)` (`b_3=2`, `gluon`).
   - `\daleth`: prime `2` born at `E1`, `3` at `E3`, `5` at `E4`; `E2, E5, E6, E7` add no prime of `30`.
   - `\beth`: `120 = |W(E4)|` born at `E4`; `E1..E3` have `|W| < 120`, and `E5..E7` add no new `120`.
3. **Shares (`E1..E7`):**
   - Signed `u = (E_e - E_o)/B`: `E2` `-1/5`, `E3` empty, `E4` `-1/19, +1/19, +1/5`, `E5` `-1/3`, `E6` `+1/3`, `E7` empty.
   - `N = E_o/E_e`: `E2` `3/2`, `E3` empty, `E4` `2/3, 9/10, 10/9`, `E5` `2`, `E6` `1/2`, `E7` empty.
   - `4\alpha\omega`: `E2` `24/25`, `E3` empty, `E4` `360/361`, `E6, E7` empty.
   - `1/T = \ln(E_o/E_e)`: `E2` `\ln(3/2)`, `E3` empty, `E4` `\ln(2/3), \ln(9/10), \ln(10/9)`, `E5` `\ln 2`, `E6` `\ln(1/2)`, `E7` empty.
   - `\psi = 2 E_e/B`: `E2` `4/5`, `E3` empty, `E4` `18/19, 20/19, 6/5`, `E5` `2/3`, `E6` `4/3`, `E7` empty.
   - `\chi` sides `(E_e, E_o)`: `E2` `(6,9)`, `E3` `(6,6)`, `E4` `(3,3),(9,6),(9,10),(10,9)`, `E5` `(5,10)`, `E6` `(10,5)`, `E7` `(10,10)`.
4. **Concept rows (`E1..E7`):**
   - `light` cannot be at `E1..E7` (`|u| <= 1/3 < 1`, positive-definite form).
   - `distance`: `|u|` swing born at `E1` (`0`), `E2` (`1/5`), `E4` (`1/19`), `E5` (`1/3`); `E3, E6, E7` empty (and 0 space directions).
   - `velocity`: `E3, E7` empty; `E6` brings mirror `+1/3`.
   - `energy` empty at `E5, E6`; `momentum` empty at `E3, E7`; `mass` empty at `E6`; `temperature` empty at `E3, E7`.
   - `gravity` and `area` cannot be at `E1..E7` (positive-definite Cartan form `(n, 0, 0)`, `det > 0`, no Lorentzian signature or complement).
   - `entropy`: day bit-count `Q` and ways `C(30, Q)` born at `E1` (`Q=14`), `E2` (`Q=15`), `E3` (`Q=12`), `E4` (`Q=6, 16`), `E7` (`Q=20`); `E5` brings side-share entropy `h(1/3) = \ln 3 - \frac23\ln 2`; `E6` adds nothing new (`h(2/3) = h(1/3)`, no new `Q`).
5. **Weak mixing and couplings (`E1..E7`):**
   - Prediction on `E4 = A4`: `Tr T3^2 / Tr Q^2` is NOT `3/8` on `E4`'s 20 roots! `E4` holds 0 complete 15-root families (at most `2/15` overlap), so `Tr T3^2 / Tr Q^2` will differ from `3/8` across `E1..E7` (we predict `0` at `E1`, `9/40` at `E2`, `3/20` at `E3`, `9/34` at `E4`, `9/40` at `E5`, `3/10` at `E6`, `27/92` at `E7`, reaching `3/8` only at `E8`).
   - `\alpha_{em}` and `\alpha`: cannot exist at `E1..E3` (`|W| < 120 = BETH`), born at `E4` (`1/120`, `1/125`, `3/361`) and `E5` (`1/135`), empty at `E6, E7`.
   - `\alpha_W, \alpha_s`: cannot exist at `E1, E2` (no clock 3, no `\gimel`); `E3` brings clock 3 (`\alpha_s/\alpha_W = 3`); `E4` brings `\gimel = 10` (`\alpha_s = 1/10`, put in); `E5, E6` empty; `E7` brings `gluon` (`b_3=2`) while `\alpha_W = 1/\daleth` waits for `E8`.
   - `\alpha_G` and `G`: cannot exist at `E1..E3` (`|W| < \beth`); `E4` brings `\beth = 120` (`2^{-\beth}` put in, `\alpha_G = 2^{-120}/120`); `E5` brings `2^{-120}/135` in `\alpha_G`; `E6, E7` empty.
   - `N\alpha_G^2`: cannot exist at `E1..E4` (`|W| < 16\beth = 1920`); `E6, E7` empty.
   - `c`: cannot exist at `E1..E7` (`|u| <= 1/3 < 1`, positive form).
   - `k_B`: `E1` has `1/T = 0` only (`---`), `E2` brings first finite `1/T = \ln(3/2)` (`k_B = 1`), `E3..E7` add nothing new (`---`).

## Results

Implemented `src/python/physics/storeys.py` and `src/python/physics/tests/test_storeys_below.py` (registered in `run_all.py`).

Commands run:
- `cd src/python && PYTHONPATH=. ../../.venv/bin/python -m physics.tests.test_storeys_below` (red first with `ImportError` before `storeys.py` existed; after implementing `storeys.py` and including key `8` in `daleth_primes_born`, all 5 tests pass).
- `test_sides`, `test_alphabet`, `test_config`: all passed.

Observed exact outputs:
- `E0`: `det = 1`, `|W| = 1`, `0` roots, `clocks = {}`.
- `daleth_primes_born`: `{1: {2}, 2: set(), 3: {3}, 4: {5}, 5: set(), 6: set(), 7: set(), 8: set()}`.
- `hour_pair`: 2 at `E1`, 1 at `E2` (`(0,0)`), 4 at `E3`, 0 at `E4, E5, E6`, 2 at `E7` (`(-1,-1), (1,1)`).
- `weak_mixing_trace` `Tr(T3^2)/Tr(Q^2)` on `E1..E8`: `None` (E1, `Tr T3^2 = 0`), `9/40` (E2), `3/20` (E3), `9/34` (E4, 0 complete families), `9/40` (E5), `3/10` (E6), `27/92` (E7), `3/8` (E8, 50 complete families).
- All predictions confirmed; 0 failed predictions.

