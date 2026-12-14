# Run 2461: entropy in the waves and at the lens

Searched first:
- `python3 scripts/registry.py find entropy` (152 records; `CRY-870` `dh/domega = ln(alpha/omega)`, `CRY-922` frame crowd entropy, `CRY-NEW-16` Shannon bits and Jaynes, `CRY-NEW-18` `binary_entropy`).
- `python3 scripts/registry.py find "binary entropy"` (matches `CRY-870`, `CRY-NEW-18`).
- `python3 scripts/seen.py entropy` (links `CRY-870`, `WAL-008`, `WAL-009`, `CRY-922`).
- `python3 scripts/seen.py phase_bits` (0 lines).

Predictions written before running:
1. Waves (modulation):
   - Clock-brightness shares `q_d = b_d / 2` (`d = 1, 2, 3, 5`) add to 1 on all 240 roots (`sum b_d = 2`). The clock Shannon entropy `H_clk = -sum (b_d / 2) log2(b_d / 2)` is 0 iff the root sits on a single clock (`f = 0`, 28 roots: 2 `W` on clock 2, 6 `gluon` on clock 3, 20 `ring` on clock 5) and positive on all 212 `f != 0` roots.
   - Seesaw wave entropy `h((1 + u)/2)` with `u = f s_2 / (15 E)` equals `binary_entropy(E_e / E, 'nat')` on all 240 roots, attains its maximum `ln 2` iff `f s_2 = 0` (the 128 rest roots), and is strictly smaller on the 112 moving doublets (`L, Lbar, X, Q, Qbar`).
2. Lens (observer depth `y`):
   - `h(y) = ln(2 cosh y) - y tanh y` equals `binary_entropy(omega(y), 'nat')`.
   - `dh/dy = -y sech^2 y`, which is `-y` times the clock-2 lens focus weight `sech^2 y`.
   - `dh/domega = (dh/dy)/(domega/dy) = -2 y = 1/T`, connecting `entropy/lens` directly to `temperature/lens`.

Results (`tests/thermo/test_entropy.py` passed after initial `ImportError`):
- `test_CRY_NEW_262_entropy_in_the_waves_and_lens`:
  - Clock-brightness shares `b_d/2` add to 1 on all 240 roots; `H_clk` is 0 on the 28 `f = 0` roots (2 `W`, 6 `gluon`, 20 `ring`) and positive on all 212 `f != 0` roots.
  - Seesaw wave entropy `h((1+u)/2)` with `u = f s_2 / (15 E)` equals `binary_entropy(E_e/E, 'nat')` on all 240 roots, reaching `ln 2` on the 128 rest roots (`E_e = E_o`).
  - Lens entropy: `h(y) = ln(2 cosh y) - y tanh y`, `dh/dy = -y sech^2 y` (`-y` times clock-2 lens focus weight), `dh/domega = -2y` verified symbolically (`sympy`) and numerically against `observer.Observer` and `modem.lens.focus_weight`.
- Side check (`tests/test_sides.py`): ok.
- Classification: `waves` (definition of clock Shannon entropy on `b_d/2` + derived seesaw binary entropy from `u = f s_2/(15E)`), `lens` (derived from `Observer(y)` shares `alpha, omega` via `y = phi`).
