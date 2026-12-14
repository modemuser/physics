# Run 2460: temperature in the holon, the waves, the screen and the lens

Searched first:
- `python3 scripts/registry.py find temperature` (146 records; `CRY-870` `1/T = ln(alpha/omega)` on the crowd, `CRY-111` Tolman `T N = T_inf`, `CRY-NEW-18` `1/T_stream = dh_nat/domega = ln N = -2 phi`).
- `python3 scripts/registry.py find Tolman` (records `CRY-111`, `WAL-015`, `H-100`).
- `python3 scripts/seen.py temperature` (440 lines; `CRY-858`, `CRY-870`, `CRY-1382`, `CRY-NEW-18`).
- `python3 scripts/seen.py stream_temperature` (5 lines; `CRY-NEW-18`).

Predictions written before running:
1. Holon (`E8`):
   - From the seesaw sides `(E_e, E_o)` (`reflect.sides`), `E_o/E_e` gives `1/T = ln(E_o/E_e)` exact on all 240 roots: `0` on the 128 rest roots (`E_e = E_o`) and nonzero in 6 conjugate pairs (`1/2, 2` on 6+6 `X`; `2/3, 3/2` on 20+20 `L`; `9/10, 10/9` on 30+30 `Q`). One tick `W` swaps `(E_e, E_o)`, inverting the ratio (`1/T -> -1/T`).
   - From the tick's bit counts `(E_0, Q)` (`tick.counts`), `E_0/Q` is `W`-invariant in 7 classes, saturating at `E_0 = 0` on the two `W` roots (`T -> -0`), and across all 240 roots `(3780, 3420)` gives `21/19`.
2. Waves (modulation):
   - Since `E = b_1 + 15 b_2 + 10 b_3 + 6 b_5` and `p = E_e - E_o = f s_2 / 15` (`f = -6Y`, `s_2 = 30 T_3`), `E_o/E_e = (15 E - f s_2) / (15 E + f s_2)` exact on all 240 roots: `1/T` lives on the cross term of the steady wave and the wave of two.
   - Owed on the tick-count side: `Q` (number of nonzero bits) cannot be written as a linear combination of the four clock brightnesses `b_d = |P_d a|^2`, because `E - Q = 3` on the 60 `Q, Qbar` roots (each carrying one `|g_t| = 2` tick) while `E = Q` on the other 180 roots, and `(b_1, b_2, b_3, b_5)` has full rank 4 on `(W, gluon, ring, e)`.
3. Screen (`E12` four null links):
   - Under `'t mod 4'` over 60 ticks (`Places`), `c_0 + c_2 = 2 E_o` and `c_1 + c_3 = 2 E_e`, so `(c_0 + c_2)/(c_1 + c_3) = E_o/E_e` exact on all 240 roots; under the default `'forward then mirror'` over 120 ticks, every link sees every tick of the day once, so `(c_0 + c_2)/(c_1 + c_3) = 1` (`1/T = 0`) on all 240 roots.
4. Lens (observer depth `y`):
   - `1/T = ln(alpha/omega) = -2 y = ln N`, and Tolman's local temperature is `T_loc = T_inf / N = T_inf e^{2y}` (matching `eps_loc = eps e^{2y}`).

Results (all 3 tests in `tests/thermo/test_temperature.py` passed after initial `ImportError`):
- `test_CRY_NEW_260_temperature_in_the_holon_and_waves`:
  - Seesaw ratio `E_o/E_e` equals `(15E - f s_2)/(15E + f s_2)` on all 240 roots, with counts `{1: 128, 1/2: 6, 2: 6, 2/3: 20, 3/2: 20, 9/10: 30, 10/9: 30}`. One tick `W` inverts the ratio. Lands on the steady x two cross term (with energy from the four clock brightnesses).
  - Tick-count ratio `E_0/Q` is `W`-invariant in 7 classes, summing to `21/19` over all 240 roots (`3780` empty, `3420` bit-carrying).
- `test_owed_tick_count_Q_is_not_linear_in_clock_brightness`:
  - `Q == E` on 180 roots; `E - Q == 3` on all 60 `Q, Qbar` roots (each has one `|g_t| = 2` tick). The 4x4 clock brightness matrix on `(W, gluon, ring, e)` is invertible and forces weights `(1, 15, 10, 6)` uniquely, so `Q` is not a linear combination of `b_1, b_2, b_3, b_5`.
- `test_CRY_NEW_261_temperature_on_the_screen_and_lens`:
  - Screen (`Places`): under `'t mod 4'` over 60 ticks, `c_0 + c_2 = 2 E_o` and `c_1 + c_3 = 2 E_e` on all 240 roots, so `(c_0+c_2)/(c_1+c_3) = E_o/E_e`; under default `'forward then mirror'` over 120 ticks, `1/T = 0` on all 240 roots.
  - Lens: `1/T = -2y` and `T_loc = T_inf e^{2y}` verified both symbolically in `sympy` and numerically against `observer.Observer` and `thermo.information.local_eps`.
- Side check (`tests/test_sides.py`): ok.
- Classification: `holon` (definition from `1/T = ln(alpha/omega)` applied to `E_o/E_e` and `E_0/Q`), `waves` (derived from `holon` + `E, p`), `screen` (derived from `Places` energy move, rests on put-in `link_order`), `lens` (derived from `y = phi` and Tolman relation `T N = T_inf`).
