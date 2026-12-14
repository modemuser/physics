# Run 2464: statistical views of momentum, mass and velocity

Searched first:
- `python3 scripts/registry.py find "Maxwell-Boltzmann"` (`CRY-133`).
- `python3 scripts/registry.py find equipartition` (`CRY-591`).
- `python3 scripts/seen.py maxent` (`CRY-177`, `CRY-NEW-16`).
- `python3 scripts/seen.py stream_spread` (`BOT-135`, `CRY-NEW-18`).

Predictions written before running:
1. Momentum (statistical):
   - On the 240 E8 roots under Jaynes weights `p_i propto 2^{-E_i / eps}` (`maxent_at_eps`), `<p> = 0` at every `eps > 0` because `W` pairs `+p` and `-p` at equal energy `E`, and in the uniform high-`T` limit `<p^2> = 720 / 240 = 3`.
   - From the relativistic column `E = m cosh phi = sqrt(m^2 + p^2)` in the slow limit `E = m + p^2/(2m) + O(p^4)`, Jaynes / Boltzmann gives Maxwell-Boltzmann `P(p) propto exp(-p^2 / (2 m T))`, `<p> = 0`, `<p^2> = m T`, and boosted `E - v p = (m / cosh y) cosh(phi - y)`.
2. Mass (statistical):
   - From the stream of `B` ticks with shares `alpha, omega` (`u = omega - alpha`), `(m/B)^2 = 4 alpha omega = 1 - u^2 = Var(+-1)` exact on all 240 roots (`1` on the 128 rest roots, `< 1` on the 112 moving roots, `0` at `u = +-1`).
   - In the slow Boltzmann ensemble, `<E> = m + T/2` (equipartition) and `m = <p^2> / T`.
3. Velocity (statistical):
   - From the `B`-tick stream, `Var(u_hat) = (1 - u^2)/B = 4 alpha omega / B` exact on all 240 roots (matching `4 * exact_window_var` of `simulate_stream_window`).
   - In the slow Boltzmann ensemble (`p = m v`), `P(v) propto exp(-m v^2 / (2 T))`, `<v> = 0`, `<v^2> = T / m`.

Results (`tests/thermo/test_kinematics_stat.py` passed after initial `ImportError`):
- `test_CRY_NEW_267_momentum_statistical`: E8 Jaynes ensemble gives `<p> = 0` at every `eps > 0` and exact high-T `<p^2> = 3`; `sympy` slow Boltzmann limit of `E = m cosh phi` gives `P(p) propto exp(-p^2/(2mT))` with `<p> = 0`, `<p^2> = mT`, and boosted `E - v p = (m/cosh y) cosh(phi - y)`.
- `test_CRY_NEW_268_mass_statistical`: `(m/B)^2 = 4 alpha omega = Var(+-1)` verified exact (`Fraction`) over all 240 roots (`1` on 128 rest roots, `< 1` on 112 moving roots, `0` at `u = +-1`); slow Jaynes gives `<E> = m + T/2` and `m = <p^2>/T`.
- `test_CRY_NEW_269_velocity_statistical`: `Var(u_hat) = (1 - u^2)/B = 4 alpha omega / B` verified exact over all 240 roots and matches `4 * simulate_stream_window(...)["exact_window_var"]`; slow Jaynes gives `<v> = 0` and `<v^2> = T/m`.
- `tests/test_sides.py`: ok.
- Classification: all three cells are derived from the slow limit of `E = m cosh phi` under Jaynes (`law_maxent_boltzmann`, borrowed) together with exact stream variance identities on `(E_e, E_o)`.
