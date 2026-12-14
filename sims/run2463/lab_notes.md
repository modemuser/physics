# Run 2463: momentum at the lens

Searched first:
- `python3 scripts/registry.py find "screen_boost"` (`CRY-NEW-209`: the screen boost in E12's boost plane).
- `python3 scripts/registry.py find "momentum boost"` (0 records).
- `python3 scripts/seen.py screen_boost` (3 lines; `CRY-NEW-209`, `run 2414`).
- `python3 scripts/seen.py seesaw` (406 lines; `CRY-NEW-247`..`251`).

Predictions written before running:
1. Seesaw at depth `y`:
   - At a chronon's own depth `y = (1/2) ln(E_e / E_o) = phi`, `p = E tanh y = m sinh y` holds on all 240 roots.
   - Boosting the seesaw by rapidity `dy` (`E_e -> E_e e^{dy}`, `E_o -> E_o e^{-dy}`) transforms `(E, p)` to `(E cosh dy + p sinh dy, p cosh dy + E sinh dy) = (m cosh(y + dy), m sinh(y + dy))`, keeping `E'^2 - p'^2 = 4 E_e E_o`.
2. Screen boost (`observer.screen_boost(y)`):
   - In E12's `(1,1)` boost plane spanned by orthonormal `(t_hat, x_hat) = ((e1 + e2)/sqrt2, (e1 - e2)/sqrt2)` (`<t_hat, t_hat> = -1`, `<x_hat, x_hat> = 1`, `<t_hat, x_hat> = 0`), any screen 4-momentum `P` decomposes into `(E_pl, p_par) = (-<P, t_hat>, <P, x_hat>)` plus `P_perp`.
   - `boost_four_momentum(P, y)` sends `(E_pl, p_par)` to `(E_pl cosh y + p_par sinh y, p_par cosh y + E_pl sinh y)`, leaves `P_perp` unchanged, preserves `P^T eta P`, and composes additively (`y1 + y2`). (Note: because the E12 boost plane is slightly tilted relative to coordinate time `(1,0,0,0)`, `screen_boost(y)` is not symmetric in coordinate space, `max |B - B.T| ~ 0.014` at `y = 0.5`.)

Results (`tests/modem/test_momentum_lens.py` passed after initial `AttributeError`):
- `test_CRY_NEW_266_momentum_at_the_lens`:
  - `sympy` exact + all 240 roots: `p = E tanh y = m sinh y` at `y_0 = (1/2) ln(E_e/E_o)` and `seesaw_boost(a, dy)` transforms `p' = p cosh dy + E sinh dy = m sinh(y + dy)` while preserving `E'^2 - p'^2 = 4 E_e E_o`.
  - Screen boost (`observer.boost_frame`, `observer.boost_four_momentum`): orthonormal `(t_hat, x_hat)` spans E12's `(1,1)` boost plane on the screen (`<t_hat, t_hat> = -1`, `<x_hat, x_hat> = 1`, `<t_hat, x_hat> = 0`), boosts `(E_pl, p_par)` by `(cosh y, sinh y)`, leaves `P_perp` untouched, preserves `diag(-1, 1, 1, 1)`, and composes additively.
- `tests/test_sides.py` and `tests/test_observer.py`: ok.
- Classification: `lens` (derived from `y = phi` and `observer.screen_boost(y)` which rests on put-in `lens_plane`).
