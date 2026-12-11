# Lab Notes: B8 — Mass as what bends the count

## Searched first
- `.venv/bin/python -B scripts/registry.py find "flux" "shares" "places" "body"` -> `CRY-1700`, `CRY-1687`, `CRY-1583`.
- `.venv/bin/python -B scripts/seen.py "CRY-1584" "shares"` -> `CRY-1584`, `CRY-1700`.

## Tested and predicted
Computed exact `M_count` in count units (`2πM ↔ Σ(Q - E)`) per root, per B1 4-frame body (both `TL` under `gN^{-1} C_4 gN` and raw `OL` under `C_4`), and per generation's 16, and compared signs, values, ratios, and ordering against B1's inertial `m^2`. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1–3 (Confirmed):**
  - `TL` (`gN^{-1} C_4 gN`): `M_4 = (+120, +40, +8, 0, 0, -8, -24, -24, -72)` for `(W, gluon, Q, L, X, d^c, u^c, singlet, e^c)`, whereas `B1 m^2 = (0, 0, 12, 108, 300, 48, 192, 0, 432)`.
  - Raw `OL` (`C_4`): `M_4 = -24` (`e`, `m^2=238`), `-8` (`e^c`, `m^2=142`), `-6` (`ν`, `m^2=22`; `ν^c`, `m^2=70`), and quarks split `{-4, -6, -24}` or `{-6, +12, -8}` by colour (`M_4/√|m^2|` varies from `-2.83` to `+8.49`).
  - Inertial `m^2` (`B1`) and gravitational count-source `M_count` (`B8`) are **unrelated**: they differ in sign (`e^c, u^c, d^c` have `M_4 < 0`), vanish on disjoint kinds (`L` has `M_4 = 0, m^2 = 108`; `W` has `M_4 = +120, m^2 = 0`), and are not proportional.

## Slips and limits
Standard order only.
