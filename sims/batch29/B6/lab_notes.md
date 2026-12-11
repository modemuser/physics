# Lab Notes: B6 — A place's shares from roots

## Searched first
- `.venv/bin/python -B scripts/registry.py find "flux" "shares" "places" "body"` -> `CRY-1584`, `CRY-1700`, `CRY-1583`.
- `.venv/bin/python -B scripts/seen.py "CRY-1584" "shares"` -> `CRY-1584`, `CRY-1687`.

## Tested and predicted
Computed `u_counts = (Σ Q_i - Σ E_i)/(Σ Q_i + Σ E_i)` (mean of classes) and `u_bits = (Q_bits - E_bits)/30` (from summed bit string `G_t = Σ g_t`) for: (1) 4-frame bodies (`OL` `C_4` and `TL` `gN^{-1} C_4 gN`), (2) `OL` copies `1..4` (16 roots each), (3) `TL` generations `1, 2, 3` (`15` roots + mover `N_k>4`), (4) all 5 `TL` places (`10`-multiplets), and (5) `OLD` (`gN`) copies `1..4`. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1–3 (Confirmed):**
  - `OL` copies `1..4` split `(1,4)` vs `(2,3)`: copies `1, 4` have `u_counts = -1/12` (`u_bits = 3/5`), copies `2, 3` have `u_counts = -1/60` (`u_bits = 2/3`).
  - `OLD` (`gN`) copies `1..4` are all identical: `u_counts = -3/40` (`(258, 222)`), `u_bits = 3/5` (`(6, 24)`).
  - `TL` generations `k = 1, 2, 3` (under `{4, X}` Higgs) are all identical: `u_counts = -1/15` (`-3/40` with `N_k>4`), `u_bits = +1` (`(0, 30)` — zero empty ticks in `G_t`!). Same `u_bits = +1` and `u_counts = -2/25` for all 5 places' `10`-multiplets.

## Slips and limits
Standard order only.
