# Lab Notes: B9 — E10 and E11 on the way

## Searched first
- `.venv/bin/python -B scripts/registry.py find "E10" "E11" "null links" "two frames"` -> `CRY-1599`, `CRY-1611`, `CRY-642`.
- `.venv/bin/python -B scripts/seen.py "two frames"` -> `CRY-1611`, `CRY-1619`.

## Tested and predicted
Computed exact `m^2 = T^2 - Σ f_i^2` on `2` links (`E_{10}`), `3` links (`E_{11}`), and `4` links (`E_{12}`) across all kinds using: (1) `k`-subsets of `OL` 4-frames, `OL` latch pairs, and `s_7 s_8` 3-orbits; (2) `TL` under `gN^{-1} (C_4, P_3) gN`; and (3) direct `P_3 = s_7 s_8` on `TL`. Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1 & 2 (Confirmed):**
  - In `TL` under `gN^{-1} (C_4, P_3) gN`: `m^2_k = k(k-1) f^2 = (2 f^2, 6 f^2, 12 f^2)` for `k = 2, 3, 4` (`1 : 3 : 6`, e.g. `e^c: 72, 216, 432`; `Q: 2, 6, 12`).
  - In raw `OL`: `e` gives `[24..60]` on 2 links, `[94..148]` on 3 links (`s_7 s_8` gives `148` on copies `1,2,3` and `54` on copy `4`), and `238` on 4 links; `ν` and some quarks turn space-like (`≤ 0`) on 2 or 3 links while 4-link is `22`.
  - No generation ladder appears: `1 : 3 : 6` in `m^2` (`1 : √3 : √6` in `m`) is far too flat and fails the `u, d, e` inter-kind ordering.

## Slips and limits
Standard order only.
