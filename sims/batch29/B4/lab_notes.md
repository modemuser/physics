# Lab Notes: B4 — Left and right as one body

## Searched first
- `.venv/bin/python -B scripts/registry.py find "left- and right-handed electron" "Compton" "CRY-1631"` -> `CRY-1631`, `CRY-1520`.
- `.venv/bin/python -B scripts/seen.py "m^2 = 238"` -> `CRY-1631`.

## Tested and predicted
Computed exact `m^2` of combined left+right (+ joining root `h`) bodies in `TL` (`a_L + b_R + h = 0`) and `OL` (`m^2(e_L)=238, m^2(e_R)=142`). Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Predictions 1 & 2 (Confirmed):**
  - In `TL`, because `v` is linear and `a_L + b_R = -h`, aligned `v(a_L) + v(b_R) = -v(h)` identically! Hence `m^2(aligned)` equals `m^2(h) ∈ {-12, 22, 44, 108, 142}` (identical across all 3 channels `e, d, u`, and `142` for all 3 generations on `h = {4, X}`!).
  - Averaged over the 4 cyclic shifts (`CRY-1520`), `e` takes `10` values (`142, 142, 134` on `{4, X}`), `d` takes `18`, `u` takes `14`. Single-link `(f_L, f_R, f_h, 0)` gives space-like `m^2 = -54` (`e`), `-14` (`d`), `-26` (`u`); `(f_L, f_R, f_L, f_R)` gives `-54` (`e`), `+26` (`d`), `+2` (`u`).
  - In `OL`, `e_L` (`238`) and `e_R` (`142`) of any copy `1..4` average (`CRY-1520`) to `m^2 = 2` (`L + R`) or `758` (`L - R`), identical across all 4 copies; quarks split across 9 pairs by colour.

## Slips and limits
Standard `C_4` and standard order only.
