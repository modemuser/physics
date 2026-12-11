# Lab Notes: A1 — The ripple energy as a rest mass

## Searched first
- `.venv/bin/python -B scripts/registry.py find ripple energy rest mass` -> 714 records at half; full hits: `CRY-1557` (run 1931: `omega = v^2 + r` exact for 180 roots, off by `1/10` on 60 quark doublets), `CRY-1652` (Lean: `mean(g^2) = v^2 + r` with `r = |P2 a|^2/2 + |P3 a|^2/3 + |P5 a|^2/5`, table by class), `CRY-1575` (`sin^2 m = r` dead).
- `.venv/bin/python -B scripts/seen.py "ripple energy"` -> `CRY-1557`, `CRY-1652`.

## Tested and predicted
Exact Parseval decomposition (`v = f/30`, `r_2, r_3, r_5`, `r = r_2+r_3+r_5`, `ω - v^2`, `ω^2 - v^2`) on all 240 roots, plus sums of `m` mutually `+1` `χ` (`m = 1..5`) and 4-frame sums `Σ_{i=0}^3 C_4^i α`. Predictions saved in `predictions.md` before `run.py`.

## Results (`out.txt`)
- **Prediction 1 (Confirmed):** `mean(g_t^2) = v^2 + r` holds for all 240 roots; `r = |P_2 α|^2/2 + |P_3 α|^2/3 + |P_5 α|^2/5`; `ω = v^2 + r` on 180 roots and `v^2 + r - ω = 1/10` on the 60 `Q/Qbar` roots.
- **Prediction 2 (Partly FAILED):** In `TL`, `r, r_2, r_3, r_5` are indeed constant across all places/pairs within each kind (blind to generation). **Failed part:** I predicted `r` would vary across `OLD` (`gN`) copies `1..4`; in fact, in `OLD` via `gN`, ALL four copies `1..4` of each kind (`e, nu, u, d, e^c, nu^c, u^c, d^c`) have the exact same `(E, Q, f, r, r_2, r_3, r_5)`! It is only in raw `OL` (`physics.labels.old_label` without `gN`) that `r` varies across copies (and even splits within single quark multiplets).
- **Prediction 3 (Confirmed):** Order of kinds in `r`: `e^c (4/25) < u^c (86/225) < singlets (2/5) < d^c (104/225) < X (17/36) < L (49/100) < Q (569/900) < gluons (2/3) < W (1)`. Guide (`sims/run1926/pdg/`): `m_e < m_u < m_d` for 1st gen, whereas `r(e^c) < r(u^c) < r(d^c)` on right-handed kinds and `r(L) < r(Q)` on left-handed kinds (no hierarchy: `sqrt(r)` spans `0.40` to `1.0`).
- **Prediction 4 (Confirmed):** `ω - v^2` is constant on every `TL` multiplet (`= r` except `Q/Qbar` where `= 479/900`), and `ω^2 - v^2` is also constant on every `TL` multiplet (`0` for `e^c`, `32/225` for `u^c`, `4/25` for singlets, `16/75` for `d^c`, `2/9` for `X`, `6/25` for `L`, `17/60` for `Q`, `4/9` for gluons, `1` for `W`).
- **Prediction 5 (Confirmed):** For `m = 1..5` mutually `+1` `χ` (`e^c`), `(|S|^2, f, v, r_2, r_3, r_5, r)` gives `r = 4/25, 6/25, 6/25, 4/25, 0` (symmetric in `m` and `5-m`, vanishing at `m=5`). For 4-frame sums `Σ C_4^i α`, `r` varies (9 values for `L`, 12 for `Q`, 3 for `e^c`, etc.), including `0` when the 4-frame sum vanishes.

## Slips and limits
First execution hit a `KeyError` due to reusing key `"r"` for both root and ripple energy in `run.py`; fixed before recording `out.txt`. Standard order only.
