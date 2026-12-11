# Lab Notes: A2 — Left and right of one particle

## Searched first
- `.venv/bin/python -B scripts/registry.py find left right overlap lag` -> `CRY-1644`, `CRY-1665`, `CRY-1666`, `CRY-1575`.
- `.venv/bin/python -B scripts/seen.py "ring of five" "phase"` -> `CRY-1561`, `CRY-1567`, `CRY-1468`.

## Tested and predicted
All joining triples `(a_L, b_R, h)` with `a_L + b_R + h = 0` (`30` for `e`, `90` for `d`, `60` for `u`). Computed bit dot product `c_0 = Σ g_t(a_L) g_t(b_R)`, cyclic overlap lags `c_max`, `c_min`, `f_L - f_R`, `(E, Q)` and `r` of `a_L ± b_R`, and `|r_L - r_R|`. Predictions saved in `predictions.md` before `run.py`.

## Results (`out.txt`)
- **Prediction 1 (FAILED):** `c_0 = Σ g_t(a_L) g_t(b_R)` did NOT depend on the pair of places! It is constant across all 30 place triples in `e` (`c_0 = -3`), all 90 in `d` (`c_0 = -9`), and all 60 in `u` (`c_0 = -8`). Reason: `a_L + b_R + h = 0` locks the places to disjoint sets covering the 5 (or pair for `u`), making `⟨P_5 a_L, P_5 b_R⟩` constant (`-6/5`? Wait: `c_0/30 = f_L f_R/900 + ⟨P_2⟩/2 + ⟨P_3⟩/3 + ⟨P_5⟩/5`).
- **Prediction 2 (Confirmed):** The lags of `c_max` and `c_min` shift mod 5 with the place triple. For `h` on `{4, X}` in `e`, `c_max = 3` occurs at lags `≡ {3,4}, {1,4}, {1,2} (mod 5)` for `(1,2;3), (1,3;2), (2,3;1)` respectively.
- **Prediction 3 (Confirmed):** `f_L - f_R` is constant per channel (`9` for `e`, `1` for `d`, `-5` for `u`) in `TL`, varying only in `OL` (and in `OLD` via `gN`, `L` and `d^c` map to non-matter `Higgs_10_6` / `other_triplet_or_10_6` because `gN` renames five-bars).
- **Prediction 4 (Confirmed):** `a_L + b_R = -h` always has `(E, Q) = (15, 15)`, `r = 49/100`.
- **Prediction 5 (Partly FAILED):** `a_L - b_R` has norm 6, `f = f_L - f_R`, and its bits `(E, Q)` and `r` are ALSO constant across all place triples (`(12, 18), 81/100` for `e`; `(8, 22), 1529/900` for `d`; `(9, 21), 277/180` for `u`) — they did NOT split by pentagon distance!
- **Prediction 6 (Confirmed):** `|r_L - r_R|` is constant per channel (`33/100` for `e`, `17/100` for `d`, `1/4` for `u`).

## Slips and limits
Standard order only.
