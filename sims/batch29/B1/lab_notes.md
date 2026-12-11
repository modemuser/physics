# Lab Notes: B1 — Every body of four days

## Searched first
- `.venv/bin/python -B scripts/registry.py find "four days" "four links" "T^2"` -> `CRY-1611`, `CRY-1615`, `CRY-1581`, `CRY-1515`.
- `.venv/bin/python -B scripts/seen.py "m^2" "E12"` -> `CRY-1611`, `CRY-1631`.

## Tested and predicted
All 6 elements of order 4 in `W(A_3) = ⟨s_7, s_8, s_0⟩ ≅ S_4` (4 are permutations of `(7, 8, 0)` since `s_7 s_0 = s_0 s_7`, plus 2 longer-word 4-cycles), evaluated on all 240 roots; plus all 256 orders' induced turns of four (`CRY-1615`). Predictions saved in `predictions.md`.

## Results (`out.txt`)
- **Prediction 1 (Partly FAILED):** On the `128` raw `OL` matter roots (`CRY-1581`), all 6 turns of four indeed give the exact same `{F, F+1, F+2, F+3}` and `m^2 ∈ {-2, 22, 70, 142, 238}`! **Failed part:** I assumed all 240 roots stay constant across the 6 turns; in fact `72` of the `112` `OL` non-matter roots split into `3` distinct `(sorted fr, T, spread, m^2)` tuples across the 3 inverse pairs of 4-cycles (e.g. `-θ` gives `m^2 ∈ {-12, -4, -10}`)! Overall `168` roots are constant across all 6 turns and `72` split 3 ways.
- **Prediction 2 (Confirmed):** Standard `C_4` gives `22` distinct `m^2` values from `-16` to `432`. In `OL`, `e` (`238`), `e^c` (`142`), `ν` (`22`), `ν^c` (`70`) are constant across copies `1..4`, while quarks split by colour across `{-2, 22, 70, 142, 238}`. In `TL` under direct `C_4`, kinds split wildly (`e^c ∈ {184, 238, 432}`); under `gN^{-1} C_4 gN` (conjugated into the tick's frame), `C_4` preserves `f_tick` so `m^2 = 12 f^2` (`0, 12, 48, 108, 192, 300, 432`), constant per `TL` kind and blind to places.
- **Prediction 3 (Confirmed):** All 256 orders' induced turns of four produce the exact same global 240-root `m^2` multiset.
- **Prediction 4 (Confirmed):** Against PDG guide (`sims/run1926/pdg/`), neither `OL` (`e` heaviest among matter, quarks split by colour) nor `TL` under `gN^{-1} C_4 gN` (`e^c > u^c > L > d^c > Q`, `W=0`) orders as measured, and neither separates generations.

## Slips and limits
Initial assertion `set(permutations(7,8,0)) == turns4` failed because `s_7, s_0` commute (4 distinct matrices, not 6); initial assertion `len(per_turn) == 1` on all 240 failed on 72 non-matter roots. Both fixed cleanly before final run.
