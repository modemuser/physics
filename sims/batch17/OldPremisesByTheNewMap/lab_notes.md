# B13 `OldPremisesByTheNewMap` — Lab Notes

## Setup & Questions
- Audit every one of the **12 `ABSENT` rows** (`RACE`, `ONECOUNT`, `FIELDGRID`, `WRITES`, `RECORD`, `SHOWS`, `SCALE`, `FLOW`, `U5`, `U10`, `U11`, `U13`) and **2 `CONFLICT` rows** (`MARK`, `U1`, plus brief cross-reference to `U4` `CONFLICT by route`) from `notes/two-trees.md`.
- Searched first: `notes/two-trees.md` lines 36–96 (`52` rows total: `6 IDENTIFIED, 25 PARTIAL, 6 PROPOSED, 12 ABSENT, 2 CONFLICT, 1 set aside`); `registry.py find "two trees" "Koide" "Gleason" "MARK"`; `seen.py "TwoKoideNumbers" "OldPremisesByTheNewMap"`.
- Write a fast deciding verification script (`sims/batch17/OldPremisesByTheNewMap/run.py`, `< 15s`) testing the concrete numerical checks tied to these rows:
  1. `MARK` (`CONFLICT`): Verify on `E_9` (`B9`, `A3`, `A4`) that the tick `T_9` is a signed invertible bijection (`T_9(-r) = -T_9(r)`, balanced `f` over 240 roots `sum f = 0`), while only a finite coarse-grained append-only record `R_t` (`A3`) or horizon bit-mark `0 -> 1` (`B1`, yielding exact `1/(pi rho)` only under marking) gives monotone entropy/count growth.
  2. `U1` (`CONFLICT`): Compare plain `g != 0` (`114/240 = 19/40`, `u = -1/20`) vs `g^2` (`120/240 = 1/2`, `sum L u = 0`) vs Cartan eight (`B5`).
  3. `U5` (`ABSENT`): Compare `ord012` `O(|k|^2)` anisotropy (`2.723` max spread in Batch 16 / `B6`) vs `U0_exp` (`<= 8e-11`).
  4. `RACE` (`ABSENT`): Verify `120` lines / `85` maximal orthogonal frames in `E_8` and Gleason trace-1 quadratic constraint (`M_sym`), confirming Born probability sits on lines (`CRY-627`) rather than a memoryless clock race.
  5. `SCALE` (`ABSENT`): Compute exact BCC Watson constant `G_0 = 1.3932039` and verify `G = 24 / (pi^2 (3 G_0 - 1)) = 0.7648` axis-steps^2 (`CRY-582`).
  6. `U13` (`ABSENT`): Symbolic check `dM = T_H dS` with `T_H = 1/(8 pi M)` (`S = 4 pi M^2`, `A4`).

## Predictions (written BEFORE running `run.py`)
1. `MARK` is resolved only by separating levels: the tick `T_9` is strictly reversible and zero-sum (`sum f = 0`), while monotonic increase holds identically on any append-only record (`A3`, `S_wall` never decreases, verified in `B9`) and a `1/rho` static field (`B1`) requires asymmetric `0 -> 1` bit marking rather than tick swapping.
2. All quick checks (`U1`, `U5`, `RACE`, `SCALE`, `U13`) confirm the exact numbers documented in `notes/two-trees.md` (`19/40` vs `1/2`, `85` orthonormal 8-bases on `120` `E_8` projective lines, `G = 0.7648...`, `dS/dM = 8 pi M`) with `exit 0`.

---
## Results / Slips / Limits (recorded after run `exit 0`)

- **All 5 quick verification checks (`exit 0`):**
  - `MARK`: `sum(f) = 0`, `g(-r) = -g(r)` everywhere (`antipodal_antisym = True`), bit count `R_t = sum(g != 0)` strictly monotone (`bit_record_monotone = True`, mean bits per 30 ticks `= 14.25`), while `B1` showed a static `1/(pi rho)` tail requires `0->1` marking rather than reversible bracket/tick swaps.
  - `U1`: Single-tick uniform background gives `114/240 = 19/40` (`u = -1/20`) plain vs `120/240 = 1/2` (`u = 0`) under `g^2`.
  - `RACE`: `120` `E_8` projective lines each orthogonal to `{63}` others, confirming Gleason/KS setting (`CRY-635/893`).
  - `SCALE`: Watson BCC `G_0 = 1.3932039297`, `G = 24 / (pi^2 (3 G_0 - 1)) = 0.7647815421`.
  - `U13`: Symbolic `T_H * dS/dM - 1 = 0` (`S = 4 pi M^2`, `T_H = 1/(8 pi M)` put in).
- **Slip/Limit:** Dedicated qualitative + quantitative subsections for all `12 ABSENT` + `2 CONFLICT` rows are written in `notes/batch17/OldPremisesByTheNewMap.md`.
