# Lab Notes — J7 `TheBooksAgain`

## Registry & Seen Searches (run BEFORE computation)
1. `.venv/bin/python scripts/registry.py find "CRY-1159" Lense-Thirring "pass_on" "4.6"` -> `CRY-1304` (Batch 19 `TheBooksOfAMerger`: `L=32`, `B=30`, `M1=M2=3.8`, `sep = 12..0`, tracks `M_far`, `n_full`, `n_shell_pl`, `B*n_full`).

## Goal
Recompute Batch 19 `B3` (`TheBooksOfAMerger`: `L = 32`, `B = 30`, `M_1 = M_2 = 3.8`, `R_src = 3.5`, `sep = 12, 8, 5, 3, 0`) adding S1/S6's **fourth book: the shell entanglement entropy `S_shell = sum_{shell: 1-2/B <= u < 1} H(omega)` and active boundary-zone entanglement `S_zone = sum_{0.5 <= u < 1} H(omega)`**, alongside `M_far`, `n_shell_pl`, and `B * n_full`, across all three cap modes (`pass_on`, `clip`, `refuse`), plus the continuum comparison at `f_rad = 0` and `f_rad = 0.046`.

## Predictions (written BEFORE running `run.py`)
- **P1 (`pass_on` merger `sep = 12 -> 0`):** As the two bodies merge (`n_full: 88 -> 561`, `n_shell_pl: 76 -> 254`), core bits jump `6.4x` and surface places jump `3.3x`; meanwhile **`S_zone = sum_{0.5<=u<1} H(omega)` grows monotonically roughly with surface area (`~2-3x`), whereas interior `u = 1` sites contribute `H(1) = 0`**! Thus the entanglement book tracks the surface area book (`n_shell`), NOT the interior `B * n_full` volume book!
- **P2 (`clip` and `refuse`):** Under `clip` and `refuse`, `M_far` drops `-5%` / `-2.8%` from non-conserving boundary loss, and the shell entanglement book shrinks relative to `pass_on` alongside `n_shell`.
- **P3 (Continuum `f_rad = 0` vs `f_rad = 0.046`):** Under `S_ent ~ A ~ M^2`, for equal-mass merger with `f_rad = 0.046` (`M_f / M = 1.908`), the area/entanglement book increases (`1.908^2 / 2 = 1.820x`, `+82%`), zero marks need be un-written from the entanglement/area books, and only the linear active-mass book (`M_marks ~ M`, ratio `0.954`) shrinks by `4.6%`.
