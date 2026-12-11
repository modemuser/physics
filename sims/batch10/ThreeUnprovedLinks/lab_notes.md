# B3(b) ThreeUnprovedLinks — Explicit `W(E8)` Conjugacy of All 256 Orientations

Date: 3 Dec 2026. Folder `sims/batch10/ThreeUnprovedLinks/`.
Reuses (unedited): `Physics/Tick/NoFamilySafeTickFrame.lean` (exact `256` entries `(ord, b_ord)`), `sims/run1816/run.py` (`EDG`, source-to-sink BFS).

## Searched first
- `.venv/bin/python scripts/registry.py find "conjugate"` (`116` hits) and `.venv/bin/python scripts/seen.py "source sink"` (`0` lines) / `.venv/bin/python scripts/seen.py "256 orientations"` (`82` hits including `CRY-255`, `CRY-967`, `CRY-973`).
- Found in `run 1816`: all `256` affine Coxeter elements `c'` in `W(E9)` (`12 × 12` matrices) are reached from outward `c` by source-to-sink flips `c' = s_k c s_k` (`k ∈ {1..9}`), giving explicit `W(E9)` conjugators `U`.
- NOT yet isolated for Lean: explicit `W(E8)` simple-reflection words `g_ord` (`s_1..s_8` only, no `s_0`) verifying `g_ord W_ord g_ord^{-1} = W_outward` and `g_ord b_ord = ±b_outward` for all `256` entries of `NoFamilySafeTickFrame.entries256`.

## Predictions (written BEFORE running)
- **P1 (1.0):** All `256` entries `ord` of `NoFamilySafeTickFrame.entries256` have pairwise distinct `8`-join orientation bit-vectors (`256` bijecting onto `{0,1}^8`), AND all `256` matrices `W_ord` are pairwise distinct (`256`, matching `C1` and `run 1816`).
- **P2 (0.99):** Since the linear part of `s_0` (node `9`) on `E8` is `s_theta ∈ W(E8)`, replacing every `9` in a source-to-sink conjugation path by an explicit `W(E8)` word for `s_theta` produces an explicit finite word `g_ord` in `{1..8}` such that `g_ord W_ord g_ord^{-1} = W_outward` identically over `ℤ` for all `256` orientations (`0` failures).
- **P3 (0.95):** For each `ord`, `g_ord b_ord = ±b_outward` (in fact `+b_outward`, or `-b_outward` if `s_theta` changes orientation of `b` — let's check both `g_ord b_ord = +b_out` vs `-b_out`!).

## Results
- Script: `sims/batch10/ThreeUnprovedLinks/run.py` -> exit 0, `results.json` & `output.txt`.
- `n_entries = 256`, `n_unique_orientations = 256`, `n_distinct_W_ord = 256`.
- `theta_word (0-based E8, len 57)` represents `s_theta ∈ W(E8)` in `{0..7}`.
- `all_256_reached_by_source_sink = True (max E9 flips = 30)`.
- `all_256_conjugate_in_W_E8_to_outward = True (max E8 word len = 127)`.
- `b_image_sign_counts = {'+1': 256}` (`G * b_ord = +b_out` for EVERY orientation).

## Predictions scored
- **P1:** PASS (`256` unique orientations, `256` distinct `W_ord` matrices).
- **P2:** PASS (`256/256` conjugate to outward `W_out` via explicit `W(E8)` words of length `≤ 127`).
- **P3:** PASS (`256/256` give `+b_out`).

## Slips & limits
- Because replacing each `s_0` flip by the `57`-letter `s_theta` word yields words up to length `127` across `256` entries (`~32,000` matrix multiplications if expanded verbatim), B3(b) stays in `sims/batch10/ThreeUnprovedLinks/` while B3(a) (256-orientation bijection & 256 distinct `WOfOrd`) and B3(c) (explicit `16 × 16` `GL32` matrix group isomorphism) go into `Physics/Tick/ThreeUnprovedLinks.lean`.
