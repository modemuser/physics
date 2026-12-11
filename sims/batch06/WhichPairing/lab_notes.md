# B7 `WhichPairing` — Lab Notes

> **Exploration: leads, not results** (`notes/batch6/the reviewer-PROMPT.md`).

## Searched first
- `.venv/bin/python scripts/registry.py find "which pairing 24 pairings 11 = 3 + 1 + 7"` -> 0 hits.
- `.venv/bin/python scripts/seen.py "ReadingWeight"` / `"WhichPairing"` -> 0 hits.
- Inspected `notes/batch4/E16SubStages.md` (`CRY-899`: 30 Fano planes, $11 = 3 + 1 + 7$ orthonormal row $E_1..E_{11}$, Weyl group $W(A_7) = S_8$ and $W(A_{10}) = S_{11}$) and `sims/batch6/DisplacedCopies/run.py` (B2).
- `ls sims/batch6/WhichPairing notes/batch6/WhichPairing.md`: both free.

## Tested, and why
Determine the relationship among the $24$ pairings $\sigma \in S_4$:
(a) Whether different pairings give different still objects in our space or the same one seen through different sets of kinds;
(b) What a union of objects along multiple pairings does (and the minimum covering number to reach all $69$ other kinds);
(c) Whether anything in $E_{16}$'s structure (`11 = 3 + 1 + 7` row of `CRY-899`, the octonion tables / Fano planes containing `ours`, or the link reflections' order) selects one pairing, or whether the pairing is free per object like spin direction.

## Predictions (written BEFORE computing)
1. **(a) Same object in $m=0$, permuted sets of kinds:** In our own copy ($m = 0$), every pairing $\sigma \in S_4$ cuts along the identical world-line $\mathbb{R}\,w_A$ (`x = 0`) and gives identical spatial distance `|x|` (`CRY-919`, `StillShadow.lean`). However, across the $69$ other kinds, different pairings share ONLY the complement `{4,5,6,7}` (`k=0`) in common (any two $\sigma_1 \neq \sigma_2$ differ on at least 2 pairs, giving overlap `1`, `2`, `4`, or `8` other kinds depending on the cycle structure of $\sigma_1^{-1}\sigma_2$!), and in parallel copies $m \neq 0$ (`B2`) $\sigma$ permutes the $4$ tetrahedral space axes $s_{\sigma(i)}$.
2. **(b) Unions of pairings:** Covering all $16$ `k=3` kinds needs $\ge 4$ pairings (each hits 4), while covering all $36$ `k=2` kinds needs $\ge 6$ pairings (each hits 6): exact minimum covering number of all 69 other kinds will be **6 or 7** pairings! In a union, each kind $B$ only sees the subset of pairings that contain $B$ at rest (diluting its signal while the rest streams at $\ge 1/\sqrt{10}\,c$).
3. **(c) Selection by tower structures:**
   - *Link reflections & `11 = 3 + 1 + 7` row (`CRY-899`):* The Bourbaki root chain $\alpha_{10}..\alpha_{16}$ orders $E_4..E_{11}$ linearly (`n_0..n_7`), picking `σ = id` only by arbitrary labelling; the symmetry preserving our 4-link sub-stage `S_A = {0..3}` is $W(A_3) \times W(A_3') \cong S_4 \times S_4$ (`1152` elements), which acts **transitively** on all 24 pairings!
   - *Octonion / Fano tables (`CRY-899`):* If we fix an octonion table with identity $n_0 = 0$ and require `ours = {0,1,2,3}` to be a quaternion sub-stage (1 of the 7 Fano lines), there are **4** Fano planes on `{1..7}` containing line `(1,2,3)` (wait: `30` total Fano planes $\times$ `7` lines / `35` triples = **`6`** Fano planes contain `{1,2,3}`!). For each such Fano plane, multiplication by $e_4$ maps `{1, e_1, e_2, e_3}` to `{e_4, e_5, e_6, e_7}` in a specific pairing — let's compute the exact pairing-to-Fano correspondence! (Even if each Fano plane picks 1 or 4 pairings, nothing in `E16` picks one Fano plane out of the 6, so the pairing stays free!)

## Results, slips, and limits
- Pairwise overlap among the `24` pairings' 15 other kinds (`overlap_vs_id`): `{15: 1, 7: 6, 3: 11, 1: 6}` (determined by fixed points `4 -> 15`, `2 -> 7`, `1 -> 3`, `0 -> 1` or `3`).
- Minimum covering number of all `69` other kinds: **`7`** pairings (`0` covers of size 6 exist; greedy/Latin-4 covers `45/69`).
- Fano / octonion correspondence (`CRY-899`): **`6`** of the `30` Fano planes on `{1..7}` contain `ours = {0,1,2,3}`; each induces `4` pairings (via multiplication by `e_4 in {4,5,6,7}`), giving a **1-to-1 bijection onto all `24/24` pairings** (also matching B3's `even4` Fano criterion `24/24`).
- **Slips (caught during review):**
  1. Prediction 1 predicted overlaps `1`, `2`, `4`, `8` (forgetting `-1` for excluding `ours`) and said different pairings share only `{4,5,6,7}`; actual overlaps are `2^{c(sigma)} - 1 = 15, 7, 3, 1` where `c(sigma)` is the cycle count of `sigma` (`c = 4, 3, 2, 1`).
  2. Prediction 3 wrote `4` Fano planes initially before correcting inline to `6`, and wrote `1152` for the order of `S_4 x S_4` (actual `|S_4 x S_4| = 576`; `1152` is `(S_4 x S_4) rtimes Z_2` stabilizing the bipartition `{0..3} | {4..7}`).
- Limits: combinatorial/symmetry analysis only; dynamic selection tested in B4.
