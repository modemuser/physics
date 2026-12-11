# Lab notes: B13 `TheGroupGeneratedByTheTwoTurns`

## Search first (before computing)
1. `.venv/bin/python scripts/registry.py find "group generated W H centraliser"` and `.venv/bin/python scripts/seen.py generated W H 696729600`:
   - `BOT-334`, `CRY-803`, `G048`: `|W(E8)| = 696729600`; `W = s_theta c_8` has order `30` (same for conjugate `H` on `HUB_LESS_8`).
2. `.venv/bin/python scripts/registry.py find "five-clocks W^6 H^6 W^10 H^10"` and `.venv/bin/python scripts/seen.py clock subgroup W^15 H^15`:
   - `G049`: `W^15 = s_gamma`, `H^15 = s_alpha2`; `run 1855` established `⟨W, H⟩ = W(E8)`.

## Test and predictions (written before running)
Reuse `sims/run1857/common.py` (`R, C8, PR, IDX, NEG, Wm, Hm, perm_of`) and verify `THETA8 = (2,3,4,6,5,4,3,2)` and `gamma = ±(1,2,2,3,2,2,1,1)` (`W^15 γ = -γ`, `W γ = -γ`). Note `β_j` lives in `E12` with `E8` projection `-θ` (`CRY-1060`).
1. **Prediction P1 (shortest words up to length 8)**: `⟨γ, α_2⟩ = -1`, so `H^15 = s_{α_2}` and `W^15 = s_γ` map between `±γ` and `±α_2` (and `W`, `H` have short words connecting `{±γ, ±α_2, ±α_5, ±θ}`). We enumerate exact BFS distances in `{W, W⁻¹, H, H⁻¹}` up to word length `8` over all pairs of signed/unsigned named roots.
2. **Prediction P2 (`k = 15`: `⟨W^15, H^15⟩`)**: Since `W^15 = s_γ`, `H^15 = s_{α_2}`, and `⟨γ, α_2⟩ = -1`, `(s_γ s_{α_2})^3 = 1`, so `⟨W^15, H^15⟩ ≅ S_3` (order `6`, Coxeter `W(A2)` acting on `{±γ, ±α_2, ±(γ+α_2)}`).
3. **Prediction P3 (`k = 10`: `⟨W^10, H^10⟩`)**: Both generators have order `3` (fixing `E6(C_A)` and `E6(C_B)` respectively). Either they generate a small finite group (order `3` or `12`, e.g. `A4`) or a larger Weyl subgroup inside `D4` (`C_A` and `C_B` together generate `D4`, order `192`!). We test exact BFS closure.
4. **Prediction P4 (`k ∈ {1,2,3,5,6}`)**: Smaller divisors (`6`, `5`, `3`, `2`, `1`) mix five-clocks or three-clocks with two-clocks and should generate either the full `W(E8)` (`696729600`) or large maximal/finite subgroups well above the BFS cap (`100000` elements -> report exact lower bound `> 100000` and element cycle types), while `k = 30` gives the trivial group `{1}` of order `1`.
5. **Failure condition**: BFS cap (`100000`) hit for any subgroup `⟨W^k, H^k⟩` — then report the cap as a strict lower bound `> 100000` together with small-word samples and generator orders/cycle types.

## Both frames
- Frame A: `W` (`γ = [1,2,2,3,2,2,1,1]`, `C_A`).
- Frame B: `H` (`α_2 = [0,1,0,0,0,0,0,0]`, `C_B`, `α_5`).
- Neutral comparison of the two conjugate Coxeter elements and their clock intersections.

## Observed results (`run.py`, exact 240-root permutation BFS, cap `100000`, exit 0)
- **Named roots & pairing (`P1`)**: True closing root `+gamma = [1,2,2,3,2,2,1,1]` (`W^15 gamma = -gamma`, `W gamma = -gamma`), `+alpha_2 = [0,1,0,0,0,0,0,0]`, `+alpha_5 = [0,0,0,0,1,0,0,0]`, `+theta = [2,3,4,6,5,4,3,2]`, with `⟨+gamma, +alpha_2⟩ = +1` (equivalently `⟨-gamma, +alpha_2⟩ = -1`). Note `ln9.GAMMA0 = [2,3,4,6,4,3,2,1]` is NOT `W^15`-inverted and was not used as `gamma`.
- **Shortest words in `{W, W^-1, H, H^-1}` (`P1` confirmed)**:
  - `+gamma <-> -gamma`: dist `1` (`W`); `+alpha_2 <-> -alpha_2`: dist `1` (`H`).
  - `+gamma -> -alpha_2`: dist `6` (`W^-1 H^-1 W^-1 H^-1 W^-1 H^-1`), `+gamma -> +alpha_2`: dist `7`; symmetric reverse `+alpha_2 -> -gamma`: dist `6` (`H W H W H W`), `+alpha_2 -> +gamma`: dist `7`.
  - `+gamma -> +alpha_5`: dist `5` (`W^-1 H W W H^-1`); `+gamma -> +theta`: dist `5` (`H W W W H^-1`).
  - `+alpha_2 -> +alpha_5`: dist `5`; `+alpha_2 -> +theta`: dist `4` (`W H H W`); `+alpha_5 -> +theta`: dist `4` (`H W H^-1 W`).
  - Note `beta_j` lies in `E12` (outside `E8`), with `E8` projection `-theta` (`CRY-1060`), so `-theta` represents `beta_j`'s `E8` shadow.
- **Divisor subgroups `⟨W^k, H^k⟩` for `k | 30` (`P2` confirmed, `P3` refined, `P4` sharp finite vs infinite boundary)**:
  - `k = 30`: order `1`, `240` joint fixed roots (`rank 8`).
  - `k = 15` (`W^15 = s_gamma`, `H^15 = s_{alpha_2}`): **order `6`** (`W(A2) ≅ S_3`, elem orders `{1:1, 2:3, 3:2}`, `ord(W^15 H^15) = 3`, `|Z| = 1`, `72` joint fixed roots = `E6`, `rank 6`). `P2` confirmed.
  - `k = 10` (the two three-clocks, order `3`): **order `24`** (`SL(2,3) ≅ 2T`, elem orders `{1:1, 2:1, 3:8, 4:6, 6:8}`, `|Z| = 2`, `ord(W^10 H^10) = 6`, `24` joint fixed roots = `D4`, `rank 4`). Notice `P3` had guessed `3` or `12` as small possibilities; exact closure is `24` (`SL(2,3)` acting faithfully on the `D4⊥` orthogonal to the joint `D4`!).
  - `k = 6` (the two five-clocks, order `5`): **order `600`** (`|Z| = 10`, element-order histogram `{1:1, 2:1, 3:20, 4:30, 5:124, 6:20, 10:124, 15:80, 20:120, 30:80}` matching `SL(2,5) × C_5` / `2I × C_5`, `ord(W^6 H^6) = 30`, `0` joint fixed roots).
  - `k = 5` (order `6` generators): **order `144`** (`|Z| = 2`, element-order histogram `{1:1, 2:7, 3:26, 4:24, 6:74, 12:12}` matching `SL(2,3) × S_3`, `ord(W^5 H^5) = 6`, `0` joint fixed roots).
  - `k = 3, 2, 1`: hit BFS cap `100000` (`|G| > 100000`, `0` joint fixed roots; `ord(W^k H^k) = 7, 30, 9` and `ord([W^k, H^k]) = 12, 18, 6`). By `run 1855`, `k = 1` generates all of `W(E8)` (order `696729600`).

