# C3: The Tick's Own Complex Unit in the Walk's Bell and Renou Tests

Date: 3 Dec 2026. Folder `sims/batch10/TickAsTheWalksI/`.
Reuses (unedited): `sims/run1839/run.py` (`quarter_turn`, `Wo`), `sims/run1803/lib03.py` (`V_b`, `Lq`, `Rq`), `sims/run1790/renou.py` (`Tval`, `G_AC`, `seesaw`), `sims/run1790/tower.py` (`JL`, `JR`, `Zfb`, `e0`), `sims/batch9/lib_batch9.py` (Reading A & B labels).

## Searched first
- `.venv/bin/python scripts/registry.py find "Renou"` and `find "shared i"`: `CRY-854`, `CRY-857`, `CRY-860`, `CRY-866`, `CRY-874`, `CRY-875`.
- `.venv/bin/python scripts/seen.py "quarter turn"` and `"CHSH"`: `CRY-692`, `CRY-735`, `CRY-100`, `CRY-097`.
- **What CRY-854 / CRY-857 / CRY-860 computed:** `CRY-854` (`run 1790`) rebuilt the Renou et al. (2021) entanglement-swapping functional `T` (two independent sources `AB_1` and `B_2C`, Alice 3 settings, Charlie 6 settings, Bob 4-outcome Bell measurement). With the tower's own pair `ψ = (e_0 ⊗ f_0 + e_1 ⊗ f_1)/√2` and real link operators `Z, J_L Z, J_R Z`, real composition gives `4 + 2√2 ≈ 6.828` (general real see-saw reaches `4√3 ≈ 6.928`, published real bound `≈ 7.66` *from memory*), whereas assuming **one shared scalar `i` for all walkers** (`CRY-857`) yields `Y = i J` and reaches **`6√2 ≈ 8.485`** (complex quantum theory). `CRY-860` (`run 1793`) noted that `J_can = A(-A^2)^{-1/2}` (`A = (V - V^T)/2`) is the quarter turn of time, absent only on eigenvalues `±1`.
- NOT found: substituting the tick's own `J_tick = A(-A^2)^{-1/2}` (from `w^` on E8's 248 states, restricted to a 16-state subspace holding the electron's 10-cycle) into the walk's CHSH and Renou tests.

## Predictions (written BEFORE running)
- **P1 (0.9):** In Reading A, the electron (`L`, `Q = -1`, `f = -3`) has 10 roots forming a single `10`-cycle of `W` (or two `5`-cycles? Wait: `f = -3` has `2` roots per `L = 10` cycle? Let's check: `L` has `20` roots total, `10` with `Q = -1` and `10` with `Q = 0`; in `run 1837` `f = ±3` cycles had `L = 10`, sign `-1`), with eigenvalues `exp(2πi k/60)` for `k ∈ {3,9,15,21,27,33,39,45,51,57}` — NONE at `k = 0` or `k = 30`, so `J_tick` IS well-defined (`J_tick^2 = -1`) on the 10-cycle! In Reading B (`lib_hinge` `matter(e)`), under `W` vs under `H_0`, let's check whether any electron root hits `k ∈ {0, 30}` (only 2-cycles or fixed points hit `0, 30`).
- **P2 (0.95):** `J_tick` is **NOT** one shared scalar `i` for all walkers (`CRY-857`). In the `w^` eigenbasis `J_tick` acts as `i sign(sin(2πk/60))` — it is a real, state-dependent (mode-dependent) antisymmetric operator on each walker's real subspace, whose sign flips between `+k` and `-k` (`60 - k`).
- **P3 (0.85):** For a single walker pair on a 2-plane where `J_tick^2 = -1` (or an 8-dim / 16-dim block where `J_tick` commutes with the step/observable pair `(Z, J Z)` vs doesn't): if `J_tick` is used as a real per-walker operator (`R'` composition, real tensor product, no central scalar `i`), CHSH still reaches `2√2 ≈ 2.828` (when `Z` anticommutes with `J_tick`), while the Renou functional stays in **real** quantum theory (`≤ 4√3 ≈ 6.928` or `4 + 2√2 ≈ 6.828`, strictly below `6√2 ≈ 8.485`), UNLESS an additional identification equating `J_tick` across independent walkers and sources is put in (turning it back into `CRY-857`'s central `i`).
- **P4 (0.8):** If the 16-state subspace includes any `k = 0` or `k = 30` mode (e.g. a Cartan state or `2`-cycle), `J_tick = 0` on that subspace (`J_tick^2 = -P` with `rank P < 16`), so `J_tick` is undefined as a complex unit there.

## Results
- Script: `sims/batch10/TickAsTheWalksI/run.py` -> exit 0, `results.json` & `output.txt`.
- `k0_singular_dims_Wh = 18`, `k0_singular_dims_H0 = 18` (248-dim `w^` has 18 singular dims at `k ∈ {0, 30}`).
- `is_J_tick_scalar_i = false`: `J_tick_action_on_modes = "i * sign(sin(2 * pi * k / 60)) on frequency k/60 (0 on k=0, 30)"` (`j_tick_equals_i_sgn_sin_resid ≈ 6.45e-15`).
- Reading A electron (`L, Q=-1`, `10` roots) sits cleanly in two `10`-cycles (`[10, 10]` of `W`, zero singular modes). Reading B `matter(e)` (`4` roots) sits in `[10, 10, 10, 10]` under `H0` (`0` singular modes), and `[5, 6, 10, 15]` under `W` (so `e[1], e[4]` touch `k=0` under `W` while `e[3]` sits in a `10`-cycle).
- **Nonsingular 16-dim subspaces** (`reading_A_nonsingular_16`, `reading_B_H0_16`, `reading_B_W_16`):
  - `chsh_walk_baseline = 2.82842712474619`, `chsh_with_J_tick = 2.828427124746197` (`2√2`).
  - `renou_walk_shared_i = 8.485281374238564` (`6√2`), `renou_tick_per_walker_natural_Rprime = 4.242640687119279` (`3√2`, matching `sims/run1790/D.out`), `renou_tick_per_walker_real_seesaw = 6.928203230019777` (`4√3 < 6√2`).
  - `opposite_freq_sign_Jopp_Y_comm_norm = 2.0`: if one walker uses `+k` and another `-k`, `J_tick` flips sign, failing the central `i` adoption.
- **Singular 16-dim subspace** (`reading_A_with_singular_16`, `10`-cycle + two `3`-cycles including `k=0`): `n_singular_dims_in_16 = 2`, so `J_tick` has zero eigenvalue there and is undefined as a complex unit (`chsh_with_J_tick = null`, `renou_tick_* = null`).

## Predictions scored
- **P1:** PASS (Reading A electron in `[10, 10]`, Reading B in `[10, 10, 10, 10]` under `H0` and `[5, 6, 10, 15]` under `W`).
- **P2:** PASS (`is_J_tick_scalar_i = false`; acts as `i sign(sin 2πk/60)`).
- **P3:** PASS (`CHSH = 2√2`; `Renou` with real per-walker `J_tick` gives `3√2` with natural `R'` pair and `4√3` under real see-saw, never `6√2` unless a shared central `i` across walkers/sources is additionally identified).
- **P4:** PASS (`reading_A_with_singular_16` has `n_singular_dims_in_16 = 2`, `J_tick` undefined on `k=0, 30`).

## Slips & limits
- Numerical checks (`float64` eigendecomposition, residual `~6.5e-15`, `seesaw` numerical maximum `4√3` within `2.6e-10`).
- Even on nonsingular frequency subspaces, `J_tick` is a per-mode real operator (`±J` across opposite frequency pairs), NOT `CRY-857`'s central scalar `i`.
