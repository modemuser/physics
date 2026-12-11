# Lab Notes: Run 1574 (Wave 21B, Pre-Registered Trial #2)

Date: 28 Nov 2026
Operator: Machine's own `E_{10}` two bipartite half-steps `(F_{10}, G_{10})` in `10D` Lorentzian/Tits space (Part 2a) and `32D` `SO(32)` Weil spinors + coherent coupled `W_{G10} W_{F10}` on the `E_{10}` real-root graph (Part 2b).
Phase: Phase 1 ONLY (light cone, top speed, and waves that add). Zero comparisons with measured physical constants or values.

## Biggest Open Debt (Stated Plainly)

The step from the One (`1`, `0`, whole ticks) to `E_8` is **NOT solid**; it is the project's biggest open debt. Everything in this run starts from the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/e8.py`, `tower/stack.py`, `Ten.lean`, `WebMotion.lean`, `TitsShift.lean`, `Spinor32AndEuler.lean`).

## Searched First

Pre-run searches were carried out by the coordinator. Files read before writing this script:
1. `tower/e8.py`, `tower/stack.py` (exact `C10`, `DELTA10`, `NEGVEC`, `mirror`, `level`, `frame10`, `xpart`).
2. `sims/run1556/run.py`, `sims/run1558/run.py`, `Physics/Billiard/Spinor32AndEuler.lean` (exact `32D` `T_1..T_{10}`, `U_1..U_{10}` in `SO(32)`, `T32Mask`, `T32Sgn`, order `31` of `U_{W10}`).
3. `Physics/Billiard/Ten.lean`, `Physics/Billiard/WebMotion.lean`, `Physics/SpaceTime/TitsShift.lean` (`CRY-265`, `CRY-266`, `CRY-282` Tits `n10` lift, Lehmer polynomial, Einstein form `(L+f)^2 = 2 x^2 + (L-f)^2 + 2 M^2`).
4. `notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md`, `notes/atlas-stack-web/e10-billiard-and-body-orbits.md`, `notes/atlas-stack-web/motion-read-off.md`, `notes/atlas-stack-web/weil-walks-interference-and-day-entanglement.md`.

## What Is Put In (Explicit Ledger)

1. **`E_8 -> E_{10}` diagram (`tower/e8.py`, `tower/stack.py`):** Open debt from the One. Nodes `0..7` (`E_8`), node `8` (closing node where the stack meets `E_8`), node `9` (tenth node hanging on node `8`).
2. **Machine's own `5 + 5` bipartite split (`Spinor32AndEuler.lean` `CRY-367`):**
   - `F_{10} = {1, 2, 4, 6, 8}` (0-based; Bourbaki `{2, 3, 5, 7, 9}`).
   - `G_{10} = {0, 3, 5, 7, 9}` (0-based; Bourbaki `{1, 4, 6, 8, 10}`).
   - Full tick `D_{10} = G_{10} o F_{10}` (five-first reading bit; reverse `F_{10} o G_{10}` is also tested).
3. **Part 2a (zero extra operator put in):** Bare `10D` reflections `s_k`, Tits double-cover signs `n10` (`TitsShift.lean`), and `CRY-266` coordinate-speed / `H^9` distance / rapidity readings relative to `(0, 1, 1)` (labelled **reading / shape, not a result**).
4. **Part 2b (pure `32D` `SO(32)`):** Exact `T_0..T_9` and `U_k = (I_{32} + T_k)/sqrt(2)` in Basis B (`sims/run1556/run.py`, `Spinor32AndEuler.lean`).
5. **Part 2b (coupled `E_{10}` real-root graph) -- EXPLICITLY PUT IN:**
   - Coherent stay-or-reflect coupling `W_k = (I tensor I + s_k tensor T_k)/sqrt(2)` acting on `l^2(roots) tensor R^{32}` (elevating the classical mirror `s_k` to a `50/50` coherent superposition).
   - Finite graph-distance truncation `d_graph <= D_max` (`#roots` in `[500, 1500]`, with reflecting boundary for long runs up to `t = 35` AND strictly zero-boundary-artifact ticks `t <= T_strict`), supplemented by a dynamically expanded zero-boundary exact infinite-web run for `t = 1..T_inf` (up to root-count budget) so spreading exponent `alpha` and visibility `V` are measured cleanly with zero boundary effects.

## Predictions (Written Before Computing)

- **P1 (Part 2a, quadratic form invariance):** Every single half-step `F_{10}` and `G_{10}` preserves `M^2 = -v^T C_{10} v = 2*L*f - x^2` exactly (0 integer error) on all 10 simple roots, all 240 `E_8` roots, `delta_9`, and the `K_{10}` representatives for `M^2 = 2, 4, 6`.
- **P2 (Part 2a, light cone and speed `v(t)`):** Under `D_{10}^t` (`t = 1..60`):
  - Every timelike body (`M^2 = 2, 4, 6`) stays strictly inside the `10D` light cone (`v(t) < 1` for all `t`, approaching `1` from below).
  - Null vector `delta_9` (`M^2 = 0`) stays strictly on the light cone (`v(t) == 1` identically at every tick with `L + f != 0`).
  - Real roots (`M^2 = -2`) stay strictly outside the light cone (`v(t) > 1` wherever `L + f != 0`, approaching `1` from above).
- **P3 (Part 2a, `H^9` step and rapidity step):** For timelike bodies (`M^2 = 2, 4, 6`), `Delta d_{H9}(t) = arccosh(-pair10(v(t-1), v(t)) / M^2)` is strictly constant for all `t = 1..60` (since `D_{10}` is an isometry) and `>= ln(lambda_Lehmer) = 0.162357612...`, while the rest-frame rapidity step `Delta eta(t)` converges to `ln(lambda_Lehmer)` as `t -> 60`. Reverse order `F_{10} o G_{10} = D_{10}^{-1}` has the same constant `Delta d_{H9}` and same asymptotic `Delta eta -> ln(lambda_Lehmer)`.
- **P4 (Part 2a, Tits double cover):** `N_{F10}` and `N_{G10}` are order-independent within each half; Tits evolution is non-branching (`1 -> 1` ray) with nontrivial `(-1)^{e(t)}` sign flips on `M^2 = 2, 4, 6` and roots.
- **P5 (Part 2b, pure `32D` `SO(32)`):**
  - `U_{F10}` and `U_{G10}` both have exact order `8` (`U^4 = -I_{32}`, `U^8 = +I_{32}`); `U_{D10} = U_{G10} U_{F10}` and `U_{F10} U_{G10}` both have exact order `31`.
  - Pre-registered test of Basis-B branching: because all 5 `F_{10}` generators in Basis B share `T32Mask = 2` (Spinor32AndEuler.lean), we predict `U_{F10}` in Basis B splits a single Basis-B vector into **2** states (NOT `32`), `U_{G10}` splits into **16** states (masks span 4 bits), while full tick `U_{D10}` reaches up to **32** states (if `1 -> 32` is tested on `U_{F10}`, that expectation will FAIL in Basis B!).
  - Two-state interference visibility `V(t)` under `U_{D10}^t` (`t = 1..31`) reaches `1.0` at overlapping steps and returns to `0` at `t = 31`.
- **P6 (Part 2b, coupled `W_{D10}` on `E_{10}` real-root graph):**
  - Exact `l^2` norm conservation (`|norm - 1| < 1e-13`) and linear superposition (`error < 1e-13`).
  - Strict causal bound `d_from_e9(t) <= c_outer * t` (`c_outer <= 10` per tick) with `0` amplitude outside, while `max |Delta L|` and `max |Delta f|` grow faster than linearly with `t`.
  - Ballistic spreading on the infinite web (`alpha` near `1`, roughly `0.85..1.05`, `<d_from_e9(t)>` linear in `t`), and NO full spatial revival at `t = 31` on either the infinite web or the ~1500-root reflecting graph (though finite-size echoes/beats appear on the reflecting graph).
  - Two-packet interference visibility `V(t) > 0.9` in the overlap region when coherent packets from `e_9` and `e_8` meet.

## Results (Observed from `python3 sims/run1574/run.py`, `13.765s`, exit code 0)

Note on run scope: after an initial 8-second run with `T_inf_max = 7`, `T_inf_max` was extended to `12` ticks (`<= 12,000` active-root guard, reached `7,459` roots at `t=12`) and `(e_9, e_7)` interference plus `W_{F10} W_{G10}` (`t=1..6`) diagnostics were added without altering any pre-registered predictions.

### Part 2a: `10D` Lorentzian Half-Steps & Tits Double Cover (`0` extra operator put in)

- **Commuting halves & Lehmer polynomial (`computed`):** Both `F_{10} = {1,2,4,6,8}` and `G_{10} = {0,3,5,7,9}` are mutually commuting 5-mirror sets (`C10[i][j] = 0`). `D_{10} = G_{10} o F_{10}` satisfies Lehmer's exact degree-10 polynomial (`lambda_Lehmer = 1.176280818260`, `ln(lambda_Lehmer) = 0.162357612008`), and reverse order `F_{10} o G_{10} = D_{10}^{-1}` identically.
- **Exact `M^2` invariance (`computed`):** Across all `256` test vectors (`10` simple roots, `240` `E_8` roots, `delta_9`, and `5` `M^2 = 2, 4, 6` `K_{10}` body representatives), every single half-step `F_{10}` and `G_{10}` preserved `M^2 = -v^T C_{10} v = 2*L*f - x^2` with `0` integer discrepancy, and preserved it across all `60` ticks.
- **Light cone, coordinate speed `v(t)`, `H^9` step `Delta d_{H9}`, rapidity step `Delta eta`, and Tits signs (`t = 0..60`, `computed`):**

| Trajectory | `M^2` | `cosh(Delta d_{H9})` (exact, const `t=1..60`) | `Delta d_{H9}` | `v(60)` | `Delta eta(60)` (err vs `ln lambda`) | Tits flips / ones (`60` ticks) |
|---|---:|---|---:|---:|---:|---|
| `M2_1_w9` `(0,1,1)` | `2` | `3/2` | `0.962423650119` | `0.999999997210` | `0.162351956515` (`5.66e-6`) | `20` flips / `26` ones |
| `M4_1_w9_w10` `(0,1,2)` | `4` | `7/4` | `1.158810360430` | `0.999999997380` | `0.162365386995` (`7.77e-6`) | `29` flips / `29` ones |
| `M4_2_w1` `(2,2)` | `4` | `5/4` | `0.693147180560` | `0.999999995548` | `0.162346258091` (`1.14e-5`) | `30` flips / `28` ones |
| `M6_1_w9_2w10` `(0,1,3)` | `6` | `13/6` | `1.408241851...` | `0.999999997727` | `0.162372385631` (`1.48e-5`) | `33` flips / `31` ones |
| `M6_2_w8` `(2,2)` | `6` | `7/6` | `0.569618100037` | `0.999999995671` | `0.162376740125` (`1.91e-5`) | `30` flips / `30` ones |
| `delta_9` | `0` | (null) | (null) | `1.0` (exact at all `t`) | (null) | `28` flips / `29` ones |
| `e_0..e_9` | `-2` | (spacelike) | (spacelike) | `1.000000007820..1.000000425512` | (spacelike) | `28..31` flips |

- **Reverse order `F_{10} o G_{10} = D_{10}^{-1}` (`computed`):** Exact same constant `cosh(Delta d_{H9})` for all `5` bodies (`3/2, 7/4, 5/4, 13/6, 7/6`), `delta_9` keeps `v(t) == 1` identically, and `Delta eta(60)` converges to `ln(lambda_Lehmer)` (e.g., `M6_2_rev`: `0.162359099974`, err `1.49e-6`).
- **Simple-root `L + f = 0` crossings (`computed`):** At `t = 0`, 9 of 10 simple roots (`e_0..e_7, e_9`) have `L + f = 0` (`e_8` has `L + f = 1`), and `e_8, e_9` hit `L + f = 0` at `t = 10` (so `v(t)` is undefined there). At every tick where `L + f != 0`, `v(t) > 1` strictly.

### Part 2b (first half): Pure `32D` `SO(32)` Weil Half-Steps (`computed`)

- **Exact orders:** `U_{F10}` has exact order `8` (`U_{F10}^4 = -I_{32}`); `U_{G10}` has exact order `8` (`U_{G10}^4 = -I_{32}`); `U_{D10} = U_{G10} U_{F10}` and reverse `U_{F10} U_{G10}` both have exact order `31` (`U^{31} = +I_{32}`).
- **Basis-B column support counts:** `U_{F10}` splits `1 -> 2` Basis-B states; `U_{G10}` splits `1 -> 8` Basis-B states; `U_{D10}` splits `1 -> 16` Basis-B states.
- **Two-state interference visibility under `U_{D10}^t` (`t = 0..31`):** Tested on pairs `(0, 1)`, `(0, 2)`, `(0, 16)`: exact `V = 1` (with `8` exact destructive zeros across `16` overlapping entries) at `15` of `30` intermediate ticks (`t = 1..30`), and `V = 0` at `t = 0, 31`.

### Part 2b (second half): Coherent Coupled `W_{G10} W_{F10}` on `E_{10}` Real-Root Graph (`W_k` & truncation PUT IN)

- **Truncated graph (Mode A, `D_max = 36`, `1,465` roots, reflecting boundary):**
  - `d(e_9, e_8) = 2`, `d(e_9, e_7) = 4`.
  - Max `l^2` norm error over `t = 1..35`: `2.998e-14 < 1e-13`.
  - First nonzero boundary amplitude (`> 1e-14`) occurs at `t = 9` (`2.37e-6`), so `T_strict = 8` ticks have strictly zero boundary artifacts (matching infinite-web Mode B to `< 1e-10`).
  - No spatial revival at `t = 31`: `p_origin(e_9, 31) = 0.005467` (compared with `0.005504` at `t = 30`, `0.003009` at `t = 32`), while `<d_from_e9>` reaches `16.295` at `t = 31` and `17.205` at `t = 35`.
- **Exact infinite web (Mode B, zero boundary artifacts, `t = 1..12`):**
  - Max `l^2` norm error: `1.499e-14`; max linear superposition error `||W^t(psi_1 + psi_2) - (W^t psi_1 + W^t psi_2)||`: `1.384e-15`.
  - BFS from `e_9` covered `120,000` roots (complete up to shell `~81`) with `0` missing active roots across all `t = 1..12`.
  - Causal light cone & spreading (`t = 1..12`, launched from `e_9`):
    - `active_roots`: `6, 20, 42, 106, 200, 318, 527, 800, 1145, 1775, 3535, 7459`.
    - `max_d_from_e9(t)`: `3, 7, 11, 15, 17, 21, 28, 34, 40, 48, 57, 66` (strictly `<= 10 * t`; max ratio `max_d / t = 5.50` at `t = 12`, `0` amplitude outside).
    - `<d_from_e9(t)>`: `1.2500, 2.6406, 3.9219, 4.9123, 5.7968, 6.6759, 7.5414, 8.1555, 8.6484, 9.1495, 9.6388, 10.1115`.
    - `sigma_d(t)`: `0.9682, 1.3213, 2.0177, 2.5665, 3.1637, 3.7513, 4.1723, 4.5031, 4.7443, 4.9060, 5.0970, 5.2595`.
    - `max |Delta L|` stayed `2` for `t = 1..11` (`3` at `t = 12`); `max |Delta f|` stayed `2` for `t = 1..10` (`3` at `t = 11, 12`).
    - Power-law fits (`t = 1..12`): `alpha(sigma_d) = 0.7384`, `alpha(<d>) = 0.8199`, `alpha(rms_x) = 0.1055`, `<d(12)>/12 = 0.8426`.
  - Reverse half-step order `W_{F10} W_{G10}` (`t = 1..6`): `active_roots = 4, 18, 40, 98, 200, 318`; `max_d = 2, 6, 10, 15, 17, 20`; `<d> = 1.0, 2.25, 3.4375, 4.4965, 5.2994, 6.2306`.
  - Two-packet interference visibility `V(t)` (`t = 1..12`):
    - `(e_9, e_8)` (distance `2`, both in `|0>_B`): `t = 1` gives `V_max = 0.0` (4 overlap roots with orthogonal spinor vectors); `t = 2..12` gives `V_max = 0.6667` (`t=2,3`) up to **`0.7723`** (`t=12`, `max_destructive = -0.6650` at `t=7`, `-0.5642` at `t=12`).
    - `(e_9, e_7)` (distance `4`, both in `|0>_B`): `t = 1` gives `V_max = 0.0`; `t = 2..12` reaches `V_max = 0.6290` (`t=7`) and `0.5099` (`t=12`).

## Failed Predictions & Surprises (Reported Plainly)

1. **Failed (P5, Basis-B branching counts):** The prompt's `1 -> 32` expectation for `U_{F10}` FAILED in Basis B (`U_{F10}` gives **`2`** states). Our own pre-registered Basis-B predictions for `U_{G10}` (predicted `16`, actual **`8`**) and `U_{D10}` (predicted `32`, actual **`16`**) also FAILED, because in Basis B `T_3` and `T_7` share mask `4` and satisfy `(I + T_3)(I + T_7)/2` = signed permutation (1 nonzero per column), collapsing 1 mask bit.
2. **Failed (P6, `max |Delta L|, max |Delta f|` growth rate over `t=1..12`):** Predicted faster-than-linear growth in `|Delta L|, |Delta f|`; observed **`max |Delta L| <= 3`** and **`max |Delta f| <= 3`** across `t = 1..12` (and even `t = 1..35` on Mode A), because `W_{D10}` routes most amplitude through low-level `E_8 / E_9` root shells first while `d_from_e9` grows to `66`.
3. **Failed (P6, spreading exponent `alpha`):** Predicted ballistic `alpha ~ 0.85..1.05`; observed `alpha(sigma_d) = 0.7384` and `alpha(<d>) = 0.8199` over `t = 1..12` (sub-ballistic, super-diffusive; `<d(t)> - <d(t-1)>` slows from `~1.3` at `t=1..3` to `~0.48` at `t=9..12`).
4. **Failed (P6, two-packet visibility threshold `V > 0.9`):** Predicted `V > 0.9` in overlap region; observed `V_max = 0.7723` for `(e_9, e_8)` and `0.6290` for `(e_9, e_7)` when both packets start in `|0>_B` (and `V = 0` at `t = 1`), because path-spinor entanglement tilts the `32D` spinors arriving from distinct sources.

## Slips & Limits

- **First-pass bug fixed before final run:** In the initial draft of `run.py`, helper `apply_Wk_truncated` skipped sites with `vi == 0` (which would have dropped incoming `j -> i` amplitude) and `build_e10_root_graph_truncated` mutated `dist` before checking the shell budget. Both were replaced by `apply_Wk_truncated_exact` and `build_e10_root_graph_clean` before running and verified against Mode B (`< 1e-10` match on `t = 1..8`).
- **Limits:**
  - `Mode A` reflects off `D_max = 36` starting at `t = 9`, so `t = 9..35` in `Mode A` is finite-graph behavior, not infinite-web behavior.
  - `Mode B` (`t = 1..12`) stops at `7,459` active roots (`12` ticks), so asymptotic `t -> infinity` spreading behavior beyond `t = 12` on the infinite web is not measured here.
  - Basis-B column support counts (`2, 8, 16`) are basis-dependent (spinor basis choice); eigenvalues and orders (`8, 8, 31`) are basis-independent.
  - Phase 1 ONLY: no `1/r` gravity, no `3+1` space-time emergence, and zero comparisons with measured physical values.

