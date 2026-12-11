# Run 1576 Lab Notes: Wave 22A (Pre-Registered Trial #4, Phase 1: E9 Chiral Reading-Bit Walk, Light Cone, and Waves)

## Open Debt #1 Notice (Mandatory)
The step from the One (`1`, `0`, whole ticks) to `E_8` is **NOT solid**; it is the biggest open debt of the entire project. This run starts from the clean-crystal `E_8 / E_9` tower (`tower/e8.py`, `tower/stack.py`, `Physics/Stack/Weil16.lean`, `Physics/Stack/HalfSteps.lean`, `Physics/SpaceTime/TitsShift.lean`, `sims/run1506/run.py`, `sims/run1573/run.py`).

## Searched first
1. `registry.py find`: carried from Trial #1 (`CRY-266`, `CRY-075`) plus `CRY-262` (reading bit: five-first `D_9^+ = G_9 o F_9` vs four-first `D_9^- = F_9 o G_9`), `CRY-319` (`Weil16.lean`: 16D `SO(16)` Weil spinors `U_0..U_8`, `PF16`, `U_6` Bourbaki / 0-based `U_5` as sole `PF16` mixer, `U_{D9}^{30} = I`).
2. `seen.py` and `notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md`: Trial #1 (`sims/run1573`) showed bare Tits `N_{G9} N_{F9}` has strict cone `c_outer = 2`, exact asymptotic front speed `c_front = 6/30 = 1/5` frames/tick, linear dispersion, and no branching (`V = 0`), while coherent mirror-splitting `W_{G9} W_{F9}` trapped the wave (`alpha = 0.345..0.353`, `99%` inside `|n| <= 3` at `t = 120`, `V_max = 8.7e-5` at `d = 3`). Trial #4 tests coupling the machine's own directed reading-bit pair `(D_9^+, D_9^-)` to `P_F = +-1` using only the machine's own 16D spinor tick `U_{D9}` (no arbitrary coin).

## What is put in (Explicit Put-In Ledger)
1. **Open Debt #1 (`One -> E_8`):** `E_8` Cartan matrix, Bourbaki node order `1..8` (0-based `0..7`), closing node `9` (0-based `8`, root `-theta`, the ninth mirror / closing seam), and `E_9` stack coordinates `(r, n)` (`of_pair(r, n) = r + n * delta`).
2. **Reading-bit / chirality binding (EXPLICITLY PUT IN):** Binding the machine's own reading bit (`D_9^+ = G_9 o F_9` five-first vs `D_9^- = F_9 o G_9 = (D_9^+)^{-1}` four-first, `CRY-262`) to the 16D `SO(16)` matter-parity chirality `P_F = +-1` (`PF16` in `Weil16.lean`, `CRY-319`) via `S_chiral = (D_9^+ x Pi_+) + (D_9^- x Pi_-)` where `Pi_+- = (I +- PF16) / 2`, together with the `l^2` amplitude norm.
3. **Zero arbitrary coin matrix:** The spinor step is strictly the machine's own 16D Weil tick `U_{D9} = U_{G9} U_{F9}` from `Weil16.lean` (`U_k = (weilSign[k] * I + hatT_k) / sqrt(2)`, `weilSign = [+1,-1,-1,+1,-1,+1,-1,+1,+1]`, where Bourbaki `U_6` / 0-based `U_5` in `G_9` is the sole `P_F` mixer). Full walk: `W_chiral = (I x U_{D9}) o S_chiral`.
4. **Control variants tested alongside:**
   * Geometric shift `D_9^+, D_9^-` vs Tits-signed exact inverse `N_{G9} N_{F9}, (N_{G9} N_{F9})^{-1}` (loop gauge) vs Tits-signed reversed word `N_{G9} N_{F9}, N_{F9} N_{G9}` (loop gauge).
   * Sole-mixer coin `W_chiral_U5 = (I x U_5) o S_chiral` and reverse operator order `S_chiral o (I x U_{D9})`.
5. **Zero comparisons with measured physical values anywhere.**

## Pre-run Predictions (written BEFORE running `run.py`)
* **P1 (Algebraic checks on `Weil16` and `D_9` orbits):**
  * `[PF16, U_k] = 0` for all `k != 5`, while `U_5` mixes `V_+ <-> V_-` with exact entry magnitude `1/sqrt(2)` (`50%` chirality-flip weight: `4/8` per subspace), and `U_{D9}^{30} = I` identically in exact `Q(sqrt(2))`.
  * `D_9^+ = G_9 o F_9` partitions the `240` roots into `22` closed orbits (lengths `L in {2, 3, 5, 6, 10, 15, 30}`), every orbit is invariant under both `D_9^+` and `D_9^- = (D_9^+)^{-1}`, and `(N_{G9} N_{F9})` vs `N_{F9} N_{G9}` has `112/240` sign differences relative to `(N_{G9} N_{F9})^{-1}` because `N_k^2 != I` on `112` / `128` roots.
* **P2 (Unitarity, norm conservation, and linearity):**
  * Across `t = 0..200` and all `k`-space Bloch blocks, `l^2` norm error and linear superposition error are `<= 1e-13` for all walk variants (Geometric, Tits-inverse, Tits-rev-word, `U_5`-only, reverse operator order).
* **P3 (Strict causal cone and topological top speed bound):**
  * Strict causal bound `c_outer <= 2` frames/tick (`0` amplitude identically outside `|n| <= 2t`).
  * Exact asymptotic front speed satisfies `c_front <= |Delta_n_orbit| / L <= 1/5 = 0.2` frames/tick on every orbit (proven `by hand` from orbit winding conservation: any closed path on an `L`-cycle shifts `n` by `w * Delta_n_orbit`), strictly below `1/5` when `U_{D9}` mixes `V_+ <-> V_-`.
* **P4 (Breaking Trial #1b's trapping: ballistic spreading on nonzero-drift orbits):**
  * On every nonzero-drift orbit (`Delta_n_orbit != 0`, especially max-drift `|Delta_n_orbit| / L = 1/5` with `L = 5`, medium `1/6`, `2/15`, `1/10`, `1/15`, and `1/30`), `W_chiral` breaks Trial #1b's `alpha ~ 0.35` trapping and produces **ballistic** spreading: log-log slope `alpha >= 0.95` (target `1.00`) over `t in [30, 200]`, with `> 90%` of probability outside `|n| <= 3` at `t = 120` and `t = 200` (for the fast `1/5` orbit) and `q99(t) / t` converging to `v_{g,max} <= 1/5`.
  * On zero-drift orbits (`Delta_n_orbit = 0`, `L = 2, 3, 5`), all Bloch bands are strictly flat (`v_g == 0` identically) and `n(t)` stays permanently bounded (`alpha = 0`, `0%` outside `|n| <= 4` for all `t`).
* **P5 (Exact Bloch dispersion, `v_{g,max}`, and Dirac/mass-gap structure):**
  * For Geometric and Tits-inverse walks, each orbit of length `L` and drift `F` decomposes exactly into `L` independent `16 x 16` blocks `U_{D9} exp(-i theta_q(k) PF16)` with `theta_q(k) = (2 pi q + pi_a + k F) / L`.
  * For `W_chiral_U5`, `U_5` decomposes into `8` identical `2 x 2` blocks giving `cos(omega) = cos(theta) / sqrt(2)`, exact mass gap `pi/4`, `v_{g,max} = (1/5) / sqrt(2) = 0.141421...`, and `16 * 170 = 2,720` ballistic bands (all `F != 0` roots) vs `16 * 70 = 1,120` flat bands (`F = 0` roots).
  * For `W_chiral` with full `U_{D9}`, all `2,720` bands in `F != 0` orbits are ballistic (`max |v_g| > 0.01`) except possibly accidental degeneracies; `v_{g,max}` on the `1/5` orbit exceeds Trial #1b's `0.045` and is bounded by `1/5 = 0.2`; and we test whether linear Dirac-like crossings (near-zero mass gaps) or gapped relativistic bands appear.
  * Reversing operator order `S_chiral o (I x U_{D9})` leaves Bloch eigenvalues and `v_{g,max}` identical; Tits-inverse gives identical `v_{g,max}` to Geometric.
* **P6 (Strong separated two-packet interference):**
  * Launching two localized packets at `n = -d` and `n = +d` (`d = 3, 5, 10`) in the same max-drift (`|F|/L = 1/5`) orbit and evolving to overlap produces strong coherent interference fringes with `V_max > 0.85` (approaching `1.0`) and deep destructive interference (`min/max ratio < 0.1` across relative phase `phi in [0, 2 pi]`), in stark contrast to Trial #1b's `V_max = 8.7e-5` at `d = 3`.

## Results
Executed `python3 <local-path>` (exit code `0`, runtime `59.663 s`). All outputs saved in `sims/run1576/results.json`.

### 1. Algebraic Verification (`Weil16` and `D_9` Orbits)
* **Weil16 (`16D` `SO(16)`):** Verified in exact `Q(sqrt(2))` arithmetic: `U_k^T U_k = I` for `k = 0..8`; `[PF16, U_k] = 0` for all `k != 5`; `U_5` mixes `V_+ <-> V_-` with exact entry magnitude `1/sqrt(2)` and cross-subspace weight `4/8 = 50%`; `[U_i, U_j] = 0` inside `F_9 = {1, 2, 4, 6, 8}` and inside `G_9 = {0, 3, 5, 7}`; `U_{F9}^4 = -I`, `U_{G9}^4 = +I`, `U_{D9}^{30} = +I` (with `U_{D9}^{15} != +-I`, `U_{D9}^{10} != I`, `U_{D9}^6 != I`), and `U_{D9}` has exact `V_+ -> V_-` weight `4.0 / 8 = 50%`.
* **`D_9` Orbit Decomposition (`240` `E_8` roots):** Decomposes into **`23` closed orbits** (every orbit strictly invariant under both `D_9^+ = G_9 o F_9` and `D_9^- = F_9 o G_9 = (D_9^+)^{-1}`):
  * `L=5, F=+-1, S=-1` (`1` each; `|F|/L = 1/5`, `30`-tick drift `+-6`): max-drift orbit `#9` has rep `(0, 0, 0, 1, 0, 0, 0, 0)`.
  * `L=6, F=+-1, S=+1` (`1` each; `|F|/L = 1/6`, `30`-tick drift `+-5`).
  * `L=15, F=+-2, S=+1` (`1` each; `|F|/L = 2/15`, `30`-tick drift `+-4`).
  * `L=10, F=+-1, S=+1` (`2` each; `|F|/L = 1/10`, `30`-tick drift `+-3`).
  * `L=15, F=+-1, S=-1` (`2` each; `|F|/L = 1/15`, `30`-tick drift `+-2`).
  * `L=30, F=+-1, S=+1` (`1` each; `|F|/L = 1/30`, `30`-tick drift `+-1`): `theta` sits in orbit `#7` (`L=30, F=+1, S=+1`, `m0 = 3`).
  * Zero-drift orbits (`F = 0, S = +1`): `L=5` (`4` orbits), `L=3` (`2` orbits), `L=2` (`1` orbit), totaling `28` roots.
  * Tits sign comparison: `N_{F9} N_{G9}` differs in sign from `(N_{G9} N_{F9})^{-1}` on **`112 / 240`** roots (loop gauge).

### 2. Unitarity, Linearity, and Causal Cone (`t = 0..200`, plus `t = 500` asymptotic check)
* **Unitarity & linearity:** Across all orbit classes and walk variants (`t = 0..200`), `max | ||psi_t||^2 - 1 | <= 2.78e-14`; linear superposition error (`t = 1..60`) is **`1.743e-16`**; full-orbit Bloch `M(k)^H M(k) = I` error is `2.23e-16`; `q`-reduction trace error is `1.17e-14`.
* **Strict causal light cone:** `0` cone violations outside `|n| <= 2t` across every run (`c_outer <= 2.0`, attained at `t = 1` by `theta` in `L = 30`; `sup c_outer = 0.333..1.0` for the other orbit reps).
* **Spreading exponent `alpha` & front speeds (`W_chiral` with `U_{D9}`, symmetric `(e_0 + e_8)/sqrt(2)`):**

| Orbit Class | `|F|/L` | `alpha(30..200)` | `alpha(60..200)` | `v_99(200)` | `P(|n|>3)` at `t=120, 200` | `peak_n(200)` |
|---|---:|---:|---:|---:|---|---|
| `L=5, F=1, S=-1` | `1/5` (`0.200`) | **`0.9935`** | `0.9976` | `0.1100` | `79.29%, 86.31%` | `16` |
| `L=6, F=1, S=+1` | `1/6` (`0.167`) | **`0.9937`** | `0.9971` | `0.0950` | `77.08%, 83.50%` | `13` |
| `L=15, F=2, S=+1` | `2/15` (`0.133`) | **`0.9847`** | `0.9931` | `0.0750` | `72.55%, 80.85%` | `10` |
| `L=10, F=1, S=+1` | `1/10` (`0.100`) | **`0.9855`** | `0.9932` | `0.0550` | `61.27%, 75.74%` | `8` |
| `L=15, F=1, S=-1` | `1/15` (`0.067`) | **`0.9552`** | `0.9775` | `0.0400` | `27.00%, 65.09%` | `5` |
| `L=30, F=1, S=+1` | `1/30` (`0.033`) | `0.8506` | `0.9162` | `0.0200` | `0.00%, 12.78%` | `3` |
| `L=5, F=0, S=+1` | `0` | `0.0074` | `0.0110` | `0.0050` | `0.00%, 0.00%` | `0` |
| `L=3, F=0, S=+1` | `0` | `-0.0009` | `0.0153` | `0.0050` | `0.00%, 0.00%` | `0` |
| `L=2, F=0, S=+1` | `0` | `0.0000` | `0.0000` | `0.0000` | `0.00%, 0.00%` | `0` |

* **Walk variants on max-drift `L=5, F=1` orbit and `theta` (`L=30, F=1`), plus `t = 500` asymptotics:**
  * `geom_UD9_max5_sym`: `alpha(30..200) = 0.9935`, `alpha(300..500) = 0.9998`, `P(|n|>3)` at `t=500` is `95.21%` (`v_99(500) = 0.1100`, bimodal `44.85%` left / `50.36%` right).
  * `geom_UD9_max5_vp` (pure `V_+` `e_0`): `alpha(30..200) = 0.9961`, `v_99(200) = 0.1100`, `out3(200) = 84.17%` (asymmetric `mean_n(200) = +5.344`).
  * `tits_inv_UD9_max5_sym`: identical to `geom_UD9_max5_sym` (`alpha = 0.9935`, `v_99 = 0.1100`, `out3(200) = 86.31%`).
  * `tits_rev_UD9_max5_sym` (`N_{F9} N_{G9}`): slower pre-asymptotic rise `alpha(30..200) = 0.9084`, `out3(200) = 76.09%`, `v_99(200) = 0.0950`; reaches `alpha(300..500) = 0.9979`, `out3(500) = 90.49%`, `v_99(500) = 0.0940`.
  * `geom_U5_max5_sym` (sole mixer `U_5`): `alpha(30..200) = 0.9990`, `alpha(300..500) = 0.9999`, `v_99(200) = 0.1450` (`v_99(500) = 0.1420`), `out3(200) = 94.57%` (`97.84%` at `t=500`).
  * `geom_UD9_rev_op_max5_sym` (`S_chiral o (I x U_{D9})`): `alpha(30..200) = 0.9911`, `v_99(200) = 0.1100`, `out3(200) = 86.40%`.
  * `geom_UD9_theta_sym` (`theta`, `L=30`): `sup c_outer = 2.000`, `alpha(30..200) = 0.8457`, rising to `alpha(300..500) = 0.9927`, `out3(500) = 70.43%`, `v_99(500) = 0.0200`.
  * `tits_rev_UD9_theta_sym` (`theta`, `L=30`): `alpha(30..200) = 0.5224`, rising to `alpha(300..500) = 0.9156`, `out3(500) = 13.99%`, `v_99(500) = 0.0120`.

### 3. Exact Bloch Dispersion `omega_a(k)` (`3,840` Bands)
* **1D `theta`-scan (`U_{D9} exp(-i theta PF16)`):** `max |d omega/d theta| = 0.548219`, `min |omega(theta)| = 0.026913` (near `theta ~ -1.97`, avoided crossing, no exact zero-gap Dirac cone). At `theta = 0`, eigenvalues are the 8 primitive-30th-root pairs `+- k * pi / 15` (`k in {1, 2, 4, 7, 8, 11, 13, 14}`), smallest gap `pi / 15 = 0.209440`, with nonzero linear slopes `v_theta in {+-0.083894, +-0.355380}` (massive linear Dirac-like branches).
* **1D `theta`-scan (`U_5 exp(-i theta PF16)`):** `max |d omega/d theta| = 0.707107 = 1/sqrt(2)`, exact mass gap `0.785398 = pi / 4` at `theta = 0` (`v_theta(0) = 0`).
* **Full `3,840` bands across all `23` `D_9` orbits:**
  * Global `v_{g,max} = 0.109644` (from `L = 5, F = +-1`, matching `v_99(500) = 0.1100`; `2.4x` faster than Trial #1b's `<= 0.045`, strictly `< 1/5 = 0.2000`).
  * `v_{g,max}` by orbit drift: `0.109644` (`1/5`), `0.091370` (`1/6`), `0.073096` (`2/15`), `0.054822` (`1/10`), `0.036548` (`1/15`), `0.018274` (`1/30`), `0.0` (`F=0`).
  * Band counts out of `3,840`: **`3,200` ballistic (`max |v_g| > 0.01`), `448` strictly flat (`28` `F=0` roots x `16`), `192` slow dispersive (`0 < max |v_g| <= 0.01`, in `L=15, 30` orbits)**.
  * `Tits-rev` `80 x 80` check on `L=5, F=1` at `k = 0.37`: `max |v_g| = 0.09135`, `rms |v_g| = 0.04231`, `min |omega| = 0.01880`, `68/80` bands with `|v_g| > 0.01`.

### 4. Separated Two-Packet Interference (`d = 3, 5, 10` on `L=5, F=1`)
* **`W_chiral` (`U_{D9}`):**
  * `d = 3`: `t_ov = 197`, frame-summed `V_max = 0.5074` at `n* = 15` (`min/max = 0.3268`), `best_n0_V = 0.4465` at `t = 118`; **channel-resolved `V_chan = 1.000000`** (`t = 21, n = 0`).
  * `d = 5`: `t_ov = 174`, frame-summed `V_max = 0.3128` at `n* = -10` (`min/max = 0.5235`), `best_n0_V = 0.2881` at `t = 198`; **channel-resolved `V_chan = 1.000000`** (`t = 81, n = -2`).
  * `d = 10`: `t_ov = 238`, frame-summed `V_max = 0.6619` at `n* = -11` (`min/max = 0.2034`), `best_n0_V = 0.5121` at `t = 182`; **channel-resolved `V_chan = 1.000000`** (`t = 195, n = -10`).
* **`W_chiral_U5` (sole mixer `U_5`):**
  * `d = 3`: `t_ov = 200`, frame-summed `V_max = 0.9731` (`min/max = 0.0136`), `best_n0_V = 0.9874` (`t = 198`), `V_chan = 1.000000` (`t = 18`).
  * `d = 5`: `t_ov = 199`, frame-summed `V_max = 0.9189` (`min/max = 0.0423`), `best_n0_V = 0.9390` (`t = 200`), `V_chan = 1.000000` (`t = 32`).
  * `d = 10`: `t_ov = 250`, frame-summed `V_max = 0.8278` (`min/max = 0.0942`), `best_n0_V = 0.8822` (`t = 247`), `V_chan = 1.000000` (`t = 65`).

## Failed predictions
1. **P4 (`alpha >= 0.95` and `P(|n|>3) > 90%` over `t <= 200` on ALL `F != 0` orbits):**
   * **Held** on `5/6` nonzero-drift orbit classes for `alpha(30..200)` (`0.9552..0.9937`), **FAILED** on the slowest `L=30, F=1` (`1/30`) orbit (`alpha(30..200) = 0.8506` / `0.8457` for `theta`, `out3(200) = 12.78%` / `19.72%`) and on `Tits-rev` (`0.9084` on `L=5`, `0.5224` on `theta`) over `t <= 200` because `L=30` only completes `6.7` cycles in `200` ticks. (At `t = 300..500`, `L=30` `theta` reaches `alpha = 0.9927`, and `L=5` `out3(500)` reaches `95.21%`.)
   * Also `out3(120, 200)` for `U_{D9}` on `L=5, F=1` is `79.29%, 86.31%` (`< 90%` at `t <= 200`, passing `90%` between `t = 200` and `t = 500`), whereas `U_5` hits `90.80%` at `t = 120` and `94.57%` at `t = 200`.
2. **P5 (flat-band count `1,120`):** Arithmetic slip in pre-registered P5 (`16 * 70 = 1,120`). There are **`28`** `F = 0` roots (not `70`), giving **`448` flat bands** (`28 * 16`) and `3,392` dispersive bands (`3,200` with `|v_g| > 0.01`, `192` with `0 < |v_g| <= 0.01`).
3. **P6 (frame-summed `V_max > 0.85` and `min/max < 0.1` for `U_{D9}`):** **FAILED for frame-summed `P(n)` under `U_{D9}`** (`V_max = 0.5074, 0.3128, 0.6619`; `min/max = 0.3268, 0.5235, 0.2034`), because `U_{D9}` spreads amplitude across all `80` internal `(r, s)` channels whose phases partially average out when summed over `(r, s)`. Per-channel `V_chan` hits **`1.000000`** for all `d = 3, 5, 10`, and sole-mixer `U_5` hits frame-summed `V_max = 0.9731, 0.9189, 0.8278` (`best_n0_V = 0.8822..0.9874`).

## Slips
* P1 copied "`22` closed orbits" from `run1573` lab notes, whereas the exact count of `D_9` orbits is `23` (`1+2+1+4+1+1+1+2+2+1+2+2+1+1+1 = 23`).
* P5 miscounted `F = 0` roots as `70` instead of `28` (`448` flat bands, not `1,120`).
* Initial run1576 draft accidentally pointed `variants` and `interference_two_packet` at `theta_orb` (`L=30, F=1`) instead of `max_drift_orb` (`L=5, F=1`) and ran `80x80` Jacobi on `480x480` (`L=30`), causing a >60s timeout; fixed by separating `max_drift_orb` (`L=5, F=1`) and `theta_orb` (`L=30, F=1`) and deduplicating `-F` in Bloch scans. Also fixed a `KeyError` in `state_prob_by_n` threshold filtering (`1e-30`) during Step 5.

## Limits
Pure Python 3.9.6 stdlib only (`int`/`Fraction`/`Q(sqrt(2))` for `Weil16` and `E_9` orbit identities; `float`/`complex` for time evolution `t <= 200` / `500` and Cayley+Jacobi Bloch eigensolver). `Tits-rev` (`N_{F9} N_{G9}`) `80 x 80` Bloch check evaluated at a single representative momentum `k = 0.37` rather than `201` `k`-points; `L >= 6` Bloch classes checked directly at `11` `k`-points plus the `720`-pt `theta`-scan (`L = 5` checked directly at `201` `k`-points). No Lean proof for the chiral walk dynamics. No comparison with experimental measurements.
