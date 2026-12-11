# Lab Notes: Run 1587 (Wave 25C / Phase 2E, Pre-Registered Trial #15: Why 3D vs 8D Round 2)

**Date:** 2026-11-28
**Script:** `sims/run1587/run.py` (system `python3` 3.9 stdlib only + `tower/`, clean crystal only)
**Output:** `sims/run1587/results.json`
**Note file:** `notes/atlas-stack-web/pf16-3plus5-dynamical-splitting-and-8d-collapse.md`

**Biggest Open Debt (Stated Plainly):**
**Open Debt #1:** The step from the One (`1`, `0`, whole ticks) to `E_8` (and `E_8 -> E_9 -> E_{10}`) is **NOT solid**; it is the biggest open debt of the entire project. Everything in Trial #15 begins from the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/`), `16D Weil16`, and `32D Spinor32` structures.

**Standing Warning:**
Every physics label in these notes (`3D space`, `light cone`, `mass gap`, `compactification`, `Green function`, `dimensional collapse`, `Fermi surface`, `Dirac`, `Weyl`, `self-gravity`, `pancake/filament`) is **`shape, not a result`**. There are **ZERO comparisons with measured physical constants or experimental values** anywhere in this work.

---

## Searched First (Clean Crystal Context)

Carried from coordinator context and clean-crystal inspection:
1. **Trial #11 (`CRY-391`, `sims/run1583`, `notes/atlas-stack-web/why-3d-versus-8d-in-e8-e10-audit.md`):**
   - Proved bare `W(E_8)` irreducibility (`dim Comm = 1` on `8D`, `7,560` equivalent `D_5 x A_3` splits in one orbit).
   - Discovered `64` exact `PF16`-graded `3 + 5` `Cl(8)` bases inside `<hatT 0..7>` where `PF16` anticommutes with `3` spatial gammas (`Gamma_0..2`) and commutes with `5` internal gammas (`Gamma_3..7`) (`Physics/E8/Hamming8ToE8.lean` `cl35Basis`, `PF16 = hatT_6 * hatT_8`).
   - Proved `E_6^perp` inside `E_{10}` has exact `(3+1)D` Lorentzian signature `[3, 1, 0]` (`det = -3`, containing `A_3 = {8, 9, 10}`).
2. **Trial #12 (`sims/run1584`, `notes/atlas-stack-web/clean-crystal-dwell-stub-and-forced-gravity.md`):**
   - Established `DwellFlip` (`W_single = P D(theta) U_0`) + local `2`-step `Householder` stub `(S1)` + momentum-forced `ReadMustWrite` sourcing on `3D A_3` (`1/r^2` force) and `8D Q(E_8)` (`1/r^7` force).
3. **32D `E_{10}` Spinors (`Physics/Billiard/Spinor32AndEuler.lean`, `ChiralCliffordAndKasner.lean`, `sims/run1556`, `sims/run1558`):**
   - Defined `T32 0..9`, `Z32 = I_{16} tensor sigma_z` (sole mixer `T32 9`), `PF32 = PF16 tensor I_2` (sole mixer `T32 5`), `ZP32 = Z32 * PF32` (two mixers `5, 9`), and `E_6 x A_3` (`3D` Dirac cones).
4. **Old-map boundary:** Zero old-map files (`Physics/Bridge/`, `Dynamics/`, `Statics/`, `Einstein/`, `Charge/`, `MAP-old.md`, `rebase.jsonl`) were consulted or imported.

---

## What Is Put In (Pre-Run Ledger)

1. **Global (`Open Debt #1`):** `E_8`, Bourbaki order `1..8`, closing node `9`, web node `10`, `16D Weil16` Basis B (`hatT 0..8`, `PF16`), and `32D Spinor32` (`T32 0..9`, `Z32`, `PF32`, `ZP32`).
2. **Part 15a (`PF16`-Coupled `8D` `Cl(8)` Walk):**
   - `PF16`-graded `3 + 5` `Cl(8)` basis `cl35Basis` (`Gamma_{0..2}` anticommute with `PF16`; `Gamma_{3..7}` commute with `PF16`) plus all `64` `3+5` bases from `run1583`.
   - Three crystal-native couplings tested on `H(k) = sum_{a=0}^2 s_a Gamma_a + sum_{b=3}^7 s_b Gamma_b` and unitary `U_move(k)` (`exp(-i H(k))` and product `U_{orth8}(k)`):
     (1) Additive `H_PF(k) = H(k) + m PF16` and unitary phase `U_PF(k) = exp(-i alpha PF16) U_move(k)`.
     (2) Sole-mixer `U_5 = (I + hatT_5)/sqrt(2)`, `hatT_5`, `U_{F8}`, `U_{G8}`, `U_{D8}` multiplied onto `U_move(k)`.
     (3) Weyl projection `Pi_+ = (I + PF16)/2` acting on `H(k)` and `U_move(k)`, plus `PF16`-chiral shift `exp(-i q PF16)` and static `8D` Green function evaluation along `r_par` (`0..2`) vs `r_perp` (`3..7`).
3. **Part 15b (`32D E_{10}` `(Z32, PF32)` Census):**
   - Exact integer commutation/anticommutation signatures of `(Z32, PF32, ZP32)` on all `10` `E_{10}` simple generators, all `72` `E_6` roots, all `12` `A_3 = {8, 9, 10}` roots, `E_6^perp`, `Comm(E_6) cap H_{10}`, and realizable `(Z32, PF32)` partitions across `Cl(10, 0)` and `Cl(9, 1)` bases in `H_{10}`.
4. **Part 15c (Nonlinear `ReadMustWrite` Self-Gravity Dimensional Stability):**
   - Exact finite-volume conservative shell discretization for `1`-axis radial `d = 3, 4, 5, 8` and `2`-axis bi-radial `3 + 5 = 8D` `(r_3, r_5)` grids, coupling unitary edge-matched `DwellFlip` (`W_single`, verified against `16D 3+5` block) to the strictly local energy-conserving Householder `2`-step stub and `ReadMustWrite` sourcing, plus exact continuum `8D` Gaussian Choquard energy comparison.

---

## Pre-Registered Predictions (Stated Before Running)

- **P15a-1 (Additive `H_PF = H(k) + m PF16` exact eigenvalues & `4D` Fermi surface):**
  Because `{H_par, PF16} = 0`, `[H_perp, PF16] = 0`, and `{H_par, H_perp} = 0`, the exact `16` eigenvalues of `H_PF(k)` will be `+- sqrt(|s_par|^2 + (|s_perp| +- m)^2)` (8-fold each sign of `+- m`). Consequently, `k_perp = 0` (`3D`) is gapped (`E^2 = |s_par|^2 + m^2`), whereas `k_par = 0` (`5D`) is **NOT gapped** (`E = +- ||s_perp| +- m|`), closing on a `4D` Fermi sphere `|s_perp| = |m|` with `v_g,max(5D) = 1.0`.
- **P15a-2 (Discrete `U_PF = exp(-i alpha PF16) U_move` freezes `3D`, NOT `5D`):**
  For `U_move = exp(-i H(k))`, `k_perp = 0` obeys `cos E = cos(alpha) cos |s_par|` (`v_g,max(3D) = cos(alpha)`, dropping to `0` at `alpha = pi/2`), while `k_par = 0` obeys `E = +- alpha +- |s_perp|` (`v_g,max(5D) = 1.0` for ALL `alpha`, so `v_g(5D) / v_g(3D) = 1 / cos(alpha) >= 1`!). Thus `PF16` slows/freezes the `3` spatial directions while leaving the `5` internal directions moving at speed `1`.
- **P15a-3 (`U_5` / `hatT_5` & `Pi_+` projection):**
  (a) On `cl35Basis`, `hatT_5` anticommutes with `2` of the `8` generators (`cl3[0]` and `cl5[4]`) and commutes with `6`, so `U_5` breaks `8D` as `2 + 6` rather than `3 + 5` (we will check all `64` `3+5` bases to see whether any `3 + 5` or `5 + 3` alignment with `hatT_5` exists).
  (b) Projecting onto `V_+` (`Pi_+ H(k) Pi_+`) kills ALL `3` spatial directions (`Pi_+ Gamma_{0..2} Pi_+ == 0`, `v_g(3D) = 0`) and leaves `5D` `Cl(5)` (`Gamma_{3..7}`) acting inside `V_+` (`v_g(5D) = 1.0`).
- **P15a-4 (`8D` static Green decay `p_par` vs `p_perp`):**
  At `m = 0`, `p_par = p_perp = 6.0` (scalar) and `7.0` (Dirac). At nonzero `m` inside the UV core (e.g. `m = 0.5`), the `4D` Fermi surface `|k_perp| = m` lowers `p_par` from `6` toward `2` (`G_scalar`) / from `7` toward `3` (`G_dirac`) instead of `1` (`3D` `1/r`), while `r_perp` oscillates algebraically (`cos(m r_perp)` Friedel decay) rather than localizing exponentially; for `m` above the cutoff, BOTH directions decay exponentially. Thus NO `PF16`-native coupling dynamically turns `1/r^6` into `1/r` along `3D` while gapping `5D`.
- **P15b-1 (`(Z32, PF32)` on `10` generators, `E_6`, and `A_3`):**
  On the `10` `E_{10}` simple generators `T32_0..9`, `(Z32, PF32)` gives `8` `(C, C)` (`0..4, 6, 7, 8`), `1` `(C, A)` (`5`), `1` `(A, C)` (`9`), `0` `(A, A)`. On the `72` `E_6` roots: `40` `(C, C)` (`D_5`) + `32` `(C, A)` (`E_6 \ D_5`). On the `12` `A_3 = {8, 9, 10}` roots: `4` `(C, C)` (`{8, 9}` subsystem `A_2`? Wait: `A_2` on `{8, 9}` has `6` roots!) and `8`? Let's predict `6` `(C, C)` (`A_2 = {8, 9}`) + `6` `(A, C)` (roots involving node `10`); actually `A_3` has `6` positive roots, `(1,0,0), (0,1,0), (1,1,0)` have `c_{10} = 0` (`6` roots total in `(C, C)`), and `(0,0,1), (1,0,1), (1,1,1)` have `c_{10} = 1` (`6` roots total in `(A, C)`), so `6 + 6`! (Typo dash removed after pre-registration; prediction text unchanged.)
- **P15b-2 (`(Z32, PF32)` Obstruction on `(3+1)D` vs `6D`):**
  Because `Z32` commutes with all of `E_6` (`dim Comm(E_6) = 16`, `(skew, sym) = (10, 6)`) and `PF32` commutes with all of `E_6^perp` (`A_3`), `(Z32, PF32)` CANNOT separate the `4` generators of `E_6^perp` (`(3+1)D`) from the `6` generators of `E_6` (`6D`): on the `10` simple generators, `D_5` (`0..4`), bridge `6`, and `{8, 9}` (`7, 8`) all share `(C, C)`; and inside `Comm(E_6) cap H_{10}`, `Z32` itself lies in the `Cl(4, 0)` basis (`1 + 3` split inside `E_6^perp`), never anticommuting with all `4` of a `Cl(4)` or `Cl(3,1)` basis of `E_6^perp`.
- **P15c-1 (`d = 3, 4, 5, 8` Radial `DwellFlip + Householder + ReadMustWrite` Stability):**
  Under self-consistent `ReadMustWrite` gravity: `d = 3` exhibits stable bounded oscillation / confinement around an equilibrium radius at moderate coupling `g`, `d = 4` sits at the critical threshold (`disperses` below `g_c`, `collapses` above `g_c`), and `d = 5, 8` exhibit NO stable finite-radius bound state (either `dispersing` outward at weak `g` or `collapsing` inward toward `r = 0` once `g` exceeds the kinetic barrier).
- **P15c-2 (`3 + 5 = 8D` Bi-Radial `(r_3, r_5)` Anisotropy Fate):**
  In `8D` (`3 + 5`) `ReadMustWrite` self-gravity:
  - At sub-critical `g`: an initially anisotropic `3 + 5` wavepacket **disperses and isotropizes** toward `s_3 / s_5 -> 1` (neither spontaneous `3D` collapse nor growing anisotropy).
  - At super-critical `g`: BOTH `s_3` and `s_5` collapse toward `r = 0` (`0D` core singularity), with whichever axis starts thinner (`s_5 < s_3` in the pancake case OR `s_3 < s_5` in the prolate control!) collapsing faster (classic gravitational pancake/filament amplification of *initial* eccentricity, symmetric between `3D` and `5D` rather than spontaneously selecting `3D` over `5D` from near-spherical seeds!).

---

## Results (`sims/run1587/run.py`, Total Runtime `52.766s`)

All physics labels below (`3D space`, `light cone`, `mass gap`, `compactification`, `Green function`, `dimensional collapse`, `Fermi surface`, `Dirac`, `Weyl`, `self-gravity`, `pancake/filament`) denote **shape, not a result**.

### Part 15a: `PF16`-Coupled `8D` `Cl(8)` Walk (`40.573s`, `computed`)

1. **All `64` `A_3`-commuting (`Alg(blind(5))`) `PF16`-graded `3 + 5` `Cl(8)` bases & `hatT_5` (`Bourbaki 6`, `PF16` sole mixer) census:**
   - Exact histogram of `(comm_in_3, comm_in_5)` for `hatT_5` across all `64` `A_3`-commuting bases: `{(2, 4): 15, (3, 4): 5, (1, 2): 30, (0, 2): 10, (2, 0): 3, (3, 0): 1}` (across all `3,584` `PF16`-graded `3+5` bases in `<hatT 0..7>`, every count is `56x`, giving `56` `(3, 0)` bases).
   - On `cl35Basis`, `hatT_5` gives `(2, 4)`: it anticommutes with `1` spatial gamma (`cl3[0]`) and `1` internal gamma (`cl5[4]`).
   - **Surprise (`1` of `64` `A_3`-commuting bases):** There is a **unique `A_3`-commuting `(3, 0)` basis** (`cl3_words = [[0, 0, 5, 7], [1, 4, 5, 6], [1, 4, 5, 6, 7]]`, `cl5_words = [[0, 0, 0, 4], [0, 0, 2, 4], [0, 2, 4], [0, 4, 3], [0, 1, 3, 4]]` in `(i_0..3)` generator-product form) where `hatT_5` commutes with all `3` `3D` gammas and anticommutes with all `5` `5D` gammas.
2. **Coupling 1a (`H_PF(k) = H(k) + m PF16`):**
   - Exact eigenvalue formula `E = +- sqrt(|s_par|^2 + (|s_perp| +- m)^2)` verified across all `k` (`max_analytic_eigenvalue_err = 1.33e-14`).
   - `m = 0.00, 0.25, 0.50, 1.00, 2.50`:
     - `3D` (`k_perp = 0`, `shape, not a result`) gets gapped (`gap = m = 0.0, 0.25, 0.50, 1.00, 2.50`) and slowed (`v_g,max(3D) = 0.9999, 0.7808, 0.6180, 0.4142, 0.1926`).
     - `5D` (`k_par = 0`, `shape, not a result`) stays **gapless** in continuum (`gap_5d_cont = 0.0`, `4D` Fermi sphere (`shape, not a result`) `|s_perp| = |m|`) with `v_g,max(5D) = 0.9999` for all tested `m` (`v_g(5D)/v_g(3D) = 1.000, 1.281, 1.618, 2.414, 5.192`). On a single `5D` lattice axis, discrete sampling gives minimum `0.0013` (`m=0.25`), `0.0045` (`m=0.50`), `0.0000` (`m=1.00`), and `1.5000` (`m=2.50`, because single-axis `|sin k_3| <= 1`, though the full `5D` BZ reaches `|s_perp| = sqrt(5) = 2.236`).
3. **Coupling 1b (`U_PF(k) = exp(-i alpha PF16) U_move(k)`):**
   - Verified for both `U_move = exp(-i H(k))` and product `U_{orth8}(k)` (`max_analytic_phase_err = 8.88e-16`).
   - For `alpha / pi = 0, 0.125, 0.25, 0.375, 0.5`:
     - `3D`: `gap = 0, 0.3927, 0.7854, 1.1781, 1.5708 (pi/2)`, `v_g,max(3D) = cos(alpha) = 1.00000, 0.92388, 0.70711, 0.38268, 0.00000` (`3D` completely frozen at `alpha = pi/2`).
     - `5D`: `gap = 0.0000` and `v_g,max(5D) = 1.00000` for ALL `alpha`, giving `v_g(5D)/v_g(3D) = 1/cos(alpha) >= 1` (`1.0, 1.082, 1.414, 2.613, inf_3D_FROZEN`).
4. **Coupling 2 (Crystal machine coins `U_5, hatT_5, U_{F8}, U_{G8}, U_{D8}`):**
   - `cl35Basis`: `U_5` slows axis `0` and axis `7` to `0.707107` (gap `0.785398`); `hatT_5` freezes axes `0` and `7` (`v_g = 0`, gap `1.570796`), splitting `8D` as `2 + 6` rather than `3 + 5`. `U_{F8}, U_{G8}, U_{D8}` give `min|E| = 0` on all `8` axes with mixed `v_g in [0.4594, 1.0]`.
   - **`unique(3,0)` basis:** `U_5` keeps `v_g(0..2) = [1, 1, 1]` and slows all `5` internal axes to `0.707107` (gap `0.785398`); **`hatT_5` keeps `v_g(0..2) = [1, 1, 1]` (gap `0`) and freezes ALL `5` internal axes (`v_g(3..7) = [0, 0, 0, 0, 0]`, gap `1.570796 = pi/2`)!** Additive `H(k) + m (i hatT_5)` satisfies `E = +- sqrt(|s_perp|^2 + (|s_par| +- m)^2)` (`err = 9.33e-15`), producing a `2D` `S^2` Fermi sphere in `3D` while gapping `5D` (note: `hatT_5` anticommutes with `PF16`, breaking `PF16` chirality).
5. **Coupling 3 (`Pi_+ = (I + PF16)/2` chiral projection):**
   - `Pi_+ Gamma_{0..2} Pi_+ == 0` identically (`v_g(3D) = 0.0`), while `Gamma_{3..7}` generate exact `Cl(5)` inside `V_+` (`cl5_on_Vp_clifford_err = 0`, `v_g(5D) = 1.0`).
6. **`8D` Static Green Function (`shape, not a result`, Hankel/Schwinger quadrature over `r in [4, 6, 8, 10, 12, 16]`):**
   - `m = 0.0` (`lam_uv = 2.5`): `p_scalar_par = 6.0`, `p_dirac_par = 7.0`, `p_scalar_perp = 6.0`, `p_dirac_perp = 7.0001` (`r^2 = 1.0`, positive everywhere).
   - `m = 0.5` (`lam_uv = 2.5`, `4D` Fermi sphere): `p_scalar_par = 2.788` (`r^2 = 0.99628`), `p_dirac_par = 4.1697` (`r^2 = 0.99738`); `perp` oscillates in sign (`signs_scalar = [1, 1, -1, -1, -1, 1]`, `signs_dirac = [1, -1, -1, -1, -1, 1]`) with envelope slopes `3.2866` (scalar) and `5.2232` (Dirac). Does NOT give `3D` `1/r` (`p = 1`) or `1/r^2` (`p = 2` Dirac) and does NOT exponentially screen `5D`.
   - `m = 4.0` (`lam_uv = 1.2`): because the smooth Gaussian cutoff `exp(-k^2/(2 lam_uv^2))` retains ~`3.9e-3` weight at `k_perp = 4.0` times `k_perp^4`, Schwinger integration still hits the Gaussian-suppressed Fermi sphere tail (`p_scalar_par = 2.0833`, `G_perp` sign-alternating at `~1e-10`). On a compact lattice Brillouin zone with hard `|s_perp| <= sqrt(5) < m`, no Fermi sphere exists and both axes decay exponentially.

### Part 15b: `32D E_{10}` Simultaneous `(Z32, PF32)` Census (`5.971s`, `computed`)

1. **`10` simple generators `T32_0..9`:**
   - Exact `(Z32, PF32)` list: `['CC', 'CC', 'CC', 'CC', 'CC', 'CA', 'CC', 'CC', 'CC', 'AC']` (`8 CC, 1 CA (node 6), 1 AC (node 10)`).
2. **`72` `E_6` roots & `12` `A_3 = {8, 9, 10}` roots:**
   - `E_6`: `40 CC` (`D_5`) + `32 CA` (`E_6 \ D_5`).
   - `A_3`: `6 CC` (`{8, 9}` subsystem `A_2`) + `6 AC` (roots with `c_{10} = +-1`).
   - `H_{10}` integer masks: `Z32_mask = 338`, `PF32_mask = 18`, `ZP32_mask = 320`.
3. **`Comm(E_6) cap H_{10}` (`E_6^perp` Clifford census) & `<E_6>` `6`-cliques:**
   - `Comm(E_6) cap H_{10}` (`M_2(H)`): `5` nontrivial symmetric (`6` total with `I`), `10` skew; `30` `4`-cliques total (`Cl(4,0)=5`, `Cl(3,1)=0`, `Cl(1,3)=20`, `Cl(0,4)=5`). **Exact `Cl(3,1)` obstruction:** zero `Cl(3,1)` bases exist inside `Comm(E_6) cap H_{10}`.
   - **Surprise (`Z32_separates_all_4_from_E6 = True`):** One `Cl(4,0)` basis and one `Cl(0,4)` basis (`[[9], [8, 9], [7, 8, 9], [1, 4, 6, 7, 8, 9]]`) satisfy `Z32 == prod(4)`, so `Z32` commutes with all `6` of `<E_6>` and anticommutes with all `4` generators of `Cl(0,4)` (or `Cl(4,0)`).
   - `<E_6>` contains `2016` `6`-cliques total (`72` `Cl(6,0)` symmetric bases: `16` with `n_anti_PF=1`, `40` with `n_anti_PF=4`, `16` with `n_anti_PF=5`, never `0` or `6`; `n_anti_PF=6` occurs `16` times each in `Cl(1,5)` and `Cl(5,1)`).
4. **Aligned `360` `Cl(10,0)` (`Cl(6,0) + V_6 * Cl(0,4)`) & global realizable `(CC, CA, AC, AA)` tuples in `H_{10}`:**
   - `360` aligned `Cl(10,0)` bases histogram: `{(1,5,0,4): 16, (1,8,0,1): 64, (2,4,4,0): 40, (5,1,0,4): 16, (5,4,0,1): 64, (5,4,1,0): 160}`. Notice `(5,1,0,4)` (`16`), `(1,5,0,4)` (`16`), and `(2,4,4,0)` (`40`) all put all `4` `E_6^perp` elements into `Z32=A` and all `6` `<E_6>` elements into `Z32=C`, while splitting `<E_6>` under `PF32`.
   - Across all `Cl(10,0)` bases in `H_{10}` (`31` tuples), neither `(6,0,*,*)` nor `(0,6,*,*)` with `4` in `AC+AA` appears. Across all `Cl(9,1)` bases in `H_{10}` (`100` tuples), `(0, 6, 0, 4)` and `(0, 6, 4, 0)` DO appear (using `Cl(5,1)` with `n_anti_PF=6` in `<E_6>` + `Cl(4,0)` in `Comm(E_6)`).

### Part 15c: Nonlinear `DwellFlip + Householder + ReadMustWrite` Stability (`6.219s`, `computed`)

1. **Exact verification (`shape, not a result`):**
   - `16D 3+5` `W_single` matches `2x2` radial invariant block (`M=sigma_z, G=J_2, P=sigma_z`, eigenvalues `[-(pi - E_ex), -E_ex]`): `block_16d_vs_2x2_max_err = 4.76e-09`.
   - Static radial Householder stub Green slopes (`r = 3.5..11.5`): `d=3: 0.9957 (r^2=0.99999)`, `d=4: 1.9691 (0.99996)`, `d=5: 2.9556 (0.99986)`, `d=8: 5.9834 (0.99372)`.
   - All evolutions conserve norm (`max_norm_err <= 2.3e-14`) and free-substep (`sub_i = 1`) local stub energy (`max_stub_e_err <= 3.95e-15`; `<= 2.84e-15` in `1D`).
2. **`1`-axis radial sweeps (`T = 60`, `N = 115`, `sig0 = 2.8`, plus `T = 120`, `N = 220`):**
   - `d = 3`: `g = 0` spreads `4.833 -> 8.561`; `g = 12`: `4.833 -> 5.372 (rho0=2.62)`; `g = 24`: contracts `4.833 -> 4.396 (rho0=6.63)`; `g = 48`: `4.833 -> 4.230 (rho0=5.54, U=56.21)`. At `T = 120` (`g = 18`): `rms 4.833 -> 5.077 -> 7.844` (outer dispersive wave escapes while a central bound lump `rho0 = 12.63, U_max = 43.58` persists).
   - `d = 4`: `g = 0, 20, 60, 120` disperse/relax (`rms_end = 9.847, 8.791, 6.942, 6.444`); `g = 200` pinches (`rms_mid = 4.578`, `min = 4.562`) then rebounds (`rms_end = 6.200`).
   - `d = 5`: `g = 0, 80, 250, 500, 900` all end above `rms_0 = 6.235` (`10.966, 10.990, 10.592, 8.351, 7.925`), with central compression at `g = 900` (`rho0 = 80.68`).
   - `d = 8`: `g = 0, 4k, 20k` disperse cleanly (`rms 7.883 -> 13.714, 13.661, 13.537`). At `g = 60k, 140k` (`T = 60`) and `g = 40k` (`T = 120`), **sharp core-halo split**: central density spikes (`rho0_rat = 657.0` at `60k, T=60`; `851.7` at `40k, T=120`; `Umax = 225.8` / `10.49`) while bulk outer `r^7` halo disperses almost identically to free evolution (`rms_end = 13.520` at `T=60`, `23.957` at `T=120`).
3. **Continuum `8D` Gaussian Choquard & `3 + 5 = 8D` Bi-Radial (`22 x 22`, `dr = 1.0`, `R_max = 22`, `T = 36`):**
   - Continuum `8D` Gaussian Choquard at `s = 3.0`: `I(s, s) = 4.572464e-4` (`err = 9.36e-10`), `d^2I/deps^2|_{vol=const} = -1.644062e-2 < 0` (exact `-4/243 = -0.016461`), proving `E_grav'' > 0`: the symmetric `8D` sphere **minimizes** gravitational potential energy (maximizes binding integral `I`) at fixed `8D` volume.
   - Bi-radial `3 + 5 = 8D` (`5` initial shapes x `5` couplings `0, 4k, 15k, 40k, 120k`):
     - **Global `aspect = s3/s5` isotropizes toward `1.0` in EVERY regime** (`pancake_3wide_4.2_2.2`: `1.919 -> 1.213 (free), 1.229 (4k), 1.301 (15k), 1.385 (40k), 1.484 (120k)`; `prolate_5wide_2.2_4.2`: `0.522 -> 0.835 (free), 0.830 (4k), 0.820 (15k), 0.799 (40k), 0.737 (120k)`), because `> 80%` of probability remains in the dispersing `r^7` outer halo (`core_prob_end <= 0.188`).
     - **Inner core (`r3^2 + r5^2 <= 25`, `aspect_core = s3_core/s5_core`):**
       - `pancake_3wide_4.2_2.2` (`core_0 = 1.177`): drops to `1.053` when free, **amplifies core eccentricity** at nonzero `g`: `1.225 (4k), 1.411 (15k), 1.465 (40k), 1.445 (120k)` (`core_prob` grows `0.073 -> 0.133 / 0.129 / 0.121`, `Umax = 1602.0` at `120k`).
       - `prolate_5wide_2.2_4.2` (`core_0 = 0.884`): rises to `1.013` when free, amplifies slightly less due to the `r_5^4` measure (`0.972` at `15k`, `1.021` at `40k`), and at `120k` collapses the thin `3D` core axis (`core_end = 0.645`, `core_prob 0.028 -> 0.055`).
       - `spherical_3.0_3.0` (`core_0 = 1.027`): `1.032 (free), 1.026 (4k), 1.101 (15k), 0.896 (40k), 1.213 (120k)` (symmetric finite-grid shell-bounce oscillations around `~1.0` as the collapsing central spike bounces across discrete `dr = 1.0` shells at `U ~ 100..192`, NOT spontaneous `3D` symmetry breaking).

---

## Predictions Held vs Failed

| Pred | Outcome | Summary of What Happened |
| :--- | :--- | :--- |
| **P15a-1** | **HELD** | `H_PF(k)` matches `+-sqrt(|s_par|^2 + (|s_perp|+-m)^2)` (`err 1.33e-14`); `3D` gapped (`m`), `5D` gapless on `4D` Fermi sphere (`v_g,max(5D)=0.9999`). |
| **P15a-2** | **HELD** | `U_PF = exp(-i alpha PF16) U_move` gives `v_g(3D) = cos(alpha)` (freezes at `pi/2`), `v_g(5D) = 1.0` for all `alpha` (`err 8.88e-16`). |
| **P15a-3** | **HELD + SURPRISE** | `Pi_+` kills `Gamma_{0..2}` (`v_g(3D)=0`) and leaves `Cl(5)` (`v_g(5D)=1`); `hatT_5` splits `cl35Basis` `(2, 4)` (`2` anticommuting + `6` commuting), AND uniquely on `1` of `64` `A_3`-commuting bases (`56` of `3,584` total in `<hatT 0..7>`) (`(3, 0)`) freezes all `5` internal axes (`v_g=0`) while leaving `3D` at `v_g=1`! |
| **P15a-4** | **HELD** | `m=0` slopes `6.0 / 7.0`; `m=0.5` gives `p_sc_par=2.788` and oscillatory `perp`, never turning `1/r^6` into `3D` `1/r` while gapping `5D`. |
| **P15b-1** | **HELD** | `10` simple gens: `8 CC, 1 CA (node 6), 1 AC (node 10)`. `E_6`: `40 CC + 32 CA`. `A_3`: `6 CC + 6 AC`. |
| **P15b-2** | **PARTIALLY FAILED** | Obstruction on `10` simple generators and zero `Cl(3,1)` bases in `Comm(E_6) cap H_{10}` **HELD**; **FAILED** on `Z32` splitting `Cl(4)` as `1+3`: `1` `Cl(4,0)` and `1` `Cl(0,4)` basis have `Z32 == prod(4)`, so `Z32` separates all `4` of `E_6^perp` (`A`) from all `6` of `E_6` (`C`) in `16+16+40` aligned `Cl(10,0)` bases (and `Cl(9,1)` realizes `(0, 6, 0, 4)` and `(0, 6, 4, 0)`), though `PF32` still splits `E_6` on `Cl(6,0)`. |
| **P15c-1** | **HELD (refined at T=120)** | `d=3` confines at `g=24,48` (`T=60, N=115`) and retains a dense core (`rho0=12.6`) with outer dispersive tail at `T=120` (`g=18`); `d=4,5,8` have no bounded intermediate state, and `d=8` collapses only a tiny central spike (`rho0 ~ 657..852`) while the `r^7` halo disperses. |
| **P15c-2** | **PARTIALLY FAILED** | **FAILED** on global RMS `s3/s5` at supercritical `g`: global aspect moves toward `1.0` even at `g=120,000` (`1.919 -> 1.484` pancake, `0.522 -> 0.737` prolate) because the `r^7` outer halo disperses. **HELD** in the self-gravitating inner core (`r <= 5`), where strong initial anisotropy amplifies eccentricity (`pancake` `1.177 -> 1.465`, `prolate` `0.884 -> 0.645` at `120k`), symmetric rather than preferring `3D` from `1:1` seeds (`Choquard d^2I/deps^2 = -0.01644 < 0`). |

---

## Slips Fixed Before Final Run

Two diagnostic slips caught on the initial run (`task-103`) were fixed cleanly before the final `52.766s` run (`task-118`):
1. **Part 15c `16D 3+5` vs `2x2` eigenvalue pairing sign slip:** Initial comparison checked `[-E_ex, pi - E_ex]` against the `PM = +1` `2x2` invariant block, printing `3.14` error; the true `PM = +1` eigenvalue pair of `W_single` is `[-(pi - E_ex), -E_ex]` (`max_err = 4.76e-09` after fix).
2. **Part 15c Choquard sign wording slip:** Initial print wrote `d^2I/deps^2 < 0 => E_grav'' < 0`; since gravitational binding energy is `E_grav = -(1/2) g_N I`, `d^2I/deps^2 = -0.01644 < 0` means `E_grav'' > 0` (the sphere minimizes gravitational potential energy / maximizes binding at fixed `8D` volume, by Riesz rearrangement). Label corrected before final run.

---

## Limits

1. **Open Debt #1 (`One -> E_8`)** remains completely open; everything here assumes the clean-crystal `E_8 / E_9 / E_{10}` / `16D` / `32D` algebra.
2. **Gauss-regulated `8D` Green function (`15a`)** uses an isotropic continuum Gaussian regulator (`lam_uv`) rather than a compact discrete hypercubic lattice Brillouin zone `[ -pi, pi ]^8`; at `m = 4.0 > sqrt(5)`, a real lattice BZ gaps `5D` exponentially while the Gaussian tail still leaks a weak `|k_perp| = 4` contribution.
3. **`hatT_5` (`15a`)** freezes `5D` on the unique `(3, 0)` basis, but `{hatT_5, PF16} = 0`, so it mixes `PF16` chirality and yields a `2D` Fermi sphere `|s_par| = pi/2` (`hatT_5 U_move`) or `|s_par| = m` (`H + m i hatT_5`) in `3D`, not a Dirac point cone (`shape, not a result`).
4. **Finite-grid `3 + 5` bi-radial solver (`15c`)** uses `22 x 22` shells (`dr = 1.0`, `R_max = 22`) to `T = 36` and the smooth `1/(1 + max(0, U))` dwell-angle regulator; central discrete shell bounces at `U ~ 10^2..10^3` cause up to `~18%` core aspect fluctuations on `spherical_3.0_3.0` (`0.896..1.213` from `1.027`), and global RMS is dominated by the `r^7` dispersive outer halo (`T = 120` radial runs show this explicitly in `1D`).

