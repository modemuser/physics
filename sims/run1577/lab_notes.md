# Lab Notes: Run 1577 (Wave 22B, Pre-Registered Trial #5)

Date: 28 Nov 2026
Operator: `E_{10}` Reading-Bit / Chiral Geodesic Walk `W_chiral^{(10)} = (I x U_{D10}) o (S_+ x Pi_+ + S_- x Pi_-)` on the 1D `M^2 = 2` and `M^2 = 4` timelike body geodesics `{D_{10}^n(v_0) : n in Z}` coupled to the `32D` `SO(32)` Weil spinor (`Z_{32}`, `P_{F32}`, and `Z_{32} * P_{F32}` gradings, plus sole-mixer baselines).
Phase: Phase 1 ONLY (light cone, top speed, and waves that add). Zero comparisons with measured physical constants or values.

## Biggest Open Debt (Stated Plainly)

The step from the One (`1`, `0`, whole ticks) to `E_8` (and `E_{10}`) is **NOT solid**; it is the biggest open debt of the entire project. Everything in this run starts from the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/e8.py`, `tower/stack.py`, `Spinor32AndEuler.lean`).

## Searched First

Pre-run searches via `.venv/bin/python scripts/registry.py` and `seen.py` hit sandbox `operation not permitted` on `.venv/bin/python`. Clean-crystal ground truth and prior trial context were read directly from:
1. `the working rules`, `Physics/Billiard/Spinor32AndEuler.lean`, `Physics/Stack/Weil16.lean`, `tower/stack.py`.
2. `notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md` (Trial #2 and Trial #5 pre-registration), `notes/atlas-stack-web/e10-halfsteps-lightcone-speed-and-waves.md`.
3. `sims/run1512/run.py`, `sims/run1556/run.py`, `sims/run1573/run.py`, `sims/run1574/run.py`, `sims/run1575/run.py`.
4. Checked `ls -d sims/run157*` to confirm `sims/run1577` is free.

## What Is Put In (Explicit Ledger)

1. **`E_8 -> E_{10}` diagram (`tower/e8.py`, `tower/stack.py`):** Open Debt #1 from the One (`1`, `0`, whole ticks).
2. **Machine's own `5 + 5` bipartite split (`Spinor32AndEuler.lean` `CRY-367`):**
   - `F_{10} = {1, 2, 4, 6, 8}` (0-based; Bourbaki `{2, 3, 5, 7, 9}`).
   - `G_{10} = {0, 3, 5, 7, 9}` (0-based; Bourbaki `{1, 4, 6, 8, 10}`).
   - Full tick `D_{10}^+ = G_{10} o F_{10}` and inverse `D_{10}^- = F_{10} o G_{10} = (D_{10}^+)^{-1}`.
3. **Pure `32D` `SO(32)` Weil spinor coin (`Spinor32AndEuler.lean`):**
   - Exact `T32 0..9`, `U32_k = (I_{32} + T32_k)/sqrt(2)`, `U_{F10} = U_1 U_2 U_4 U_6 U_8`, `U_{G10} = U_0 U_3 U_5 U_7 U_9`, `U_{D10} = U_{G10} U_{F10}` (exact order `31`, trace `1`).
   - **ZERO arbitrary coin matrix is put in.**
4. **Explicitly PUT IN (Trial #5 chiral geodesic walk):**
   - State space restricted to the 1D timelike body geodesic `{v_n = D_{10}^n(v_0) : n in Z}` (`M^2 = 2` from `v_0 = w_9 = NEGVEC` and `M^2 = 4` from `v_0 = w_9 + w_{10} = NEGVEC + DELTA10`).
   - Binding the machine's own reading bit (`D_{10}^+` moving `n -> n + 1` vs `D_{10}^-` moving `n -> n - 1`) to a built-in `Z_2` grading `P` of the `32D` spinor (`Pi_+ = (I + P)/2`, `Pi_- = (I - P)/2`):
     - `(5a)` `Z_{32} = I_{16} x sigma_z` (sole mixer `U_9` = Bourbaki `U_{10}` in `G_{10}`),
     - `(5b)` `P_{F32} = P_{F16} x I_2` (sole mixer `U_5` = Bourbaki `U_6` in `G_{10}`),
     - `(5c)` product `Z_{32} * P_{F32}` (mixers `U_5` and `U_9`, both in `G_{10}`),
     - plus sole-mixer baselines `(I x U_9) o S_{Z32}` and `(I x U_5) o S_{PF32}`.
   - `l^2` amplitude norm on `l^2(Z) x R^{32}` (or `C^{32}` for complex relative-phase interference).
5. **Readings (`shape, not a result`):** `CRY-266` coordinate speed `v(n)`, `H^9` distance, rapidity `eta(n)` relative to `(0, 1, 1)`, Bloch dispersion `omega_a(k)`, Dirac cones / mass gaps, and wavepacket interference visibility. Zero comparisons with measured physical values.

## Predictions (Written Before Running)

- **P1 (Exact algebra, geodesic invariance, norm, linearity, causal cone):**
  - `U_{D10}^{31} = +I_{32}`, `tr(U_{D10}) = 1`; sole mixer of `Z_{32}` is `U_9`, sole mixer of `P_{F32}` is `U_5`, mixers of `Z_{32} * P_{F32}` are `{U_5, U_9}` (all in `G_{10}`).
  - Along `n in [-300, 300]`, `M^2 = 2 L f - x^2` is identically `2` (`w_9`) and `4` (`w_9 + w_{10}`), coordinate speed `v(n) < 1` everywhere, and `Delta eta(n) -> ln(lambda_Lehmer) = 0.162357612...` as `|n|` grows.
  - All chiral walks conserve `l^2` norm (`err < 1e-12`), obey linearity (`err < 1e-12`), and have strict geodesic causal cone (`0` amplitude for `|n| > t`).
- **P2 (32-band Bloch dispersion `omega_a(k)` and exact symmetries):**
  - By `U(k)^dagger U'(k) = i P`, every band group velocity obeys `|v_g(k)| = |d omega_a / dk| <= 1` everywhere.
  - Because `U(0) = U_{D10}` has order `31` and trace `1`, at `k = 0` the 32 eigenphases are `{2 pi m / 31 : m in -15..15}` with `0` appearing with multiplicity `2` and each `m != 0` with multiplicity `1` (since `1 + sum_{m=0}^{30} e^{2 pi i m / 31} = 1`). At `k = pi`, `U(pi) = -U_{D10}` shifts all 32 eigenphases by `pi`.
  - Because `U_{D10}` and `Pi_+-` are real, `U(-k) = conj(U(k))`, forcing exact `omega(-k) = -omega(k)` (mod `2 pi`) band pairing at every `k`.
  - We predict all 32 bands in (5a), (5b), (5c) are dispersive (0 flat bands), `v_{g,max} < 1` (in `[0.5, 0.99]`), and the 2-fold degenerate `omega = 0` mode at `k = 0` forms a gapless Dirac-like linear crossing at `(k = 0, omega = 0)` (with nonzero slope `+-v_0`, unless `P` projects to zero on that 2D eigenspace).
- **P3 (Direct time evolution `t = 0..250`, ballistic spreading & geodesic mapping):**
  - Over `t in [40, 250]`, `sigma_n(t) ~ t^alpha` will be **ballistic `alpha = 1.00`** (`+-0.02`) for (5a), (5b), and (5c) from localized initial states (`|e_0>`, `Pi_+` eigenstate, symmetric superposition).
  - Front speed `q99(t)/t` will approach `v_{g,max}` from below (within `~0.03` by `t = 250`).
  - Mapped onto the `M^2 = 2` and `M^2 = 4` `H^9` geodesics, `<v>(t)` and `q99_v(t)` stay strictly `< 1` and approach `1`, while `<eta>(t) / t` approaches `<|v_g|> * ln(lambda_Lehmer)` (`<= v_{g,max} * ln(lambda_Lehmer)`) and `q99_eta(t) / t` approaches `v_{g,max} * ln(lambda_Lehmer)`.
- **P4 (Separated two-packet interference `d = 5, 10, 20`):**
  - Sweeping relative phase `phi in [0, 2pi]` between packets launched at `n = -d` and `n = +d`, total site probability fringe visibility `V_site,max` reaches `-> 1.0` (`> 0.90`, and single-spinor-component visibility reaches `1.000`) with deep destructive cancellations once the causal cones overlap (`t >= d`).

## Results (Observed from `python3 sims/run1577/run.py`, `83.328s`, exit code 0)

### Task 1: Exact `32D` `SO(32)` Algebra & Sole Mixers (`computed`)
- `U_{D10} = U_{G10} U_{F10}` has exact integer-verified order `31` (`S_{D10}^{31} = 32^{31} I_{32}`), `tr(U_{D10}) = 1` (`tr(S_{D10}) = 32`), and `16` nonzeros per row in Basis B.
- Sole mixer of `Z_{32}` among `U_0..U_9`: **`U_9`** (Bourbaki `U_{10}`, in `G_{10}`).
- Sole mixer of `P_{F32}` among `U_0..U_9`: **`U_5`** (Bourbaki `U_6`, in `G_{10}`).
- Mixers of `Z_{32} * P_{F32}`: **`{U_5, U_9}`** (Bourbaki `{U_6, U_{10}}`, both in `G_{10}`).

### Task 2: Exact `M^2 = 2` and `M^2 = 4` Geodesic Chains `n in [-300, 300]` (`computed`)
- Verified `D_{10}^-(D_{10}^+(v_n)) == v_n` and `M^2 = 2 L f - x^2` constant (`2` for `NEGVEC`, `4` for `NEGVEC + DELTA10`) at all `601` sites `n in [-300, 300]`.
- Exact coordinate speed `v(n) < 1` at every site:
  - `M^2 = 2`: `v(0) = 0`, `v(+-1) = 0.7453559925`, `v(+-10) = 0.968245836552`, `1 - v(+-50) = 7.177e-8`, `1 - v(+-100) = 6.380e-15`, `1 - v(+-200) = 5.042e-29`, `1 - v(+-300) = 3.985e-43`; `eta(+-300) = 49.160919`, `Delta eta(+-300) = 0.162357612` (`= ln(lambda_Lehmer)`).
  - `M^2 = 4`: `v(0) = 1/3`, `v(+1) = 0.707106781187`, `v(-1) = 0.824621125124`, `1 - v(+100) = 5.990e-15`, `1 - v(-100) = 5.377e-15`, `1 - v(+300) = 3.741e-43`, `1 - v(-300) = 3.358e-43`; `eta(+300) = 49.192439`, `eta(-300) = 49.246452`, `Delta eta(+-300) = 0.162357612`.
- Because `D_{10}^{-1}` shares the Perron eigenvalue `lambda_Lehmer`, `eta(n) ~ |n| * ln(lambda_Lehmer)` grows linearly in BOTH `+n` and `-n` directions.

### Task 4(a)-(d): Chiral Geodesic Walks `(5a)`, `(5b)`, `(5c)` and Sole-Mixer Baselines (`computed`)

1. **Norm, linearity, causal cone (`computed`):**
   - `max |norm - 1| <= 8.88e-16` for `(5a, 5b, 5c)` (`<= 4.49e-14` for baselines) across all `250` ticks.
   - `max linearity error <= 1.25e-16` (`t = 1..25`).
   - `max causal leak` (`|n| > t`): **`0.0` identically** for all models.

2. **Exact 32-band Bloch dispersion (`401` `k`-points in `[-pi, pi]`, `computed` + `by hand`):**
   - Exact `k = 0` eigenphases match `2 pi m / 31` (with `0` multiplicity `2`) to `8.88e-16`; `U(k + pi) = -U(k)` to `< 8.5e-15`; time-reversal `omega(-k) = -omega(k)` to `< 8.2e-15`.
   - `0` flat bands, `32` dispersive bands in all 5 models (`|<psi|P|psi>| <= 1` everywhere).

| Model | `v_{g,max}` (at `k`) | `mean |v_g|` | `rms v_g` | `k = 0, omega = 0` slopes | Exact crossings | Same-`k` `+-omega` err | Min nonzero gap |
|---|---:|---:|---:|---|---:|---:|---:|
| `5a_Z32` | `0.394031` (`1.7821`) | `0.128289` | `0.156002` | `[-0.1502211, +0.2147372]` (`(1 +- 4*sqrt(2))/31`) | `5` (`k = 0, +-pi/2, +-pi`) | `0.1939` | `0.005735` |
| `5b_PF32` | `0.420792` (`-2.5926`) | `0.131301` | `0.160307` | `[-0.2147372, +0.1502211]` (`(-1 +- 4*sqrt(2))/31`) | `5` (`k = 0, +-pi/2, +-pi`) | `0.1571` | `0.029886` |
| `5c_Z32_PF32` | `0.468367` (`2.2062`) | `0.148636` | `0.186174` | `[-0.1502211, +0.2147372]` (`(1 +- 4*sqrt(2))/31`) | `28` (`k = 0, +-pi/4, +-3pi/4, +-pi`) | `0.2611` | `0.004968` |
| `base_U9_Z32` | `0.707107` (`1/sqrt(2)`) | `0.499987` | `0.541196` | `[]` (gapped `pi/2` at `k=0`) | `30` (`k = +-pi` only, `16`-fold) | `8.89e-16` | `1.570796` (`pi/2`) |
| `base_U5_PF32` | `0.707107` (`1/sqrt(2)`) | `0.499987` | `0.541196` | `[]` (gapped `pi/2` at `k=0`) | `30` (`k = +-pi` only, `16`-fold) | `7.78e-16` | `1.570796` (`pi/2`) |

   - **Follow-up exact algebraic discoveries (`computed`):**
     - Verified by exact rational projector `Q_0 = (1/31) sum_{m=0}^{30} U_{D10}^m`: `tr(Q_0 P Q_0) = +2/31` (`Z_{32}`, `Z_{32} P_{F32}`) and `-2/31` (`P_{F32}`), with `det(Q_0 P Q_0|_{V_0}) = -1/31`, proving the `k = 0, omega = 0` Dirac slopes are **exactly** `(1 +- 4*sqrt(2)) / 31` and `(-1 +- 4*sqrt(2)) / 31`!
     - Verified by exact integer matrix powers: **`(U_{D10} P)^{31} = +I_{32}`** for ALL THREE `P in {Z_{32}, P_{F32}, Z_{32} P_{F32}}`, explaining why `U(+-pi/2) = +-i (U_{D10} P)` reproduces the exact `31`-cycle spectrum shifted by `+-pi/2` and forces exact crossings at `k = +-pi/2`!
     - Verified for `(5c)` at `k = +-pi/4, +-3pi/4`: **`U_{5c}(pi/4)^{24} = +I_{32}`** (max error `3.54e-16`), with eigenvalues all exact `24`-th roots of unity (`2 pi m / 24`)!

3. **Direct time evolution `t = 0..250` (`computed`):**

| Model / Init | `alpha(40..250)` | `alpha(150..250)` | `sigma(250)/250` | `q90/250` | `q99/250` | `M^2=2` `<eta>/t` | `M^2=2` `q99_eta/t` | `M^2=2` `1 - q99_v(250)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `5a_Z32` (`basis_e0`) | `0.9517` | `0.9894` | `0.13028` | `0.2160` | `0.3360` | `0.019845` | `0.056367` | `1.19e-12` |
| `5a_Z32` (`pi_plus`) | `0.9552` | `0.9896` | `0.14347` | `0.2400` | `0.3280` | `0.021359` | `0.055068` | `1.70e-12` |
| `5a_Z32` (`sym_50_50`) | `0.9680` | `0.9978` | `0.14490` | `0.2320` | `0.3520` | `0.021852` | `0.058964` | `3.99e-13` |
| `5b_PF32` (`basis_e0`) | `0.9590` | `0.9843` | `0.16328` | `0.2640` | `0.3760` | `0.025309` | `0.062861` | `7.33e-14` |
| `5b_PF32` (`pi_plus`) | `0.9655` | `0.9905` | `0.15333` | `0.2480` | `0.3520` | `0.022385` | `0.058964` | `3.99e-13` |
| `5b_PF32` (`sym_50_50`) | `0.9638` | `0.9863` | `0.15735` | `0.2560` | `0.3600` | `0.023240` | `0.060263` | `2.37e-13` |
| `5c_Z32_PF32` (`basis_e0`) | `0.9803` | `1.0031` | `0.20211` | `0.3440` | `0.4720` | `0.028666` | `0.078447` | `1.44e-16` |
| `5c_Z32_PF32` (`pi_plus`) | `0.9764` | `0.9971` | `0.16770` | `0.2960` | `0.4000` | `0.023508` | `0.066758` | `1.54e-14` |
| `5c_Z32_PF32` (`sym_50_50`) | `0.9507` | `0.9880` | `0.17852` | `0.2960` | `0.4560` | `0.024826` | `0.075850` | `4.44e-16` |
| `base_U9_Z32` (`basis_e0`) | `1.0047` | `1.0025` | `0.45419` | `0.6960` | `0.7200` | `0.083006` | `0.118712` | `0.00e+00` (2.3e-26 exact) |
| `base_U5_PF32` (`basis_e0`) | `1.0047` | `1.0025` | `0.45419` | `0.6960` | `0.7200` | `0.083006` | `0.118712` | `0.00e+00` (2.3e-26 exact) |

4. **Separated two-packet interference (`d = 5, 10, 20`, `t = 1..80`, `computed`):**
   - For `(5a, 5b, 5c)`: `V_site,max` across `d = 5, 10, 20` stayed in **`0.2616 .. 0.5762`** (best: `0.5149` for `5a` `sym` `d=10`, `0.5600` for `5b` `e0` `d=5`, `0.5762` for `5c` `e0` `d=10`), with destructive ratio `p_min / p_max >= 0.2688`, while component-wise `V_comp_max = 1.000000` in every case.
   - For sole-mixer baselines `base_U9_Z32` and `base_U5_PF32`: `V_site,max = 0.999973` (`p_min / p_max = 1.33e-5`).

## Failed Predictions & Surprises (Reported Plainly)

1. **Failed P4 (`V_site,max -> 1.0` / `> 0.90` for `5a, 5b, 5c`):** Total site-probability interference visibility stopped at `0.464..0.576` (`d = 5, 10`) and `0.262..0.450` (`d = 20`) instead of `> 0.90`. Because `U_{D10}` mixes all 32 spinor components across paths, left-arriving and right-arriving 32D spinors at an overlap site are tilted relative to each other (`|<psi_1|psi_2>| / (||psi_1|| ||psi_2||) < 1`), preventing simultaneous total-site cancellation across all 32 components (even though single-component `V_comp_max = 1.000000` and sole-mixer baselines reach `V_site_max = 0.999973`).
2. **Failed P3 (Pre-registered `alpha(40..250) = 1.00 +- 0.02`):** Measured `alpha(40..250) = 0.951..0.980` (`5a` and `5b` fell `0.02..0.05` below `1.00`) because `sigma_n(t)/t` drops from an early transient (`~0.143..0.213` at `t=40`) before flattening onto its ballistic plateau at `t = 150..250` (`alpha(150..250) = 0.984..1.003`).
3. **Failed P2 (Upper `v_{g,max}` range `[0.5, 0.99]` and symmetric `+-v_0` Dirac slopes):** `v_{g,max}` for `5a, 5b, 5c` is `0.394, 0.421, 0.468` (below `0.5`, though strictly `< 1` and well above Trial #1b's `0.045`), and the `k = 0, omega = 0` crossing has **asymmetric** slopes `(+-1 +- 4*sqrt(2))/31` rather than `+-v_0`, because `U(k)` breaks same-`k` `(omega, -omega)` symmetry (`same_k_pair_err = 0.157..0.261`).
4. **Minor finite-`t` note on `5c` `q99/t`:** At `t = 250`, `q99(250)/250 = 118/250 = 0.472` slightly exceeds `v_{g,max} = 0.4684` (`117.09`) by `< 1` site due to the Airy front width `O(t^{1/3})`.
5. **Major Surprises:** `(U_{D10} P)^{31} = +I_{32}` holds for all three gradings `P` (forcing `k = +-pi/2` crossings), and `U_{5c}(pi/4)^{24} = +I_{32}` (exact order `24` at `k = +-pi/4, +-3pi/4`)!

## Slips & Limits

- **Slips:** Runtime was `83.3s` (exceeded the `60s` soft target due to 401 full `32x32` QR diagonalizations across 5 models; results are exact). No bugs in the physics/math checks (`eig_unitary_32` residuals `< 5e-14`, norm errors `< 5e-14`, linearity `< 2e-16`).
- **Limits:**
  - Restricted by hand to a single `1D` timelike geodesic orbit `{D_{10}^n(v_0)}` (`M^2 = 2, 4`) with reading-bit binding (`5a, 5b, 5c`) put in.
  - Phase 1 ONLY: no `3+1` space-time emergence, no `1/r` gravity, and zero comparisons with measured physical values.
