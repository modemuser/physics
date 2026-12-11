# E2 GrowthUnderTheTwelveTurn — Lab Notes

Date: 3 Dec 2026. Folder: `sims/batch9/GrowthUnderTheTwelveTurn/`.  
**Frame:** Both Reading A (`CRY-975/978`) and Reading B (`CRY-213/981`) side by side for internal `E8` action `C_12|_{E8}`.  
Status: Exploration (`lead, not a result`). Exact polynomial algebra on `E12` and walk evolution under `C_12` in Reading A and Reading B.

## Searched first
- `.venv/bin/python scripts/registry.py find growth doubling expansion tetranacci` -> `BOT-118`, `CRY-930`, `CRY-781` (`run 1763`: `lambda = 1.17628, 1.23039, 1.26123, 1.28064` at E10..E13; null eigenvectors `v+, v-` and boost of rapidity `log lambda`). Also `notes/tower-big-bang-2026-11-26.md` (`0.52 e-folds a tick`, `run 614`).
- `.venv/bin/python scripts/registry.py find redshift hubble twelve-turn eigenvalue` -> `COS-008`, `COS-059` (`a = s^2`, `D = D_0 e^{2ht}`), `CRY-081` (`1 + z = a_o / a_e`), `CRY-634`.
- `.venv/bin/python scripts/seen.py growth`, `.venv/bin/python scripts/seen.py tetranacci`, `.venv/bin/python scripts/seen.py redshift`, `.venv/bin/python scripts/seen.py twelve-turn` -> all searched; `CRY-583` (`run 1763`) found `lambda_12 = 1.26123` is a `1+1` Lorentz boost along one null plane `(v_+, v_-)`, NOT a uniform 3D spatial expansion.
- NOT yet computed:
  1. Exact check of whether `lambda_12` obeys `x^3 - 2 = 0` (`2^{1/3}`) vs exact minimal polynomial of `C_12` on `E12`.
  2. Running a walk / packet under `C_12` in BOTH Reading A and Reading B (action on momentum `k`, internal labels, equal-time momentum invariance vs cross-time wavelength stretch `1 + z = lambda_12^k` along the expanding mode).
  3. Direct quantitative comparison of `ln(lambda_12)` (`~ 0.23209`) against `run 614` (`0.52`), `BOT-118` (`ln 2 ~ 0.693`), and `CRY-781` (`run 1763`).

## Put-ins (count: 3)
1. `E12 = E8 + L` Cartan matrix and twelve-turn `C_12 = K * c` (`s_{12} s_{11} s_{10} s_9 s_8 ...`).
2. 1D/3D Dirac walk dispersion (`U_walk` in `k`-space and position space on lattice grid) pushed forward by `C_12` link/momentum transformation `R_D` and internal `E8` Weyl action `C_12|_{E8}`.
3. Reading A and Reading B label tables for the internal `E8` action `C_12|_{E8}`.

## Predictions (BEFORE running `run.py`)
- **P1 (0.98) Minimal polynomial and `2^{1/3}` test:** On `E12` (`12 x 12`), the exact integer characteristic polynomial of `C_12` is **NOT** `lambda^3 - 2`: `det(lambda I - C_12)` is a degree-`12` monic palindromic integer polynomial (`Lehmer`-type Salem/hyperbolic polynomial!) whose real root `lambda_12 ≈ 1.2612302...` satisfies `lambda_12^3 = 2.0062... != 2` (whereas `2^{1/3} = 1.2599210...`, relative diff `0.104%`, exact integer residual `lambda_12^3 - 2 != 0`!). Specifically, the `12` eigenvalues split into: `1` real expanding pair `(lambda_12, 1/lambda_12)` (`lambda_12 > 1`) and `5` unit-circle complex conjugate pairs (rank-2 hyperbolic boost, NOT `3`-fold cubic doubling!).
- **P2 (0.95) Internal action `C_12|_{E8}` in Reading A vs Reading B:** Because `C_12 = K * c` and `K = s_{12} s_{11} s_{10}` acts trivially on `E8` (`K|_{E8} = I_8`), **`C_12|_{E8}` IS identical to `c|_{E8}` = `c_8`**! Wait: NOT `W = s_theta c_8`, it is `c_8` (order `30` without `s_theta`, wait: what IS the order of `c_8` (`4,2,3,5,1,6,7,8`)? On `E8`, the Coxeter element `c_8` has order `30` too — let's check what `C_12` does to SM charges in A and B!). Because `c_8` does NOT commute with `b_A` or SM `(Q, Y, T_3, col)` (only `W = s_theta c_8` fixes `b_A`!), iterating `C_12` rotates particle labels in BOTH Reading A and Reading B!
- **P3 (0.95) Equal-time vs cross-time wavelength stretch (`1 + z`):**
  - On the `2D` `(v_+, v_-)` boost plane (`C_12 v_+ = lambda_12 v_+`, `C_12 v_- = lambda_12^{-1} v_-`):
    - An **equal-time** spatial displacement `Delta x` inside the `10`-dimensional orthogonal rotation subspace `span(v_+, v_-)^perp` only rotates in length (`||C_12^k Delta x|| = ||Delta x||`, **NO isotropic 3D spatial stretch**!).
    - Along the expanding eigenvector `v_+` (or generic non-orthogonal vector projected onto `v_+`), the lattice separation scales as `lambda_12^k`, giving **cross-time wavelength stretch `1 + z = lambda_12^k`** (`z_1 = lambda_12 - 1 ≈ 0.26123` per tick) and momentum decay `k_+ -> lambda_12^{-k} k_+` (redshift along the 1D boost axis only, NOT isotropic `a(t) I_3`!).
- **P4 (0.95) Registry comparison:** `ln(lambda_12) ≈ 0.23209` e-folds per twelve-turn (`< 0.52` from run 614 and `< ln 2 = 0.69315` doubling); `(lambda_12)^3 ≈ 2.0062` (`~1` doubling every `2.987` ticks).

## Outcome (scored predictions)
- **P1 PASSED:** Exact characteristic and minimal polynomial of `C_12` on `E12` is `(x^2 + x + 1)(x^{10} - x^8 - x^5 - x^2 + 1)` (`rem mod (x^3 - 2) = 2 x^2 - 5 x + 3 != 0`). Its real root `lambda_12 = 1.261230961137` differs from `2^{1/3} = 1.259921049895` by `0.103968%` (`lambda_12^3 = 2.006244551272 != 2`). The `12` eigenvalues comprise `(lambda_12, 1/lambda_12)` on a `1+1` null boost plane (`<v_+, v_+> = <v_-, v_-> = 0`, `<v_+, v_-> = +0.0277`, with `v_+` having equal/opposite E8 norm `+0.0679` and L norm `-0.0679`) plus `5` unit-circle pairs (`10D` rotation). The `4x4` link block gives the exact tetranacci polynomial `x^4 - x^3 - x^2 - x - 1`.
- **P2 PASSED:** `C_12|_{E8} = c_8` (order `30`). Under repeated `C_12` turns (`t = 0..5`), particle labels leave leptons in BOTH frames: in Reading A (`L (Q=-1) -> dbar (-1/3) -> dbar (-1/3) -> Qbar (-2/3) -> Qbar (+1/3) -> W (-1)`), in Reading B (`e[1] (-1) -> other_triplet_or_10_6 (-2/3) -> leptoquark (-4/3) -> -u[-3] (-2/3) -> other_triplet_or_10_6 (-1/3) -> e[4] (-1)`).
- **P3 PASSED:** Displacements inside the `10D` orthogonal rotation subspace preserve invariant norm `1.0000000000` at all `t`; only the `1D` expanding boost direction `v_+` stretches as `lambda_12^t`, producing cross-time wavelength redshift `1 + z = lambda_12^t` (`1.2612, 1.5907, 2.0062, ...`).
- **P4 PASSED:** `ln(lambda_12) = 0.2320881973` e-folds per twelve-turn (`< 0.52` from run 614 and `< ln 2 = 0.69315` doubling); `1` doubling every `2.9866` twelve-turns.

