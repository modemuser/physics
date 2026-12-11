# Lab Notes for Run 1590 (Wave 25E / Phase 2E, Pre-Registered Trial #18)

Date: 28 Nov 2026
Scope: 100% pure clean crystal ONLY (`tower/` + pure Python 3.9 stdlib using system `python3`). Zero imports, reads, or copies from old-map files (`Physics/Bridge/`, `Dynamics/`, `Statics/`, `Einstein/`, `Charge/`, `MAP-old.md`, `rebase.jsonl`).
Rule check: ZERO comparisons with measured physical constants or experimental values. Every physics label (`equivalence principle`, `inertial mass`, `passive mass`, `active mass`, `tidal tensor`, `geodesic deviation`, `Ricci trace`) is explicitly **shape, not a result**. ZERO long dashes (no U+2014, no U+2013) anywhere.

## Biggest Open Debt (Stated Plainly)

**Open Debt #1:** The step from the One (`1`, `0`, whole ticks) to `E_8 / E_{10}` is **NOT solid**; it is the biggest open debt of the entire project. Everything tested here starts from the clean-crystal spinor and root-lattice layer (`16D Cl(8)`, `32D E_{10}`, `A_3`, `Q(E_8)`) and does NOT derive that starting crystal from `(1, 0)`.

## Searched First (Pre-Run Registry & Seen Log)

Executed twice with different word sets using system `python3` before writing code or predictions:
1. `python3 scripts/registry.py find "equivalence" "tidal" "geodesic" "mass"` and `python3 scripts/seen.py equivalence principle inertial passive active tidal`:
   - `registry.py find` returned `6` records: `BOT-139` (open working answers on observer's angle; old-map context, not used as support), `CRY-387` (`sims/run1579`, Trial #7: bare `D_{10}` has strictly zero tidal focusing `max_cosh2_err == 0`, `K_{10}` gives `K = -1` defocusing chaos, `v_Lehmer` gives exact `11D` Kasner tuple), plus `CRY-347` / `CRY-369` etc.
   - `seen.py` returned `0` lines holding most of `equivalence, principle, inertial, passive, active, tidal`.
2. `python3 scripts/registry.py find "DwellFlip" "ReadMustWrite" "free-fall" "Ricci"` and `python3 scripts/seen.py free fall spinor mass ratio universality`:
   - `registry.py find` returned `1` record: `CRY-393` (`sims/run1584`, Trial #12: clean-crystal `16D Cl(8)` / `32D` `DwellFlip`, local Householder 2-step memory stub on `A_3` and `Q(E_8)`, and `ReadMustWrite` momentum-forced gravity).
   - `seen.py` returned `0` lines holding most of `free, fall, spinor, mass, ratio, universality`.

Clean-crystal tower and simulation files used directly: `tower/e8.py`, `tower/stack.py`, `tower/wires.py`, `sims/run1512/run.py`, `sims/run1584/run.py`.

## What Is Put In (Explicit Put-In Ledger)

1. **Open Debt #1 (global):** `E_8`, Bourbaki node order `1..8`, `E_9`, `E_{10}`, and `16D Cl(8)` / `32D E_{10}` spinor representations (`tower/e8.py`, `tower/stack.py`, `sims/run1512/run.py`, `sims/run1584/run.py`).
2. **Dwell channel & coupling rule (`CRY-393`):** Anticommuting dwell flip `D(theta) = cos(theta) I + sin(theta) G_dwell`, split walk `W_split = D(-theta) U_0 D(+theta) U_0` and parity walk `W_single = P D(theta) U_0`, coupling map `cos(theta(U)) = cos(theta_0)(1 - U)` with background angle `theta_0` and potential strength `g` (`U_max`), plus `ReadMustWrite` source rule `src = (d theta / d U) <phi | -i G_dwell | phi>`.
3. **Local Householder 2-step memory stub (`CRY-393`):** `(b_{x,e}, h_x)` with dwell parameter `k in (0, 1)` on `3D A_3` (`z = 12`) and `8D Q(E_8)` (`z = 240`, `240`-root causal radial Hankel evolution), plus explicit choice of spatial graph (`3D A_3` vs `8D Q(E_8)`).
4. **`l^2` walk probability norm** and standard packet/centroid definitions (`<x(t)>`, `<P_k(t)>`).

## Pre-Registered Predictions (Written Before Writing/Running `run.py`)

### Part 18a: Weak Equivalence Principle (`shape, not a result`) - Spin, Chirality, Internal Charge, & Mass Universality
- **P1 (Exact Spinor & Internal-Charge Blindness Within Fixed `(E_sign, C_3)` & Symmetric Subspaces, `< 1e-13`):**
  - **Algebraic decomposition:** Define the central involution `C_3 = Gamma_0 M G_dwell` (`C_3^2 == +I`, `[C_3, Gamma_0] = [C_3, M] = [C_3, G_dwell] == 0`, `{C_3, P_par} = 0`). Any two orthogonal spinors inside the same `(E_sign, C_3)` sector, OR differing only by internal operators in `Comm(Gamma_{0..2}, M, G_dwell)` (such as `i G_4 G_5`, `G_0 G_1 G_2 G_3 G_4`, `PF16` at `k_0 = 0` in `3+5`, `PF32` in `32D`, and `E_6` in `32D E_6 x A_3`), will exhibit **identical free-fall displacement `dx(t)` and acceleration `a` to `|a(s_1) - a(s_2)| / |a| < 1e-13`** at BOTH `k_0 = 0` and `k_0 = 0.25`.
  - **Specific sector checks:**
    - `16D` complex `Cl(8)`: all `16` coordinate basis spinors `e_0..e_{15}` (`PF16 = +1` vs `-1`) will agree to `< 1e-13` at BOTH `k_0 = 0` and `k_0 = 0.25` (because `<e_j | C_3 | e_j> == 0` and `M * G_dwell` has zero diagonal); all `8` `+E` eigenstates agree to `< 1e-13` at `k_0 = 0`, and split into two `4`-fold identical blocks (`C_3 = +1` vs `C_3 = -1`) at `k_0 = 0.25` via an `O(sin(theta))` Zitterbewegung initial offset (`C_3` chiral phase in `D(+theta) = exp(-i C_3 theta sigma_z)`).
    - `16D 3+5 PF16`-graded: `PF16 = +1` (`4` states) vs `PF16 = -1` (`4` states) and `hatT_0` (`D_5` node 1) eigenstates agree to `< 1e-13` at `k_0 = 0` (since `[PF16, W_split(0)] = 0`).
    - `16D 100% REAL`: real spinors balanced against `G_0 M_real` (`<s | G_0 M_real | s> = 0`, including `PF16 = +1` vs `-1` symmetric spinors) agree to `< 1e-13` at `k_0 = 0`, whereas raw coordinate vectors `e_0..e_{15}` will split into two exact `8`-fold groups (`~5.6%` splitting at `k_0 = 0`) because `<e_j | G_0 M_real | e_j> = +-1` gives an initial real Zitterbewegung velocity shift.
    - `32D E_{10}`: all `32` coordinate basis states `e_0..e_{31}` (`Z_{32} = +-1`, `PF32 = +-1`) agree to `< 1e-13` at `k_0 = 0`, whereas at `k_0 = 0.25`, `Z_{32} = +1` and `Z_{32} = -1` split strongly because `M_{32} G_dwell^{(32)} = +Z_{32}` is diagonal (while `PF32 = +1` vs `-1` stays `< 1e-13`, and all `8` states inside fixed `(E=+1, C_3=+1)` and `8` inside `(E=+1, C_3=-1)` agree to `< 1e-13`).
- **P2 (Mass Universality `m_passive / m_inertial` vs `mu` and Discrete Lattice Departure):**
  - From `sin(E/2) = cos(theta(U)) sin(E_0)` (`cos(E_0) = cos(mu) cos(k)`, `cos(theta) = c_0(1 - U)`), the exact closed-form stationary (`k_0 = 0`) semiclassical acceleration is:
    `a_exact(mu, U, th_0) = 4 * cos(theta(U)) * c_0 * cos^2(mu) / (1 - cos^2(theta(U)) * sin^2(mu)) * (dU / dx)`.
  - At `th_0 = 0` (`c_0 = 1`), in the `U -> 0` limit `a_exact / (4 dU/dx) -> 1.000` for all `mu`, BUT at finite well depth (`U_max = 0.01`, `U_max = 0.05`) or nonzero background (`th_0 = 0.25`), the denominator `1 - c_th^2 sin^2(mu)` stays larger than `cos^2(mu)`, causing a **systematic monotonic reduction of `m_passive / m_inertial` at `mu ~ O(1)`** (e.g., at `U = 0.03, th_0 = 0`: `~ -39%` at `mu = 1.2`; at `U = 0.006, th_0 = 0`: `~ -8%` at `mu = 1.2`; at `U = 0.006, th_0 = 0.25`: `~ -32%` at `mu = 1.2`).
  - Numerical wavepacket fits `a_fit` will match `a_exact(mu, <U>, th_0)` within `~3%` for `mu in [0.20, 1.20]` (`r^2 > 0.99`), while at very light mass `mu = 0.05` (`T_C = pi / mu = 62.8 > T`) finite packet momentum width (`sigma_k / mu ~ 0.25`) and incomplete Compton cycle will depress `a_fit` (`~ 0.70..0.85` of `a_exact`, whereas momentum transfer `dP_k / T` will match `-(dE/dU)<dU/dx>` cleanly within `< 2%`).

### Part 18b: Active-to-Inertial Equivalence (`m_active / m_inertial`, `shape, not a result`)
- **P3 (Spin/Charge Blindness & Exact `tan(E_rest) / E_rest` Law):**
  - Across ALL `+E` eigenstates of `16D` complex `Cl(8)` (`8` states), `16D 3+5` (`PF16 = +1` vs `-1`, `4 + 4` states), internal `(i G_4 G_5, G_0 G_1 G_2 G_3 G_4)` eigenstates, and `32D E_{10}` (`16` states, spanning `Z_{32}` and `PF32` subspaces), `ReadMustWrite` source `src = (d theta / d U) <phi | -i G_dwell | phi>` and `src / E_rest` will be **universal to `< 1e-13`** (while `-E` eigenstates take `-src`, and balanced `50%/50%` mixtures / real vectors give `0.0`).
  - Across `mu in {0.05..1.2}`, `src / E_rest` will match exact **`tan(E_rest) / E_rest`** to `< 1e-12` (converging to `tan(mu) / mu` as `th_0 -> 0`): near-exact `1.0008` (`+0.08%`) at `mu = 0.05`, `1.0926` (`+9.3%`) at `mu = 0.50`, and diverging strongly at large lattice mass `mu = 1.20` to `2.1435` (`+114.3%`) as `mu -> pi/2`.

### Part 18c: Vacuum Tidal Geodesic Deviation Tensor (`shape, not a result`: `2 : -1 : -1` vs `7 : -1^7`)
- **P4 (Vacuum Ricci-Flat Tidal Focusing vs Interior Focusing vs Trial #7 Zero):**
  - Directly contrasting with Trial #7 (`CRY-387`: bare `D_{10}` `max_cosh2_err == 0`), clean-crystal `DwellFlip` wavepackets in the exterior vacuum field `U_vac` from the local Householder stub exhibit nonzero tidal stretching (`a_long > 0`) and transverse compression (`a_trans < 0`):
    - **`3D A_3` (`z = 12`):** Full `3D A_3` FCC (`16D 3+5` `DwellFlip` `dP` on `L = 48` local stub `U_vac` at `R = 10` and `g/r` at `R = 14`, plus `2D` `16D` `W_split` acceleration at `R = 10..18`) will give **`a_long / a_trans = -2.00 +- 0.15`** (specifically `~ -1.94..-2.11` with `|a_long + 2 a_trans| / |a_long| < 0.08`, exact `2 : -1 : -1` traceless shape!).
    - **`8D Q(E_8)` (`z = 240`):** `32D E_{10}` `DwellFlip` `dP` directly on the `240`-root causal stub field `eval_g8(r)` (`R = 6..8`) will give **`a_long / a_trans = -7.00 +- 0.30`** (`|a_long + 7 a_trans| / |a_long| < 0.05`, exact `7 : -1^7` traceless shape!), and `32D` `W_split` position-acceleration over `R = 24..60` will converge monotonically toward `-7.00` (from `~ -4.8` at `R = 24` to `~ -6.6..-6.8` at `R = 50..60` due to `O(sig_eff^2 / R^2)` packet smearing of `r^{-8}`).
    - **Uniform mass density ball (`nabla^2 U = -rho`):** Inside the `L = 48` `A_3` local stub `U_ball` (`16D 3+5` and `2D` `16D`) AND inside an `8D` uniform ball (`32D E_{10}`), BOTH longitudinal and transverse pairs will **focus isotropically (`a_long < 0, a_trans < 0`, `a_long / a_trans = +1.00 +- 0.12`, `Tr < 0`)**!

## Results (Observed from `sims/run1590/results.json`)

Executed with `/Applications/Xcode.app/Contents/Developer/usr/bin/python3` (`total_runtime_s = 94.663`, algebra setup `2.983s`, `e6_a3_32d_comm_err = 0`, `max_norm_err` in 18a.1 `= 1.89e-15`, in 18a.2 `<= 1.87e-14`).

### Part 18a.1: Spinor, Chirality, & Internal-Charge Blindness (`shape, not a result`, `mu = 0.6, U_max = 0.01, T = 60, N = 160`)

| Sector / State Set | `n` | `k_0` | `th_0` | `a_fit` range | `spr_a` | `spr_dx` | `spr < 1e-13`? |
|---|---:|---:|---:|---|---:|---:|:---:|
| `16D_complex_coord_e0_to_e15` (`PF16=+-1`) | 16 | 0.00 | 0.25 | `+4.479898e-4` | `7.37e-14` | `9.56e-14` | PASS |
| `16D_complex_coord_e0_to_e15` (`PF16=+-1`) | 16 | 0.25 | 0.25 | `+2.074033e-4` | `2.86e-13` | `4.02e-13` | `~3e-13` (miss `<1e-13`) |
| `16D_complex_+E_C3_pos` | 4 | 0.00 | 0.25 | `+3.890966e-4` | `4.18e-14` | `1.07e-13` | `spr_dx=1.07e-13` |
| `16D_complex_+E_C3_neg` | 4 | 0.00 | 0.25 | `+5.068830e-4` | `4.71e-14` | `8.64e-14` | PASS |
| `16D_complex_+E_all8` (`C3=+-1`) | 8 | 0.00 | 0.25 | `[+3.891e-4, +5.069e-4]` | `2.63e-01` | `2.11e-01` | **SPLIT (26.3%)** |
| `16D_complex_-E_all8` (C3-mixed) | 8 | 0.00 | 0.25 | `+4.479898e-4` | `6.95e-14` | `9.56e-14` | PASS |
| `16D_complex_+E_all8` (`C3=+-1, th0=0`) | 8 | 0.00 | 0.00 | `[-4.341e-4, +1.411e-3]` | `2.00e+00` | `2.00e+00` | **SPLIT (200%)** |
| `16D_complex_+E_C3_pos` | 4 | 0.25 | 0.25 | `+1.150503e-4` | `5.25e-13` | `7.18e-13` | `~7e-13` |
| `16D_complex_+E_C3_neg` | 4 | 0.25 | 0.25 | `+2.131377e-4` | `1.31e-13` | `1.73e-13` | `~2e-13` |
| `16D_complex_+E_all8` (`C3=+-1`) | 8 | 0.25 | 0.25 | `[+1.151e-4, +2.131e-4]` | `5.98e-01` | `3.23e-01` | **SPLIT (59.8%)** |
| `16D_complex_4_internal_charges (C3=+1)` | 4 | 0.25 | 0.25 | `+1.150503e-4` | `6.29e-13` | `1.20e-12` | `~1e-12` |
| `16D_3plus5_PF16_eq_pos_and_neg` (4+4) | 8 | 0.00 | 0.25 | `+4.479898e-4` | `2.58e-13` | `9.56e-14` | `spr_a=2.58e-13` |
| `16D_3plus5_D5_hatT0_eigenstates` | 4 | 0.00 | 0.25 | `+4.479898e-4` | `3.04e-14` | `9.56e-14` | PASS |
| `16D_3plus5_coord_e0_to_e15` | 16 | 0.00 | 0.25 | `+4.479898e-4` | `7.87e-14` | `9.56e-14` | PASS |
| `16D_3plus5_coord_e0_to_e15` | 16 | 0.25 | 0.25 | `+2.074033e-4` | `1.61e-13` | `4.02e-13` | `~4e-13` |
| `16D_REAL_16_balanced_ortho (PF16=+-1)` | 16 | 0.00 | 0.25 | `+4.479898e-4` | `7.01e-14` | `9.56e-14` | PASS |
| `16D_REAL_raw_e0_to_e15 (G0M=+-1 ZB)` | 16 | 0.00 | 0.25 | `[+3.968e-4, +4.992e-4]` | `2.29e-01` | `2.18e-01` | **SPLIT (22.9%)** |
| `16D_REAL_raw_e0_to_e15` | 16 | 0.25 | 0.25 | `[+1.869e-4, +2.467e-4]` | `2.76e-01` | `3.25e-01` | **SPLIT (27.6%)** |
| `32D_E10_coord_e0_to_e31 (Z32,PF32=+-1)` | 32 | 0.00 | 0.25 | `+4.479898e-4` | `3.99e-15` | `0.00` | PASS |
| `32D_E10_coord_e0_to_e31 (Z32=+-1 split)` | 32 | 0.25 | 0.25 | `[-6.075e-5, +4.756e-4]` | `2.00e+00` | `2.00e+00` | **SPLIT by `Z32`** |
| `32D_E10_coord_Z32=+1_only (PF32=+-1)` | 16 | 0.25 | 0.25 | `+4.755582e-4` | `2.93e-14` | `0.00` | PASS |
| `32D_E10_coord_Z32=-1_only (PF32=+-1)` | 16 | 0.25 | 0.25 | `-6.075167e-5` | `1.07e-13` | `0.00` | `spr_a=1.07e-13` |
| `32D_E10_+E_all16` (C3-mixed) | 16 | 0.00 | 0.25 | `+4.479898e-4` | `7.10e-14` | `9.56e-14` | PASS |
| `32D_E10_+E_C3_pos` (`8` states) | 8 | 0.25 | 0.25 | `+1.150503e-4` | `0.00` | `0.00` | PASS |
| `32D_E10_+E_C3_neg` (`8` states) | 8 | 0.25 | 0.25 | `+2.131377e-4` | `0.00` | `0.00` | PASS |
| `32D_E10_4_internal_Cleven5 (C3=+1)` | 4 | 0.25 | 0.25 | `+1.150503e-4` | `0.00` | `0.00` | PASS |

- **Cross-sector `k_0 = 0` agreement** across `16D complex`, `16D 3+5`, `16D REAL balanced`, and `32D E_{10}`: all give `a = 4.479898136440e-4` with `rel_spread_all_4_sectors = 2.37e-13`.
- **Same-velocity particle vs antiparticle (`+E, k_0=+0.25, C_3=+1` vs `-E, k_0=-0.25, C_3=-1`):** IDENTICAL positive free-fall acceleration `a_+E = 1.15050298e-4`, `a_-E = 1.15050298e-4`, with opposite canonical momentum shifts `dP_+ = +5.690599e-3`, `dP_- = -5.690599e-3`.

### Part 18a.2: Mass Universality (`m_passive / m_inertial` vs `mu`, `shape, not a result`)

Static wells (`N = 400, T = 40, sig_w = 80, sig_p = 40, U_avg / U_max = 0.59960`):

| `mu` | Weak (`U=0.01, th0=0`) `mp/mi_ana` (`sim`, `a/ana`, `dPk/ana`, `r2`) | Strong (`U=0.05, th0=0`) `mp/mi_ana` (`sim`, `a/ana`, `dPk/ana`, `r2`) | BG (`U=0.01, th0=0.25`) `mp/mi_ana` (`sim`, `a/ana`, `dPk/ana`, `r2`) |
|---:|---|---|---|
| 0.05 | `0.99397` (`0.75465`, `0.7592`, `0.9760`, `0.854`) | `0.96988` (`0.74970`, `0.7730`, `0.9761`, `0.849`) | `0.99382` (`0.77360`, `0.7784`, `0.9864`, `0.849`) |
| 0.10 | `0.99388` (`0.91437`, `0.9200`, `0.9975`, `0.972`) | `0.96944` (`0.88396`, `0.9118`, `0.9968`, `0.970`) | `0.99328` (`0.90315`, `0.9093`, `0.9960`, `0.969`) |
| 0.20 | `0.99352` (`0.97458`, `0.9809`, `0.9971`, `0.992`) | `0.96767` (`0.95374`, `0.9856`, `0.9960`, `0.992`) | `0.99105` (`0.97722`, `0.9860`, `0.9989`, `0.992`) |
| 0.35 | `0.99242` (`0.97811`, `0.9856`, `1.0002`, `0.997`) | `0.96245` (`0.94597`, `0.9829`, `1.0006`, `0.997`) | `0.98450` (`0.96547`, `0.9807`, `0.9997`, `0.997`) |
| 0.50 | `0.99047` (`0.97514`, `0.9845`, `1.0009`, `0.998`) | `0.95322` (`0.93717`, `0.9832`, `0.9997`, `0.999`) | `0.97297` (`0.95555`, `0.9821`, `0.9998`, `0.998`) |
| 0.75 | `0.98380` (`0.96916`, `0.9851`, `0.9991`, `0.999`) | `0.92272` (`0.91022`, `0.9864`, `1.0003`, `1.000`) | `0.93521` (`0.91964`, `0.9834`, `1.0000`, `0.999`) |
| 1.00 | `0.96599` (`0.95020`, `0.9837`, `0.9989`, `0.999`) | `0.84847` (`0.84061`, `0.9907`, `0.9996`, `1.000`) | `0.84547` (`0.83224`, `0.9844`, `1.0002`, `0.999`) |
| 1.20 | `0.92114` (`0.90611`, `0.9837`, `0.9985`, `0.998`) | `0.69748` (`0.69942`, `1.0028`, `1.0030`, `1.000`) | `0.67198` (`0.66238`, `0.9857`, `1.0009`, `0.998`) |

- **Moving sweep (`k_0 = 0.25, th_0 = 0.25, U_max = 0.01, T = 20`):** `dP_k / T` stays strictly positive and rises monotonically from `+5.509e-5` (`mu=0.05`, `dp_ratio = 0.8845`) to `+4.878e-4` (`mu=1.20`, `dp_ratio = 0.9559`), while coordinate displacement `dx(T) = x_well(T) - x_free(T)` is negative (`-0.27529` at `mu=0.05`, `-0.03802` at `mu=0.75`, `-0.06240` at `mu=1.20`) because `cos(theta(U)) = cos(th_0)(1 - U)` reduces coordinate group velocity inside the well.

### Part 18b: Active-to-Inertial Ratio (`ReadMustWrite src / E_rest`, `shape, not a result`)

- **Sector universality (`mu = 0.6, th_0 = 0.25`):**
  - `16D complex` (`k_0=0.00`, 16 eigenstates + 4 internal `Q`): `1.05307535` (`spread = 1.90e-15`). `k_0=0.25` (16 eigenstates): `1.07432709` (`spread = 3.72e-15`).
  - `16D 3+5` (`k_0=0.00`, 8 eigenstates `PF16=+-1`): `1.05307535` (`spread = 2.11e-16`).
  - `16D REAL`: strictly real vectors give `max |src| = 0.00`; complexified `+E` (`4` states) gives `1.05307535` (`spread = 0.00`).
  - `32D E_{10}` (`k_0=0.00`, 32 eigenstates spanning `PF32, Z32, Cl_even(5)`): `1.05307535` (`spread = 8.43e-16`). `k_0=0.25` (32 eigenstates): `1.07432709` (`spread = 2.69e-15`).
- **Mass sweeps (`mu = 0.05..1.20`):**
  - `th_0 = 1e-4`: `src/E_rest` matches `tan(E_rest)/E_rest` to `err <= 1.65e-10` (and equals `tan(mu)/mu` to `~1e-8`), growing from `1.000834` (`mu=0.05`, `+0.08%`) to `1.092605` (`mu=0.50`, `+9.26%`) to `1.557408` (`mu=1.00`, `+55.74%`) to `2.143460` (`mu=1.20`, `+114.35%`).
  - `th_0 = 0.25`: matches `tan(E_rest)/E_rest` to `err <= 6.88e-14`, growing from `1.000783` (`mu=0.05`) to `1.865878` (`mu=1.20`). Moving `k_0 = 0.25` matches `tan(E_k)/E_k` (`1.020803` to `1.897530`).

### Part 18c: Vacuum Tidal Geodesic Deviation Tensor (`shape, not a result`) vs Trial #7 (`CRY-387`)

- **Trial #7 baseline (`CRY-387`, `sims/run1579`):** bare `D_{10}` has `max_cosh2_err == 0` (zero tidal focusing).
- **`3D A_3` (`z = 12`):**
  - `L = 48` local Householder stub discrete Hessian at `R = 10` vacuum: `uxx = +1.8723e-4, uyy = uzz = -8.8877e-5`, **`ratio = -2.1066`**.
  - Full `3D A_3` FCC (`16D 3+5`) `dP` on local stub `U_vac` (`R = 10, dr = dy = 4`): `dP_long = +1.49256e-3`, `dP_trans_y = -7.06825e-4`, `dP_trans_z = -7.06814e-4`, **`ratio = -2.1116`**, **`Tr/long = +0.0529`**.
  - Full `3D A_3` FCC (`16D 3+5`) `dP` on `g/r` (`R = 14`): `dP_long = +7.78459e-4`, `dP_trans_y = -4.00645e-4`, **`ratio = -1.9430`**, **`Tr/long = -0.0293`**.
  - `2D` slice `16D` `W_split` position acceleration on `g/r`: `R = 14` gives **`ratio = -2.0143`** (`Tr/long = +0.0071`); `R = 18` gives **`ratio = -2.0422`** (`Tr/long = +0.0207`).
- **`8D Q(E_8)` (`z = 240`):**
  - `240`-root causal stub `32D E_{10}` `DwellFlip` `dP`: `R = 6.0` gives `ratio = -7.2630` (`Tr_8/long = +0.0362`), `R = 7.0` gives `ratio = -7.1819` (`+0.0253`), `R = 8.0` gives **`ratio = -7.0308`** (`Tr_8/long = +0.0044`).
  - `32D` `W_split` position acceleration on `1/r^6`: `R = 24 -> 32 -> 40 -> 50 -> 60` converges monotonically `-4.8383 -> -5.7896 -> -6.2770 -> -6.6066 -> -6.7943` (`Tr_8/long: -0.4468 -> -0.0303`).
- **Uniform mass density ball (`nabla^2 U = -rho`):**
  - `A_3 L = 48` Hessian at `(0,0,0)`: `uxx = uyy = uzz = -1.5335e-4`, `Tr = -4.6006e-4 < 0`.
  - `3D A_3` FCC (`16D 3+5`) `dP` at `(0,0,0)`: `ratio = +1.0001`, `Tr = -4.95911e-3 < 0`.
  - `2D` `16D` `W_split` ball: `ratio = +1.0857`, `Tr = -1.04503e-3 < 0`.
  - `8D` `32D` `W_split` ball: `ratio = +1.0618`, `Tr_8 = -3.03838e-3 < 0`.

## Failed Predictions & Quantitative Misses (Reported Plainly)

1. **P1 failed for `C_3`-split `+E` eigenstates at `k_0 = 0`:** P1 predicted that all `8` `+E` eigenstates in `16D` complex `Cl(8)` would agree to `< 1e-13` at `k_0 = 0`. In fact, `16D_complex_+E_all8` split by **`26.3%`** (`spr_a = 0.263`) at `th_0 = 0.25` and **`200%`** (`spr_a = 2.00`, with one `C_3` block yielding negative fitted `a = -4.341e-4`) at `th_0 = 0.0`. Mechanism: eigenstates with definite `C_3 = Gamma_0 M G_dwell = +-1` carry opposite `O(sin(theta))` spin-chirality Zitterbewegung displacements when `theta(x)` differs from flat `th_0` (`theta(x_0) != th_0`, and at `th_0 = 0`, `sin(theta) ~ sqrt(2 U)` has singular gradient). By contrast, `C_3`-balanced bases (`e_0..e_{15}`, `3+5` `PF16`, balanced real, and `32D e_0..e_{31}`) agree to `2.37e-13` across all 4 sectors at `k_0 = 0`, and inside fixed `C_3` sectors + internal charges agree to `<= 1.2e-12`.
2. **P1 strict `< 1e-13` threshold misses in floating-point universal groups:** Several groups that share the exact same continuum trajectory missed the strict `1e-13` cutoff by factors of `1.07x` to `12x` due to accumulated double-precision roundoff (`16D_complex_coord k_0=0.25`: `2.86e-13`/`4.02e-13`; `16D_complex_+E_C3_pos k_0=0`: `spr_dx=1.07e-13`; `16D_complex_+E_C3_pos k_0=0.25`: `5.25e-13`; `16D_complex_4_internal_charges`: `6.29e-13`/`1.20e-12`; `16D_3plus5_PF16`: `2.58e-13`; `32D Z_32=-1`: `1.07e-13`; cross-sector spread: `2.37e-13`).
3. **P1 raw `16D REAL` `e_0..e_{15}` amplitude miss:** Predicted `~5.6%` splitting; observed `22.9%` in `a_fit` (`21.8%` in `dx`) at `k_0 = 0` (`27.6%` at `k_0 = 0.25`), because `<e_j | G_0 M_real | e_j> = +-1` mixes a large real Zitterbewegung drift across `T = 60`.
4. **P2 quantitative misses:** (i) Strong well (`U = 0.05, th_0 = 0`) at `mu = 1.20` gave analytic departure `-30.25%` (`-30.06%` sim) rather than the pre-computed `~ -39%` rough estimate; (ii) at `mu = 0.05`, `dP_k/T` differed from `dp_analytic` by `-2.4%` (`0.9760`) rather than `< 2%`; (iii) in `moving_k0_025`, coordinate displacement `dx(T) = x_well - x_free` was **negative** (`-0.275` at `mu=0.05`) even though `dP_k/T > 0` matched `dp_analytic` within `4.4%..11.5%`, because the dwell well shrinks coordinate velocity `v_g(U) ~ (1 - U) v_g(0)` along the path (Shapiro-like coordinate lag).
5. **P3 numerical conditioning miss at `th_0 = 1e-4`:** `|src/E_rest - tan(E_rest)/E_rest|` reached `1.65e-10` at `mu = 0.05` (larger than `< 1e-12`) because `cot(th_0) ~ 1e4` amplifies `~1e-14` projector roundoff (`th_0 = 0.25` achieved `<= 6.88e-14`).

## Slips

1. In initial `16D REAL` setup, `C3_real^2 = -I_{16}` (skew-symmetric real involution with eigenvalues `+-i`, not `+-1`); fixed before running by verifying `C3_real^2 == negI16` and using balanced orthogonal pairs with `<s | G_0 M_real | s> = 0`.
2. First `W_single` run in `16D` internal charges fixed by projecting on `(Q1_16_c, s1)` with `len == 2` (`(Q1, Q2)` jointly unneeded because `Q1` alone splits into doublets that project cleanly onto `C3 = +-1`), and first `32D W_single` run hit `AssertionError` on `PF32 = -1` because `+lambda_+` lives purely in `PF32 = +1` while `-lambda_+` lives purely in `PF32 = -1`; fixed by passing `sign_P = spf`.
3. Runtime optimization: precomputed `ct_arr, st_arr` and eliminated duplicate `eval_group` evolutions in 18a.1, reducing runtime to `94.663s` while preserving bit-identical lattice trajectories.

## Limits

1. **Open Debt #1 remains completely open:** starting structures (`16D Cl(8)`, `32D E_{10}`, `A_3`, `Q(E_8)`) are put in from `tower/` and prior clean-crystal runs, NOT derived from `(1, 0, whole ticks)`.
2. **All physics interpretations are `shape, not a result`:** universal free fall across charges (`18a`), `m_active / m_inertial` (`18b`), and Ricci-flat/ball tidal ratios (`18c`) describe algebraic and discrete-walk shapes in clean-crystal toy walks; ZERO comparison with experimental values is made or implied.
3. **2D slice vs full 8D dynamic tidal trajectories (`18c`):** Momentum-transfer tidal checks ran directly on `3D A_3` FCC (`16D 3+5`) and the `8D Q(E_8)` `240`-root causal stub (`32D E_{10}`), whereas multi-step `W_split` position-acceleration curves (`T = 6..8`) evolved on `2D` (`x-y`) radial-transverse slices due to exponential `L^8` memory cost.
4. **Forced (`ReadMustWrite`) external potential (`U`):** Gravity here is a fixed background `U` sourced by `ReadMustWrite`, not self-consistent coupled dynamical back-reaction between packet stress and the Householder stub.
5. **Lattice discrete dispersion (`mu ~ O(1)` and light `mu`):** Both `m_passive/m_inertial` (`cos^2(mu)/(1 - c_th^2 sin^2(mu))`) and `m_active/m_inertial` (`tan(E_rest)/E_rest`) depart substantially from `1.000` at large lattice mass `mu ~ O(1)`, and fixed spin-chirality `C_3 = +-1` states split even at `k_0 = 0` when `theta(x) != th_0`.
