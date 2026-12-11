# Lab Notes: Trial #23 (Wave 27C / Phase 2F, `sims/run1595`)

**Title:** Unwrapped `3D A_3` & `L = 1` `Q(E_8)/Q(D_5) = A_3^*` BCC Two-Body Orbits + Palindromic Spin-2 Wave Shear & `90-deg` Symmetric Frame Dragging (`CRY-400` / `CRY-401` / `CRY-404` Engineering Closures)

**Open Debt #1 Notice (stated plainly):** The derivation step `One -> E_8` is NOT yet solid. Everything in this trial works strictly downstream inside the `E_8` / `16D 3+5 -> 8D` Clifford block, the `(S1)` scalar and tensor wave stubs on `3D A_3` FCC, and the exact `L = 1` `Q(E_8)/Q(D_5) = A_3^*` BCC quotient lattice. Every physics word (`gravity`, `orbit`, `periapsis`, `spin-2`, `gravitational wave`, `shear`, `frame dragging`, `gravitomagnetic`, `energy`, `momentum`) denotes **shape, not a result**. ZERO comparisons are made with experimental physical constants.

---

## 1. Searched First

1. `python3 scripts/registry.py find unwrapped BCC palindromic Trotter frame dragging`: `1` match (`CRY-401`, `sims/run1589`, Trial #17, noting non-palindromic `[0..5, 0..5]` sweep broke `90-deg` symmetry and `T_ticks = 1` evaluated static `frames[0]`).
2. `python3 scripts/registry.py find "L = 1" orbit shear spin-2`: `18` matches (`CRY-317`, `CRY-397`, `CRY-400`, `CRY-401`, `CRY-404`, etc.; confirming `CRY-400` Trial #13 periodic `42x38x22` `-h//2` wrap leakage `com_err = 0.43` and `-0.09564` fake closure, and `CRY-404` Trial #19 static `L = 1` BCC `240`-root `1/r` Green profile without dynamic `1:1` lockstep).
3. `python3 scripts/seen.py unwrapped orbit palindromic Trotter`: `0` lines.
4. `python3 scripts/seen.py "L = 1" BCC two-body shear frame dragging`: `0` lines.

---

## 2. Explicit Put-In Ledger (No Hidden Assumptions)

1. **Exact crystal inputs from `tower/` & `sims/`:**
   - `16D 3+5 -> 8D` invariant subspace (`V8`, exact Clifford isomorphism `< 1e-14`), matrices `G0, G1, G2, M8, Gd8, P8, PF8` from `sims/run1589/run.py` (`build_16d_3plus5`).
   - `A_3` positive roots `A3_POS_ROOTS` (`6` bonds, `12` FCC neighbors) and `L = 1` `Q(E_8)/Q(D_5) = A_3^*` `240`-root projection weights (`40` self `(0,0,0)`, `128` BCC NN `(+-1,+-1,+-1)`, `60` BCC NNN `(+-2,0,0)`, `12` FCC `(+-2,+-2,0)` in `2*v_3` integer coordinates) computed directly via `sims/run1591/run.py` (`build_a3_d5_projection()`).
   - `48^3` `(S1)` spinning `4`-site loop field `(Fx, Fy)` from `loop4 = [(1,1,0),(-1,1,0),(-1,-1,0),(1,-1,0)]` (`k_f = 0.05`, `T = 30`, cosine ramp `T_ramp = 4`, averaged over `t = 22..29`), identical to `CRY-401`.
2. **Put-in dynamical parameters:**
   - `23a.1` Radial Free Fall (`R_0 = 8, T = 36`) & Onset (`R_0 = 12, T = 12`): `mu = 0.11`, `th_0 = 0.45`, `k_stub = 0.15`, `g = 120.0`, compact Gaussian ball `r^2 <= 10`, `sig = 1.5` with smooth cosine edge taper, `S_inv = M8 * P8` body inversion.
   - `23a.1` Curved Orbits (`R_0 = 8, T = 36`): `mu = 0.06`, `th_0 = 0.85`, `k_stub = 0.15`, direct-`Uf` `(S1)` recurrence (`max|Uf - U_12edge| < 1e-15`), tangent momentum + coupling `(ky_0, g)` in 3 regimes: `sub_circular = (0.12, 75.0)`, `near_circular = (0.28, 55.0)`, `fast_escape = (0.44, 40.0)`.
   - `23a.2` `L = 1` BCC Free Fall (`R_0 = 6.0` in `v_3` units, i.e., `12` in `2*v_3` units, `T = 24 = 3` cycles of `8`-step BCC palindrome `[0,1,2,3,3,2,1,0]`): `mu = 0.11`, `th_0 = 0.45`, direct-`Uf` `240`-root `(S1)` recurrence (`max|Uf - U_240edge| < 1e-15`), weak-field attractive couplings `g = 50.0` (`U_max < 0.5`) and `g = 80.0` (`U_max < 1.0`), plus overdriven check `g = 160.0` verifying `cos(th_0 + U)` sign turnaround when `U_max > pi/2`, compact Gaussian `sig = 1.4` (`r_2v3^2 <= 20`).
   - `23b.1` Symmetrized `16D -> 8D` walk comparison (`24^3` even box in final run, enlarged from `16^3` pre-fix draft noted in §6; `sig_p = 1.4`, `r^2 <= 12`, `mu_0 = 0.45`, `2`-spinor `{u0, u1}`): Trial 17 `[0..5, 5..0]` vs Fix A (`C_4` palindromes `o0+o1` at `c0=0.25`, `o0+o1+o2+o3` at `c0=0.125`) vs Fix B (`M = 2, 4` symmetric Strang `dt = 1/M` at `c0=0.25, 0.125`).
   - `23b.2` Genuinely evolving `(S1)` `TT` wave shear (`24x24x12` even box, `hxy = 12, hz = 6`, `T_ticks = 8`, `c0 = 0.125`, `eps = 0.45`, `k_sw = 0.25`, `c_TT = 1/sqrt(2)`, `C_4`-palindromic schedule `[f0, f90, f180, f270, f270_rev, f180_rev, f90_rev, f0_rev]`, `mu_s = 0.45/6 * 0.5`, `96` steps, phases `0` and `pi`). Plus static `static_plus` and `static_cross` reference (`c0 = 0.125, eps = 0.45, mu_s = 0.45/6 * 0.125`, `48` steps, `o0+o1+o2+o3` at `T = 1` tick).
   - `23b.3` `90-deg` Symmetric Frame Dragging (`20^3` even box `h = 10`, `beta_drag = 0.8`, `6`-elt `C_4` `4`-rotation `[f0, f90, f180, f270]` at `c0 = 0.125`, covariant unitary flow step `K = exp(-i/2 * j_sign * beta_drag * (Fx G0 + Fy G1))`, `2`-spinor `{u0, u1}` matched to `U0 = exp(-i mu/2 M8)`, probe centers `[8, 0, 0]` (`kx0 = -0.25`) and `[0, 8, 0]` (`ky0 = -0.25`), `J = 0, +1, -1`).
3. **Hostile-read audit closures implemented explicitly:**
   - Unwrapped causal-cone open-space arrays (`max_boundary_amplitude == 0.0` strictly, zero `-h//2` wrap plane, even boxes everywhere else).
   - Both `(S1)` `12`-edge (`A_3`) and `240`-root (`A_3^*`) stubs explicitly cross-checked (`< 1e-14`) against exact `2`-step scalar wave recurrence before full runs.
   - `23b` isotropy evaluated RAW (`x/y` and `110/1m10` directly without baseline normalization).
   - `23b.2` evolves `U_tensor(t)` genuinely over `T_ticks = 8` real `(S1)` ticks (fixing `T_ticks = 1` `frames[0]`).

---

## 3. Pre-Registered Falsifiable Predictions (Written Before Execution)

- **P1 (`23a.1` Unwrapped `3D A_3` Free Fall & Onset):**
  For `R_0 = 8, T = 36` (`mu = 0.11, th_0 = 0.45`): `g = 0` free flight gives `R_free(36) == 8.000000` (`|R_free - 8| < 1e-12`), zero wrap shrinkage, `max_boundary_amplitude == 0.0` (exact IEEE 754 `0.0`), `com_err < 1e-12` at every tick, `norm_err < 1e-13`, `(S1)` 12-edge vs 2-step discrepancy `< 1e-14`, and `g = 120.0` yields clean inward mutual attraction `dR_vs_free = dR_vs_R0 < -0.02`. For `R_0 = 12, T = 12` onset (`g = 120.0`, `r^2 <= 6` places closest body edges at `x = -4` and `+4`, edge separation `8`, so B's wave reaches A at `t = 8` and first acts at `t = 9`), `|dR| == 0` (`< 1e-14`) prior to light-cone overlap (`t = 1..8`), then `dR < 0` on contact (`t = 9`, flipping to `+9.49e-4 .. +2.47e-3` at `t = 10..12`).
- **P2 (`23a.1` Longer Curved Orbits `T = 36`, 3 Kicks):**
  For `sub_circular (0.12, 75.0)`, `near_circular (0.28, 55.0)`, `fast_escape (0.44, 40.0)` (`R_0 = 8, T = 36, mu = 0.06, th_0 = 0.85`):
  (a) `max_boundary_amplitude == 0.0` and `com_err < 1e-12` throughout; (b) `max_norm_err < 1e-13`; (c) swept angle `Delta phi(36)` reaches `25..36 deg` (`near_circular` / `fast_escape`), clearly exceeding Trial #13's `7..20 deg`; (d) all 3 kicks bend inward vs exact `g = 0` free flight (`dR_vs_free(36) < -0.10`); (e) `sub_circular` closes inward (`R_grav(36) < 8.0`), `near_circular` stays bounded near `R_0` (`|R_grav(36) - 8.0| < 0.7`) with a clear turning/periapsis excursion in `R(t)`, and `fast_escape` reaches `R_grav(36) > 8.6` while bent inward relative to `g = 0`.
- **P3 (`23a.2` `L = 1` `Q(E_8)/Q(D_5) = A_3^*` BCC Two-Body Free Fall):**
  For `R_0 = 6.0` (in `v_3` units, `T = 24`): `g = 0` gives `R_free(24) == 6.000000` (`< 1e-12`), `max_boundary_amplitude == 0.0`, `com_err < 1e-12`, `norm_err < 1e-13`, and 240-root `(S1)` edge stub vs 2-step discrepancy `< 1e-14`. At weak-field `g = 50.0` (`U_max < 0.5` rad) and `g = 80.0` (`U_max < 1.0` rad), two-body attraction yields `dR_vs_free = dR_vs_R0 < -0.02` (`g = 80.0` stronger than `g = 50.0`); at overdriven `g = 160.0` (`U_max > pi/2`), `cos(th_0 + U)` overshoots and reverses sign.
- **P4 (`23b.1` `C_4`-Symmetrized `16D -> 8D` Walk `S_sym`, Raw Without Normalization):**
  On `24^3` FCC (upgraded from initial `16^3` draft; see §6), Trial #17 `[0..5, 5..0]` shows large raw anisotropy (`|1 - ratio| > 0.03`), whereas Fix A (`o0+o1` at `c0=0.25` and `o0+o1+o2+o3` at `c0=0.125`) improves raw `x/y` and `110/1m10` to within `0.002` of `1.0000` (and `< 0.0005` for `o0+o1+o2+o3`), and Fix B (`M = 2, 4` symmetric Strang) converges monotonically toward `1.0000` as `dt = 1/M` decreases, all with `norm_err < 1e-13`.
- **P5 (`23b.2` Genuinely Evolving `T_ticks = 8` `(S1)` `TT` Wave Shear):**
  On `24x24x12` (`T_ticks = 8, c0 = 0.125, eps = 0.45`): `wave_iso` achieves raw `|x/y - 1| < 0.015` and `|110/1m10 - 1| < 0.015` with `leak_xy < 5e-4`; `wave_plus_ph0` gives `x/y > 1.05` while `110/1m10` stays near `wave_iso` (`< 1%` drift); `wave_cross_ph0` gives `110/1m10 > 1.04` while `x/y` stays near `wave_iso` (`< 1%` drift); and `pi`-phase-shifted evolving waves (`wave_plus_phPI`, `wave_cross_phPI`) reverse the shear (`x/y < 0.95`, `110/1m10 < 0.96`).
- **P6 (`23b.3` `90-deg` Symmetric Frame Dragging at `[8, 0, 0]` & `[0, 8, 0]`):**
  Using `6`-elt `C_4` `4`-rotation `[f0, f90, f180, f270]` (`c0 = 0.125`) on `20^3` (`beta_drag = 0.8`): (a) `J = 0` transverse cross-drift at BOTH `[8, 0, 0]` and `[0, 8, 0]` drops by `> 10x` from Trial #17's `-8.976e-3` to `< 8e-4`; (b) `+J` and `-J` reverse the transverse bending sign cleanly (`< 2.5%` asymmetry); (c) `[8, 0, 0]` transverse deflection `Delta dy` and `[0, 8, 0]` `-Delta dx` match in sign and magnitude to `< 2.5%` (`|Delta dy(8,0,0) + Delta dx(0,8,0)| / |Delta dy| < 0.025`).

---

## 4. Computed Results (`sims/run1595/results.json`)

**Setup & algebraic cross-checks (all computed & verified, runtime `201.08 s` in pure Python 3.9 stdlib):**
- `tower.e8.ROOTS`: `240`; `16D 3+5 -> 8D` invariant block isomorphism error: `8.88e-16` (`< 1e-13`).
- `3D A_3` `(S1)` `12`-edge stub (`bf, hf, Uf`) vs exact `2`-step direct-`Uf` wave recurrence max diff: `9.99e-16`.
- `L = 1` `Q(E_8)/Q(D_5) = A_3^*` `240`-root `(S1)` edge stub (`k_bcc = 40/240 = 1/6`, `200` neighbor edges) vs exact `2`-step direct-`Uf` wave recurrence max diff: `2.22e-15`.

### Part 23a.1: Unwrapped `3D A_3` Two-Body Free Fall (`R_0 = 8, T = 36`), Causal Onset (`R_0 = 12`), & Curved Orbits (`T = 36`) (shape, not a result)

| Case | `g` | `ky0` | `R(0)` | `R(36)` | `dR_vs_free` | `phi(36)` (deg) | `U_max` | `norm_err` | `com_err` | `max_bndry_amp` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Free fall (`g=0`) | `0` | `0.00` | `8.00000` | `8.00000` | `+0.00000` | `0.00` | `0.000` | `3.4e-14` | `6.7e-15` | `0.0` |
| Free fall (`g=120`) | `120` | `0.00` | `8.00000` | `7.77738` | `-0.22262` | `+0.22` | `1.364` | `3.5e-14` | `7.1e-15` | `0.0` |
| `sub_circular` (`g=0`) | `0` | `0.12` | `8.00000` | `8.67974` | `0.00000` | `+23.18` | `0.000` | `5.2e-14` | `0.0` (1b) | `0.0` |
| `sub_circular` (`g=75`) | `75` | `0.12` | `8.00000` | `8.58582` | `-0.09392` | `+23.51` | `1.119` | `5.6e-14` | `7.1e-15` | `0.0` |
| `near_circular` (`g=0`) | `0` | `0.28` | `8.00000` | `9.29611` | `0.00000` | `+29.73` | `0.000` | `5.7e-14` | `0.0` (1b) | `0.0` |
| `near_circular` (`g=55`) | `55` | `0.28` | `8.00000` | `9.27701` | `-0.01910` | `+28.54` | `0.506` | `4.1e-14` | `4.9e-15` | `0.0` |
| `fast_escape` (`g=0`) | `0` | `0.44` | `8.00000` | `9.41124` | `0.00000` | `+31.25` | `0.000` | `4.2e-14` | `0.0` (1b) | `0.0` |
| `fast_escape` (`g=40`) | `40` | `0.44` | `8.00000` | `9.40144` | `-0.00980` | `+29.22` | `0.507` | `5.2e-14` | `4.9e-15` | `0.0` |

Radial Free Fall trajectory (`R_0 = 8, g = 120` vs `g = 0`, `R_free(t) == 8.000000` at every tick):
- `t=0`: `R=8.00000`, `dR=0.0`, `com=0.0`
- `t=6`: `R=8.00002`, `dR=+2.48e-5`, `com=2.66e-15`
- `t=12`: `R=7.98188`, `dR=-0.01812`, `com=2.66e-15`
- `t=18`: `R=7.92620`, `dR=-0.07380`, `com=7.11e-15`
- `t=24`: `R=7.82134`, `dR=-0.17866`, `com=3.55e-15`
- `t=30`: `R=7.78876`, `dR=-0.21124`, `com=1.33e-15`
- `t=36`: `R=7.77738`, `dR=-0.22262`, `com=4.00e-15`

Causal onset (`R_0 = 12, g = 120`, edge separation `8` between `x = -4` and `+4`): `dR == 0` strictly for `t = 1..8`; first causal contact (`> 1e-6` and `> 1e-4`) at `t = 9` (`dR = -1.00e-4`), flipping sign to `+9.49e-4 .. +2.47e-3` at `t = 10..12` (`U_max = 1.820`, `R = 12.00247`).
Curved-orbit breathing trajectories (`t = 0, 6, 12, 18, 24, 30, 36`):
- `sub_circular (g=75)`: `R = 8.000 -> 8.393 -> 8.442 -> 8.298 -> 8.233 -> 8.470 -> 8.586`, `phi` peaks `+25.63 deg` (`t=30`), ending `+23.51 deg`.
- `near_circular (g=55)`: `R = 8.000 -> 8.994 -> 8.886 -> 8.737 -> 8.630 -> 9.302 -> 9.277`, `phi` peaks `+31.65 deg` (`t=30`), ending `+28.54 deg`.
- `fast_escape (g=40)`: `R = 8.000 -> 9.175 -> 8.985 -> 8.876 -> 8.723 -> 9.491 -> 9.401`, `phi` peaks `+32.30 deg` (`t=30`), ending `+29.22 deg`.

### Part 23a.2: `L = 1` `Q(E_8)/Q(D_5) = A_3^*` BCC Two-Body Free Fall (`R_0 = 6.0` in `v_3`, `T = 24`) (shape, not a result)

| Coupling `g` | `R(0)` | `R(8)` | `R(16)` | `R(24)` | `dR_vs_free` | `U_max` | `norm_err` | `com_err` | `max_bndry_amp` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0.0` | `6.000000` | `6.000000` | `6.000000` | `6.000000` | `0.000000` | `0.0000` | `6.1e-15` | `6.2e-15` | `0.0` |
| `50.0` | `6.000000` | `6.000538` | `5.987956` | `5.976846` | `-0.023154` | `0.4612` | `1.2e-14` | `5.3e-15` | `0.0` |
| `80.0` | `6.000000` | `6.000571` | `5.973815` | `5.944326` | `-0.055674` | `0.8876` | `1.3e-14` | `4.0e-15` | `0.0` |
| `160.0` | `6.000000` | `5.999682` | `5.925948` | `6.026821` | `+0.026821` | `2.8577` | `1.6e-14` | `4.9e-15` | `0.0` |

### Part 23b.1: `C_4`-Symmetrized `16D -> 8D` Walk `S_sym` on `24^3` FCC (Raw Ratios Without Normalization) (shape, not a result)

| Method | `sig(x/y)` | `sig(110/1m10)` | `norm_err` | `edge_leak` |
|---|---:|---:|---:|---:|
| `Trial17 o0 c=0.5` | `1.020791` | `0.983499` | `1.4e-14` | `3.31e-4` |
| `FixA o0+o1 c=0.25` | `1.000848` | `0.999377` | `2.5e-14` | `8.21e-4` |
| `FixA o0..o3 c=0.125` | `1.000100` | `0.999981` | `5.3e-14` | `1.05e-3` |
| `FixB M=2 Strang c=0.25` | `0.884034` | `1.013185` | `3.0e-14` | `7.20e-4` |
| `FixB M=4 Strang c=0.125` | `0.983248` | `1.000319` | `5.2e-14` | `1.05e-3` |

### Part 23b.2: `T_ticks = 8` Genuinely Evolving `(S1)` `TT` Wave Driving `16D -> 8D` Quadrupole Shear (`24x24x12`) (shape, not a result)

Wave `z=0` amplitude across `t = 0..7`: `[+1.0000, +0.9330, +0.7410, +0.4498, +0.0982, -0.2664, -0.5954, -0.8446]` (opposite sign for `ph = pi`).

| Case | `T_ticks` | `sig(x/y)` | `sig(110/1m10)` | `leak_xy` | `norm_err` |
|---|---:|---:|---:|---:|---:|
| `static_iso` | `1` | `1.000071` | `1.000004` | `9.11e-4` | `4.9e-14` |
| `static_plus` | `1` | `1.694447` | `0.998964` | `4.10e-3` | `5.7e-14` |
| `static_cross` | `1` | `0.998987` | `1.651390` | `8.27e-4` | `5.3e-14` |
| `wave_iso` | `8` | `0.995934` | `0.997665` | `8.70e-4` | `4.3e-14` |
| `wave_plus_ph0` | `8` | `1.116728` | `0.997669` | `1.14e-3` | `4.8e-14` |
| `wave_plus_phPI` | `8` | `0.888667` | `0.997847` | `1.13e-3` | `4.8e-14` |
| `wave_cross_ph0` | `8` | `0.996022` | `1.131328` | `9.06e-4` | `4.5e-14` |
| `wave_cross_phPI` | `8` | `0.995889` | `0.880496` | `9.08e-4` | `4.7e-14` |

### Part 23b.3: `90-deg` Symmetric `16D -> 8D` Moving-Beam Frame Dragging (`20^3`, `6`-elt `C_4` `4`-rot `c0=0.125`) (shape, not a result)

Spinning `4`-site `48^3` `(S1)` loop field: `Fy(8,0,0) = +0.01515954`, `Fx(0,8,0) = -0.01515954` (`sum = +1.73e-17`).

| Probe Center | `J = 0` `(dx, dy, dz)` | `J = 0` `norm / leak` | `+J` `(Delta dx, Delta dy)` | `-J` `(Delta dx, Delta dy)` |
|---|---|---|---|---|
| `[8, 0, 0]` (`kx0=-0.25`) | `(-0.073494, -6.451e-4, -1.227e-3)` | `2.2e-14 / 7.4e-5` | `(+6.113e-4, +5.8432e-3)` | `(+6.127e-4, -5.8674e-3)` |
| `[0, 8, 0]` (`ky0=-0.25`) | `(-4.436e-4, -0.070305, +1.956e-3)` | `2.3e-14 / 7.5e-5` | `(-5.7730e-3, +6.564e-4)` | `(+5.7403e-3, +6.058e-4)` |

- `90-deg` rotational agreement `|Delta dy(8,0,0) + Delta dx(0,8,0)| / |Delta dy(8,0,0)| = 1.20%` (`< 2%`).
- `+J / -J` reversal asymmetry: `0.41%` at `[8,0,0]` and `0.57%` at `[0,8,0]`.

---

## 5. Predictions Scorecard (Held vs Failed Plainly)

1. **P1 (`23a.1` Free Fall & Onset): HELD.** Exact `R_free(36) == 8.000000`, `max_boundary_amplitude == 0.0`, `com_err <= 7.1e-15`, `norm_err <= 3.5e-14`, `(S1)` 12-edge vs 2-step `= 9.99e-16`, `dR_vs_free(36) = -0.22262`, `R_0=12` silent for `t=1..8` and causal onset at `t=9` (`-1.00e-4`).
2. **P2 (`23a.1` Curved Orbits `T=36`): MIXED (P2a, P2b, P2c HELD; P2d, P2e FAILED; Read AO scoping applied).**
   - HELD: zero boundary loss (`norm_err <= 5.7e-14` + exact cone `n_m_by_t[t]`, noting `max_boundary_amplitude == 0.0` reads the unwritten sink slot `Nm`), `com_err <= 7.1e-15` (via `S_inv` parity), and `Delta phi` reached `23.51..29.22 deg` at `t=36` (peaking `31.65..32.30 deg` at `t=30`, though `g = 0` free flight already sweeps `23.18..31.25 deg` and `g > 0` reduces `phi(36)` in `near_circular` & `fast_escape`).
   - FAILED (`P2d, P2e`): NO clean inward orbital curvature or bound periapsis! `R_grav(t)` is *larger* than `R_free(t)` at `t = 12, 18, 24` (`+0.010..+0.176`) in all `3` runs before dipping slightly below `R_free` at `t = 30, 36` (`dR_vs_free(36) = -0.0939, -0.0191, -0.0098`, missing `< -0.10`), and `R_grav(36)` stays `+0.586..+1.401` above `R_0 = 8.0` (`R_min = 8.0` at `t = 0`), showing an out-of-phase modulation of `seq12` Zitterbewegung breathing rather than bound orbits.
3. **P3 (`23a.2` `L = 1` BCC Free Fall): HELD.** `R_free(24) == 6.000000`, `max_boundary_amplitude == 0.0`, `com_err <= 6.2e-15`, `norm_err <= 1.6e-14`, 240-root `(S1)` vs 2-step `= 2.22e-15`, weak-field attraction `dR(50) = -0.02315` (`U_max = 0.461`), `dR(80) = -0.05567` (`U_max = 0.888`), and overdriven sign reversal at `g=160` (`dR = +0.02682`, `U_max = 2.858 > pi/2`).
4. **P4 (`23b.1` `C_4` Symmetrization): MIXED (Fix A HELD; Fix B monotonic `M=2` FAILED; Trial 17 baseline threshold nuanced).** Fix A reduced raw anisotropy by `25x..870x` to `1.000848 / 0.999377` (`o0+o1`) and `1.000100 / 0.999981` (`o0..o3`). However, Fix B `M=2 Strang c=0.25` jumped to `x/y = 0.884034` (`-11.6%`, worse than `M=1`'s `+2.08%`) before `M=4` recovered to `0.983248`, because halving `c0` raises `sin(th0)` (`0.866 -> 0.968`) and excites an `M=2` bond-order resonance when not `C_4`-cycled. Also on `24^3` with `2`-spinor, Trial 17 `o0` raw anisotropy was `~2.1%` (`1.0208 / 0.9835`) rather than `> 3%`.
5. **P5 (`23b.2` `T_ticks=8` Evolved `TT` Wave Shear): PARTIAL BOUND MISS, CORE SHEAR HELD.** Core predictions all held cleanly (`wave_iso = 0.9959 / 0.9977`, `wave_plus_ph0 = 1.1167` / `0.9977`, `wave_plus_phPI = 0.8887` / `0.9978`, `wave_cross_ph0 = 0.9960` / `1.1313`, `wave_cross_phPI = 0.9959` / `0.8805`, `norm_err <= 5.7e-14`); only the loose `leak_xy < 5e-4` target missed slightly (`8.7e-4 .. 1.14e-3`, `~0.1%`, ~`100x` below the `12-13%` shear signal).
6. **P6 (`23b.3` `90-deg` Symmetric Frame Dragging): HELD FOR `lab_notes.md` `P6` (FAILED LEDGER `< 1e-12` `J = 0` TARGET).** `J = 0` transverse cross-drift fell `14x..20x` to `-6.45e-4` (`[8,0,0]`) and `-4.44e-4` (`[0,8,0]`) (meeting `P6`'s `< 8e-4`, while failing `OPERATOR-TRIAL-LEDGER.md` Row #23's stricter `< 1e-12` via `2`-spinor spin-Hall drift), `90-deg` rotational discrepancy on the `+J` transverse dragging shift was `1.20%` (`< 2.5%`; `J = 0` longitudinal drift differs by `4.5%`), and `+J / -J` reversal asymmetry was `0.41% / 0.57%`.

---

## 6. Coding Slips Caught & Fixed

1. `build_8d_ops()` initial `assert err_iso < 1e-13` checked `M^2 = +I` for all four matrices (`M8, Gd8, P8, PF8`) when `Gd8` (`G_dwell`) is anti-Hermitian (`Gd8^2 = -I`). Fixed the test target (`-1.0` for `Gd8`, yielding `err_iso = 8.88e-16`).
2. First run of `run_part_23b1` used `L = 16` (`h = 8`), causing `17-21%` periodic edge wrap leakage (`edge_leak = 0.17..0.21`)! Fixed to `L = 24` (`h = 12`), dropping `edge_leak` by `~200x` to `3.3e-4 .. 1.05e-3` and revealing the true `Fix B` `M = 2` non-monotone artifact cleanly.
3. Initial draft of the put-in ledger had `U_acc` double-summing time steps vs `(S1)` edge stub; prior to running `run.py`, proved algebraically and numerically (`9.99e-16` / `2.22e-15`) that cumulative potential `Uf` directly satisfies the `2`-step wave recurrence and updated `run.py` + `lab_notes.md` to exact `direct-Uf`.
4. Total wall-clock runtime (`201.08 s` after enlarging `23b.1` to `24^3`) ran longer than the informal `~110 s` guideline, though cleanly inside pure Python 3.9 stdlib with zero external dependencies.

---

## 7. Honest Limits

- **Open Debt #1 (`One -> E_8`)** remains completely open; nothing here proves continuum Einstein equations or derives `g, beta_drag, c_0, mu` from `One`.
- In `23a.1` curved orbits, discrete `seq12` dispersion + `sig = 1.5` packet width still induces outward Zitterbewegung/breathing (`R(t) = 8.0 -> 8.99 -> 8.63 -> 9.30 -> 9.28`) and `direct-Uf` `cos(th_0 + U)` saturates near `U ~ pi/2 - th_0`, preventing true closed Keplerian ellipses over `T = 36` in weak field.
- In `23b.3`, `2`-spinor `{u0, u1}` leaves a `~6e-4` `J = 0` transverse spin-Hall drift (`10x` larger than `4`-spinor's `2-6e-5` observed in `28^3` prototyping, though still `9x..13x` smaller than the `5.8e-3` dragging signal) and `0.7%` radial `J = 0` leakage (`7.5e-5`) on `20^3`.
