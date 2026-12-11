# Lab Notes: Run 1605 (Knot Wave 8 W8-3: Why `3+1`, `E_10` Inflation & Bounce, and Arrow of Time)

Date: 29 Nov 2026
Target Conundrums: `CRY-130` (why three directions and one time), `CRY-141` (inflation), `CRY-131` (the Big Bang), `CRY-142` (the arrow of time).
Environment: 100% pure clean crystal ONLY (system `python3` stdlib + `tower/` ONLY; zero `.venv`, zero `numpy`/`scipy`/`sympy`, zero `lean`/`lake`, zero old-map imports or files).
Status: Run completed cleanly in `5.792s`, saved to `sims/run1605/results.json`.
Standing of physics labels: Every physics label (`3+1 spacetime`, `Lorentzian`, `Dirac`, `Weyl`, `Kasner`, `DeWitt`, `inflation`, `de Sitter`, `Hartle-Hawking bounce`, `Big Bang`, `Casimir`, `arrow of time`, `Janus`, `CP`/`T` violation) denotes **shape, not a result**. Zero comparisons with measured physical constants appear anywhere.

---

## 1. Searched First (`registry.py find` and `seen.py`, pure `python3`)

1. `python3 scripts/registry.py find "three directions" "inflation" "arrow of time"`:
   `0 records hold at least half of: three directions, inflation, arrow of time`.
2. `python3 scripts/seen.py "three directions" "CRY-130"`:
   `5 lines` including `MAP.md` (`CRY-130` open in `names: the floor`, `5/6` proven), `registry/results/crystal.jsonl` (`CRY-130` lead), and `sims/run1583/lab_notes.md` (Trial #11: `W(E_8)` irreducibility, `E_{10}` `E_6^perp` = `A_3` signature `(3, 1, 0)`, `E_{10}` Kasner `(6, 4)` / `(7, 3)` vs `(3, 7)` = `0.1%`, Huygens `d=3` + Ehrenfest stability).
3. `python3 scripts/seen.py "inflation" "Big Bang" "arrow"`:
   `14 lines` including `CRY-131` (the Big Bang, open), `CRY-080` (Poincare recurrence + `E_9` drift + `E_{10}` Loschmidt/Lehmer dichotomy), `CRY-454` (`E10KasnerBilliard.lean` master showcase), and `notes/tower-big-bang-2026-11-26.md` (old-map/sandbox note, NOT used as support).
4. Clean-crystal context inspected directly: `tower/e8.py`, `tower/stack.py`, `tower/days.py`, `Physics/Gravity/E10KasnerBilliard.lean`, `sims/run1583/lab_notes.md`, `notes/storeys/knot-wave1-k1b-quaternionic-e1-complex-time.md` (`K1b`), `notes/storeys/knot-wave2-s6-born-rule-quaternion-arrow.md` (`S6`), `notes/storeys/knot-wave3-w1-e10-dynamical-gravity-metric.md` (`W3-1`), `notes/storeys/knot-wave4-w2-3d-fcc-pg-kerr-and-e12-trace.md` (`W4-2`), `notes/storeys/knot-wave4-w6-e10-leptogenesis-washout-and-nu4.md` (`W4-6`), `notes/storeys/knot-wave5-w2-dark-matter-spectrum-and-unimodular-lambda.md` (`W5-2`).

---

## 2. What Is Put In

1. **Open Debt #1 (global):** `E_8` and its Dynkin tail `8 - 9 - 10 - 11 - 12 - 13 - 14` (`tower/e8.py`, `tower/stack.py`) are taken as given.
2. **Test 1 inputs:** Exact `C_n` Cartan matrices (`n = 8..14`), quaternion algebra `H` and complex-time biquaternions `C x H`, explicit Clifford matrices `Cl(1, d)` (`d = 1..5`), `A_d` root counts, `D = d + 1` graviton/rSplit/Huygens/Ehrenfest formulas (`CRY-077, 085, 086, 130`), and `D = 11` DeWitt metric `G_{ab} = delta_{ab} - 1`.
3. **Test 2 inputs:** `E_{10}` fundamental-chamber Kasner billiard (`9` symmetry walls + electric wall `beta^1 + beta^2 + beta^3 = 0`), `E_{10}` Lehmer matrix `MD10`, `W5-2`'s `E_8` `(P, P)` Casimir coefficient `C_Cas = +6.700` coupled to anisotropic `3 + d_int` FLRW minisuperspace, and Hartle-Hawking unimodular minisuperspace (`H^2 = Lambda_int/3 - k/a^2`, `k = +1`, `Lambda_int > 0` put in as reading) with `E_1` complex time `tau = tau_E + i t`.
4. **Test 3 inputs:** Reversible `E_{10}` `MD10` (`F10^2 = G10^2 = I`) on `1,000` localized integer states in `Z^{10}`, and a strictly unitary split-step `FCC12` (`L = 10`, `500` sites) `3`-flavor quantum walk coupled to a `W4-6`-type `w_0 * CP` (`P Y^T P = Y^*`) Yukawa matrix with `Z_5` complex-time phase `zeta_5 = exp(2 pi i / 5)`.

---

## 3. Pre-Registered Predictions (Written Before Writing or Running `run.py`)

### Test 1: Why `3+1` (`CRY-130`)
- **P1A (`E_8..E_{14}` Cartan Signatures, `E_8^perp`, and DeWitt Isometry):**
  `det(C_n) = 9 - n`, Sylvester inertia `(8,0,0), (8,0,1), (n-1, 1, 0)` (`n = 10..14`), `E_8^perp` spans `{delta_n} + A_{n-9}` with signature `(0,0,1)` (`E_9`) and `(n-9, 1, 0)` (`n = 10..14`), `(E_8 x A_{n-9})^perp` has primitive integer vector `w_time(n)` with `nrm = -(n-9)(n-8)`, and DeWitt isometry `Phi_n^T G_n Phi_n = C_n` holds with `0` error for `n = 10..14`.
- **P1B (Algebraic Uniqueness of `d = 3`, `D = 4`):**
  Quaternionic `E_1` gives `Im(H) = R^3`, `Spin(3) = SU(2)`, `SL(2, C) = Spin(1, 3)`. `Cl(1, d)` chiral Weyl projectors exist ONLY in even `D = 2, 4, 6` (`d = 1, 3, 5`), failing at `d = 4` (`D = 5`, `E_{13}` `A_4`). Across `d = 1..10`, `d = 3` (`D = 4`, `E_{12} = E_8 perp A_3`) is unique for combining `12`-neighbor `FCC` matching `SL(2, C)` Weyl spinors, `D(D-3)/2 = 2`, `rSplit(D) = 2`, Huygens odd `d >= 3`, and Ehrenfest `4 - d > 0`.
- **P1C (`E_{10}` Kasner Wall Splitting No-Go for `3+7`):**
  Unordered electric/symmetry walls are `S_{10}`-symmetric, and across `200` trajectories x `500` bounces (`100,000` bounces), `(3, 7)` will occur in `< 2%` of bounces while `(6, 4)` and `(7, 3)` dominate.

### Test 2: `E_{10}` Billiard + Casimir Inflation & `E_1` Complex-Time Bounce (`CRY-141`, `CRY-131`)
- **P2A (`E_{10}` Billiard Invariants & Lyapunov Chaos):**
  All `100,000` bounces keep `sum p_i = 1`, `sum p_i^2 = 1`, constant `Sigma^2 = 9/20 = 0.45`, and positive Lyapunov rate `lambda_L > 0`.
- **P2B (Lehmer Stretching & `E_8` Positive Casimir `3 + d_int` Minisuperspace Obstruction):**
  `MD10` Lehmer stretching gives `(6, 4)` anisotropic growth, NOT `3+7` inflation. Pure `E_8` positive Casimir `rho = +6.700 / b^4` (`d_int = 7, 6`) gives no sustained `3D` inflation and causes internal runaway `b -> +infty` with `4D` Einstein-frame slow-roll `epsilon_V = 121/63` (`d_int=7`) and `25/12` (`d_int=6`) both `> 1` (decelerating); only an explicit stabilizing minimum `V_E(b_0) > 0` sustains `a'' > 0` with `b ~ const`.
- **P2C (Quaternionic `E_1` Complex-Time Hartle-Hawking No-Boundary Bounce):**
  Smooth `S^4` cap `a_E(tau_E) = (1/H_0) sin(H_0 tau_E)` (`K = 24 H_0^4`, zero singularity) matches `C^1`-smoothly at `tau_E = pi/(2 H_0)` onto Lorentzian de Sitter `a_L(t) = (1/H_0) cosh(H_0 t)`.

### Test 3: Arrow of Time (`CRY-142`)
- **P3A (Janus Double-Arrow from Minimal-Entropy `t = 0` Seed):**
  Coarse-grained entropy grows in BOTH `+t` and `-t` away from `t = 0` in reversible `E_{10}` `MD10` and unitary `FCC12`.
- **P3B (`w_0 * CP` Microscopic `T`-Violation vs Coarse-Grained Entropy Rate):**
  `w_0 * CP` breaks microscopic `T` (`|P(a->b) - P(b->a)| > 0`), while `S_cg(+t) == S_cg(-t)` for `CP`/parity-symmetric seeds, and unitarity forces entropy growth in both `+t` and `-t` regardless of `CP`-asymmetric seeding.

---

## 4. Results (`sims/run1605/results.json`, `5.792s`)

### Test 1 (`CRY-130`)
- **P1A (`HELD`):**
  - `E_8..E_{14}` exact Cartan data:
    - `E_8`: `det = +1`, sig `(8, 0, 0)`, `E_8^perp` dim `0`.
    - `E_9`: `det = 0`, sig `(8, 0, 1)`, `E_8^perp` = `null delta_9`, sig `(0, 0, 1)`, `w_time = (2,3,4,6,5,4,3,2,1)`, `nrm = 0`.
    - `E_{10}`: `det = -1`, sig `(9, 1, 0)`, `E_8^perp` sig `(1, 1, 0)`, `A_1`, `w_time[8..9] = (2, 1)`, `nrm = -2`, `det(Phi_{10}) = 1/3`, isometry err `0`.
    - `E_{11}`: `det = -2`, sig `(10, 1, 0)`, `E_8^perp` sig `(2, 1, 0)`, `A_2`, `w_time[8..10] = (3, 2, 1)`, `nrm = -6`, `det(Phi_{11}) = 2/3`, isometry err `0`.
    - `E_{12}`: `det = -3`, sig `(11, 1, 0)`, `E_8^perp` sig `(3, 1, 0)` (`3+1`!), `A_3` (`FCC`), `w_time[8..11] = (4, 3, 2, 1)`, `nrm = -12`, `det(Phi_{12}) = 1`, isometry err `0`.
    - `E_{13}`: `det = -4`, sig `(12, 1, 0)`, `E_8^perp` sig `(4, 1, 0)`, `A_4`, `w_time[8..12] = (5, 4, 3, 2, 1)`, `nrm = -20`, `det(Phi_{13}) = 4/3`, isometry err `0`.
    - `E_{14}`: `det = -5`, sig `(13, 1, 0)`, `E_8^perp` sig `(5, 1, 0)`, `A_5`, `w_time[8..13] = (6, 5, 4, 3, 2, 1)`, `nrm = -30`, `det(Phi_{14}) = 5/3`, isometry err `0`.
- **P1B (`HELD`):**
  - Quaternionic `H` gives Euclidean form (`err = 0.0`), complex-time `C x H` gives Lorentzian wave form (`err = 5.55e-17`).
  - `Cl(1, d)` explicit matrix check (`err = 0.0`): Weyl split exists at `d = 1 (D=2, C^2)`, `d = 3 (D=4, C^4)`, `d = 5 (D=6, C^8)`, and FAILS at `d = 2 (D=3, C^2)` and `d = 4 (D=5, C^4, E_13 A_4)` where `Gamma_*` commutes with all `gamma_mu`.
  - Only `d = 3` (`D = 4`, `E_{12}`) simultaneously has `Spin(3) = SU(2)` (`E_1`), `Spin(1,3) = SL(2, C)` Weyl fermions, `A_3` `12`-root `FCC`, `D(D-3)/2 = 2`, `rSplit(4) = 2`, Huygens sharp front (`d >= 3` odd), and Ehrenfest bound orbits (`4 - d > 0`).
- **P1C (`HELD`):**
  - `100,000` epoch bounces (`200` rays x `500` bounces): `(3, 7): 22 (0.022%)`, `(4, 6): 2,444 (2.444%)`, `(5, 5): 16,900 (16.900%)`, `(6, 4): 45,975 (45.975%)`, `(7, 3): 31,718 (31.718%)`, `(8, 2): 2,934 (2.934%)`, `(9, 1): 7 (0.007%)`; mean `n_+ = 6.1575`. Level-`0` `E_{10}` does NOT select `3+7`.

### Test 2 (`CRY-141`, `CRY-131`)
- **P2A (`HELD`):**
  - `max |sum p_i - 1| = 4.44e-16`, `max |sum p_i^2 - 1| = 4.44e-16`, `Sigma^2 = 0.45` (`max err = 2.22e-16`). Continuous ray hits: `90,377` symmetry, `9,623` electric; Lyapunov rate `0.016557` per wall hit and `0.975146` per `ln ||beta||`.
- **P2B (`HELD WITH FRAME CLARIFICATION`):**
  - `MD10` Lehmer: `lam = 1.17628081826` (`ln lam = 0.162358`), DeWitt Kasner signature `(6, 4)`, NOT `3+7` or isotropic.
  - Pure `E_8` `(P, P)` Casimir `rho = +6.700 / b^4` integrated to `t_J = 200.0`:
    - `d_int = 7`: `3D` Jordan scale factor **contracts** (`N_efolds_3D_Jordan = -1.4040`, `H_a(200) = -0.001592`) while `b` runs away (`1.0 -> 18.648`). In `4D` Einstein proper time `t_E`, `eps_H_Einstein_end = 1.920566` (matching exact `121/63 = 1.920635`), giving `d^2 a_E / d t_E^2 < 0` (`-6.02e-14`, decelerating power-law).
    - `d_int = 6`: `N_efolds_3D_Jordan = -1.3526`, `b: 1.0 -> 21.186`, `eps_H_Einstein_end = 2.082672` (matching exact `25/12 = 2.083333`), `d^2 a_E / d t_E^2 < 0`.
  - Stabilized `V_E` minimum (`d_int = 7`, `V0 = 3, m^2 = 20`): `b` oscillates near `1.005` (`1.05 -> 1.0046`), `N_efolds_3D_Jordan = 10.8680`, `N_efolds_4D_Einstein = 10.7133`, `eps_H_Einstein_end = 1.7e-5`, `d^2 a_E / d t_E^2 > 0` (`+1.000059`).
- **P2C (`HELD`):**
  - Euclidean `S^4` cap (`tau_E = 0..1.5707963268`): `max |a_E - sin(tau_E)| = 4.57e-13`, `max |K - 24 H_0^4| = 7.84e-11`. Smooth bounce at `a = 1.0`, `a' = 1e-12` onto Lorentzian de Sitter (`t = 0..8.0`): `max |a_L - cosh(t)| = 9.84e-7`, `max |K - 24 H_0^4| = 1.48e-11`, `max Friedmann err = 6.18e-13`, `a(8) = 1490.479`, `N_efolds = 7.3069`.

### Test 3 (`CRY-142`)
- **P3A (`HELD`):**
  - Reversible `E_{10}` `MD10` (`1,000` integer states): `S_box10` grows monotonically in BOTH directions from `t = 0` (`0.000` -> `3.465, 4.504, 5.201, 5.774, 6.278, 6.606` at `t = 5..30`; and `3.377, 4.420, 5.141, 5.798, 6.343, 6.694` at `t = -5..-30`).
  - Unitary `FCC_{10}` (`500` sites, `max norm err <= 2.89e-15`, `5`-step return err `<= 3.00e-16`): `S_site` jumps from `0.0` at `t = 0` to `2.4849 (t=+-1), 5.1071 (t=+-5), 5.5344 (t=+-10), 4.9419 (t=+-20)` (finite `L = 10` torus wrap after `t ~ 10`).
- **P3B (`HELD WITH SHARP ALGEBRAIC DISTINCTION`):**
  - **Algebraic trap caught:** A single `3 x 3` Hermitian matrix `H = Y + Y^\dagger` obeying `P H^T P = H^*` automatically commutes with `P` (`[P, H] = 0`) and reduces to a `2 x 2 (+) 1 x 1` block-diagonal matrix with **zero** `T`-asymmetry `|U_{ij}|^2 - |U_{ji}|^2 = 0`. Using the non-commuting `w_0 * CP` Hermitian pair `H_1 = Y_{w0}^\dagger Y_{w0}` and `H_2 = Y_{w0} Y_{w0}^\dagger` (`P Y_{w0}^T P = Y_{w0}^*`, err `0.0`) breaks microscopic `T` cleanly: `max |P_{i->j} - P_{j->i}| = 0.088371` (`1` step) and `0.139842` (`2` steps).
  - Across ALL four seeds (`seed_cp_sym`, `seed_flav0_cp_asym`, `seed_chiral_complex`, `control_no_CP_chiral`), **`S_site(+t) == S_site(-t)` to `<= 8.88e-15`**.
  - Meanwhile, internal flavor probabilities DO exhibit strong `+t` vs `-t` `T`-asymmetry when `w_0 * CP` is on (`max |P_f0(+t) - P_f0(-t)| = 0.1235` for `seed_cp_sym`, `0.4621` for `seed_chiral_complex`; `max |P_f2(+t) - P_f2(-t)| = 0.2331` for `seed_flav0_cp_asym`), vs `0.000` in `control_no_CP_chiral`.

---

## 5. Failed Predictions, Slips, and Limits

- **Failed predictions / subtleties:**
  - In `P2B`, pure `E_8` Casimir in `3D` Jordan frame did not merely fail to sustain inflation: `a(t)` actually **contracted** (`N_efolds_3D = -1.404`) while `b(t)` ran away (`1 -> 18.65`). Also, in `4D` Einstein frame, `d^2 a_E / dt_J^2` stayed positive in Jordan time `t_J` (`dt_E / dt_J = b^{d/2}` grows), while proper-time `d^2 a_E / d t_E^2` went negative (`eps_H_E = 1.9206 > 1`), matching `121/63`.
  - In `P3B`, a `P`-symmetric Hermitian `H = Y + Y^\dagger` failed to break `|U_{ij}|^2 = |U_{ji}|^2`; `H_1 = Y^\dagger Y` and `H_2 = Y Y^\dagger` were needed. Also, `S_block(+t)` vs `S_block(-t)` differed by `0.2911` for `seed_chiral_complex` (including the `no-CP` control) purely because `(0,0,0)` sits on the boundary of a `2x2x2` coarse block while `seed_chiral` is directionally biased (`dx = +1` vs `-1`).
- **Slips caught and fixed during development:**
  1. Initial `jacobi_eigs_real` used `80` single rotations (`< 1` sweep for `n >= 10`); fixed to `max_iters = 3000`.
  2. Initial `w_time` scaling used `w[8] = n - 9` and `int(...)` truncation; the primitive integer vector has `w[8] = n - 8` (`w[8..n-1] = n-8, ..., 1`) and `nrm = -(n-9)(n-8)`. Fixed and asserted exact integer divisibility.
  3. Initial `E_{10}` Kasner epoch loop hit floating-point off-shell drift (`sum p^2` drifted to `0.2487` at bounce `61`) because `1 + (p_0+p_1+p_2)/3 < 1` amplifies `sum p^2 - 1` rounding errors exponentially. Fixed with exact Kasner-sphere re-projection at every bounce (`max err <= 4.44e-16` across `100,000` bounces).
  4. Initial `FCC12` walk used asymmetric `S_shift * C_coin` (`1.386` step-order `t = +-1` artifact for directional seeds) and `H = Y + Y^\dagger` (`T`-asym `0`); replaced with symmetric split-step `(C_half x U_2) * S_shift * (C_half x U_1)` and `H_1 = Y^\dagger Y, H_2 = Y Y^\dagger`.
  5. Initial `run_minisuperspace` ran only to `t_J = 20` and checked Jordan-time `d^2 a_E / dt_J^2` instead of Einstein proper-time `eps_H_E`. Extended to `t_J = 200` and computed exact `eps_H_E`.
  6. Initial folder `run1603` collided with concurrent explorers; moved cleanly to `sims/run1605/`.
- **Limits:**
  - Open Debt #1 (`One -> E_8..E_{14}`) remains open.
  - Zero comparisons with measured physical constants.
  - `E_1` complex-time bounce assumes `k = +1` and `Lambda_int > 0` as inputs and does not derive graceful exit / reheating (`CRY-141`).
  - Arrow of time (`CRY-142`): microscopic `w_0 * CP` breaks `T` in internal flavor channels, NOT in total coarse-grained spatial entropy `S_cg(t)` from a minimal-entropy bounce; why `t = 0` begins in a minimal-entropy state remains an open boundary reading.
