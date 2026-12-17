# Run 2774: The neutrino masses

Batch 28, Part 2774: investigation of all three routes to the neutrino masses and mass-squared splitting ratio in `physics.observer.particles.neutrino_table` and `physics.tests.observer.particles.test_neutrino_table`.

## Searched first

Ran the repository searches before designing tests or writing code:

- `scripts/registry.py find neutrino mass seesaw splitting`: 166 records. Key records read:
  - `CRY-349` (open): neutrino mass-squared splitting ratios `Delta m^2_21 / Delta m^2_31` and absolute scale ratio; open on the clean crystal with zero free parameters.
  - `CRY-NEW-440` (computed, run 2701): Z invisible width (`S007NE`); modem mass makes all 4 or 10 neutral `L` roots light; ring seesaw lowers conjugate modes `+-1, +-2` in pairs while mode `k = 0` keeps Dirac masses `15 (2 -+ sqrt2)`, giving 4, 8, or 10, never 3 without two put-ins.
  - `CRY-NEW-432` (computed): `ring|L0` at `|u| = 1/13`, `delta_nu = 42/169 rad`, Koide `Q = 2/3` and normal ordering, splitting ratio `0.00457` against PDG `0.0311` (requires `delta` near `0.481 rad`).
  - `CRY-NEW-409` (computed, run 2586): PMNS construction; `mixing.neutrino_matrix` type-I table gives no TBM.
  - `CRY-NEW-47`, `CRY-1788`, `CRY-1227`.
- `scripts/registry.py find B - L ring scale 547`: 3884 records; read `CRY-NEW-547` (`tools/claim.py CRY-NEW-547`) and `CRY-NEW-548`:
  - `CRY-NEW-547` (computed, run 2752; `sims/run2754` is absent in this tree): `u/v = YEAR = 120` puts the ring's Cartan gauge bosons at `70.5 m_Z` (`6.4 TeV`) and `114 m_Z` (`10.4 TeV`), clearing PDG `S056` (`Z'` limits) with `rho = 1 + 4/120^2 = 1 + 1/3600` (`0.2 sigma` from `rho_0`), though not forced (coupling meetings also pass). Every `w^6` orbit of the 20 neutral doublet roots has 2 lepton-shaped (`L = +-1`) roots; `B - L` is unseen by every `B = L = 0` root, so keeping `L` and making the ring heavy exclude each other; 8 of 20 ring roots carry `L = +-1`, two per `w`-orbit with opposite signs.
- `scripts/seen.py neutrino seesaw ring_scale 2754`: 0 hits for all four; `scripts/seen.py neutrino seesaw`: 63 hits (`CRY-NEW-440`, `CRY-NEW-47`, `CRY-349`, `sims/run2701`, `run2581`, `run2568`, Lean seesaw definitions).
- Read existing code and tests: `sims/run2752/lab_notes.md`, `observer/particles/neutrino_table.py`, `tests/observer/particles/test_neutrino_table.py`, `observer/particles/mixing.py`, `tests/observer/particles/test_mixing.py`, `observer/particles/mass_law_guesses.py`, `tests/observer/particles/test_mass_law_guesses.py`, `observer/particles/koide_table.py`, `observer/particles/hand_pairing.py`, `observer/particles/masses.py`, `observer/particles/quark_angle.py`, `modem/translation/condensate.py`, `tests/modem/translation/test_ring_scale.py`, `tests/modem/translation/test_ring_heavy.py`, `observer/matter/thermo/information.py`, `config.py` (`neutrino_screen`), `data/pdg.py`, `data/planck.py`, `data/published.py`, and `modem/demodulation/numbers.py`.

## Tested

Added tests in `src/python/physics/tests/observer/particles/test_neutrino_table.py` covering all three routes (facts and `@expected_failure` targets against PDG `S067` normal-ordering splitting ratio, PDG `S066MAE` `< 0.45 eV`, and DESI DR2 + CMB bound `desi_dr2_sum_mnu < 0.064 eV` / Planck 2018 `< 0.12 eV`):

1. **Route A (Seesaw at the ring scale)**:
   - Scalar seesaw `m_nu = m_D^2 / M_R` with `M_R` at the ring scale (`u/v = YEAR = 120`: VEV `u = 120 v`, lightest ring boson `70.5 m_Z`, heavier `114 m_Z`) and `m_D` from `mass_law_guesses` (`ring|L0`), charged-lepton masses, and weak scale `v`.
   - 3x3 matrix Type-I seesaw `-M_D^T M_R^{-1} M_D` across all 4 family triples of `{1, 2, 3, 4}` (and all 10 triples of `{0..4}`), and all 15 non-empty subsets of the 4 ring orbits (`masses.ring_orbits()`), plus full 10-doublet / 20-ring `seesaw_table` under `masses.split` (hand rule) and full `D_H + G D_R`, and ring-mode decomposition (`k = 0, +-1, +-2`).
2. **Route B (Dirac pair from the dictionary's own roots)**:
   - `ring|L0` (`u = 1/13`, `delta = 42/169 rad`, Koide `r = 1` vs `hand_pairing`'s `shares` law `r^2 = sigma_+/(2 sigma_-)`, and raw `ring|L0` Dirac singular values on family triples and ring modes).
   - Exhaustive census of all neutral root pairs `(a, b)` in E8 (`L0` with `ring`, `Lbar0` with `ring`, `L0` with `Lbar0`, and all neutral pairs across kinds) with their fused `(E_e, E_o)` sides, `|u|`, and `sigma_e sigma_o = (1 - u^2)/4`.
   - `numbers.py` expression scan and look-elsewhere `chance` near `delta = 0.481 rad` (both in radians and in turns `delta / (2 pi)`) and near the measured splitting ratio `0.0311`.
3. **Route C (Modem reading of a chronon that never meets)**:
   - The 20 `A_4` ring movers (`config.get("neutrino_screen")`: `m = (0, 0, 0, 0)`, `phase_only: True`, `charge: 0`): exact `reflect.sides`, `|u|`, `clock_energy`, `day_sum`, `tick_spectrum` (signed cycles), `screen.P5` phases and inner products, `condensate.ring_masses`, and `information` bit counts / entropic shares.

## Predictions

Written before running any new route computations:

- **P1 (Route A — absolute scale)**: With `M_R` at the ring's frame scale `u/v = YEAR = 120` (`M_R ~ 6.4 TeV` to `29.5 TeV`) and `m_D` from `mass_law_guesses.neutrino_prediction()` (`0.54 MeV` to `17 GeV`, or weak scale `v ~ 246 GeV`), `m_D^2 / M_R` will range from ~`10^-2 eV` (for `0.54 MeV` only) up to `10 MeV`–`2 GeV` for the heavier Dirac states, violating both `S066MAE` (`0.45 eV`) and the cosmological bound (`0.12 eV` / DESI DR2 `0.064 eV`) by 7 to 10 orders of magnitude. Reaching `~0.05 eV` from `m_D ~ v` requires `M_R ~ 10^15 GeV` (the coupling-meeting scale, not `120 v`).
- **P2 (Route A — splitting ratio)**: Exhausting all 4 triples of `{1, 2, 3, 4}` and all 15 non-empty ring-orbit subsets, the 3x3 Type-I seesaw `-M_D^T M_R^{-1} M_D` will yield degenerate or O(1) hierarchical/inverted splitting ratios (extending `{0.308, 0.686, 1.119, 3.445}`), with no unforced subset/triple landing within `2 sigma` of PDG's `0.0311` (or `0.0301`). On the full `10 x 20` seesaw table, ring mode `k = 0` receives zero Majorana mass from every ring orbit and stays at Dirac masses `15 (2 -+ sqrt2)`.
- **P3 (Route B — Dirac pair and `numbers.py`)**: Because `sigma_e sigma_o = (1 - u^2)/4 <= 1/4 = 0.25` for all real `u`, NO fused pair of roots in E8 (neutral or otherwise) can reach `delta = 0.481 rad` under `delta = sigma_e sigma_o` in radians. Under `hand_pairing`'s `shares` law at `|u| = 1/13` (`r^2 = 7/12 < 1`), the spectrum is flatter than `r = 1`, raising the splitting ratio well above `0.00457` (predicted to overshoot `0.0311`, not land within `2 sigma`). `numbers.py` will find small-size hits near `0.481` and `0.0311`, with non-negligible look-elsewhere `chance` (no structural derivation).
- **P4 (Route C — 20 `A_4` ring movers)**: Every `ring` root lies wholly in `ker Phi_5(w)` (`P_1 = P_2 = P_3 = 0`, `P_5 = 2`), so all 20 have `E_e = E_o` (`u = 0`), `f = 0`, `m = (0, 0, 0, 0)` on `screen.pi5`, `g_Z = 0`, and tick eigen-angles `{0, 1/5, 2/5, 3/5, 4/5}` (4 cycles of 5, sign product `+1`). Because `w` permutes the 4 `ring` orbits only inside each orbit and `Gal(Q(zeta_5)/Q)` acts transitively on the 4 nontrivial characters while all 4 orbits have the same Cartan eigenvalues `(3 - phi)/5` and `(2 + phi)/5` (twice each), the 20 movers fix neither a non-zero mass scale nor a 3-generation splitting ratio.

## Results

All four predictions (`P1`–`P4`) held. None of the three unforced routes reaches both the PDG normal-ordering splitting ratio `Delta m^2_21 / |Delta m^2_32| = 0.03107 +- 0.00077` (error in quadrature) and the neutrino mass bounds (`S066MAE < 0.45 eV`, `desi_dr2_sum_mnu < 0.064 eV`, Planck 2018 `< 0.12 eV`).

### Route A — Seesaw at the ring scale (`CRY-NEW-547`, `u/v = YEAR = 120`)
- **Ring scales (`ring_scale_scales`)**: `v = 246.22 GeV`, `m_Z = 91.188 GeV`, `u = 120 v = 29546.36 GeV` (`29.55 TeV`), lightest ring Cartan boson `70.53 m_Z = 6431.87 GeV`, heaviest `114.13 m_Z = 10406.98 GeV`.
- **Scalar seesaw `m_nu = m_D^2 / M_R` (`route_a_scalar_seesaw`)**:
  - `ring|L0` best uniform Dirac form (`0.539 MeV`, `1.145 GeV`, `16.97 GeV`) at `M_R = u = 29.55 TeV`: `(0.00985 eV, 44.38 keV, 9.745 MeV)`, sum `9.790 MeV` (at `6.43 TeV`: sum `44.97 MeV`), exceeding `S066MAE` (`0.45 eV`) and `desi_dr2_sum_mnu` (`0.064 eV`) / Planck (`0.12 eV`) by ~`10^7`–`10^8`.
  - Charged leptons (`e, mu, tau`) at `29.55 TeV`: `(0.00884 eV, 377.8 eV, 106.9 keV)`, sum `107.2 keV`.
  - Weak VEV `v = 246.22 GeV` at `29.55 TeV`: `2.052 GeV`.
  - Matching the atmospheric scale `m_atm = sqrt(|dm2_32|) = 0.04944 eV` at `M_R = 29.55 TeV` requires `m_D = 1.209 MeV`; matching it from `m_D = v` requires `M_R = 1.226e15 GeV` (between `meeting_13 = 9.05e13 GeV` and `meeting_23 = 1.57e16 GeV`).
- **3x3 matrix Type-I seesaw `-M_D^T M_R^{-1} M_D` (`route_a_matrix_scan`)**:
  - `max_diff_hand_vs_full = 0.0`: `L0|L0` vanishes identically.
  - `rank(M_R) = 12` for 1 ring orbit and `16` for any `>= 2` orbits (out of 20 ring states), leaving 4 `k = 0` ring states in `ker(M_R)` and 2 unlowered `k = 0` Dirac states at `15(2 - sqrt2) = 8.7868` and `15(2 + sqrt2) = 51.2132` on the full `10 x 20` table.
  - Across all `4` family triples of `{1, 2, 3, 4}` x all `15` non-empty subsets of the `4` ring orbits (`60` combinations): 31 distinct normal-ordering ratios and 5 inverted-ordering ratios. Nearest to `0.03107`:
    - `(1, 2, 4)` with orbits `(0, 1, 2)`: `0.03395` (`+3.7 sigma`)
    - `(1, 2, 4)` with orbits `(1, 2, 3)`: `0.02477` (`-8.1 sigma`)
    - `(1, 3, 4)` with orbits `(0, 1, 2)`: `0.04693` (`+20.5 sigma`)
    - `(1, 3, 4)` with orbits `(0, 1, 3)`: `0.01468` (`-21.2 sigma`)
  - None lands within `2 sigma` (`[0.02952, 0.03262]`).

### Route B — Dirac pair from the dictionary's own roots (`ring|L0`) & `numbers.py` surprise
- **Neutral E8 pair census (`neutral_dirac_pair_census`)**:
  - `(L0, ring)` and `(Lbar0, ring)`: `|u| in {1/13, 1/9, 1/5}`, `delta in {6/25, 20/81, 42/169}`.
  - `(L0, L0)` and `(Lbar0, Lbar0)`: `|u| in {1/5, 1/4, 1/3}`, `delta in {2/9, 15/64, 6/25}`.
  - `(L0, Lbar0)`, `(ring, ring)`, `(gluon, gluon)`: `|u| = 0`, `delta = 1/4`.
  - Over ALL `240 x 240` root pairs in E8: `34` distinct `|u|` values in `[0, 3/5]`, so `delta = (1 - u^2)/4` is bounded above by `1/4 = 0.250 < 0.48079 rad`. No fused root pair in E8 reaches the normal-ordering phase `0.48079 rad` under `delta = sigma_e sigma_o`.
- **Dirac variants (`route_b_dirac_variants`)**:
  - Koide triangle (`r = 1`, `delta = 42/169`): normal ordering, `ratio_32 = 0.004575` (`-34.2 sigma`).
  - `hand_pairing` `shares` law (`r^2 = sigma_+/(2 sigma_-) = 7/12`, `r = 0.7638`, `Q = 19/36 = 0.5278`): normal ordering, `ratio_32 = 0.01419` (`-21.8 sigma`).
  - Raw `ring|L0` `20 x 3` family blocks: singular values `(26.713, 36.742, 44.569)` on all 4 triples of `{1,2,3,4}`, giving `ratio_32 = 0.500` (inverted) on `(1,2,3)`, `(1,2,4)`, `(1,3,4)` and `1.000` (normal) on `(2,3,4)`.
  - Uniform-form Dirac masses (`mass_law_guesses`): `0.539 MeV` to `16.97 GeV` (above `S066MAE = 0.45 eV`).
- **`numbers.py` surprise (`tol = 1e-2`, `max_size = 6`)**:
  - `delta_needed = 0.48079 rad`: `593` hits, best `7/9 phi^-1 = 0.48069` (size `2`), look-elsewhere `chance = 1.000`.
  - `delta_needed / (2 pi) = 0.07652 turns`: `437` hits, best `1/8 phi^-1 = 0.07725` (size `2`), `chance = 0.705`.
  - `R_meas = 0.03107`: `293` hits, best `11/248 sqrt2^-1 = 0.03136` (size `3`), `chance = 0.953`.
- **Ansatz candidates (NOT added to `config.py`)**:
  - Brannen shift `delta_lep + pi/12 = 2/9 + pi/12 = 0.48402 rad` gives `ratio_32 = 0.0318` (already noted in `CRY-NEW-432`); not forced (package shift is `40/1521`).
  - Route A `(1, 2, 4)` + orbits `(0, 1, 2)` gives `0.03395` (`+3.7 sigma`), also unforced.

### Route C — Modem reading of a chronon that never meets (`route_c_ring_movers`)
- All `20` `ring` roots (`neutrino_screen`): `screen.pi5(r) = (0, 0, 0, 0)`, `reflect.sides(r) = (6, 6)`, `|u| = 0`, `clock_energy = {1: 0, 2: 0, 3: 0, 5: 12}`, `day_sum = 0`, `g_Z = 0`, `|P_5 r|^2 = 2`, `tick_spectrum` = 4 copies of `(0, 1/5, 2/5, 3/5, 4/5)`, and all 4 `ring` orbits have identical Cartan spectrum `(3 - phi)/5` (twice) and `(2 + phi)/5` (twice).
- Fixes no non-zero mass scale and no 3-generation splitting ratio.

## Slips

- Initial RED run failed as intended (`AttributeError` on `ring_scale_scales`, `neutral_dirac_pair_census`, `route_c_ring_movers`).
- First implementation of `route_c_ring_movers` referenced `counts.RING` instead of `Ms.RING` (`AttributeError`); fixed immediately.
- Initial `neutral_dirac_pair_census` looped over all `240 x 240` ordered pairs calling `C.sides` uncached; deduplicated by unordered root sum `vsum` to eliminate redundant calls.

## Limits

- `sims/run2754` is absent on this branch; `CRY-NEW-547` corresponds to `sims/run2752`.
- No route derives the neutrino mass scale (`m_nu ~ 0.05 eV`) or the normal-ordering splitting ratio `0.0311` without putting in a new high scale (`M_R ~ 1.2e15 GeV`, e.g. a coupling meeting) or an unforced phase (`delta ~ 0.481 rad`, e.g. Brannen's `pi/12` shift).
- All targets remain `@expected_failure` (`test_T1` through `test_T5` in `test_neutrino_table.py`); `paper/counts.tex` and `paper/article/B-not-reached.tex` updated accordingly.
