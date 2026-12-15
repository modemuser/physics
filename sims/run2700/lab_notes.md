# Run 2700: area, information, c and k_B on the cheat sheets

Cells batch 4 (26 open cells of `ROWS` for `area`, `information` and `CONSTANTS` for `$c$`, `$k_B$`).
Package module: `physics/thermo/surface_bits.py`; tests: `physics/tests/thermo/test_surface_bits.py`.

## Searched first

- `scripts/registry.py find area bekenstein` (154 hits: `WAL-198`..`WAL-206` Bekenstein bound and generalised second law, `CRY-651`, `CRY-1233`, `CRY-1369`, `CRY-1399`), `find information landauer shannon` (includes `CRY-NEW-16`, `CRY-NEW-17`, `CRY-NEW-18`), `find boltzmann k_B`, `find "speed of light" "c = 1"`.
- `scripts/seen.py bekenstein`, `landauer`, `"area law"` (hits `CRY-114`, `CRY-182`, `H-028`, `H-029`, `CRY-178`, `CRY-179`, `sims/run1894/lab_notes.md` on shell counts and `c = sqrt(3)/4` on BCC cubes, `sims/run1669/lab_notes.md` on `S = 3.7289 T/W nats`).
- Package modules already present:
  - `thermo/modem_information.py` (`tests/thermo/test_modem_information.py`, run 2534): `holon_ruler_squared`, `carrier_cell`, `carrier_index`, `shell_places` (`6 r^2 + 2`), `ball_places`, `ball_outflux`, `sphere_area_at_depth`, `told_apart`, `wave_bits`, `projection_classes`, `projection_bits`, `depth_fisher`, `eight_bits`, `holons_nats`, `hole_nats`, `holons_hole_crossing`.
  - `thermo/information.py` (`tests/thermo/test_information.py`): `shannon_entropy`, `phase_bits`, `fibre_bits`, `heat`, `first_law`, `implied_temperature`, `binary_entropy`, `stream_inv_temperature`, `consistency_table`.
  - `thermo/entropy.py` and `thermo/temperature.py` (`tests/thermo/test_entropy.py`, `test_temperature.py`).
  - `spacetime/horizons.py` (`tests/spacetime/test_horizons.py`, run 2595): `area_coefficient` (`TURN/(8 pi) = 1/4` from `dM = T d(eta A)`), `de_sitter_entropy`, `hole_entropy_of_count`.
  - `spacetime/higher.py` (`tests/spacetime/test_higher.py`, run 2541): `sphere_area_coeff(d)` for `d = n - 9`.
  - `quantum/gravity_entangles.py` (`tests/quantum/test_gravity_entangles.py`, run 2594): `turns_at_rest`, `yardstick`, `concurrence_of_table`.
  - `modem/test_light.py` (run 2448, 2510): `e_equals_m_c_squared`, `light_on_the_waves`.
  - `modem/test_momentum_lens.py` (run 2510): `observer.seen_displacement` keeps `dt^2 - |dx|^2` and null moves.
  - `tests/laws/test_views_of_the_basics.py` (run 2535): `area` (quantum, newton), `information` (einstein, quantum), `c` (quantum, statistical), `k_B` (einstein, quantum).

## Predictions (written before running the tests)

1. **One holon cannot hold an area**: E8's Cartan matrix has signature `(8, 0)` (8 positive eigenvalues, 0 negative; `spacetime.signature(8) == (8, 0)`, no space-time split; a 2-sphere requires `d = n - 9 >= 3`, which first enters at E12). Every single root spans a 1D line (`matrix_rank == 1`), and `N = E_o / E_e >= 1/2 > 0` on all 240 roots, so one holon holds no horizon (`N = 0`).
2. **Waves area**: carrier lattice Gram determinants are `30, 2, 3, 5` with index `DALETH = 30`, and on all 240 roots the ruler squared `psi^2 = (1 + u)^2` from `u = f s_2 / (15 E)` agrees exactly with `holon_ruler_squared(a)` and satisfies `N psi^2 = 1 - u^2 = 4 E_e E_o / E^2`.
3. **Screen area and surface bits vs `S = A/4`**:
   - Chebyshev `r`-step shell on the BCC four-link net (`net.box(32)`, `r = 0..7`): `N_shell(r) = 6 r^2 + 2` (`r >= 1`, `1` at `r = 0`), and the number of directed links crossing from `dist <= r` to `dist = r + 1` is `L_cut(r) = 8 ((r + 1)^3 - r^3) = 24 r^2 + 24 r + 8`. Thus `N_shell(r) / L_cut(r) -> 1/4` as `r -> infinity`: 1 bit (`ln 2` nats) per boundary place gives `1/4` bit/link `= (ln 2)/4 ~ 0.1733` nat/link (1 nat/place gives `1/4` nat/link; 1 bit/link gives `ln 2 ~ 0.6931` nat/link; 1 chronon `ln 240` nats per boundary place gives `(ln 240)/4 ~ 1.3702` nat/link).
   - Euclidean sphere of radius `R` on the BCC net (`|x| <= R` to `|x'| > R`): in a BCC lattice of unit cell volume `2` (two places per cube of side `2`, or link length `ell = sqrt(3)`), the isotropic average of `|n_j . e_r|` over the 8 half-links `(+-1, +-1, +-1)` is `1/2` per unit vector? Wait: each of the 8 links has length `sqrt(3)` and projection `|v . e_r|`, whose spherical average over the unit sphere is `sqrt(3)/2` per link? Let us predict carefully: the flux of vector `v` of length `sqrt(3)` through a sphere of area `4 pi R^2` is `int_{v.n > 0} (v.n) dA = pi R^2 |v| = pi R^2 sqrt(3)`, divided by volume per site `V_site = 4` (since in `L x L x L` there are `L^3 / 4` BCC sites: coordinates all even `(L/2)^3` plus all odd `(L/2)^3 = L^3/4`)! Wait: `(8 links) * (pi R^2 sqrt(3)) / 4 = 2 sqrt(3) pi R^2`, so `L_sph(R) / (4 pi R^2) -> sqrt(3) / 2 ~ 0.8660254` crossing links per unit coordinate area! Since each link has squared length `ell^2 = 3`, `L_sph(R) / (4 pi R^2 / ell^2) -> 3 sqrt(3) / 2 ~ 2.598076` links per link-squared area. At 1 bit (`ln 2` nats) per crossing link, `S / A_link -> (3 sqrt(3) / 2) ln 2 ~ 1.80085 != 1/4` (factor `6 sqrt(3) ln 2 ~ 7.2034` above `1/4`, matching `S = A / (4 l_P^2)` only if `ell / l_P = sqrt(6 sqrt(3) ln 2) ~ 2.6839`). By contrast, `horizons.area_coefficient` obtains `eta = TURN / (8 pi) = 1/4` from the first law `dM = T d(eta A)`.
4. **Quantum information**: reduced-state von Neumann entropy `S_vN(rho_A) = -Tr(rho_A log2 rho_A)` on a pure two-qubit state of the shares gives `H_2(omega) <= 1` bit, and on `quantum.gravity_entangles.turns_at_rest` gives `0` under `'as read'` (`Delta = 0`, product state) and `H_2((1 + |cos(Delta/2)|)/2) <= 1` bit under `'each possibility'`, reaching `1` bit when `Delta = turn() / 2`.
5. **Newtonian information**: classical Hartley/Shannon count `H = log2 W` bits (additive over independent days), slow limit `H_2((1+u)/2) = 1 - u^2 / (2 ln 2) + O(u^4)` bits, Landauer `dE = eps dH = T dS`, and the Bekenstein bound `2 pi R E / (hbar c) -> infinity` as `hbar -> 0`.
6. **`c` at the lens**: `c = 1` — `observer.seen_displacement` keeps `dt^2 - |dx|^2 = 0` for single-link null moves at any depth `y`, local proper light speed `d ell / d tau = 1`, while coordinate light speed is `N / psi^2 = e^(-4y) cosh^2 y`, matching `gravity.light_speed(M, rho)` at `u = tanh y = M / (2 rho)`.
7. **`k_B` across layers (`holons`, `waves`, `projection`, `screen`, `lens`)**: `config.get("k_B") == 1.0`, converting bits to nats via `k_B ln 2` per bit (`S = k_B ln 2 H_bit`); Landauer `eps = k_B T ln 2` on the screen scales inversely with `k_B` under `config.override(k_B=...)`, and Tolman `k_B T_loc = k_B T_inf e^{2y}` holds at the lens.

## Results

`physics.tests.thermo.test_surface_bits`: 13 tests, all pass (first run red on missing `physics.thermo.surface_bits`, second run failed on `stream_inv_temperature(eps=...)` signature mismatch in test, fixed to `config.override(eps=...)`).

1. **One holon (`area x holon`)**: `holon_area_obstruction()` confirms E8 Cartan signature `(8, 0)`, 1D root span across all 240 roots, first 2-sphere storey `12`, minimum clock `min(E_o/E_e) = 1/2`, `has_horizon = False`.
2. **Waves (`area x waves`)**: `carrier_cell` `{1: 30, 2: 2, 3: 3, 5: 5}`, `carrier_index == 30`, and `wave_ruler_squared(a) == holon_ruler_squared(a) == (1 + u)^2` with `N * psi^2 = 1 - u^2` across all 240 roots.
3. **Screen area (`area x screen`)**: on `net.box(32)` for `r = 0..7`, `shell_places(r) = 6 r^2 + 2` (`r >= 1`), `shell_crossing_links(r) = 8 ((r + 1)^3 - r^3) = 24 r^2 + 24 r + 8`. On Euclidean spheres:
   - `R = 10`: `1112` crossing links, `1067` inside places, `L / (4 pi R^2) = 0.884901`, `L / (4 pi R^2 / 3) = 2.654704`;
   - `R = 20`: `4376` crossing links, `8393` inside places, `L / (4 pi R^2) = 0.870578`, `L / (4 pi R^2 / 3) = 2.611733`;
   - `R = 30`: `9896` crossing links, `28475` inside places, `L / (4 pi R^2) = 0.874999`, `L / (4 pi R^2 / 3) = 2.624996`;
   - `R = 40`: `17384` crossing links, `66953` inside places, `L / (4 pi R^2) = 0.864609`, `L / (4 pi R^2 / 3) = 2.593828` (limit `sqrt(3)/2 = 0.866025`, per link area `3 sqrt(3)/2 = 2.598076`).
4. **Screen surface bits vs `S = A/4` (`information x screen`)**:
   - Chebyshev shell exact symbolic limit `places / crossing_links = (6 r^2 + 2)/(24 r^2 + 24 r + 8) -> 1/4` (`0.25`):
     - 1 bit per boundary place: `(ln 2)/4 = 0.173287` nat/link;
     - 1 nat per boundary place: `1/4 = 0.25` nat/link;
     - 1 bit per crossing link: `ln 2 = 0.693147` nat/link;
     - 1 chronon (`ln 240` nats) per boundary place: `(ln 240)/4 = 1.370160` nat/link.
   - Euclidean sphere continuum limit:
     - 1 bit (`ln 2` nats) per crossing link gives `(sqrt(3)/2) ln 2 = 0.600283` nat per coordinate area, and `(3 sqrt(3)/2) ln 2 = 1.800849` nat per link-squared area (`ell^2 = 3`).
     - This is NOT `1/4` (`eta = 0.25` from `horizons.area_coefficient`): it is `6 sqrt(3) ln 2 = 7.203397` times `1/4`, matching `S = A/(4 l_P^2)` only at `ell / l_P = sqrt(6 sqrt(3) ln 2) = 2.683914`.
   - Local phase fibre: `log2 5` (electron/proton) and `log2 21` (neutral).
5. **Holons information (`information x holons`)**: `DALETH * H_2(omega)` bits per frame (`30` at rest, `< 30` off rest across 240 roots), `N log2 240` bits (`N ln 240` nats), hole crossing at `N* = ln 240 / (4 pi alpha_G)`.
6. **Quantum information (`information x quantum`)**: reduced-state `S_vN(rho_A) = H_2(omega)` on pure two-qubit share states; on `gravity_entangles.turns_at_rest`, `0` under `'as read'` (`Delta = 0`) and `H_2((1 + |cos(Delta/2)|)/2) <= 1` bit under `'each possibility'`, reaching `1` bit at `Delta = turn() / 2`.
7. **Newtonian information (`information x newton`)**: `H = log2 W` additive; `H_2((1+u)/2) = 1 - u^2/(2 ln 2) + O(u^4)` bits; Landauer `dE = T dS`; Bekenstein bound `2 pi R E / (hbar c)` diverges as `hbar -> 0`.
8. **`c` at the lens (`$c$ x lens`)**: single-link null displacements preserve `dt^2 - |dx|^2 = 0` under `observer.seen_displacement`; local proper speed `d ell / d tau = 1`, coordinate speed `N/psi^2 = e^{-4y} cosh^2 y` matching `gravity.light_speed`.
9. **`k_B` across layers (`holons`, `waves`, `projection`, `screen`, `lens`)**: `config.get("k_B") == 1.0`, `bits_to_nats` gives `ln 2` per bit, Landauer `eps = k_B T ln 2` scales as `1/k_B` under `config.override(k_B=2.0)`, Tolman `k_B T_loc = k_B T_inf e^{2y}` holds at the lens.
10. **Guards**: `test_sides`, `test_numbers`, `test_config`, and `test_turn` all pass with zero new bare numbers, zero bare `2 pi`, and zero wrong-way reads.

## Failed predictions and slips

- Slip in initial test draft: called `information.stream_inv_temperature(eps=...)` instead of using `config.override(eps=...)`; fixed in `test_surface_bits.py`.
- All numerical predictions held within expected tolerances.

## Limits

- The Euclidean sphere surface counting `S/A_link -> (3 sqrt(3)/2) ln 2` assumes 1 independent bit (`ln 2` nats) per crossing link without a horizon constraint or Planck-scale ratio `ell / l_P`; the Chebyshev `1/4` place-to-link ratio is lattice-axis-dependent and gives `1/4` nat/link only at 1 nat per boundary place, not 1 bit per crossing link.
- `alpha_G = 2^-127` in `information x holons` and `eps = k_B T ln 2` (`law_landauer_heat`) on the screen remain put-in / borrowed.
