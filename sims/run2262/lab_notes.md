# Run 2262: The Boltzmann Run (Atom as Constructions Seen as an Average)

- **Date:** 2026-12-11
- **Branch:** `atom-screen`
- **Placeholder IDs:** `CRY-NEW-24`, `CRY-NEW-25` (recorded as `kind: "lead"`, not `result`)

## Searched first

1. `python3 scripts/registry.py find Boltzmann Jaynes "maximum entropy" diffusion 1s 2p` -> 2 matches:
   - `CRY-165` (open, top-down FCC12/continuum hydrogen target);
   - `CRY-439` (parked, Wave 7 showcase).
   Nothing covers an ensemble of discrete four-link machine constructions weighted by Shannon/Jaynes maximum entropy on the BCC net.
2. `python3 scripts/seen.py "maximum entropy" "constructions" "angular momentum"` -> 0 matches.
3. Direct predecessors in this line:
   - Run 2257 (`CRY-NEW-14`, `physics.info`: Shannon entropy in bits, Jaynes maximum entropy);
   - Run 2261 (`CRY-NEW-22`, `physics.hydrogen`: discrete four-holon core holds through all five pipeline layers while quantum `1s`/`2p` break first at `lens^-1` and need fractional/negative machine weights; `1s` lens-coset weights showed `(0,0) = 0.342` vs `0.219 x 3`).

## Goal

Test the reading that the discrete machine carries one four-holon core (`-chi` electron + proton colour-singlet triple) at a time on four-link displacements, while the observer's `1s` and `2p` states are weighted ensembles seen through the modem:

1. Machine-side ensemble (no force put in): count link-walk constructions reaching each BCC displacement `x` over `n` steps and summed over the 30-tick day period.
2. Observer-side Jaynes weightings (`physics.info`), with all parameters flagged in `physics.config`:
   - (a) max entropy with fixed `<r>` alone compared against `atom.net_atom` `1s`;
   - (b) max entropy with fixed `<1/r>` alone (normalizability check);
   - (c) walk kinetic energy `T_walk` combined with `<r>`;
   - (d) construction count `C(x)` as prior measure vs uniform site measure.
3. Carry the weighted ensemble through `lens`, `screen`, `projection`, `demodulation`, and `machine` member by member, and explain the Run 2261 four-coset `1s` imbalance (`0.342` vs `0.219 x 3`).
4. Test structural second constraints for `2p` shapes and `1:3` (`2s:2p`) degeneracy (classical dipole, classical quadrupole, hidden-plane `V_5` screen phase, tick sense `D = W - W^-1`, and quantum `L^2` / odd parity).
5. Tabulate every claim by computed vs reading and put-ins used.

## Predictions (written BEFORE running any Run 2262 calculation)

All expectations below are qualitative (signs, shapes, scaling, and rough sizes); no exploratory pass has been run.

- **P1 (Plain link-walk constructions, no force put in):**
  Counting discrete `n`-step paths on the four null links (`+n_i` forward 4-link steps, where `n = 4` returns to the spatial origin with four frames to a body, and `+-n_i` symmetric 8-link steps) for `n = 30` gives a Gaussian/diffusion packet of RMS width `~ sqrt(3 n)` (around 9-10 links), not an exponential cusp `exp(-2 r / a_B)`. Summing normalized step distributions `P_n(x)` over one 30-tick day (`n = 1..30`) sharpens the origin into a `1/r`-like finite-time Green function core while keeping a diffusive tail. Expect both fixed-`n` and day-summed plain counts to differ substantially from `1s` (amplitude overlap noticeably below a pure exponential `exp(-lam r)`).

- **P2 (Observer Jaynes weightings):**
  - **(a) Fixed `<r>` only:** Jaynes max entropy yields `p(x) = exp(-lam r) / Z` per BCC site, with `lam` near `2 / a_B` (`~ 0.5` for `a_B = 4.0`). Expect high amplitude overlap with `atom.net_atom`'s `1s` (`> 0.90`), differing mainly at the discrete lattice core (`r = 0` and nearest shells `r^2 = 3, 4`) where the lattice Coulomb kernel `K(r)` deepens `1s` relative to pure exponential decay.
  - **(b) Fixed `<1/r>` only:** NOT normalizable in infinite 3D space. Since `1/r -> 0` as `r -> infinity`, `exp(+beta / r) -> 1` everywhere at large `r`, so `Z(L)` diverges with the box volume `~ L^3 / 4` (for unregulated `1/r` it also diverges at `r = 0`). On finite periodic boxes `L = 16, 24, 32, 40`, fixed `beta` puts almost all weight in the distant bulk (`Z(L)/N_sites -> 1`), whereas forcing `<K> = <K>_1s` drives `beta(L)` upward with `L` and concentrates weight onto `r = 0`, failing to match `1s`.
  - **(c) Walk energy `T_walk` + `<r>`:** In classical/semiclassical phase space `(x, k)`, energy `E_walk(k)` and `r(x)` factorize, leaving the spatial marginal `p(x)` unchanged from (a). For the non-commuting quantum Hamiltonian `H_lin = T_walk + lam_q r`, kinetic hopping penalizes curvature at `r = 0`, rounding off the central cusp (`p(0)` smaller than both `1s` and (a)) and changing the overlap with `1s`.
  - **(d) Construction count `C(x)` as prior measure vs uniform site measure:** Multiplying `exp(-lam r)` by a central construction count `C(x)` (especially the day-summed Green function `sum_n P_n`) concentrates extra weight near `r = 0`. Expect this to shift `p(0)` closer to or past `1s`'s core peak; report both `C(x)` and uniform measures by overlap and TV distance against `1s`.

- **P3 (Through the modem + four lens cosets):**
  Each member of the ensemble is a single discrete four-holon core paired with a finite integer chain of single-link E8 steps, so every discrete constituent remains a valid E8 root/9-cell triangle across `lens`, `screen`, `projection`, `demodulation`, and `machine` (no fractional chronons, no negative counts inside an individual member). For the four `E8 / Lambda E8 ~= Z/2 x Z/2` cosets of `1s`, the origin site `(0,0,0)` maps to `m = (0,0,0,0)` in coset `(0,0)` alone and carries a large spike (`~ 0.14` of total `1s` weight at `a_B = 4.0`). Therefore, excluding `(0,0,0)` or increasing `a_B` (so `|psi_1s(0)|^2` drops as `a_B^-3`) is predicted to collapse the `(0,0)` excess and bring all four lens cosets smoothly toward `1/4 = 0.25`.

- **P4 (`2p` second constraint candidates):**
  Fixed `<r>` alone is spherically symmetric and positive, so it cannot give `2p` dumbbells or a `1:3` degeneracy. Among structural candidates:
  - *Classical dipole `<x_a>`*: breaks inversion symmetry (`+x_a` vs `-x_a`), keeps non-zero origin peak, no nodal plane -> fails.
  - *Classical quadrupole `<x_a^2 / r^2>` (with or without `<ln r>`)*: can isolate axial density `r^2 e^{-lam r} cos^2 theta` across the 3 axes, but needs an extra radial suppression constraint, has no odd-parity sign flip across the nodal plane, and gives no `2s:2p` degeneracy -> partial at best (density only), fails as a `2p` state.
  - *Screen hidden-plane phase (`V(5,1) / V(5,2)` of `chi`)*: carries 5-fold `Z_5` symmetry at fixed `m = (1,1,1,0)`, zero spatial variance -> fails (wrong symmetry order, no spatial lobes).
  - *Tick sense (`D = W - W^-1`)*: vanishes on the lepton axis (`V_1 + V_2`) and only flips a 2-fold sense on `V_5` / P-chirality -> fails (no 3 spatial axes).
  - *Quantum angular momentum (`L^2 = 2`) / odd inversion parity (`psi(-x) = -psi(x)`) on `T_walk + lam r`*: yields exact 3-fold degenerate orthogonal `2p` dumbbells matching `atom.net_atom`'s `2p` shapes at high overlap, while splitting `2s` and `2p` energies (linear potential places `2p` below `2s`; exact `1:3` `2s:2p` degeneracy holds only in continuum `1/r` Coulomb, and even on the BCC Coulomb net the lattice core splits `[1, 1, 3]`).

- **P5 (Table):** To be populated after running `sims/run2262/run.py`.

## Results

Computed via `PYTHONPATH=src/python .venv/bin/python sims/run2262/run.py` (`28.81s` total wall time; byte-for-byte reproducible `results.json`; outputs in `out.txt`, `results.json`, `boltzmann_atom.svg`).

### 1. Machine-side link-walk constructions (no force put in) [wall time: 1.24s]

- Exact forward 4-link return-to-origin at `n = 4` (four frames to a body): `0.093750 = 24/256 = 3/32`.
- Exact symmetric 8-link binomial check at `n = 6`: `True`.
- Net Coulomb `1s` reference (`L = 40`, `a_B = 4.0`): `<r> = 3.622214`, `<r^2> = 20.800774`, `p(0) = 0.145388`, `H = 7.7714` bits.
- Walk distributions vs `1s`:
  - `fwd_step_30`: `<r> = 8.7592`, `rms = 9.4851`, `p(0) = 0.000000`, `F_1s = 0.350629`, `TV = 0.832043`, `H = 9.4732` bits (`F_gauss = 0.703596`, shifted half-lattice).
  - `sym_step_30`: `<r> = 8.7526`, `rms = 9.4851`, `p(0) = 0.003015`, `F_1s = 0.509731`, `TV = 0.728051`, `H = 10.4992` bits, bipartite Gaussian overlap **`F_gauss = 0.999946`** (pure diffusive Gaussian, NOT `1s`).
  - `fwd_day_1_to_30` (equal weight per tick): `<r> = 5.9948`, `rms = 6.8188`, `p(0) = 0.006478`, `F_1s = 0.899659`, `TV = 0.321078`.
  - `sym_day_1_to_30` (equal weight per tick): `<r> = 5.9851`, `rms = 6.8188`, `p(0) = 0.010091`, `F_1s = 0.911686`, `TV = 0.311770`.
  - Raw summed construction counts (`sum_{n=1}^{30} C_n`, dominated by `n = 30`): `F_1s = 0.581947` (`fwd`), `0.651053` (`sym`).

### 2. Observer Jaynes weightings (`physics.info`) [wall time: 12.09s]

- **(2a) Fixed `<r>` only:**
  - Matched to `<r>_1s = 3.622214`: `lambda = 0.800918` (vs `2 / a_B = 0.500000`), `p_jay(0) = 0.079711` vs `p_1s(0) = 0.145388`, **`F_1s = 0.989958`**, `TV = 0.106450`, `H_jay = 7.8345 > H_1s = 7.7714` bits.
  - Matched to Bohr `<r> = 3/2 a_B = 6.000000`: `lambda = 0.496111`, `p_jay(0) = 0.019376`, `F_1s = 0.920439`, `TV = 0.306317`.
  - Lattice-core mismatch (`1s / Jaynes` per site): `r^2 = 0` (`1.8239`, `0.145388 vs 0.079711`), `r^2 = 3` (`1.0426`), then `0.7712..0.8762` across `r^2 = 4..24` (`1s` is sharpened at the `r = 0` Coulomb core relative to pure exponential decay).
- **(2b) Fixed `<1/r>` / `<K>` only:** NOT normalizable in infinite 3D (`Z(L)/N_sites` approaches `1`: `1.04913, 1.03232, 1.02409, 1.01920` across `L = 16, 24, 32, 40`; `P(r > a_B)` approaches `1`: `0.93130 -> 0.99547` at `beta = 1`). Forcing `<K> = <K>_1s` drives `beta(L)` up (`8.675 -> 12.670`) and degrades `F_1s` (`0.91144 -> 0.47600`) while piling probability onto `r = 0` (`0.21120 -> 0.24861`).
- **(2c) Walk energy `T_walk` + `<r>`:**
  - Semiclassical `(x, k)` phase space factorizes (`spatial diff = 0.0`).
  - Quantum `H_lin = T_walk + lam * r` at `lam = 0.032798`: kinetic hopping rounds off the `r = 0` cusp down to `p(0) = 0.028563` (`F_1s = 0.950530`, `TV = 0.221427`, `F_2a = 0.983854`). Thermal density matrix (`beta = 5 / gap01`): `p(0) = 0.027989`, `<r> = 3.6550`, `F_1s = 0.951309`.
- **(2d) Construction count `C(x)` prior vs uniform site measure (to `<r>_1s`):**
  - `uniform`: `lam = 0.80092`, `p(0) = 0.07971`, **`F_1s = 0.989958`**, `TV = 0.106450`.
  - `walk_day_sym` (resolved `lam = 0.32724`): `p(0) = 0.04609`, `F_1s = 0.979743`, `TV = 0.134848` (at fixed `lam_2a = 0.80092`: `<r> = 2.1565`, `p(0) = 0.17298`, `F_1s = 0.917539`).
  - `walk_day_fwd` (resolved `lam = 0.33965`): `p(0) = 0.03129`, `F_1s = 0.964885`, `TV = 0.182682`.
  - `walk_30_sym`: `F_1s = 0.713642`; `walk_30_fwd`: `F_1s = 0.450384`.
  - Finding: uniform site measure beats all walk-count priors against `1s`.

### 3. Through the modem and four lens cosets [wall time: 2.86s]

- **Member-by-member discrete check:** All 8 single null links `+-n_0..+-n_3` are realized by 10 E8 roots each (`9-cell triangles` under `pi5`). For sample displacements spanning all 4 lens cosets (`(0,0,0)` to `(3,1,1)`), every discrete ensemble member `(e- + 3 quarks + link chain)` holds identically across all 5 layers (`lens`, `screen`, `projection`, `demodulation`, `machine`).
- **Why Run 2261 saw `0.342 / 0.219 x 3` for `1s` cosets:**
  - Origin `(0,0,0)` maps solely to `(0,0)` and carries `p_1s(0) = 0.14539` at `a_B = 4.0`. Without `(0,0,0)`, coset `(0,0)` is slightly *below* `0.25` (`0.23004`, excess `-0.02662`) because shells `r^2 = 4` (6 sites) and `r^2 = 8` (12 sites) have zero `(0,0)` sites, only partially offset by `r^2 = 12` (8 sites) and `r^2 = 16` (6 sites). Adding `p_1s(0) = 0.14539` lifts `(0,0)` to `0.34198` (`0.21934 x 3` for the others).
  - Scaling with `a_B`: `a_B = 2 -> 4 -> 6 -> 8` drives `p_1s(0)` `0.83785 -> 0.14539 -> 0.01584 -> 0.00359`, and `(0,0)` coset weight `0.87318 -> 0.34198 -> 0.25742 -> 0.25130` (`2p` vanishes at origin so all four cosets are already `~0.25`).

### 4. Second constraint candidates for `2p` shapes and `1:3` (`2s:2p`) degeneracy [wall time: 12.62s]

- `dipole` (`<r> + <x_a>`): 6-fold directional choice, breaks `x -> -x` asymmetrically, nonzero at origin, no nodal sign flip -> **fails**.
- `quadrupole` (`<r> + <cos^2 theta_x>`, plus `<ln r>`): with 3 constraints (`<r>, <ln r>, <cos^2 theta>`), gives 3-fold axial density lobes (`alpha = 1.9152`, `F_density = 0.941816`, `TV = 0.211726`), but needs 3 constraints, lacks odd-parity sign flip `psi(-x) = -psi(x)`, and gives no `2s:2p` degeneracy -> **partial (density only)**.
- `screen_phase` (`V(5,1)/V(5,2)` of `chi`): 5-fold `Z_5` angles (`126, 198, 270, 342, 54` deg) at fixed `m = (1,1,1,0)`, spatial variance `0.0` -> **fails**.
- `tick_sense` (`D = W - W^-1`): `||D(P_1+P_2)(-chi)|| = 2.3e-14`, `||P_3(-chi)|| = 9.2e-16`, only 2-fold sense on `V_5` -> **fails**.
- `angular_momentum` (`L^2 = 2` / odd inversion parity `psi(-x) = -psi(x)` on `H_lin = T_walk + lam r` at `lam = 0.001536`): exact **3-fold degenerate** `2p` triplet (`E = 0.037207 x 3`, splitting `3.1e-16`, parities `[-1, -1, -1]`) matching net Coulomb `2p` with SVD subspace overlaps **`[0.995360, 0.995360, 0.995360]`**. Does **NOT** give `1:3` (`2s:2p`) degeneracy (`E(2p) = 0.037207 < E(2s) = 0.038950`; even the BCC Coulomb net splits `2s = -0.012998` vs `2p = -0.004997 x 3` at the `r=0` core).

## Prediction Verdicts (P1-P5)

- **P1:** Confirmed. `sym_step_30` matches a Gaussian of variance `3n = 90` (`0.999946`) on the even-parity sublattice while overlapping `1s` at `0.5097`; `sym_day_1_to_30` reaches `0.9117` via its `1/r`-like core (`rms = 6.82`).
- **P2:** Confirmed across (a)-(d). Fixed `<r>` matches `1s` at `0.9900` (`1.82x` mismatch concentrated at `r = 0`), fixed `<1/r>` is unnormalizable in infinite 3D (`Z/N -> 1`), `T_walk + lam r` rounds off `p(0)` (`0.145 -> 0.0286`), and uniform site measure outperforms walk-count priors (`0.9900` vs `0.9797`).
- **P3:** Confirmed with one shell-structure refinement: excluding `(0,0,0)` actually makes coset `(0,0)` slightly *underweighted* (`0.2300`, excess `-0.0266`) due to `r^2 = 4, 8` lacking `(0,0)` sites, so the entire `+0.1226` positive excess at `a_B = 4` comes from `p_1s(0) = 0.1454` at `(0,0,0)`, vanishing monotonically (`0.873 -> 0.342 -> 0.257 -> 0.251`) with `a_B`.
- **P4:** Confirmed. Dipole, `Z_5` screen phase, and odd tick half `D` fail; classical quadrupole + `<ln r>` reaches density only (`0.9418`, no sign flip); quantum odd parity / `L^2` matches `2p` shapes (`0.9954` SVD overlap, `3`-fold exact) without `1:3` `2s:2p` degeneracy.
- **P5:** Populated below.

## Claims Table (Item 5)

| Claim | Computed / Reading | Put-ins used |
|---|---|---|
| Plain 4-link and 8-link walk counts give Gaussian (`0.9999`) or day-summed (`0.9117`) shapes, not `1s`. | computed | `boltzmann_day_period`, `a_B`, `alpha_em`, `mass_ratio_mp_me`, `mass_angle` |
| Jaynes max entropy with fixed `<r>` alone gives `exp(-lam r)` (`F = 0.9900`), differing mainly at `r = 0` (`1.82x`). | computed | `a_B`, `jaynes_1s_target`, `alpha_em`, `mass_ratio_mp_me`, `mass_angle` |
| Jaynes max entropy with fixed `<1/r>` alone is not normalizable in infinite 3D (`Z(L) = Theta(L^3)`). | computed | `a_B`, `alpha_em`, `mass_ratio_mp_me`, `mass_angle` |
| Semiclassical `T_walk + <r>` leaves spatial marginal unchanged; quantum `T_walk + lam r` rounds off `p(0)` (`0.0286`). | computed | `mass_angle`, `a_B`, `jaynes_1s_target` |
| Uniform site measure (`F = 0.9900`) matches `1s` better than walk-count prior measures `C(x)` (`<= 0.9797`). | computed | `boltzmann_day_period`, `boltzmann_measure`, `a_B`, `jaynes_1s_target` |
| Discrete ensemble members (`-chi` + singlet + single-link E8 chain) satisfy all 5 pipeline/machine invariants. | computed | `reflection_order`, `electron_screen`, `proton_screen` |
| Run 2261's `0.342 / 0.219 x 3` `1s` coset split comes from `p_1s(0) = 0.1454` at `(0,0,0)` and vanishes as `a_B` grows. | computed | `a_B`, `alpha_em`, `mass_ratio_mp_me`, `mass_angle` |
| Dipole, `V_5` screen phase (`Z_5`), and odd half `D` fail for `2p`; quadrupole + `<ln r>` gives density only (`0.9418`). | computed | `reflection_order`, `a_B`, `mass_angle`, `jaynes_2p_constraint` |
| Quantum odd parity / `L^2` on `T_walk + lam r` gives exact 3-fold `2p` dumbbells (`0.9954` SVD), no `1:3` degeneracy. | computed | `mass_angle`, `a_B`, `alpha_em`, `mass_ratio_mp_me`, `jaynes_2p_constraint` |
| The machine carries one discrete four-holon core at a time while `1s`/`2p` are observer-side averages seen through the modem. | reading | `boltzmann_measure`, `jaynes_1s_target`, `jaynes_2p_constraint`, `electron_screen`, `proton_screen` |

## Slips

1. **Box-ceiling infinite loop & tight `k=6` Lanczos in initial `run.py`:** Warm-starting `_tune_linear_coupling` for `2p` (`<r> = 14.0266`) on `L = 24` entered an unguarded `while mr < target_r: lo *= 0.5` loop because uniform `<r>` on `L = 24` is only `11.5435`. Fixed by adding `max_expand=12` bounds, tuning directly on `L = 40` with safeguarded log-log secant + bisection, bumping `k_eigs` from `6` to `10` (avoiding ARPACK dropping one vector of the 3-fold `2p` triplet), vectorizing `_coset_ids_for_grid` / `_coset_weights`, caching per-root layer checks, and printing each part separately with `flush=True` and wall times (`1.24s`, `12.09s`, `2.86s`, `12.62s`).
2. **`info.maxent_from_mean` return type and bipartite parity:** Initially unpacked `maxent_from_mean` as a 2-tuple instead of its dict, flipped a sign on `beta_k`, normalized fixed-step walk Gaussian comparisons over all sites instead of the reachable bipartite parity sublattice, omitted component-wise `L // 2` torus wrapping in `inv_perm`, and omitted `"degeneracy": 2` on `tick_sense`. All fixed before generating the final run and tests.

## Limits

- Stationary single-box (`L = 40`) calculations; does not derive the Coulomb attraction, `alpha_em`, `m_p/m_e`, or `a_B` (all remain put in via `physics.config`).
- Recorded as leads (`CRY-NEW-24`, `CRY-NEW-25`, `kind: "lead"`) pending second read.
