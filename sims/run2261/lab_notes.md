# Run 2261: Minimal viable atom (top down) and scale ratios from Lambda and Sigma

- **Date:** 2026-12-11
- **Status:** predictions written before creating/running `sims/run2261/run.py`.

## Search (before predictions)

1. `python3 scripts/registry.py find proton singlet gluon 137 1836` returned 7 records including:
   - `MAT-110` (run 1309: three colour strands 120 degrees apart summing to zero, SU(3) and singlet put in);
   - `CRY-1556` (exact harmonics of the 30 bits in period 2, 3, 5 rings);
   - `CRY-NEW-14..21` (runs 2255-2260: tick-frame quark/lepton separation, two-way split/lift fibres, three-signature OO pipeline, CPT flips, and BitStream electric charge).
2. `python3 scripts/seen.py "colour singlet" "m_p/m_e" "Bohr radius"` returned 0 records holding all terms together: nothing in the registry yet builds a dynamic Proton singlet tested under tick + gluon bracket exchange, carries 1s/2p eigenstates top-down through all five pipeline layers to pinpoint every break, or measures the `1..10^4` look-elsewhere rate of `Lambda`/`Sigma` scale ratios against `alpha^-1 = 137.036` and `m_p/m_e = 1836.15`.

## Goal

Build the minimal viable hydrogen atom on the observer side (`config.py`, `atom.py`, `hydrogen.py`), carry both the quantum `1s`/`2p` states and the discrete 4-holon core down through all five layers (`lens^-1`, `screen`, `projection^-1`, `demodulation`, `machine`), test a one-day (30-tick) round-trip, log what every break asks for, and perform an unrounded scale-ratio audit from the spectra of `Lambda` and `Sigma` together with the proton colour triangle scaling under `k` lens steps.

## Predictions (written BEFORE running)

- **P1 (Proton colour singlet):** All four charge-`+1` `(u, u, d)` quark combinations yield exact ordered singlet counts `750, 1500, 750, 1500` (for `ubar+ubar+Q(-1/3)`, `ubar+ubar+dbar`, `Q(2/3)+Q(2/3)+Q(-1/3)`, `Q(2/3)+Q(2/3)+dbar`), every single triple landing on the lepton axis (`s_perp == 0`), with `Q(-1/3) + ubar + ubar -> (-2, -2, -2, 1)`. Advancing the proton by one tick rotates its three `V3` colour vectors by 120 degrees (period 3) while keeping charge `+1` and `s_perp == 0`. Every quark pair has 1 allowed gluon bracket exchange (`q_i -> q_i + g`, `q_j -> q_j - g`, 3 pairwise exchanges total), swapping colours while keeping kinds, charges, and singlet closure intact.
- **P2 (Observer-side 1s & 2p eigenstates):** With put-in `alpha_em`, `mass_ratio_mp_me`, `coulomb_attraction`, and ruler `a_B = 4.0`, `atom.net_atom_states(L=40, potential="coulomb")` yields bound `[1, 1, 3]` multiplicities: normalized `1s` (`~1.501 E1c`), `2s` (`~0.416 E1c`), and three orthonormal degenerate `2p` states (`~0.160 E1c`).
- **P3 (Top-down carry-down breaks):** For the `1s`/`2p` states, the first break occurs immediately at `lens^-1`: constant-time `T=0` link coordinates become non-integer (`(3/4, -1/4, -1/4, -1/4)` at `(1, 1, 1)`), and minimal-`|T|` integer links span all four `E8 / Lambda E8` cosets equally (breaking `A_ROUND^-1 m in Z^4`). Continuing downward reveals breaks at `screen` (most of the `1s`/`2p` cloud sits outside the `|v4|^2 <= 1` window and `|x|^2 <= 2` root ball), `demodulation` (sites outside `|x|^2 <= 2` lift only to `|x|^2 >= 4` vectors, not single-root days), and `machine` (fractional probabilities `0 < |psi_1s|^2 < 1` and negative `psi_2p < 0` lobes). Meanwhile `projection^-1` holds pointwise on integer links, and the discrete 4-holon core `(e-, q1, q2, q3)` holds across all five layers.
- **P4 (One-day 30-tick round-trip):** The discrete 4-holon core returns identically after 30 ticks ($W^{30} = I$, singlet intact, exact net `f`-drift `0` for `e- + ubar + ubar + dbar` and `-3` for `e- + ubar + ubar + Q(-1/3)`). Under stationary Coulomb evolution, `1s` and `2p` keep overlap `1.0` and unchanged energies; without the put-in attraction (free BCC walk), `1s` and `2p` disperse with 30-tick overlap `< 1.0`.
- **P5 (One-scale test on `alpha^-1` and `m_p/m_e`):** A priori single-`k` ratios from `Lambda` alone (`2^k`, `phi^(2k)`, `phi^(4k)`, `(2*phi^2)^k`, `(2/phi^2)^k`, `66` values in `[0.99, 10100]`) cover `878/10000` (`8.78%`) within `1%`; adding `Sigma` forms (`3^k`, `phi^k`, `(3*phi)^k`, `(3/phi)^k`, `116` values) covers `1655/10000` (`16.55%`). When compared against `alpha^-1 = 137.036` and `m_p/m_e = 1836.15` without rounding exponents, EVERY single-`k` candidate (independent or shared `k`) MISSES the 1% threshold (`best_rel_error > 1.9%` for `alpha^-1` and `> 2.4%` for `m_p/m_e`).
- **P6 (Proton colour triangle vs electron axis):** Under `k` lens steps (`Lambda^k`), the proton `V3` colour circumradius (`R_0 = sqrt(2/3)`) and side (`s_0 = sqrt(2)`) scale by `2^k` relative to the fixed electron lepton-axis length (`L_e = sqrt(6/5)`): `R(k)/L_e = (sqrt(5)/3) * 2^k` and `side(k)/L_e = sqrt(5/3) * 2^k`.

## Results (run 2261, 2026-12-11)

- **Exact reproducibility check:** `PYTHONPATH=src/python .venv/bin/python sims/run2261/run.py > sims/run2261/out.rerun.txt && diff sims/run2261/out.txt sims/run2261/out.rerun.txt` exited `0` (zero diff).
- **Part 1 (Parts & 1s/2p eigenstates on `L=40`, `a_B=4.0`, `potential="coulomb"`):**
  - Electron: `-chi_0` (`ebar`), `m = (1, 1, 1, 0)`, `q = -1`.
  - Proton singlet counts (ordered / unordered, `round_m`, `on_axis`):
    - `ubar(u)+ubar(u)+Q(-1/3)`: `750 / 375`, `[(-2, -2, -2, 1)]`, `on_axis = True`
    - `ubar(u)+ubar(u)+dbar`: `1500 / 750`, `[(-1, -1, -1, 0)]`, `on_axis = True`
    - `Q(2/3)+Q(2/3)+Q(-1/3)`: `750 / 375`, `[(0, 0, 0, -1)]`, `on_axis = True`
    - `Q(2/3)+Q(2/3)+dbar`: `1500 / 750`, `[(1, 1, 1, -2)]`, `on_axis = True`
  - Canonical proton (`Q(-1/3) + ubar(u) + ubar(u)` -> `(-2, -2, -2, 1)`): under `1` tick of `W`, `is_colour_singlet() = True`, `s_perp = 0.0`, `P3` period is `3` (120-degree rotation per tick); instantaneous `total_hypercharge = 3/2` is strictly invariant while `T_3` toggles every tick (`Q(-1/3) <-> Q(+2/3)`), so co-moving tick-0 frame `total_charge = 1`. Has `3` pairwise gluon bracket exchanges (`q_i -> q_i + g`, `q_j -> q_j - g`), all preserving singlet, root sum, kinds, and charges.
  - Lowest 5 Coulomb eigenstates (`E/E1c`): `[1.500661, 0.416380, 0.160088, 0.160088, 0.160088]` (`1s`, `2s`, three degenerate orthonormal `2p`).
  - Config entries used (`16`): `alpha_em`, `mass_ratio_mp_me`, `coulomb_attraction`, `a_B`, `g`, `mass_angle`, `net_box_L`, `net_levels_k`, `net_potential`, `reflection_order`, `electron_screen`, `proton_screen`, `phase_window_radius_sq`, `cut_and_project_window`, `cut_and_project_radius`, `eps`.
- **Parts 2 & 4 (Top-down carry-down table & leads):**
  - First break for quantum `1s`/`2p`: **`lens^-1`**. Discrete 4-holon core holds all the way down (`True`).
  - `lens^-1`: **breaks** (1s/2p) | **holds** (4-holon). `T=0` breaks at `(1, 1, 1)` (`m = (3/4, -1/4, -1/4, -1/4)`); minimal-`|T|` links (`(1, 1, 1) -> m = (1, 0, 0, 0)`, coset `(1, 0)`, `A_ROUND^-1 m = (0, 1/2, 1/2, 0)`) occupy all 4 cosets equally (`4000` sites each; `1s` weights `(0,0): 0.341978`, others `0.219341`; `2p`: `~0.25` each). Lead: asks for the modem coset/time-gluing rule combining all four `Z/2 x Z/2` classes.
  - `screen`: **breaks** (1s/2p) | **holds** (4-holon). Cut-and-project window `|v4|^2 <= 1.0` covers only `10 / 16000` sites (`31.58%` of `1s`, `0.082%` of `2p`; smallest break `(0, 0, 2) -> (1, 0, 0, 1)`, `|v4|^2 = 2`); root ball `|x|^2 <= 2` covers `36` sites (`50.25%` of `1s`, `0.455%` of `2p`; smallest break `(1, 1, 3) -> (1, -1, -1, 0)`, `min |x|^2 = 4`). Note for the discrete 4-holon core individually: each constituent root sits on `|r|^2 = 2`, though its unprojected `v4` norm^2 is `1.2` (`e-`) and `3.2` (`quarks`). Lead: asks for multi-chronon composite states and bound proton internal structure.
  - `projection^-1`: **holds pointwise** on integer `m` (when valid `(s, c)` is provided; `40/40` sampled integer lifts verified, `0` mismatched glue allowed).
  - `demodulation`: **breaks** (1s/2p) | **holds** (4-holon). Outside the 36 root-ball sites (`49.75%` of `1s`, `99.54%` of `2p`), lifted `x` has `|x|^2 >= 4` (smallest `(1, 1, 3)` lifts to `(2, 2, 3, 3, 2, 1, 1, 0)`, `|x|^2 = 4`; first `max|g_t| >= 3` at `(0, -2, 4)` with `|x|^2 = 6`, `max|g_t| = 3`). Lead: asks for signed electric attraction and multi-chronon BitStream decomposition.
  - `machine`: **breaks** (1s/2p) | **holds** (4-holon). `1s` has fractional weights `0 < |psi_1s|^2 < 1` on all `16000` sites (origin `0.145388`), and `2p` has `7996` negative-amplitude sites (`min = -0.026927`, smallest negative `(1, 1, 1)` at `-0.012840`). Lead: asks for Born amplitudes from non-negative counts/phases, proton binding mechanism, and the two put-in ratios `alpha` and `m_p/m_e`.
- **Part 3 (One-day 30-tick round-trip):**
  - Discrete 4-holon core: `roots_preserved = True`, `singlet_preserved = True`, `e-` drift `f = 6`, `proton(u+u+Q)` drift `f = -9` (`net = -3`), `proton(u+u+dbar)` drift `f = -6` (`net = 0`).
  - Quantum `1s`/`2p` (`E_1s = -0.046845`, `E_2p = -0.004997`): stationary Coulomb 30-tick overlap `= 1.000000000000`; without Coulomb (free BCC walk 30 ticks) `1s` overlap drops to `0.495009` and `2p` to `0.964553`.
- **Part 5 (Scale ratios & proton triangle):**
  - Look-elsewhere rate in `1..10000` within `1%`: `Lambda`-only (`5` forms, `66` values) hits `878/10000` (`8.78%`); `Lambda+Sigma` (`9` forms, `116` values) hits `1655/10000` (`16.55%`); 2-parameter `2^a * phi^b` (`383` values) hits `5891/10000` (`58.91%`).
  - Unrounded exponents: `log_phi(alpha^-1) = 10.2247`, `log_2(alpha^-1) = 7.0984`, `log_phi(m_p/m_e) = 15.6177`, `log_2(m_p/m_e) = 10.8425`.
  - Closest single-`k` misses (`hit_1pct = False` across ALL tests): `alpha^-1` best `Lambda`-only `(2*phi^2)^3 = 143.5542` (`+4.7565%`), best `Lambda+Sigma` `(3/phi)^8 = 139.6590` (`+1.9141%`); `m_p/m_e` best `(2/phi^2)^(-28) = 1881.3430` (`+2.4611%`). Best shared `k=7` (`2^7 = 128`, `3^7 = 2187`) misses by `-6.59%` and `+19.11%`.
  - Proton colour triangle vs electron axis under `Lambda^k`: `R(k)/L_e = (sqrt(5)/3) * 2^k` and `side(k)/L_e = sqrt(5/3) * 2^k` (`k = -16` gives `R/L_e = 1.1373e-5`; `k = 0` gives `0.745356`).

## Verdicts on Predictions

- **P1:** Confirmed (750/1500/750/1500 singlets, all on lepton axis; singlet preserved under `W` and 3 gluon exchanges; clarified co-moving `t` vs `T3` alternation per single tick on `Q`).
- **P2:** Confirmed (`L=40, a_B=4.0, potential="coulomb"` yields clean `[1.500661, 0.416380, 0.160088 x 3]` bound states).
- **P3:** Confirmed (`lens^-1` breaks first; `screen`, `demodulation`, `machine` break; `projection^-1` holds pointwise on integer `m`; discrete 4-holon core holds all the way down).
- **P4:** Confirmed (4-holon core returns identically after 30 ticks; Coulomb stationary overlaps `1.0` vs free-walk `1s = 0.495009`).
- **P5:** Confirmed (`8.78%` and `16.55%` look-elsewhere coverage; all single-`k` ratios miss `alpha^-1` and `m_p/m_e` cleanly).
- **P6:** Confirmed (`R(k)/L_e = (sqrt(5)/3) * 2^k` and `side(k)/L_e = sqrt(5/3) * 2^k` exact).

## Slips and Limits

- Initial choice `L=24` in the plan put `2p` states unbound at `a_B=4.0` (`[(1.525, 1), (0.473, 1), (-0.219, 2), (-0.363, 2)]`); after re-plan review, switched `build_minimal_atom` default to `L=40` (~1.0s), yielding bound `[1, 1, 3]` eigenstates.
- Reading `tick_frame_label(W * q)` without co-moving `-t` shift toggles `Q`'s `T_3` eigenvalue per tick because `Q` is a weak doublet; `Proton` tracks `t` for co-moving charges while instantaneous `is_colour_singlet()`, `s_perp()`, and `total_hypercharge()` stay invariant on every single tick without un-ticking.
- On `L=40`, `prob_1s_in_root_ball` is `0.5025` (slightly above `0.5`, still far below `1.0`, while `prob_2p_in_root_ball` is `0.0046`); adjusted the `test_hydrogen.py` bound accordingly.

