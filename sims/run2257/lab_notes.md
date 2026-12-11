# Run 2257: Settings-driven Shannon/Jaynes entropic attraction, `atom.score()`, and exchange-rate consistency

## Search before writing
- `python3 scripts/registry.py find H-027 H-028 Boltzmann Landauer horizon omega alpha`
- `python3 scripts/registry.py find "e^(-f/T)" "1/T = ln" "Boltzmann" "kappa/(2 pi)"`

Earlier records:
- `H-027` (`undecided`) & `BOT-269` (`proven`) & `CRY-1376` (`by-hand`): Landauer's counting half is proven (`log2 k` tape entries); `k_B T ln 2` per bit is a reading (`eps` taken as given in `config.py`).
- `H-028` (`part`), `CRY-791`, `CRY-739`, `CRY-858`: horizon Hawking temperature `T_H = kappa / (2 pi) = 1 / (8 pi M)` gives `eps_horizon = ln(2) / (8 pi M)`.
- `WAL-015` / `CRY-858` / `CRY-1326` / `CRY-1397`: two Boltzmann weights exist on the map: Weight 1 (tick crowd `1/T_c = ln(alpha/omega) = ln N = -2 phi`, a dimensionless potential, negative near a mass and infinite in flat space) vs Weight 2 (Tolman walker crowd `e^(-E N / T_inf)`, obeying `T_loc N = T_inf`, `H-100` / `CRY-111`).
- `CRY-1569` (run 1933) & `atom.py`: BCC net atom with put-in `-g K(r)`, `g = pi / (tan(m) a_B)`.
- `CRY-NEW-14` & `CRY-NEW-15`: electron = `-chi` (`ebar`, `m = (1,1,1,0)`), proton = 3 colour-singlet quarks (`ubar+ubar+dbar`, `m = (-1,-1,-1,0)`, ground shell `|s|^2 = 4/5`), neutrino = phase only (`m = (0,0,0,0)`).

## Goal
1. Inspect all entries in `physics.config` and verify cascade overrides (`eps`, `net_potential`, `entropic_constraint`).
2. Compare the three Jaynes phase constraints (`local_fibre`, `phase_only_K`, `e8_inner_K`) for `V_eff(r) = -eps H_tot(r)` and `F(r) = eps dH/dr`: check log-log radial scaling (`1/r` vs `1/r^2` vs constant) and strength in units of `eps`.
3. Switch `atom.net_atom` from `-g K(r)` to `info.entropic_potential_on_kernel` and compute `atom.score()` across `eps in {0.25, 0.5, 0.6545, 1.0, 2.0}`, tabulating `A-01..A-07` values and NIST pulls (in error bars).
4. Run `info.consistency_table()` across all 7 places an energy-per-bit exchange rate appears and identify which ones fit a single `eps` and which do not.

## Predictions (written BEFORE running `run.py`)
- **P1 (Scaling of `V_eff(r)` by constraint):**
  - `'local_fibre'` gives constant `H_tot = 0` (zero `1/r` attraction, zero force `F = 0`).
  - `'phase_only_K'` has `sum_{i} <s_e, s_p>_i = 0` by 5-fold symmetry, so the linear `1/r` term vanishes identically and `V_eff(r)` falls as `-((0.16 ln 2) / 2) Z^2 eps K(r)^2 ~ -1/r^2` (log-log slope `-2.0`).
  - `'e8_inner_K'` includes `<v4_e, v4_p> = -6/5`, so `V_eff(r)` falls as `-(6/5) Z eps K(r) ~ -((6/5) Z eps) / (pi r)` (log-log slope `-1.0`, effective coupling `g_eff = (6/5) Z eps`, plus the `-1/r^2` phase-polarizability correction).
- **P2 (`atom.score()` under the entropic potential):**
  - With default `eps = 1.0` (`g_eff = 1.2`, tighter core than `a_B = 4` where `g = pi/4 = 0.7854`), `A-01`, `A-02`, `A-04`, and `A-05` move from `'open'` to numerical predictions, while `A-03` (fine structure), `A-06` (deuterium reduced mass), and `A-07` (absolute eV scale) remain `open`.
  - None of `A-01, A-02, A-04, A-05` will fall within NIST error bars (`1e5` to `1e10` sigma away), because the finite-core lattice deepens `1s` (`B_2/B_1 < 0.25`, negative `Lamb` shift `E_2s < E_2p`), unlike pure continuum `-1/r` (`B_2/B_1 = 0.25`, `E_2s = E_2p`). Reducing `eps` (e.g. `0.25`) moves `A-01` and `A-02` closer to `1/4` and `1/9` and reduces the relative `|2s - 2p|` core splitting, while never matching `1e-8` NIST error bars at `L = 64` (continuum limit requires `g_eff -> 0` / larger `a_B` and `L`).
- **P3 (Exchange-rate consistency):**
  - One `eps` from `config` serves `H-027` (Landauer), `info.py` (screen phases), `WAL-015` Weight 2 (`e^(-E N / T_inf)` with Tolman redshift `eps/N`), and the hinge's dimensionless ratio `omega/alpha = 1/N`.
  - It does NOT simultaneously serve `H-028` (`eps_H(M) = ln(2)/(8 pi M)`, which fixes `eps` as a function of mass `M`), `WAL-015` Weight 1 (`1/T_c = ln(alpha/omega)`, which diverges in flat space and turns negative near a body), or `CRY-1370` unless `E_in == eps`.

## Results (from `out.txt`, `results.json`)

1. **Config inventory:** `19` entries in `physics.config.SETTINGS` (`2` `given`, `11` `put in`, `6` `interpretation`).

2. **Entropic potential `V_eff(r) = -eps H_tot(r)` and force `F(r) = eps dH/dr` (`eps = 1.0`):**
   - `local_fibre` (counting phases alone, no `K(r)`): `0.0` (`F = 0`).
   - `phase_only_K` (phase overlap `<s_e, s_p> K(r)`): `g_eff / eps = 0.0`, `log-log slope (r >= 8) = -1.99114` (`1/r^2`), `V_eff(4, 10, 20) = [-0.000336, -5.6e-05, -1.4e-05]`, `F(10) = 1.1e-05`.
   - `e8_inner_K`: `g_eff / eps = 1.200` (`6/5`), `log-log slope (r >= 8) = -0.99508` (`1/r`), `V_eff(4, 10, 20) = [-0.09322, -0.038071, -0.019096]`, `F(10) = 0.003835`.
   - Plainly: counting phases alone gave **zero** (`local_fibre`) or **$1/r^2$** (`phase_only_K`); the **$1/r$ law came from `K(r)`, put in** (multiplied by `6/5 eps`).

3. **`atom.net_atom` switch at `L = 64` (`m = pi/4`):**
   - `kernel` (`E/E1c`): `[(1.5014, 1), (0.3357, 1), (0.2416, 3), (0.1453, 1), (0.1253, 2)]`.
   - `entropic` (`E/E1c` at `eps = 1.0`): `[(2.9841, 1), (0.492, 1), (0.2595, 3), (0.1871, 1), (0.127, 2)]` (`raw E`: `[-0.217692, -0.035889, -0.018929 (x3), -0.013651, -0.009268 (x2)]`).

4. **`atom.score()` under the entropic potential across `eps` (`L = 64`):**
   - `A-01, A-02, A-04, A-05` move from `open` to numerical predictions; `A-03`, `A-06`, `A-07` remain `open`:
     - **`eps = 1.0` (default):**
       - `A-01` (`0.249999278 +- 9.1e-08`): `0.106431381` (`-1,574,635.1 sigma`)
       - `A-02` (`0.111110542 +- 4.6e-08`): `0.0359828228` (`-1,647,983.2 sigma`)
       - `A-04` (`3.21721e-07 +- 2.7e-12`): `-0.0779083463` (`-28,482,931,826.4 sigma`)
       - `A-05` (`4.00176690 +- 7.3e-11`): `4.90741099` (`+12,400,736,413.9 sigma`)
     - **`eps = 0.6545` (`g_eff = pi/4`, matching `a_B = 4` leading coupling):**
       - `A-01 = 0.166228122` (`-918,791.8 sigma`), `A-02 = 0.029646754` (`-1,786,969.6 sigma`), `A-04 = -0.064359805` (`-2.35e10 sigma`), `A-05 = 9.54229677` (`+7.59e10 sigma`).
     - **`eps = 0.5`:** `A-01 = 0.195657454` (`-596,014.5 sigma`), `A-02 = -0.032523546` (`-3.15e6 sigma`, `n=3` states hit positive finite-box continuum), `A-04 = -0.112569489`, `A-05 = 10.6700883`.
     - **`eps = 0.25`:** finite-box `L = 64` unbinds `n = 2, 3` (`A-01 = -0.0946`, `A-02 = -0.9488`, `A-04 = -0.4130`, `A-05 = 4.6386`).
     - **`eps = 2.0`:** deeper finite-core binding (`A-01 = 0.102896`, `A-02 = 0.037652`, `A-04 = -0.074080`, `A-05 = 2.832220`).

5. **Exchange-rate consistency audit (`eps = 1.0`, `M_horizon = 1.0`, `alpha = 2/3`, `omega = 1/3`):**
   - Compatible with a single `eps`: `H-027` (`eps`, given), `CRY-NEW-16` (`eps`), `WAL-015/H-100` Weight 2 Tolman walker crowd (`eps / N = 0.500` locally, `eps` at infinity), and `WAL-013` hinge clock ratio (`omega/alpha = 1/N = 0.500` dimensionless multiplier).
   - Incompatible with a single `eps`: `H-028` horizon temperature (`eps_H = ln(2)/(8 pi M) = 0.027579` at `M = 1`; equals `1.0` only at `M = 0.027579`), `WAL-015/CRY-870` Weight 1 tick crowd (`1/T_c = ln(alpha/omega)`, gives `eps_tick = 1/log2(N) = 1.0` at `omega = 1/3` only by coincidence, diverges `inf` in flat space `alpha = omega = 1/2`, turns negative near a body), and `CRY-1370/1376` mark heat ratio (matches only if `E_in = eps`).

## Verdicts on predictions
- **P1 (`V_eff(r)` scaling by constraint): Confirmed** (`local_fibre = 0`, `phase_only_K` slope `-1.99114`, `e8_inner_K` slope `-0.99508`, strength `1.200 eps`).
- **P2 (`atom.score()` predictions and pulls): Partially confirmed, one small-`eps` box-size surprise.** `A-01, A-02, A-04, A-05` all move to finite predictions far outside NIST error bars (`5.96e5` to `2.85e10 sigma`) while `A-03, A-06, A-07` stay `open`. Decreasing `eps` from `1.0` through `0.6545` to `0.5` moves `A-01` closer to `0.25` (`0.1064 -> 0.1662 -> 0.1957`), as predicted, EXCEPT below `eps ~ 0.5` the finite `L = 64` box fails to bind `n = 3` (`eps = 0.5`) and `n = 2` (`eps = 0.25`), flipping `A-02` and `A-01` negative instead of approaching `1/4, 1/9`.
- **P3 (Exchange-rate consistency audit): Confirmed.**

## Limits
- Counting phases alone gave `0` (`local_fibre`) or `1/r^2` (`phase_only_K`); the `1/r` potential in `e8_inner_K` came from the net's Green function `K(r)` put in, times `(6/5) eps`.
- At `eps = 1.0`, the resulting Bohr radius is `a_B = pi / (6/5) = 2.618` (~2.6 lattice sites across), so the `1.5e6` to `2.8e10 sigma` pulls on `A-01, A-02, A-04, A-05` measure the discrete BCC lattice core, not hydrogen. Those four targets therefore remain **known gaps**.
- `eps = k_B T ln 2` is taken as given (`config.py`); `L = 64` finite-box truncation limits small-`eps` continuum convergence (`eps <= 0.5` unbinds excited shells).
- No spin-orbit term (`A-03`), nuclear reduced mass (`A-06`), or absolute eV scale (`A-07`) is included yet in `net_atom`.

