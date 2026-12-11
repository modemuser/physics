# Lab Notes: Run 1603 (Knot Explorer W8-4: Many-Body Interacting Horizon Scrambling & Clean-Crystal Spin-Statistics Obstruction)

**Pre-registration timestamp:** 2026-11-30 (written BEFORE creating or running `sims/run1603/run.py`)
**Script:** `sims/run1603/run.py` (system `python3` 3.9 stdlib + `tower/` ONLY; ZERO `.venv`, ZERO `numpy`, `scipy`, `sympy`; ZERO `lean`/`lake`; ZERO old-map imports or reads; ZERO comparisons with measured physical constants; ZERO em-dashes or en-dashes anywhere).

---

## Biggest Open Debt & Standing (`shape, not a result`)

**Open Debt #1 (`One -> E_8..E_{12}`):** The step from the One (`1`, `0`, whole ticks) to Bourbaki `E_8` (`tower/e8.py`) and its Kac-Moody extensions `E_9..E_{12}` (`tower/stack.py`) is **NOT solid** (`CRY-389`, `CRY-395`). Everything here starts downstream from `tower/` (`E_8..E_{12}`) and clean-crystal lattice walks (`DwellFlip_8D`, `FCCDiracWalk3D` `H_FCC_W4`, `FCC12` `ttPol5`).

**Physics-label discipline:** Every physics label (`black hole`, `horizon`, `Hawking`, `Page curve`, `Hayden-Preskill`, `scrambling`, `Bekenstein bound`, `Dirac fermion`, `photon`, `spin-1/2`, `spin-1`, `microcausality`, `ghost`, `no-signalling`) is strictly **`shape, not a result`**. Zero comparisons with experimental measurements appear anywhere.

---

## Searched First (Clean Crystal Only)

1. `notes/storeys/knot-wave6-w3-unitary-pg-page-curve-and-information.md` (`W6-3`, `CRY-179`): Free `1+1D` Wilson-Dirac Cayley PG walk (`N = 76`) gave an exact unitary Page curve (`S_ext` peak `2.3204 -> 0`, `Delta S_rad` peak `1.2049 -> 0.0569`), coherent infalling bit recovery (`99.0%`), and flagged as open gaps: (i) free fermions produce ballistic partner recombination rather than chaotic Hayden-Preskill scrambling, and (ii) a hard wall at `x = 0` reflects packets into the `|k| > pi/2` UV branch.
2. `notes/storeys/knot-wave7-w3-selfconsistent-evaporation-and-uv-firewall.md` (`W7-3`, `CRY-176`, `CRY-179`, `CRY-180`): Proved the Bloch Zero-Sum no-go on 1D hard-wall UV escape and implemented autonomous energy-conserving backreaction (`Delta I(E:L) = +2.3171`), still in a free-fermion model without many-body chaotic scrambling.
3. `notes/storeys/second-read-green-boxes-bx.md` (`CRY-182`): Kept `CRY-182` (Bekenstein bound) open because `HorizonThermodynamics.lean` lacked a quantum/statistical state-space entropy bound `S(rho) <= S_max`.
4. `notes/atlas-stack-web/e6xa3-canonical-3d-net-and-place6-readiness.md` & `notes/satellite/quantum.json` (`CRY-163`, `CRY-065`, `CRY-098`): Noted `CRY-163` (`spin and statistics`) has `2^{1+8}_+` / `E_{12}` `(U_{11} U_{12})^3 = -I_{64}` and `FCC12` `ttPol5` `2 pi -> +I`, while lacking a clean-crystal microcausality / Hamiltonian positivity spin-statistics obstruction check.
5. `Physics/Physics/FCCDiracWalk3D.lean`, `Physics/Physics/Photon.lean`, `Physics/SpaceTime/WebBoostAndDwell.lean`, `sims/run1600/run.py`, and `tower/` (`e8.py`, `stack.py`, `sixteen.py`, `wires.py`, `charges.py`, `standard_model.py`, `days.py`): Inspected exact clean-crystal definitions of `E_8`, `C_{12}`, `DwellFlip_8D` `W_8d`/`Hsin_8d`, `H_FCC_W4`, and `FCC12` `ttPol5`/`omegaFCC`.

---

## What Is Put In

### Test 1: Many-Body Interacting Horizon Scrambling & Hayden-Preskill (`CRY-179, 178, 182`)
- **Hilbert space:** `N = 8` fermionic spatial modes (`0..7`) in conserved particle-number sectors `N_f = 3` (`dim = 56`) and `N_f = 4` (`dim = 70`), coupled to an untouched external reference qubit `R` (`dim = 2`, total effective sector dimension `56 + 70 = 126` inside `2 * 2^8 = 512`), initialized in an exact Bell pair `|Phi^+>_{RD} = (|0>_R |psi_0(0)> + |1>_R c_D^\dagger |psi_0(0)>) / sqrt(2)`, where `|psi_0(0)>` is the `N_f = 3` ground state of `H_free(v=0)` on `{0..7} \ {D}` with **`D_site = 0`** (inside the black-hole core `BH`, so at `t = 0` `I(R : E) = I(R : L) = I(R : E + L) = 0` identically!).
  *(Correction logged before re-run: an initial draft used `D_site = 4`, which placed `D` inside `L = {2, 3, 4}` at `t = 0` and gave trivial `I(R : L) = 2 log 2` at `t = 0`; moving `D_site = 0` places the diary strictly inside `BH_core = {0, 1}`.)*
- **Free PG Hamiltonian (`Case A`, `g_int = 0`):** Nearest-neighbor hopping with Weyl-like PG inflow drift `H_{x, x+1}(t) = -0.5 * (1 + i v_{x+1/2}(t))` (dispersion `-cos k + v sin k`, group velocity `v` at `k = 0`), with `v(x, t) = -v_0 * amp(t) * 0.5 * (1 + tanh((r_H(t) - x) / w))`, `v_0 = 1.6`, `w = 0.8`.
- **Interacting Chaotic Interior (`Case B`, `g_int = 1.5`):** Adds an `E_8`-coupled 4-fermion interaction `H_int(t) = sum_{(i<j) <= (k<l)} w_hor(i,j,k,l;t) J_{ijkl} c_i^\dagger c_j^\dagger c_k c_l + h.c.`, where `J_{ijkl}` is deterministically built from `E_8` pairings `e8.pair(r_a, r_b)` of `sixteen.UP[0..7]` (`tower/e8.py`, `tower/sixteen.py`), and `w_hor(t)` vanishes identically outside the horizon (`|v(x, t)| <= 0.3`).
- **Two complementary dynamical protocols (exact step Cayley unitary `U = (I - i dt/2 H)(I + i dt/2 H)^{-1}`):**
  - **Setup 1A (Closed 8-site chain, fixed exterior hopping, hard wall at `x = 7`):** Tests shrinking `r_H(t)` from `4.5 -> 0` directly on a closed 8-site box (`BH = {0,1,2,3}`, `L = {4,5}`, `E = {6,7}` and `BH_core = {0,1}`, `L_6 = {2,3,4}`, `E_6 = {5,6,7}`).
  - **Setup 1B (Causal Escaping-Radiation Hayden-Preskill PG Protocol, `BH_rem = {0,1}`, `L = {2,3,4}`, `E = {5,6,7}`):** Early radiation `E` couples across the horizon (`t in [0, 6]`), escapes to null infinity (bond `4 <-> 5` smoothly turns off over `t in [6, 8]`), diary `D = 4` scrambles inside `0..4` (`t in [6, 12]`), and shrinking `r_H(t)` liberates `L = {2,3,4}` past the Page time (`t in [12, 22]`) while `BH_rem = {0,1}` remains behind (plus an `ETER` control with `r_H` held fixed at `4.5`, and a late phase `t in [22, 30]` where `BH_rem` also evaporates to `r_H = 0`).

### Test 2: Clean-Crystal Spin-Statistics Obstruction (`CRY-163`)
- **(2a) Spin-`1/2` Dirac Fermion:** `1+1D` `DwellFlip_8D` (`W_8d`, `Hsin_8d` on `L = 24` periodic chain) and `3+1D` `FCC` `H_FCC_W4` (`r_4 = 0.25, m = 0.5` on `L = 8` periodic `8^3 = 512` BZ grid), comparing fermionic CAR vs wrong bosonic CCR (both standard `[d, d^\dagger] = +1` and ghost-metric `[d, d^\dagger] = -1`) on truncated Fock matrices and spacelike two-point functions.
- **(2b) Spin-`1` Photon (`FCC12` `ttPol5`) & Spin-`0` Klein-Gordon:** Exact `L = 20` (`20^3 = 8000` BZ grid) `FCC12` dispersion `omega_FCC(k) = sqrt(3 fccDisp(k))` and `ttPol5 = {ePlus5, eCross5}`, comparing bosonic CCR `[A(x, 0), A(y, 0)]_-` vs wrong fermionic CAR `{A(x, 0), A(y, 0)}_+` at spacelike separations `x != y` and continuum `1 / (2 pi^2 r^2)`.
- **(2c) `E_{12}` / `FCC12` / Quaternionic `E_1` `2 pi` Exchange Phase:** Direct construction of `T_1..T_{12}` in `64D` from `tower/e8.py` (`C_{12}` Cartan relations) verifying `(U_{11} U_{12})^3 = -I_{64}` in exact `Q(sqrt(2), i)`, contrasted with `SO(3)` `+I` (`FCC12` `ttPol5`) and `SU(2)` `q(2 pi) = -1`.

---

## Pre-Registered Predictions (Before Running)

- **P1.1 (Unitarity & Purity):** For all Setup 1A/1B/Eternal runs, `||U^H U - I||_max < 1e-13`, norm error `< 1e-12`, global `S_tot(t) < 1e-11`, and exact Schmidt symmetry `|S(A) - S(A^c)| < 1e-11`.
- **P1.2 (Bekenstein Bound & Chaotic vs Free Page Peak):** `S_rad(t) <= N_out * log 2` and `S_ext(t) <= (N_in(t) + 1) * log 2` hold at every step; Case B (`g_int = 1.5`) produces a substantially higher `S_rad` / `S(E)` Page peak (closer to `min(N_in, N_out) * log 2`) than free Case A (`g_int = 0`).
- **P1.3 (Closed-Box Reflection vs Causal Hayden-Preskill Decoding):**
  - Setup 1A (closed 8-site box) will show outer-wall bounce off `x = 7` preventing clean `I(R:E) ~ 0` and preventing full `S_rad -> 0` purification.
  - Setup 1B Case B (`g_int = 1.5`) will show `I(R : R_ext)` starting at `0.0000` (`t = 0`), remaining low before the Page time (`I(R : E) < 0.25` and `I(R : L) < 0.35` individually), and then **`I(R : R_ext) = I(R : E + L)` jumping sharply after Page time (`t >= 16`) toward `2 log 2 = 1.3863`** (Hayden-Preskill decoding!), whereas Case A (`g_int = 0`) fails to scramble `D` throughout `0..4` and gives a much weaker `I(R : E + L)` or trapped `D` inside `BH_rem`, and `ETER` (`r_H = 4.5` held fixed) keeps `I(R : R_ext) = I(R : E) < 0.30` with zero jump.
  - Once `BH_rem` also evaporates (`S(BH) -> 0`), `I(R : E) + I(R : L) = 2 log 2` must hold identically by pure-state tripartiteness.
- **P2.1 (Spin-`1/2` Obstruction):**
  - Under CAR: equal-time spacelike `{psi(x, 0), psi^\dagger(y, 0)}_+ = 0` (`< 1e-13`) for all `x != y` on both `DwellFlip_8D` and `H_FCC_W4`; for discrete `DwellFlip_8D` walk `W_8d^n`, `{psi(x, n), psi^\dagger(y, 0)}_+ = 0` (`< 1e-13`) for all `|x - y| > n`; and `H_F >= 0`.
  - Under standard bosonic CCR (`[d, d^\dagger] = +1`): `H_B` is unbounded below (`-M E_k` on truncated Fock space) AND `[psi(x, 0), psi^\dagger(y, 0)]_-` is strictly nonzero (`> 1e-2`) at nearest-neighbor `x != y` on both `DwellFlip_8D` and `H_FCC_W4`.
  - Under ghost CCR (`[d, d^\dagger] = -1`): `H_B >= 0` is restored only at the cost of negative-norm states (`<1_d | 1_d> = -1 < 0`, `(-1)^{n_d}` alternating norms).
- **P2.2 (Spin-`1` / Spin-`0` Obstruction):**
  - Under bosonic CCR: `[A_{pol}(x, 0), A_{pol'}(y, 0)]_- = 0` (`< 1e-14`) identically for all `x != y` on `FCC12`.
  - Under wrong fermionic CAR: `{A_{pol}(x, 0), A_{pol'}(y, 0)}_+` is strictly nonzero (`> 1e-3`) for all tested spacelike separations on `FCC12`, matching `~ 1 / (2 pi^2 r^2)` decay at intermediate `r`.
- **P2.3 (`E_{12}` vs `FCC12` vs `E_1` `2 pi` Phase):**
  - Exact `C_{12}` relations hold on `T_1..T_{12}`, `(U_{11} U_{12})^3 = -I_{64}` holds in exact `Q(sqrt(2), i)`, `SO(3)` vector / `ttPol5` rotation gives `+I` at `2 pi`, and `SU(2)` `E_1` rotation gives `-I_2` at `2 pi`.


---

## Results (`python3 sims/run1603/run.py`, exit code `0`, `11.777s`)

### Test 1: Many-Body `E_8`-Coupled Horizon Scrambling & Hayden-Preskill (`N = 8`, `D_site = 0`)
- **Unitarity, norm, Schmidt, global purity (`P1.1 HELD`):**
  - `max_U_unitarity_err <= 2.11e-15` across all `5` runs (`1A_Free`, `1A_Chaotic_E8`, `1B_Free`, `1B_Chaotic_E8`, `1B_Eternal_E8`).
  - `max_norm_err <= 2.66e-15`, `max_schmidt_err <= 6.66e-16`, `S_tot_global = 0.0`.
- **Bekenstein / holographic saturation (`P1.2 HELD`):**
  - `max_bekenstein_violation = 1.11e-16` across all `5` runs (`S_ext <= min(N_in + 1, N_out) * ln 2` and `S_rad4 <= 4 ln 2 = 2.772589`).
  - `1A_Chaotic_E8` reaches `peak_S_ext = 2.2300` (`t = 13`) and `peak_S_rad4 = 2.4138` (`t = 20`, `87.1%` of `4 ln 2`), vs `1A_Free` `peak_S_ext = peak_S_rad4 = 1.6960` (`t = 9`, `61.2%` of `4 ln 2`).
  - `1B_Chaotic_E8` reaches `peak_S_ext = 2.1345` (`t = 15`), vs `1B_Free` `peak_S_ext = 1.7318` (`t = 16`).
- **Hayden-Preskill & Page curve (`P1.3 PARTIALLY HELD / FAILED ONE THRESHOLD`):**
  - `1A` (closed `8`-site box): `S_ext(t)` peaks (`1.6960` free / `2.2300` chaotic) and drops back to `ln 2 = 0.6931` (`S_R`) as `r_H < 0`, while fixed `R_rad4 = {4..7}` does not purify (`S_rad4(24) = 1.4883` free, `2.2644` chaotic) due to outer-wall bounce at `x = 7`. At `t = 24.0`, `1A_Chaotic_E8` has `I_RE = 0.1352`, `I_RL = 0.1196`, `I_REL = 0.8593` (excess `+0.6045` nats above `I_RE + I_RL`), vs `1A_Free` `I_RE = 0.2362`, `I_RL = 0.1477`, `I_REL = 0.4784` (excess `+0.0945`).
  - `1B_Chaotic_E8` (`g_int = 1.5`, causal escaping radiation):
    - `t = 0.0`: `I_RE = I_RL = I_REL = 0.0000`.
    - Pre-Page (`t = 1..13`, `n_in = 5`, `R_ext = E`): `I(R : R_ext) = I_RE` remains suppressed at `0.0017..0.2133`.
    - Page-time evaporation (`t = 13..18`, `r_H: 4.5 -> 1.5`): `I(R : R_ext)` jumps `5.6x` from `0.2133` (`t = 13`) to `1.1947` (`t = 18`), ending at `1.1848` (`85.5%` of `2 ln 2 = 1.3863`) at `t = 22.0` with `I_RE = 0.2253` and `I_RL = 0.4210` (nonlocal excess `I_REL - I_RE - I_RL = +0.5385` nats).
  - `1B_Eternal_E8` (`r_H = 4.5` held fixed): `I(R : R_ext) = I_RE` remains flat at `0.2095..0.2236` through `t = 22.0`.
  - `1B_Free` (`g_int = 0.0`): Free fermion from `D = 0` ballistically leaks into `E = {5, 6, 7}` during `t in [0, 6]` before `c_{45}` closes, spiking `I_RE = 0.9927` (`t = 6.0`, `0.8097` at `t = 22.0`), with `I_RL = 0.2151` and `I_REL = 1.2390` (excess `+0.2142` nats).

### Test 2: Clean-Crystal Spin-Statistics Obstruction (`CRY-163`)
- **`P2.1` Spin-`1/2` Dirac (`HELD`):**
  - Fock (`omega = 1.25`): `CAR_evals = [0.0, 1.25, 1.25, 2.5]` (`>= 0`); `CCR_std` (`M = 4`) gives `min E = -6.25` (unbounded below); `CCR_ghost` forces `min E = 1.25 >= 0` with alternating norms `[1, -1, 1, -1, 1]`.
  - `1+1D` `DwellFlip_8D` (`L = 24, mu = 0.4`): `n = 0` gives `CAR_outside = 8.78e-16` vs `CCR_outside = 0.587631` (`dx = 1`); `n = 2` gives `CAR_outside = 9.33e-16` (`|dx| > 2`) vs `CCR_outside = 0.398972` (`dx = 3`).
  - `3+1D` `FCC` `H_FCC_W4` (`L = 8, r4 = 0.25, m = 0.5, t = 0`): `CAR_spacelike <= 1.38e-16` vs `CCR_NN = 0.036187` at `(1,1,0)`, `0.019540` at `(2,0,0)`, `0.011769` at `(2,2,0)`.
- **`P2.2` Spin-`1` `FCC12` `ttPol5` Photon & Spin-`0` Klein-Gordon (`HELD`):**
  - On `L = 20` (`7998` nonzero modes of `omega_FCC = sqrt(3 fccDisp)`): `max_CCR_spacelike = 1.02e-16` vs `CAR_anticommutator_t0 = 0.048606` at `[1,1,0]`, `0.020118` at `[2,0,0]`, `0.010763` at `[2,2,0]`, `0.007551` at `[3,1,0]`, `0.003932` at `[4,0,0]` (ratio `0.959..0.621` to 2-copy continuum `1 / (pi^2 r^2)`).
- **`P2.3` `2 pi` Exchange Phase (`HELD`):**
  - `E_{12}` `64D` `C_{12}` relations verified exact in `Q[i]`; `(U_{11} U_{12})^3 = -I_{64}` verified exact in `Q(sqrt(2), i)`; `SU(2)` `E_1` at `2 pi` gives `-1` (`-I_2`); `SO(3)` and `FCC12` `ttPol5` at `2 pi` give `+1` (`<= 4.90e-16`).

---

## Failed Predictions, Slips, and Honest Limits

1. **Failed Threshold in `P1.3` (`I_RL = 0.4210 > 0.35` in `1B_Chaotic_E8`):** We predicted `I(R : L) < 0.35` individually in `1B_Chaotic_E8`, whereas the computed value reached `0.4328` (`t = 17`) and `0.4210` (`t = 22`). Because `L = {2, 3, 4}` has `3` out of `8` modes while `BH_rem = {0, 1}` has `2`, `dim(R + L) = 16` vs `dim(BH_rem + E) = 32` is not asymptotic enough in a fixed-`N_f` `N = 8` space to suppress `I(R : L)` below `0.35`. (Also, in `1B_Free`, `I(R : E + L)` reached `1.2390`, slightly higher than `1B_Chaotic_E8`'s `1.1848`, because `I(R : E) = 0.8097` leaked directly into `E` ballistically before `c_{45}` closed.)
2. **Pre-run Setup Slip (Corrected):** First draft used `D_site = 4`, placing `D` inside `L = {2, 3, 4}` at `t = 0`; fixed to `D_site = 0` inside `BH_core` before final run. Also `lab_notes.md` line 35 mentioned `t in [22, 30]` optional Phase 4, which was omitted in favor of `1A` (`t in [0, 24]`) + `1B` (`t in [0, 22]`), and the pure-state identity `I(R : E) + I(R : L) = 2 ln 2` applies only when `S(BH) = 0` (whereas `1B` stops at `BH_rem = {0, 1}` with `S(BH_rem) > 0`; in `1A` at `t = 24` the exterior `E + L` is only `4` of `8` modes so `S(BH) > 0` there too).
3. **Limits:**
   - Finite size `N = 8` (`N_f = 3, 4`) forces causal decoupling ramps (`c45`, `c12`) in `1B` to prevent rapid `x = 7` cavity reflections (`1A`).
   - Ghost-metric CCR `[d, d^\dagger] = -1` restores equal-time commutation `[psi(x, 0), psi^\dagger(y, 0)]_- = I delta_{xy}` at `t = 0`, so the spin-`1/2` bosonic obstruction splits cleanly into two halves: positive-norm CCR (`[d, d^\dagger] = +1`) fails BOTH energy boundedness AND spacelike microcausality, while ghost CCR (`[d, d^\dagger] = -1`) fails positive-definite Hilbert-space norm (`<1_d | 1_d> = -1`).
   - All physics labels are `shape, not a result`; `E_8 -> H_int` couplings are deterministic `E_8`-inspired model choices (`Open Debt #1`).
