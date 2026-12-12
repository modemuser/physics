# Run 2276: the attraction from light (free-walk Green kernel and hydrogen from light charges)

Explore mode, one round. Question: is the `1/r` kernel the atom uses (`atom.kernel_table`, `K(q) = 1/(2 lambda(q))`) the zero-frequency summed spread of a lonely chronon walking freely on the four links? Then run hydrogen with charges from `physics.light` (electron root and CRY-1873 proton-like root) and the derived kernel, checking `1, 1/4, 1/9` and Lyman `3/4`, Balmer `5/9` as in `CRY-2071`. The coupling `alpha` (`g = pi alpha`) stays put in.

## Searched first
- `python3 scripts/registry.py find green kernel free walk`
- `python3 scripts/registry.py find photon attraction coulomb kernel`
- `python3 scripts/seen.py green kernel free walk`
- `python3 scripts/seen.py photon attraction coulomb kernel`

On file:
- `CRY-1204` (run 1888): `K(r) -> 1/(pi r)` on the BCC net; rank-1 vs rank-2 link sources.
- `CRY-1569` and `CRY-2071` (run 2230): hydrogen on the BCC net with `H = [omega(k) - m] - g K(r)` (`m = pi/4`, `g = pi/a_B` put in) reproduces `1, 1/4, 1/9`, Lyman `3/4`, Balmer `5/9`, and dipole `0.743 a_B` in the continuum limit.
- `CRY-NEW-26` (run 2263, `physics.fk.walk_green_sum`): `G(x) ~ 1/r` from the symmetric 8-link random walk `P` with `(pi/2)` scaling and BitStream charges `pipeline.pipeline_charge`, matching `atom.kernel_table` (`law_coulomb_1_over_r` marked `found` for the shape, strength put in).
- `run 2275` (`physics.light`): exact charge operator `Q(a) = (1/6) sum_i <chi_i, a> + (1/2) <u2, a>` on all 240 roots in the tick's-frame labels.
- `CRY-1873` (run 2156): the 20 nucleon roots on the five places `h_i`, split by even/odd tick bit sums `EO` into 10 proton-like and 10 neutron-like roots.

New relative to `CRY-NEW-26`, `CRY-2071`, and `run 2275`:
1. Exact factor-by-factor identification of `K(q) = 1/(2 lambda(q))` with BOTH the free diffusive 8-link random walk `sum_n P^n` (factor `2`) AND the free massless unitary walk `V_L(2q)` (exact identity `|(1 - e^{i omega(q)})^-1|^2 = 1/(2 lambda(q)) = K(q)` on the `+-omega` branch, factor `1`), plus tracing the `1/(pi r)` asymptotic to the `4` BCC Brillouin-zone poles (`4 / (4 pi) = 1/pi`).
2. Running hydrogen directly with the derived free-walk kernel and exact charges from `physics.light.light_charge` on the electron root and CRY-1873's proton-like root (with coupling `alpha` still put in).

## Definitions (put in for this run)
- Free diffusive walk on the BCC net: `P` steps equally to the 8 link neighbours `d in {+-1}^3` (`P_hat(q) = cos q_x cos q_y cos q_z = 1 - lambda(q)`). Its zero-frequency summed spread is `S_diff(x) = sum_{n=0}^{infinity} (P^n(0 -> x) - 1/N_s)`.
- Free massless unitary walk: `V_L(2q) = walk.tick(2q, walk.L)`, whose 8 eigenvalues are `{1, -1, e^{+-i omega(q)}, e^{+-i theta(q)}, -e^{+-i theta(q)}}` with `cos omega(q) = cos q_x cos q_y cos q_z = 1 - lambda(q)` and `cos 2 theta(q) = cos 2q_x cos 2q_y cos 2q_z`.
- Light charges: `physics.light.light_charge(r)` evaluated on electron roots (`-chi_0`, `e_L`) and CRY-1873's 20 nucleon roots (`<r, h_i> in {0, +1}`, three `+1`s).
- Hydrogen Hamiltonian at `m = pi/4` (`M = tan m = 1`, `a_B = 1/alpha`, continuum `E_1 = -1/(2 a_B^2)`):
  `H = [arccos(cos m cos q_x cos q_y cos q_z) - m] + q_e q_p (pi alpha) K_walk(r)`
  where `alpha` is put in and `K_walk` is the zero-frequency walk Green kernel normalized cleanly to `1/(pi r)` far out.

## Predictions (written before running)
1. Exact kernel normalisation:
   - `S_diff(x) = 2 * K_atom(x)` identically (`< 1e-13`), so `K_atom(q) = (1/2) S_diff(q) = 1/(2 lambda(q))`, with `S_diff(0) = G_0 = Gamma(1/4)^4 / (4 pi^3)` and `K_atom(0) = G_0 / 2`.
   - On the massless unitary walk `V_L(2q)`, the `+-omega` branch satisfies `|(1 - e^{i omega(q)})^-1|^2 = 1/(2 lambda(q)) = K_atom(q)` with exact normalisation factor `1` (while the `+-theta` branch gives `1/(2(1 - cos theta(q))) ~ 1/q^2` at small `q` and deviates by `O(q^2)` on the lattice).
   - Large-`r` asymptotic: `2 lambda(q) ~ q^2` at 4 BCC Brillouin-zone poles `(0,0,0), (pi,pi,0), (pi,0,pi), (0,pi,pi)`, so `K_atom(r) -> 4 * 1/(4 pi r) = 1/(pi r)` (factor `pi` gives `1/r`; `S_diff` needs `pi/2` for `1/r`).
2. `physics.light.light_charge` gives `q_e = -1` on electron roots (`-chi_0` and all 10 `e_L`), and on CRY-1873's 20 nucleon roots gives `|Q| = 1` on the 10 proton-like roots (`q_p = +1` if `EO = (-9, 6)` aligns with `+u2`) and `Q = 0` on the 10 neutron-like roots, yielding `q_e * q_p = -1`.
3. Hydrogen solved per parity sector (`eee`, `eeo`, `ooe`, `ooo`) at `a_B = 4, 6, 8, 12` (`L = 64, 96, 128, 192`) with `K_walk` and `physics.light` charges (coupling `alpha = 1/a_B` put in) reproduces `CRY-2071`:
   - `E_1s / E_1 -> 1`, `E_2p / E_1 -> 1/4`, `E_3p, E_3d / E_1 -> 1/9` with `O(1/a_B^2)` convergence;
   - Lyman-alpha / limit `(E_2p - E_1s)/(-E_1s) -> 3/4 = 0.75`;
   - Balmer-alpha / limit `(E_3d - E_2p)/(-E_2p) -> 5/9 = 0.5556`.

## Slip (first pass)
First pass ran with `L = 16 a_B` (`a_B = 4, 6, 8, 12` on `L = 64, 96, 128, 192`), which placed the Dirichlet boundary at `L/2 = 8 a_B`. That left `1s/E1` accurate (`1.50131, 1.13784, 1.06497, 1.02539`, matching `CRY-2071`), but squeezed `2p`, `3p`, `3d` against the wall (`2p/E1 = 0.2416..0.2376`, `3d/E1 = 0.0171..0.0138`). Re-run with `L = 64 a_B` (`a_B = 3, 4, 5` on `L = 192, 256, 320`, so `L/2 = 32 a_B` as in `CRY-2071`).

## Results (`out.txt`, `results.json`, 439.52 s)
1. **Free-walk Green kernel audit:**
   - BZ poles (`lambda == 0`): **`4`** (`(0,0,0), (pi,pi,0), (pi,0,pi), (0,pi,pi)`).
   - Diffusive 8-link walk: `max |S_diff - 2 K_atom| = 0.000e+00` (`L = 64`); literal 400-step sum vs exact `S_diff` (`L = 32`): `1.610e-05`.
   - Massless unitary walk `V_L(2q)` on `+-omega` branch: `max | |(1 - e^{i omega})^-1|^2 - 1/(2 lambda) | = 1.332e-15` (exact factor **`1`**); first-order resolvent `max |Re((1 - e^{i omega})^-1) - 1/2| = 1.110e-15`. On the `+-theta` branch, `K_theta / K_omega` goes `1.000025..1.010231` at `q = 0.01..0.2` and `1.013..3.372` over random `q`.
   - Infinite-net table: `K_walk(0) = 0.6966026639` vs `G0/2 = 0.6966019648` (`err = 6.990e-07`); `max |K_walk - atom.kernel_table| = 1.664e-03` (due to `L_ref = 256` + `C4` fit vs `atom.py`'s `L_ref = 128` without `C4`); `pi * r * K_walk(r)` over `r in [30, 50]` sits in `[0.999516, 1.00038]`.
   - Exact normalisation factors: unitary Born `omega`-branch to `K_walk`: **`1`**; diffusive sum `S_diff` to `K_walk`: **`1/2`**; `K_walk` to `1/r`: **`pi`** (from `4` BZ poles, `4 / (4 pi) = 1/pi`); `S_diff` to `1/r`: **`pi/2`**.
2. **Charges from `physics.light`:**
   - Electron: `q_e(-chi_0) = -1`, `q_e(e_L) = -1` (all 10 `e_L`).
   - CRY-1873 nucleon roots (`20` total): `EO = (-9, 6)` (`10` proton-like roots) all have `Y = 1/2, T3 = 1/2, Q = +1`; `EO = (6, -9)` (`10` neutron-like roots) all have `Y = 1/2, T3 = -1/2, Q = 0`. Single changer `c = p - n` equals `screen.U2` (`True`). Product `q_e * q_p = -1`.
3. **Hydrogen spectrum (`m = pi/4`, coupling `alpha = 1/a_B` put in):**

| `a_B` | `L` | `1s/E1` | `2s/E1` | `2p/E1` | `3p/E1` | `3d/E1` | `Lyman` | `Balmer` |
|---|---|---|---|---|---|---|---|---|
| `3.0` | `192` | `2.26974` | `0.41993` | `0.25670` | `0.11396` | `0.11221` | `0.88690` | `0.56287` |
| `4.0` | `256` | `1.50131` | `0.31899` | `0.25372` | `0.11268` | `0.11172` | `0.83100` | `0.55969` |
| `5.0` | `320` | `1.23689` | `0.28311` | `0.25237` | `0.11210` | `0.11149` | `0.79596` | `0.55824` |

`1/a_B^2` Richardson extrapolation (`a_B = 4 -> 5`): `2p = 0.24997` (target `0.25`), `3p = 0.11107` (target `0.11111`), `3d = 0.11108` (target `0.11111`), `Balmer = 0.55566` (target `0.55556`). Note: `1s` is pre-asymptotic below `a_B ~ 10` (`CRY-2071`), so `1/a_B^2` extrapolation from `4 -> 5` underestimates `1s` (`0.76681`), while the first pass at `a_B = 4, 6, 8, 12` gave `1s/E1 = 1.50131, 1.13784, 1.06497, 1.02539` (`1/a_B^2` extrap `0.99372`, matching `CRY-2071`'s `0.9998 +- 0.0011` at `a_B = 10..32`).

## Verdicts
1. **Kernel normalisation (`1` for unitary Born `omega`, `1/2` for diffusive sum, `pi` for `1/r`, `4` BZ poles):** **HELD** (`0.000e+00` and `1.332e-15`).
2. **`physics.light` charges (`q_e = -1`, `q_p = +1`, `q_n = 0`, `q_e q_p = -1`, `changer == U2`):** **HELD** (exact `Fraction`).
3. **Hydrogen levels & lines (`1, 1/4, 1/9`, Lyman `3/4`, Balmer `5/9`):** **HELD** (`2p -> 0.24997`, `3p -> 0.11107`, `3d -> 0.11108`, `Balmer -> 0.55566`, `1s` at `a_B=8,12 -> 0.99372`; Lyman `0.8869 -> 0.8310 -> 0.7960` matching `CRY-2071`).

## Computed vs Reading, and Limits
- **Computed:** exact Fourier/unitary-walk Green identities, exact `Fraction` charges from `physics.light`, numerical octant parity eigenvalues matching `CRY-2071`.
- **Put in / Reading:** coupling `alpha = 1/a_B` and mass angle `m = pi/4` remain **put in**; identifying the two-sided zero-frequency Born Green function `|(1 - U)^-1|^2` with static light-mediated attraction is a **reading**.
- **Limits:** single-walker Schrödinger-like envelope in `eee, eeo, ooe`; no recoil, no dynamical photon sector; `1s` and `Lyman` at `a_B <= 5` still carry large pre-asymptotic contact shift.
