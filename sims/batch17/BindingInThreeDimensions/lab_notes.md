# Lab notes — B3 `BindingInThreeDimensions`

**Spine section:** `Interactions`
**Frame:** neutral (3D BCC lattice two-body problem; label enters via `g_a g_b` or `c_a c_b`)
**Put-ins (count: 3):** (1) coupling strength `g`; (2) two-body centre-of-mass kinetic dispersion (tested for both BCC lattice Laplacian `2 * (1 - cos(kx/2)cos(ky/2)cos(kz/2))` and the relativistic walk dispersion `2 * arccos(cos m cos(kx/2)cos(ky/2)cos(kz/2))`); (3) the lattice Coulomb potential `V(r) = -g_eff K(r)` from `CRY-1202`/`CRY-1204`.

## Searched first
- `SPINE-INDEX.md` block `interactions` (HL-40): `CRY-686`, `CRY-1097`, `CRY-1132` (no binding in 1D / rings), `CRY-1202` (3D BCC lattice Green function `K_2(r) -> 1/(pi r)`), `CRY-1204` (`Sym^k`, `k = 1` opposite bits attract, `k = 2` equal bodies attract).
- `.venv/bin/python scripts/registry.py find "bound state"` -> `CRY-686`, `CRY-1097`, `CRY-1132`.
- `.venv/bin/python scripts/seen.py "three dimensions binding"` -> 0 hits; `seen.py "lattice Green function"` -> `CRY-533`, `CRY-826`, `CRY-1202`.
- Checked `ls sims/batch17/BindingInThreeDimensions` free.

## What is tested and why
Every prior test of binding (`CRY-686`, `CRY-1097`, `CRY-1132`) was in one dimension or on short rings and found no bound state (or only trivial threshold effects). Here we diagonalise the exact two-body centre-of-mass Hamiltonian (`P_tot = 0`) on the 3D BCC periodic box of side `L in {8, 12, 16, 20, 24}` (using dense exact diagonalisation for `L <= 8` and matrix-free FFT + sparse Lanczos `eigsh` to `1e-11` for `L = 12, 16, 20, 24`) for:
1. **Long-range lattice Coulomb attraction** `V(r) = -g_eff * K_BCC(r)` (where `K_BCC(r)` is the exact zero-mode-subtracted periodic lattice Green function on side `L`, converging to `1/(pi r)` as `L -> inf`), for rank 1 (opposite bits) and rank 2 (two equal bodies).
2. **Short-range contact attraction (control)** `V(r) = -g_eff * delta_{r, 0}` on the same 3D BCC lattice.
We measure:
- Threshold `g_c`: whether a bound state (`E_0 < E_band_min`) exists for EVERY `g > 0` (as `L -> inf`) or only above a threshold `g_c > 0`.
- Binding energy `E_b(g) = -E_0(g)` vs `g` (scaling with `g^2`? Remember `V(r) = -g_eff / (pi r)` with `g_eff ~ g^2`, so if kinetic term ~ `k^2 / (2 m_red)`, Hydrogen ground state energy scales as `E_b ~ m_red * g_eff^2 ~ g^4` if `g_eff = g^2`, or `g_eff^2` in `g_eff`!).
- Ground-state RMS radius `<r^2>^{1/2}` and `<1/r>` check.
- First three energy levels `E_1, E_2, E_3` and their ratios against `1 : 1/4 : 1/9` (Hydrogenic `1/n^2`).
- Degeneracies of the low-lying shells against the cubic group `O_h` (`1s: 1`, `2s+2p: 1+3` split by lattice discretization / finite-`L` / short-range `K(0)` correction, `3s+3p+3d: 1+3+(2+3)`).

## Predictions (written BEFORE running)
- **P1 (Threshold vs every `g > 0`):** On the 3D BCC lattice, the short-range contact attraction `V = -g_eff delta_{r,0}` binds ONLY above a finite threshold `g_eff > g_c = 1 / G_0_BCC = 1 / 1.393204 ≈ 0.71777` (standard Watson/lattice-Green-function theorem, from memory). In contrast, the long-range lattice Coulomb kernel `K_BCC(r) -> 1/(pi r)` binds for EVERY `g_eff > 0` in the infinite-volume limit (and on a box of side `L`, binds once the Bohr radius `a_0 ~ 1 / g_eff` fits inside the box, i.e., `g_eff * L > O(1)`).
- **P2 (Energy scaling & radius):** For non-relativistic / small-`k` BCC dispersion `H_0 = 2(1 - cos kx cos ky cos kz) ≈ k^2`, with `V(r) = -g_eff K_BCC(r)` where `K_BCC(r) -> c_K / r` (`c_K = 1/pi` or `2/pi` depending on unit normalization: let's match `run 1886` explicitly!), the Hydrogenic binding energy is `E_b = c_K^2 g_eff^2 / 4` (`E_n = -c_K^2 g_eff^2 / (4 n^2)`) and Bohr radius `a_0 = 2 / (c_K g_eff)`. Wait: for the relativistic walk shell `2 arccos(cos m cos phi(k)) - 2m`, near `k=0` it behaves as `(cot m) k^2 / 4` (or `tan m` mass), giving `E_b ~ m_eff * g_eff^2` at small `g_eff`!
- **P3 (Spectrum ratios & degeneracies):** For small `g_eff` on large `L = 24`, the lowest levels follow `1 : 1/4 : 1/9` (with `2s` pushed slightly above `2p` because `K_BCC(0)` is finite rather than divergent, and `3d` split into `E_g (2) + T_{2g} (3)` under `O_h`). At large `g_eff`, the `r = 0` contact core dominates and `E_1` separates deeply from `2s, 2p`.
- **P4 (Rank 1 vs Rank 2):** Rank 1 (`g_a g_b < 0`, `E = -(3/2) g_1^2 |g_a g_b| K(r)`) and Rank 2 (`c_a c_b > 0`, `E = -(3/2) g_2^2 c_a c_b K(r)` coherent or `-3/2` incoherent) have the EXACT SAME spatial Hamiltonian `H_0 - g_eff K(r)` with `g_eff` replaced by the rank-2 coupling, so rank-2 equal bodies bind by the exact same mechanism once `g_eff > 0`.

## Results (run after predictions)
- **Script:** `sims/batch17/BindingInThreeDimensions/run.py` -> exit `0`; outputs in `out.txt` and `results.json`.
- **BCC Watson / threshold check:** `G_0 = 1.3932039297`, `K_2(0) = G_0 / 2 = 0.6966019648`, contact threshold for `H_0 = 2 L_BCC` is `g_c = 2 / G_0 = 1.435540` (Note: `lab_notes.md` P1 above had `1/G_0 = 0.71777` forgetting the factor of `2` in `H_0 = 2 L_BCC`; the script used the exact `2/G_0 = 1.435540` and contact control confirmed the sharp crossover between `g_eff = 1.4` (`IPR*M = 6.15`) and `g_eff = 1.5` (`IPR*M = 106.13`)).
- **Coulomb binding vs threshold up to `L = 24` (P1, P2):**
  - On `L <= 24`, a localized bound state (`1s`, `IPR*M >> 1`, `r_rms << L/2`) is **found** for `g_eff >= 2.0` (`g_eff=2.0`: `E0=-0.075256`, `r_rms=3.941`, `IPR*M=131.44`; `g_eff=3.0`: `E0=-0.402576`, `r_rms=1.477`, `IPR*M=1342.42`; `g_eff=4.0`: `E0=-0.923500`, `r_rms=0.846`, `IPR*M=2341.39`), with transitional weak localization at `g_eff = 1.5` (`E0=-0.019582`, `r_rms=7.551`, `IPR*M=11.15`).
  - At `g_eff = 0.5` and `1.0`, the state on `L <= 24` remains delocalized across the box (`IPR*M = 1.05` and `1.63`, `r_rms = 11.44` and `10.32`) because the continuum Bohr radius `a_0 = 2 pi / g_eff` (`12.57` and `6.28`) exceeds or saturates the box half-width `L/2 = 12`. Thus, "bound for every `g > 0`" is **NOT directly observable** at `g_eff <= 1.0` on a periodic box of side `L <= 24`.
- **Excited levels, `1 : 1/4 : 1/9` ratios, and `O_h` degeneracies (P3 — negative/partial result reported plainly):**
  - In raw periodic `K_24(r)` (with zero-mode subtracted, `Delta_24 = G_0/2 - K_24(0) = 0.037728`, `L * Delta_L -> 0.905`), `E_0` is shifted up by `~ g_eff Delta_L`, leaving only **1** state below `0` at `g_eff = 2.0` (`-0.075256`, then `+0.016542 (1), +0.065176 (3), +0.073690 (2), +0.096100 (1)`) and **2** states below `0` at `g_eff = 3.0` (`1.000, 0.0054`) and `4.0` (`1.000, 0.0457`).
  - With the finite-box Madelung offset added (`V = -g_eff (K_24 + Delta_24)`), `g_eff = 2.0` shows negative states `(-0.150711, deg 1)`, `(-0.058913, deg 1)`, `(-0.010279, deg 3)`, `(-0.001765, deg 2)` — i.e., **cubic `O_h` shell multiplicities `1`, `1`, `3`, `2`, `1`, `3`, `3`, `2` (`A_1`, `T_1`, `E`) are cleanly present**, while **`1 : 1/4 : 1/9` is NOT recovered on `L <= 24`** (here `E_2s / E_1s = 0.3909`, `E_2p / E_1s = 0.0682`, no clean `n = 3` manifold) because at `g_eff >= 2` the finite core (`a_0 <= pi`) breaks `1/n^2` and splits `2s` below `2p` (`2s` vs `2p` lifted even more strongly than point-Coulomb; note also `1/(pi r)` short-range core is LESS binding on `s`-waves at `r=0` than `1/r`,Wait: `E_cont = -0.1013` vs Madelung `-0.1507` shows periodic/discrete BCC dispersion flattens at higher `k`, deepening `1s` relative to `-k^2` continuum!).
- **Walk shell (`m = 0.5`, `L = 20`) & Rank-2:** Relativistic walk dispersion also binds (`E0 = -0.226697`, `r_rms = 2.060` at `g_eff = 3.0`). Rank-2 two-equal-bodies (`c_a c_b > 0`) uses the identical spatial operator `-g_eff K_2(r)`, where symmetric spatial parity restricts identical spin/label-symmetric pairs to even states (`1s, 2s, 3s, 3d`) while odd `2p` (`deg 3`) requires an antisymmetric internal factor.

## Slips & Limits
- Slip caught before/during update: P1 wrote `1/G_0` instead of `2/G_0 = 1.435540` for `H_0 = 2 L_BCC` (`run.py` already had `2/G_0` right).
- Limit: `L <= 24` cannot resolve weak-coupling `1 : 1/4 : 1/9` Hydrogenic shells cleanly because `a_0 = 2 pi / g_eff` requires `L >> 9 a_0` (`L ~ 200` for `g_eff = 1`), where lattice core effects and box truncation simultaneously vanish.

