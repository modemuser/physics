# Lab Notes: S6 `EntropyFromThePair`

## 1. Searched first
- `.venv/bin/python scripts/registry.py find pair trace entanglement entropy wall` -> `CRY-870` (`S_eq_area_div_four`), `CRY-582` (`a = 1.1435 l_P` / `2.287 l_P` half-cube).
- `.venv/bin/python scripts/seen.py vacuum Rindler Tolman Born` -> `CRY-445..451`.

## 2. Tested and predicted BEFORE running
- **Test:** Compute free-fermion entanglement entropy `S_ent = sum H(omega_j)` (binary Shannon entropy `H(omega) = -omega ln omega - (1 - omega) ln(1 - omega)` summed over single-particle correlation matrix eigenvalues `nu_j in (0, 1)` of `C_A = Pi_A P_-^W Pi_A`, Peschel's formula for a filled Fermi sea!) for:
  1. 1D half-chain of length `L_A in {20, 40, 80, 160}` inside `L = 400` (`W_local` vs `W_wilson`): verify `S_1D ~ (c/3) ln(L_A)` with central charge `c = 1` (Dirac) vs `c = 2` (naive doubled Dirac)!
  2. 3D planar slab cut (or transverse momentum sum over 2D BZ `(kx, ky)` of `N_t x N_t`, `N_t = 32, 48` with `L_z = 80, L_A = 40`, where each `(kx, ky)` is a massive 1D Dirac chain with `m_eff(kx, ky) = sqrt(sin^2 kx + sin^2 ky)` for naive Dirac or Wilson-Dirac!). Extract `S_3D / A = c_0` (per transverse cell area `a^2`, per Dirac spinor of `d_spin` components) and check `a / l_P = sqrt(4 * c_0)`.
- **Prediction:**
  1. In 1D, `W_wilson` (`r = 0.5`) has 1 Dirac fermion (`c = 1`, slope `1/3 = 0.333` in `ln L_A`? Wait: for open half-chain `[0, L/2)` with one boundary, `S ~ (c/6) ln(L) + const`, whereas for an interval `[a, b]` with two boundaries, `S ~ (c/3) ln(l)`! With `W_local`, fermion doubling gives `2x` the entropy of `W_wilson`!).
  2. In 3D, each transverse `(kx, ky)` gives a finite correlation length `1 / m_eff`, so summing `S_1D(kx, ky)` over `(kx, ky)` gives a strict **area law** `S_ent = c_0 (A / a^2)` (with `c_0 ~ 0.05..0.3` per 2-component Weyl/Dirac species, `[known math]`: Bombelli–Koul–Lee–Sorkin / Srednicki area law).
  3. Because `c_0` depends on UV species count (e.g. `4` copies / `16` fermions vs `1` Dirac pair) and lattice regulator (`W_local` vs `W_wilson`), matching `S_ent = A / (4 l_P^2)` fixes `a / l_P = sqrt(4 * c_0 * N_species)` — which is a UV regulator matching, NOT a derivation of `B(M)` or `CRY-582`'s `2.287 l_P` unless `N_species` is fixed.
