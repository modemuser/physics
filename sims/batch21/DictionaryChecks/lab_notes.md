# D4 — DictionaryChecks (Pressure & Ideal Gas Law on the 3D BCC Walk)

## Prediction (BEFORE running)
1. **Massless walkers (`m = 0` / relativistic 3D BCC Dirac walk / null tetrahedron):**
   For an isotropic ensemble over the four tetrahedral null directions `v_j` (`|v_j| = 1`, `v_j^x^2 = v_j^y^2 = v_j^z^2 = 1/3`, `P = (1/3) rho` by exact isotropy `sum_{j=0}^3 v_{j,a}^2 = 4/3 -> mean 1/3`) OR isotropic `BCC` `(6 axes + 8 diagonals)` null radiation (`|v| = 1`), the directional momentum flux `sigma_{aa} = <E v_a p_a / E> = rho * <v_a^2> = rho / 3` holds **IDENTICALLY** at `m = 0`.
2. **Massive dispersion on the 1D/3D walk (`cos w = cos m * prod cos(k_i)` or BCC `cos w = cos m * (c1 c2 c3)`):**
   For finite mass `m > 0`, group velocity `v_a = d w / d k_a < 1`, so `P / rho = <k_a v_a / w> / 3` (or `<sin k_a sin w ...>`) drops strictly below `1/3` as `m` grows (`P / rho -> T_kin / (3 m)` at low `k`), AND approaches `1/3` only in the ultrarelativistic limit `k >> m` (before lattice Bragg zone-boundary turning `k ~ pi/2`).
3. **Gas law `P V = N T` with counts:**
   For `N_w` non-interacting indistinguishable walkers in a box of `V` places at Unruh/bath temperature `T` (T1):
   - In the **dilute Boltzmann limit** (`N_w / V << 1`), non-relativistic kinetic equipartition `(1/2) m <v^2> = (3/2) T` and relativistic `E = |p|` both yield `P V = N_w T` **in the dilute continuum regime** `[known math]`.
   - **Finite lattice / quantum statistics falsification:** At high density (`N_w / V ~ O(1)` Pauli exclusion on fermion/walk occupancies `n_max = 1`) or high `T` near the discrete band top `w <= pi`, `P V / (N_w T)` deviates strongly from `1` (`> 1` Fermi degeneracy pressure at low `T`; `< 1` band-saturation suppression at high `T`). Thus `P V = N T` is an **asymptotic continuum gas law**, NOT a bare finite-lattice count identity!
