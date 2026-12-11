# Lab Notes: Run 1570 (Wave 20B)

28 Nov 2026. Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`). Pure Python 3.9 stdlib (`python3`). No long dashes anywhere.

## Searched first (carried from coordinator)

1. `python3 scripts/registry.py find SO256 256D E16 conductor 11 17 Jacobi triple product` -> `0` records; `seen.py` -> `0` lines.
2. `python3 scripts/registry.py find hyperplane reflection factorization irreducible length 13 sign_pair odd Salem` -> hits `CRY-341`, `CRY-361`, `CRY-365` (`0` lines in `seen.py`).
3. Prior clean-crystal records built on: `sims/run1562/script.py` (`l2-modular-closed-form-ising-and-lambda2.md`) and `sims/run1566/run.py` (`l3-weyl-kac-potts-defect-and-l4-parity.md`).

## What is put in

- `E_8` (`240` roots, `CARTAN`), closing node `alpha_9` (`E_9`), tenth node `alpha_{10}` (`E_{10}`, web coordinates `(x, L, f)` with `m = L * f - h(x)`), and Bourbaki wire coordinates `D_8 cup (D_8 + s_0)` from `tower/e8.py`, `tower/stack.py`, `tower/wires.py`.
- Exact 1D-projected `E_8` Jacobi theta counts `N_x(h, k)` for `Q(E_8)/3Q(E_8)` (`5` orbits) and `Q(E_8)/4Q(E_8)` (`10` orbits).
- Exact Peterson recursion at `L = 0, 1, 2, 3, 4`, Weyl-Kac denominator expansion at `L = 3` and `L = 4`, Adams/Newton exterior-power identities, Freudenthal multiplicity formula for `V(omega_6)`, and `M_4(Gamma_0(9))` modular basis (`E_4(q), E_4(q^3), E_4(q^9), E_{4, chi_3, chi_3}(q), eta(3 tau)^8`).

## Predictions (stated before running code)

1. **`L = 3` push to `m = 107` (`37` terms of `x_3`):**
   - `lam3[(4, m)] == lam3[(1, m)]` will hold identically across all `37` terms `m = -4, -1, ..., 104`.
   - `(R_3(o=4) - R_3(o=1)) * phi(x_3)^9 == sum_{k in Z} (-1)^k x_3^{(11 k^2 - 9 k)/2}` will hold identically across all `37` terms, catching both `k = -2` (`x_3^{31}`) and `k = 3` (`x_3^{36}`).
   - `(chi_1 * chi_2(o=4) - chi_1 * chi_2(o=1)) * phi(x_3)^9 == (theta_4(x_3) - phi(x_3)) / x_3` will hold identically across all `37` terms.
2. **`Gamma_0(9)` proof of `lam3[(4, m)] == lam3[(1, m)]`:**
   - The single-coset theta series `Theta^{(3)}_4(q) - Theta^{(3)}_1(q)` will equal `-q * phi(q^3)^8 = -eta(3 tau)^8` identically (`S_4(Gamma_0(9))` is 1-dimensional), and all `5` `Theta^{(3)}_o(q)` will lie in `M_4(Gamma_0(9)) = span(E_4(q), E_4(q^3), E_4(q^9), E_{4, chi_3, chi_3}(q), eta(3 tau)^8)`.
   - `(E_4(q) + E_4(omega q) + E_4(omega^2 q)) / 3 == 28 E_4(q^3) - 27 E_4(q^9)` (note: weight-4 Hecke `T_3(E_4) = (1 + 3^3) E_4 = 28 E_4`, not `82 E_4`).
3. **Other `L = 3` pairs and string functions:**
   - None of the other `9` pairwise differences `(R_3(o_a) - R_3(o_b)) * phi(x_3)^9` (whether `m`-aligned for `(3, 0)` or `f`-aligned for cross-residue pairs) will collapse to a single Jacobi triple product.
4. **`L = 4` Weyl-Kac decomposition `R_4 = ch(V_4(omega_6))`:**
   - `weyl_dim(omega_6) == 2,450,240`.
   - `R_4 := (chi_1 * chi_3 - ch(Lambda^2 V_1) * chi_2 + ch(Lambda^2 chi_2) + ch(Lambda^4 V_1)) - chi_4` will vanish for `f <= -2`, be strictly non-negative everywhere through `m = 32`, and at `f = -1` match `V(omega_6)` across `H[0..6]` summing to `2,450,240`.
5. **`L = 4` Conductor-17 Jacobi triple product hunt:**
   - At least one same-residue pairwise difference `(R_4(o_a) - R_4(o_b)) * phi(x_4)^9` (with `17 = (4 + 30)/2`) will collapse to a sparse conductor-17 Jacobi triple product `sum_{k in Z} (-1)^k x_4^{(17 k^2 - b k)/2}`, and we will check whether `Lambda^4(V_1)` or `chi_1 * chi_3` vanishes or simplifies on any `(o_a, o_b)` pair.

## Results (computed in `sims/run1570/run.py`, `49.930s`, exit code `0`)

1. **Predictions 1 & 2 (HELD across all `38` terms `m = -4..107`, `x_3^0..x_3^{37}`):**
   - `lam3[(4, m)] == lam3[(1, m)]` holds identically across all `38` terms (`m = -4..107`).
   - `(R_3(o=4) - R_3(o=1)) * phi(x_3)^9 == sum_{k in Z} (-1)^k x_3^{(11 k^2 - 9 k)/2}` holds identically across all `38` terms (`[1, -1, 0, ..., 0, -1, 0, 0, 1, 0, ..., 0, 1, 0, 0, 0, 0, -1, 0]`), catching BOTH `k = -2` (`+1` at `x_3^{31}`, `m = 89`) and `k = 3` (`-1` at `x_3^{36}`, `m = 104`).
   - `(chi_1 * chi_2(o=4) - chi_1 * chi_2(o=1)) * phi(x_3)^9 == (theta_4(x_3) - phi(x_3)) / x_3` holds identically across all `38` terms (`by hand` + `computed`).
   - Single-coset `Theta^{(3)}_4(q) - Theta^{(3)}_1(q) == -q * phi(q^3)^8 = -eta(3 tau)^8` through `q^{30}`, and all `5` `Theta^{(3)}_o(q)` lie identically in `M_4(Gamma_0(9))` (`orb 0 = E_4(q^9)`, `orb 3 = (E_4(q^3) - E_4(q^9))/80`, `orb 4 - orb 1 = -eta(3 tau)^8`). Also `(E_4(q) + E_4(omega q) + E_4(omega^2 q))/3 == 28 E_4(q^3) - 27 E_4(q^9)` (`T_3(E_4) = 28 E_4`, not `82 E_4`).
2. **Prediction 3 (HELD):**
   - All other `9` pairwise differences `(R_3(o_a) - R_3(o_b)) * phi(x_3)^9` (`(3, 0)` `m`-aligned and all `10` pairs `f`-aligned) grow without collapsing to a Jacobi triple product.
   - Conformal weight `Delta(omega_7) = 20/11` (`shape, not a result`).
3. **Prediction 4 (HELD through `m = 36`):**
   - `V(omega_6)` has Weyl dimension `2,450,240`, with Freudenthal shell totals `{0: 2960, 1: 253440, 2: 756000, 3: 705600, 4: 490320, 5: 181440, 6: 60480}` and per-weight `orb4` multiplicities `{0: 2960, 1: 1056, 2: 350, 3: 105, 4: 27, 5: 28, 6: 6, 7: 1, 8: 0, 9: 0}`.
   - `R_4` vanishes identically for `f <= -2`, is strictly non-negative everywhere through `m = 36`, and at `f = -1` matches `V(omega_6)` on all `10` `orb4` orbits summing across `H[0..6]` to `2,450,240`.
4. **Prediction 5 (FAILED for pairwise differences; NEW 3-orbit collapse discovered on `{4, 5, 9}`):**
   - **Failed prediction:** NONE of the `9` same-residue pairwise differences `(R_4(o_b) - R_4(o_a)) * phi(x_4)^k` (`k = 8, 9, 10`) nor any of the `45` leading-aligned differences collapses to a conductor-17 Jacobi triple product, and `lam4(o_b) - lam4(o_a)` is nonzero on all `9` pairs.
   - **Surprise discovery:** On the `3`-orbit combination `2 * (orb4=5) - (orb4=4) - (orb4=9)` (`m = -8..36`, `12` terms `x_4^0..x_4^{11}`):
     - Single-coset theta relation: `2 * Theta^{(4)}_5(q) - Theta^{(4)}_4(q) - Theta^{(4)}_9(q) == 0` identically (`q^0..q^{20}`), where `Theta^{(4)}_5(q) = (E_4(q^4) - E_4(q^8))/240 = q^4 * phi(q^8)^{16} / phi(q^4)^8`, `Theta^{(4)}_4(q) = (E_4(q^4) - E_4(-q^4))/240`, `Theta^{(4)}_9(q) = (E_4(q^8) - E_4(q^{16}))/15`.
     - `2 * lam4[(5, m)] - lam4[(4, m)] - lam4[(9, m)] == 0` identically across all `12` terms (`m = -8..36`).
     - `(2 * (Lambda^2 V_1 * chi_2)(5) - (Lambda^2 V_1 * chi_2)(4) - (Lambda^2 V_1 * chi_2)(9)) * phi(x_4)^9 == (theta_4(x_4) - phi(x_4)) / x_4` identically across all `12` terms.
     - `2 * R_4(5) - R_4(4) - R_4(9)` cancels `9` orders of magnitude (`91.6B` and pairwise `1.77M` down to `79` after `* phi^8`):
       - `(2 R_4(5) - R_4(4) - R_4(9)) * phi(x_4)^8  = [1, 0, 1, 2, 4, 5, 11, 14, 26, 36, 57, 79]`
       - `(2 R_4(5) - R_4(4) - R_4(9)) * phi(x_4)^9  = [1, -1, 0, 1, 1, 0, 2, 0, 3, 1, 2, 1]`
       - `(2 R_4(5) - R_4(4) - R_4(9)) * phi(x_4)^{10} = [1, -2, 0, 2, 0, -1, 0, -1, 1, -1, -1, 1]`.

## Slips and fixes during development

1. Initial `h4_lim = max_f + 6` raised `IndexError` in `rhs_22_aa` (`h1_max = 2*f1 + 1`); fixed to `2 * max_f_for_rep[o4] + 4`.
2. Initial `h3_max = 3*f3 + 3` in `s_e3_p1` inside `Lambda^4(V_1)` clipped `lam3` at `f3 = -1, h3 = 1..3`, causing `R4[(1, -9)] = -9`; fixed to `h3_max = 3*f3 + 7` and `range(-9, m4_max + 5)`.
3. Initial `f = -1` check divided `omega6_by_orb4[4]` by `orb4_sizes_sorted[4] = 120` instead of `shell_vecs_by_orb4[4] = 240` (since `2r` and `-2r` share a mod-4 coset); fixed to count weights in `H[0..6]` per `orb4`.
4. Note in `run.py` line 743 docstring/print message: `m3_max = 107` actually gives `38` terms (`x_3^0..x_3^{37}`, printed accurately by `{n_terms_41}`), even though the header print string said `(37 terms of x_3)`.

## Limits

- No Lean proof; one round, not yet reviewed by a hostile reader; no experimental measurement is touched.
- `(R_3(4) - R_3(1)) * phi(x_3)^9 == JTP_11` is verified to `38` terms (`x_3^{37}`) and still lacks a closed Kac-Peterson / `M(11, 12)` derivation to all orders (whereas `lam3(4-1) == 0` and `chi12(4-1) * phi^9 == (theta_4 - phi)/x_3` ARE proved to all orders).
- Closed-form identification of `2 * R_4(5) - R_4(4) - R_4(9)` beyond `x_4^{11}` and an all-orders proof of `2 * lam4(5) - lam4(4) - lam4(9) == 0` remain open.
