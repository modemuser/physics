# Run 1562 Lab Notes (Wave 18B)

Date: 28 Nov 2026.

## Searched first (carried from coordinator)
- `.venv/bin/python scripts/registry.py find SO64 64D Ising Virasoro antisymmetric square Lambda2 string function` -> 0 records; `seen.py` -> 0 lines.
- `.venv/bin/python scripts/registry.py find Brillouin moment Taylor slope Siegel asymptotic Salem length 19` -> 0 records; `seen.py` -> 0 lines.
- Prior clean-crystal work inspected: `notes/atlas-stack-web/l2-modular-identity-l3-parity-and-e11-m16.md` and `sims/run1557/run.py` (CRY-366).

## What is put in
- `tower/e8.py`, `tower/stack.py`, `tower/wires.py`: `E_8` root system, Cartan form, `E_9` closing node `alpha_9`, `E_10` tenth node `alpha_10` with web coordinates `(x, L, f)` and `m = L*f - h(x)`, and Bourbaki wire coordinates `D_8 cup (D_8 + s_0)` via `UP` and `B`.
- Exact Peterson root-multiplicity recursion for `E_10` at levels `L = 0, 1, 2, 3`, accelerated for `L = 2` and `L = 3` by replacing explicit shell sums with exact 1D-projected `E_8` Jacobi theta counts `N_{E8}(h, k) = #{y in E_8 : h(y) = h, (x_rep, y) = k}` (cross-checked against `H[0..4]` and `run 1557` values).
- Standard affine `E_8` level-1 and level-2 character ingredients, `c = 1/2` Ising Virasoro minimal model characters (`chi_0, chi_{1/2}, chi_{1/16}`), `phi(q^d)` / `psi(q^d)` / `theta` / `E_4(q)` modular identities, and `L = 3` joint `(orb_3, k)` theta series via wire coordinates.

## Predictions (stated before running code)
1. **L = 2 extension and odd-power vanishing (`q^0..q^{80}`, `m = -1..79`):**
   - `mult_{L2}(m)` remains independent of `F_2^8` coset (`orb_2 in {0, 1, 2}`) for all `m <= 79` (`40/40` even-`m` checks `mult2[(0, m)] == mult2[(2, m)]`).
   - All `40` odd powers `q^1, q^3, ..., q^{79}` of `G(q) := F_{L2}(q) * phi(q)^8` are identically `0`.
   - With `x = q^2`, `G(x)` preserves strict sign alternation `(-1)^k [x^k] G(x) >= 0` for `k >= 2` through `x^{40}`, so `G(-x)` has non-negative coefficients through `x^{40}`.
2. **L = 2 closed-form identification:**
   - `F_{L2}(q)` is NOT the pure oscillator antisymmetric square `(1/phi(q)^{16} - 1/phi(q^2)^8)/2`.
   - `G(x = q^2)` has an exact all-orders closed form built from `c = 1/2` Ising / `q`-Pochhammer / `phi(x^d)` / Ramanujan theta functions (or exterior/symmetric square combinations of `(E_8)_1` / `(E_8)_2` string functions), and its evenness in `q` (`G(q) = G(-q)`) directly yields an algebraic proof that `Tr_{L2, f}(weak) == -3 * Tr_{L2, f}(P_F)` for all `f >= 1` (`shape, not a result`).
3. **L = 3 extension and parity defect (`f = 0..15`, `q^0..q^{46}`):**
   - The 1D-projected Jacobi theta acceleration reproduces `run 1557` exactly for `f = 0..7` and extends `mult_3[(orb_3, m)]` and `Tr_{L3, f}(P_F)`, `Tr_{L3, f}(weak)` to `f = 0..15`.
   - `orb_3` splitting `mult_3[(3, m)] > mult_3[(0, m)]` and `mult_3[(4, m)] > mult_3[(1, m)]` persists for every shared `m >= 3` up to `m = 45`.
   - The parity defects `Tr_{L3, f}(weak) - Tr_{L3, f}(P_F)` (odd `f >= 3`) and `Tr_{L3, f}(weak) + 3 * Tr_{L3, f}(P_F)` (even `f >= 4`) remain strictly negative through `f = 15`.

## Results (verified in `python3 sims/run1562/script.py`, `11.111s`, `sims/run1562/results.json`)
1. **Prediction 1 HELD (`m = -1..79`, `q^0..q^{80}`):**
   - `40/40` even-`m` checks `mult2[(0, m)] == mult2[(2, m)]` passed.
   - `40/40` odd powers `q^1, q^3, ..., q^{79}` of `G(q) = F_{L2}(q) * phi(q)^8` are identically `0`.
   - `G(x = q^2) = [1, 0, 1, -1, 1, -1, 1, -2, 2, -2, 2, -3, 3, -3, 4, -5, 5, -5, 6, -7, 8, -8, 9, -11, 12, -12, 14, -16, 17, -18, 20, -23, 25, -26, 29, -33, 35, -37, 41, -46, 49]` (`x^0..x^{40}`). `G(-x)` is non-negative and weakly increasing throughout.
2. **Prediction 2 HELD and EXCEEDED (Exact closed form + All-orders proof):**
   - **Closed form of `G(x)` (`computed` through `x^{40}`, `by hand` all orders):**
     `G(x) = (1 - phi(x) / phi(x^2)) / x = (1 - prod_{k >= 1} (1 - x^{2k-1})) / x = (1 - 1 / prod_{m >= 1} (1 + x^m)) / x`.
     Equivalently `G(-x) = (prod_{k >= 1} (1 + x^{2k-1}) - 1) / x`, the shifted generating function of partitions into distinct odd parts (dropping empty partition), and `G(x) * psi(x) = (psi(x) - phi(x^2)) / x`.
   - **Closed form of `F_{L2}(q)` (`computed` through `q^{80}`, `by hand` all orders):**
     `F_{L2}(q) = (1 / (q^2 * phi(q)^8)) * (1 - phi(q^2) / phi(q^4)) = (1 / (q^2 * phi(q)^8)) * (1 - q^{1/8} / chi_{1/16}(q^2)) = (1 / (q^2 * phi(q)^8)) * (1 - (chi_0(q^4) - chi_{1/2}(q^4)))`.
   - **Surprise (`Lambda^2(V_1)` coset-independence):** In the level-1 basic rep `V_1`, `dim Lambda^2(V_1)_{(x, 2, f)} == mult_1(2f - h(x) + 2)` identically across all `x in E_8` (`computed` for `f <= 15`; proved `by hand` + `textbook` via `dim M_4(Gamma_0(2)) = 2` and Hecke `T_2(E_4) = 9 E_4`, Identities A, B, C verified through `q^{80}`).
   - **All-orders `L = 2` parity proof (`by hand` + `computed` `f = 0..39`):**
     `Theta_{P_F}(q) = phi(q)^{16} / phi(q^2)^8` and `Theta_{weak}(q) = (phi(q)^8 / phi(q^2)^8) * (2 * phi(-q)^8 - phi(q)^8)`, so `Theta_{weak}(q) + 3 * Theta_{P_F}(q) = 2 * phi(q)^8 * (phi(q)^8 + phi(-q)^8) / phi(q^2)^8`. Since `F_{L2}(q) = G(q^2) / phi(q)^8`, the product `F_{L2}(q) * (Theta_{weak}(q) + 3 * Theta_{P_F}(q))` is purely even in `q`, so every odd power `[q^{2f+1}]` vanishes identically: `Tr_{L2, f}(weak) == -3 * Tr_{L2, f}(P_F)` for all `f >= 0` (`shape, not a result`).
3. **Prediction 3 HELD (`L = 3`, `m <= 45`, `f = 0..15`):**
   - Exact match with `run 1557` for `f = 0..7`; extended cleanly through `m = 45` (`q^{46}`) and `f = 0..15`.
   - `orb_3` differences `d30(x=q^3) = (F_{L3, 3} - F_{L3, 0}) / q^4` (`[1, 13, 98, 506, 2200, 8375, 28828, 91752, 273955, 774673, 2091982, 5426913, 13588264, 32968752, 77761991]`) and `d41(x=q^3) = (F_{L3, 4} - F_{L3, 1}) / q^6` (`[2, 17, 99, 455, 1806, 6415, 20940, 63791, 183550, 503027, 1321824, 3347527, 8204851, 19529529]`) are strictly positive throughout.
   - Parity defects `Tr_{L3, f}(weak) - (-3 or +1) * Tr_{L3, f}(P_F)` remain strictly negative across `f = 3..15` (`-800` at `f=3` to `-3,169,947,456` at `f=15`).
   - Why `L = 1` and `L = 2` satisfy the `+1 / -3` law (`by hand`): `(Theta_{weak} - Theta_{P_F}) / phi(q)^8 = -2 * (phi(q)^8 - phi(-q)^8) / phi(q^2)^8` is purely odd in `q`, while `(Theta_{weak} + 3*Theta_{P_F}) / phi(q)^8` is purely even in `q`.

## Failed predictions and slips
- **Failed search assumption (initial basis search):** The initial linear-combination basis test in `Part 2` returned `None` / dense ratios because it included `x * f(x)` and `x^2 * f(x)` shifts rather than `(1 - f(x)) / x`. Inspecting `G(-x) * phi(x)` directly revealed the exact closed form `G(x) = (1 - phi(x)/phi(x^2)) / x`.
- **Coding slips caught and fixed during development:**
  1. Two `NameError` typos (`inv_phi_80` and `phi8_q`) during script assembly were fixed and re-run cleanly (`0` exit code).
  2. In an intermediate `L = 3` run with `f <= 15`, `F_{L3, 3}` and `F_{L3, 4}` lacked `m = 45` (`f = 16, h = 3`) and `m = 44` (`f = 16, h = 4`), causing negative tail artifacts in `d30[14]` and `d41[13]`. Fixed in the final `script.py` by running `targets3` up to `f <= 16` with `m <= 45`, giving complete, clean series through `q^{46}` (`m = 45`).

## Limits
- The `E_{10}` Weyl-Kac minimal-coset reduction `ch(g_2) = (1 - phi(q)/phi(q^2)) * ch(Lambda^2 V_1)` and `Gamma_0(2)` modular identities are proved by hand/textbook and verified computationally through `q^{80}` (`f = 39`); no Lean formalization has been written.
- For `L = 3`, `F_{L3, o}(q)` and the splitting series `d30`, `d41` are computed through `m = 45`, and the `L = 3` denominator decomposition `chi_3 = chi_1 chi_2 - ch(Lambda^3 V_1) + ch(V_3(Lambda_7))` is noted by hand, while a closed-form modular formula for `F_{L3, o}(q)` and `d30`, `d41` remains open.
- No experimental measurement is touched.
