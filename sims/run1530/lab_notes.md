# Run 1530 Lab Notes: `W(D_7)` Decomposition of `148D` (`M^2 = 4`), `n_{10}` on `M^2 = 6` (`727D`), and `V(1, 3) = 213,126` Parity Splits

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`, `sims/run1522/run.py`).
Pure Python 3.9 stdlib (`fractions.Fraction`, exact integers, `math`, `collections`, `json`).

## Searched first (carried from coordinator)

1. `"Lyapunov spherical design 727 halfday reflection"` -> 0 records.
2. `"ergodicity BKL fourth moment singlet 148"` -> 0 records.
3. Prior clean-crystal records: `CRY-307` (`run 1522`: `g_{(omega_1, 2, 2)}` `192D` splits under `n_{10}` into `44` triplets (`-1`) and `148` singlets (`+1`), `44D` triplet `W(D_7)` check; `V(1, 2) = 34,752` Freudenthal and `P_F / UP1 / weak`).

## What is put in

1. **`W(D_7)` action on `g_{(omega_1, 2, 2)}` (`192D`) and `148D` singlet subspace (`ker(f_{10})`):**
   - Reconstruct `g_{(omega_1, 2, 2)}` (`192D`) via exact `E10` `L = 2` brackets and Shapovalov form (`omega_1 = (4, 5, 7, 10, 8, 6, 4, 2)`), `ad(f_{10}) : 192D -> 44D`, and `ker(f_{10})` (`148D`, `G`-orthogonal to the `44D` triplet subspace).
   - Construct exact `Ad(n_i)` (`i = 1..7`, Bourbaki nodes `s_2..s_8` generating `W(D_7)` of order `322,560`) on `E9` modes (`h_k[g]` and `e_r[g]` via `exp(ad e_i) exp(-ad f_i) exp(ad e_i)`), lift to `192D` (`N_192[1..7]`), verify Tits relations, `G`-unitarity, and commutation with `n_{10}`, and restrict to `148D` (`N_148[1..7]`).
   - Build the full `55 x 55` character table of `W(D_7)` (Murnaghan-Nakayama + signed-cycle Frobenius formula, verified by exact row/column orthogonality), evaluate `chi_{148}` on all `55` conjugacy classes via signed-permutation wire words, compute exact irrep multiplicities, and verify against `dim(148^{W(D_7)})`, `C_refl^{D7}` (`42` positive roots), and `charpoly(W_{D7})`.
2. **`M^2 = 6` (`m = 3`) on `M6_2 = (r, 2, 2)` (`727D`, `r = THETA`):**
   - Exact Peterson recursion (`L = 0..4`) to confirm the `alpha_{10}`-string `(1, 192, 727, 192, 1)` on `(r, 0..4, 4..0)`.
   - Construct `g_{(THETA, 1, 3)}` (`192D`, `L = 1, f = 3, v[8] = 4`) in `V(1, 3)`, locate `e_{THETA}[4]|v_0>` (`1D`), check `L = 2` Shapovalov norm of `[e_{10}, [e_{10}, e_{THETA}[4]]]` and exact matrix `ad(f_{10}) ad(e_{10})` on `g_{(THETA, 1, 3)}` (`192D`), and decompose `192D` and the `191D` triplet subspace under `W(E_7) = <s_1..s_7>` (`order 2,903,040`).
3. **`V(1, 3) = 213,126` (`m = 3, L = 1, f = 3`, `726D` zero-weight space) parity splits:**
   - Partition `H[4]` (`17,520`) into its two `W(E8)` orbits (`240` `2*r` vs `17,280` shallow holes), verify Weyl dimensions (`248, 3875, 30380, 27000, 147250`), run exact Freudenthal recursion on the `6` orbits `(H0, H1, H2, H3, H4_2r, H4_sh)`, verify `V(1, 3) = 2*1 + 3*248 + 2*3875 + 30380 + 27000 + 147250 = 213,126`, and evaluate `P_F`, `wires.UP[1]`, and `weak` splits.

## Predictions (written BEFORE running `run.py`)

1. **P1 (`W(D_7)` decomposition of `148D` singlets in `g_{(omega_1, 2, 2)}`):**
   - `148D` decomposes cleanly into small irreps of `W(D_7)` (from the exact `W(D_7)` irrep degrees `1, 6, 7, 14, 15, 20, 21, 35, ...`) with `dim(148^{W(D_7)}) >= 1`, exact dimension sum `= 148`, and exact `charpoly(W_{D7})` product matching.
   - Also check `44D` triplets against the `55 x 55` `W(D_7)` character table: since `27` of `O(7)`/`W(E_7)` splits under `W(D_7)` as `6 + 21` (`27` is not a `W(D_7)` irrep degree), `44D` decomposes as `3*(1) + 2*(7) + 6 + 21`.
2. **P2 (`M^2 = 6`, `g_{(THETA, 2, 2)}` `727D`, `n_{10}`, and `W(E_7)`):**
   - The `alpha_{10}`-string on `(r, 2, 2)` is `(1, 192, 727, 192, 1)`.
   - `[e_{10}, [e_{10}, e_{THETA}[4]]]` survives in `g_{(THETA, 2, 2)}` with exact `L = 2` Shapovalov norm `24` and `ad(f_{10}) ad(e_{10})` eigenvalue `6`, while `ad(f_{10}) ad(e_{10})` on `g_{(THETA, 1, 3)}` (`192D`) has eigenvalues `6^1` and `2^{191}` (full rank `192`).
   - Thus `g_{(THETA, 2, 2)}` (`727D`) splits as `1` spin-2 quintuplet (`j = 2, n_{10} = +1`), `191` spin-1 triplets (`j = 1, n_{10} = -1`), and `535` spin-0 singlets (`j = 0, n_{10} = +1`), giving `n_{10} = diag(+1 x 536, -1 x 191)`, `Tr(n_{10}) = +345`.
   - Under `W(E_7)`, the `1D` spin-2 line is trivial (`1`), and the `191D` triplet subspace decomposes as `4*(1) + 5*(7) + 2*(21) + 2*(27) + 56`.
3. **P3 (`V(1, 3) = 213,126` Freudenthal and parity splits):**
   - `V(1, 3) = 2*1 + 3*248 + 2*3875 + 30380 + 27000 + 147250 = 213,126`, where `27,000 = V(2*omega_8)` (`2*r` orbit of `H[4]`, `240` vectors) and `147,250 = V(omega_2)` (shallow-hole orbit of `H[4]`, `17,280` vectors).
   - `P_F` and `wires.UP[1]` match on every orbit, every irrep, and `V(1, 3)` total (`|Tr(P_F)| <= 1,000`), while `weak` differs from `P_F`.

---

## Results (`python3 sims/run1530/run.py`, `175.01s`, Python 3.9.6, `sims/run1530/results.json`)

### Part 1: `W(D_7)` decomposition of `148D` singlets (`ker(f_{10})`) and `44D` triplets in `g_{(omega_1, 2, 2)}` (**computed**)

- Reconstructed `g_{(omega_1, 2, 2)}` (`192D`, `44` `e10_13` + `64` `h1_h1v11` + `84` `11_orth`, positive-definite Shapovalov Gram verified via `LDL^T` over `Q`, `12.405s`).
- Verified directly `n_i(v_{11}) = +v_{11}` for all `i = 1..7` (`s_2..s_8`), projected the `174` unique canonical `11_orth` brackets onto the `192D` basis, verified `N_192[1..7]^2 = I_{192}`, `G`-symmetry (`G * N_192[i]` symmetric), `ad(f_{10}) (N_192[i] K_{148}) = 0`, and all `D_7` Tits relations on `N_148[1..7]` (`29.936s`).
- Built the full `55 x 55` character table of `W(D_7)` (`322,560` elements, `55` irreps `{lam, mu}` with `|lam| + |mu| = 7`, `55` conjugacy classes `(alpha, beta)` with `len(beta)` even), verified all `55 x 55` orthogonality relations, and evaluated `chi_{148}` and `chi_{44}` on all `55` classes (`37.714s`):
  - **`44D` triplet `W(D_7)` decomposition:** `3*(1) + 1*(6) + 2*(7) + 1*(21) = 44`, i.e., `3*{(), (7)} + {(), (6, 1)} + 2*{(1), (6)} + {(2), (5)}`. (Refines `run1522`: the `27` of `O(7)`/`W(E_7)` splits into `6 + 21` under `W(D_7)`.)
  - **`148D` singlet `W(D_7)` decomposition:**
    - `2` x `1` (`{(), (7)}`, `C_refl = 42`, `W_{D7}` charpoly `Phi_1`)
    - `1` x `6` (`{(), (6, 1)}`, `C_refl = 28`, `W_{D7}` charpoly `Phi_1 * Phi_2 * Phi_3 * Phi_6`)
    - `4` x `7` (`{(1), (6)}`, `C_refl = 30`, `W_{D7}` charpoly `Phi_2 * Phi_4 * Phi_{12}`)
    - `1` x `21` (`{(2), (5)}`, `C_refl = 18`, `W_{D7}` charpoly `Phi_1^2 * Phi_2^3 * Phi_3^2 * Phi_4 * Phi_6^3 * Phi_{12}`)
    - `1` x `21'` (`{(1, 1), (5)}`, `C_refl = 22`, `W_{D7}` charpoly `Phi_1^3 * Phi_2^2 * Phi_3^3 * Phi_4 * Phi_6^2 * Phi_{12}`)
    - `1` x `35` (`{(1), (5, 1)}`, `C_refl = 18`, `W_{D7}` charpoly `Phi_1 * Phi_3 * Phi_4^5 * Phi_6 * Phi_{12}^5`)
    - `1` x `35'` (`{(3), (4)}`, `C_refl = 18`, `W_{D7}` charpoly `Phi_1^3 * Phi_2^2 * Phi_3^3 * Phi_4^4 * Phi_6^2 * Phi_{12}^3`)
  - Cross-checks on `148D`: `dim(148^{W(D_7)}) = 2`; `C_refl^{D7}` (`42` positive roots) eigenspaces `{18: 91, 22: 21, 28: 6, 30: 28, 42: 2}` (`Tr = 3,192`); `W_{D7}` Coxeter charpoly `Phi_1^12 * Phi_2^12 * Phi_3^10 * Phi_4^15 * Phi_6^9 * Phi_{12}^{14}` (`Tr(W_{D7}) = -1`), matching the irrep product identically.

### Part 2: `M^2 = 6` (`m = 3`) on `M6_2 = (THETA, 2, 2)` (`727D`) and `W(E_7)` (**computed**)

- Exact `L = 0..2` Peterson recursion confirms the `alpha_{10}`-string `(1, 192, 727, 192, 1)` on `(r, 0..4, 4..0)`.
- `Stab_{W(E8)}(THETA) = W(E_7)` (`s_1..s_7`, order `2,903,040`).
- In `g_{(THETA, 1, 3)}` (`192D`, `L = 1, f = 3, v[8] = 4`, Gram rank `192`), `e_{THETA}[4]|v_0>` has `V(1, 3)` norm `4` and is fixed by `W(E_7)`.
- Direct `L = 2` Shapovalov check: `[e_{10}, [e_{10}, e_{THETA}[4]]]` (`= -[|v_0>, e_{THETA}[4]|v_0>]`) has exact `L = 2` norm `24` and `ad(f_{10}) = 6 * e_{THETA}[4]|v_0>` (`j = 2` quintuplet).
- Exact `192 x 192` matrix `ad(f_{10}) ad(e_{10})` on `g_{(THETA, 1, 3)}` has eigenvalues `6^1` and `2^{191}` (Gram `G * M` rank `192`). Hence on `g_{(THETA, 2, 2)}` (`727D`): `1` spin-2 quintuplet (`j = 2, n_{10} = +1`), `191` spin-1 triplets (`j = 1, n_{10} = -1`), and `535` spin-0 singlets (`j = 0, n_{10} = +1`, `ker(f_{10})`), giving **`n_{10} = diag(+1 x 536, -1 x 191)` (`Tr = +345`)**.
- Exact `W(E_7)` decomposition via `C_refl^{E7}` (`63` roots) and `weyl_submodule_dim` irreducibility checks:
  - `8_A -> 1 + 7`; `1 -> 1`; `28 -> 7 + 21_a` (`C_refl = 27`, `W_{E7}` charpoly `Phi_1^3 * Phi_3^3 * Phi_9^2`); `35 -> 1 + 7 + 27` (`C_refl = 35`, `Phi_1^3 * Phi_3^3 * Phi_9^3`); `8_B -> 1 + 7`; `112 -> 1 + 7 + 21_b + 27 + 56` (`21_b`: `C_refl = 33`, `Phi_2^3 * Phi_6^3 * Phi_{18}^2`; `56`: `C_refl = 27`, `Phi_2^6 * Phi_6^7 * Phi_{18}^6`).
  - Total `g_{(THETA, 1, 3)}` (`192D`): `5*(1) + 5*(7) + 21_a + 21_b + 2*(27) + 56`.
  - Subtracting the `W(E_7)`-invariant `1D` spin-2 line gives the **`191D` triplet subspace**: **`4*(1) + 5*(7) + 21_a + 21_b + 2*(27) + 56`**.

### Part 3: `V(1, 3) = 213,126` Freudenthal and `P_F / UP1 / weak` splits (**computed**)

- `E_4(q) / phi(q)^8 = 1 + 248 q + 4,124 q^2 + 34,752 q^3 + 213,126 q^4 + ...`.
- `H[4]` (`17,520`) splits into `H4_2r` (`240`, `2*omega_8` gives `27,000`) and `H4_sh` (`17,280`, `omega_2` gives `147,250`).
- Exact Freudenthal multiplicities on `(H0, H1, H2, H3, H4_2r, H4_sh)`:
  - `248`: `(8, 1, 0, 0, 0, 0)`
  - `3,875`: `(35, 7, 1, 0, 0, 0)`
  - `30,380`: `(140, 35, 7, 1, 0, 0)`
  - `27,000`: `(120, 29, 6, 1, 1, 0)`
  - `147,250`: `(370, 111, 29, 6, 0, 1)`
  - Sum on `V(1, 3) = 2*1 + 3*248 + 2*3875 + 30380 + 27000 + 147250 = 213,126`: `(726, 192, 44, 8, 1, 1)`.
- Parity splits (`+1 / -1`):
  - `P_F` and `wires.UP[1]` (identical): `H4_2r = 240 / 0`, `H4_sh = 9,088 / 8,192`, `27,000 = 13,560 / 13,440` (`Tr = +120`), `147,250 = 73,650 / 73,600` (`Tr = +50`), **`V(1, 3) = 106,630 / 106,496` (`Tr = +134`)**.
  - `weak`: `H4_2r = 240 / 0`, `H4_sh = 8,064 / 9,216`, `27,000 = 13,704 / 13,296` (`Tr = +408`), `147,250 = 73,378 / 73,872` (`Tr = -494`), **`V(1, 3) = 106,630 / 106,496` (`Tr = +134`)** (all orbit/irrep differences cancel across `V(1, 3)`!).

## Failed predictions, slips, and limits

- **Failed predictions:**
  1. **P3 (`weak` vs `P_F` on `V(1, 3)`):** Predicted `weak` would differ from `P_F` on `V(1, 3)` total as it did on `V(1, 2)`. Instead, although `weak` differs from `P_F` on `H[1..3], H4_sh` and every nontrivial irrep, the differences cancel identically (`6,144 - 11,264 + 7,168 - 2,048 = 0`) to give the exact same total **`106,630 (+1) / 106,496 (-1)` (`Tr = +134`)**.
  2. **P2 (`21D` multiplicity in `W(E_7)`):** Predicted `2*(21)` as one repeated irrep, whereas `28_{E8}` contributes `21_a` (`C_refl = 27`, `\Lambda^2(7)`) and `112_{E8}` contributes `21_b` (`C_refl = 33`), two non-isomorphic `21D` irreps of `W(E_7)`.
- **Slips caught and fixed before final run:**
  1. Fixed sign in `Ad(n_i)` root action (`-f_i = +e_{-alpha_i}` has `x_sign = +1`, not `-1`), caught immediately by `assert len(d) == 1`.
  2. Fixed `W(E_7)` `C_refl` scan in `28_{E8}` where both `21_a = \Lambda^2(7)` and `56` share `C_refl^{E7} = 27`.
  3. Replaced `Fraction` `mat_vec` with cleared-LCM integer dot product for the `174` `11_orth` projections and used mod-`p` Gram-Schmidt (plus exact `LDL^T` over `Q`) for basis selection.
- **Limits:** Pure Python 3.9.6 exact arithmetic (`175.01s`, longer than our `50s` target because of `55`-class `148x148` traces, `42`-reflection `C_refl^{D7}`, and `W(E_7)` `weyl_submodule_dim` irreducibility checks). One round, not yet read by a hostile reader; no Lean proof; no experimental measurement is touched.

