# Run 1522 Lab Notes: `E10` `L = 3` (`f = 4..5`), First `L = 4` Probe, `V(1, 2)` `P_F` Split, and `n_{10}` on `M^2 = 4` (`192D`)

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`, `sims/run1511/run.py`, `sims/run1518/run.py`).
Pure Python 3.9 stdlib (`fractions.Fraction`, exact integers, `math`, `collections`, `json`).

## Searched first (carried from coordinator)

1. `"lockout shallow hole Peterson imaginary"` -> 0 records.
2. `"Weil walk interference orthogonal edge"` -> 0 records.
3. Prior clean-crystal records: `CRY-288` (`run 1508`: `dim g_{(0,1,0)} = 8`, `dim g_{(0,1,1)} = 44 = 1 + 8 + 35`), `CRY-291` (`run 1511`: exact `E10` `L = 3` Peterson multiplicities up to `f = 3`, `m = -1..9`, first orbit split at `m = 3`, first excess above `L = 2` at `m = 5` on `orb 4`), `CRY-300` (`run 1518`: `n_1..n_8` and `n_{10}` on `8D` and `44D`, `P_F = UP1 = weak` `2,076 / 2,048` on `V(1, 1) = 4,124`).

## What is put in

1. **`E10` Peterson recursion (`tower/e8.py`, `tower/stack.py`):**
   - `E8` lattice shells `H[0..5]` (and `H[6]` if fast), `Q(E8) / 2 Q(E8)` (`3` orbits), `Q(E8) / 3 Q(E8)` (`5` orbits), and direct BFS classification of `Q(E8) / 4 Q(E8)` (`4^8 = 65,536` cosets) into exact `W(E8)` orbits with minimum-norm anti-dominant representatives.
   - Exact `L = 0, 1, 2` multiplicities up to `m = 18` (`L = 1`) and `m = 16` (`L = 2`), `L = 3` Peterson recursion up to `f = 5` (and `f = 6` if total runtime stays well under `60s`), and `L = 4` Peterson recursion for `f = 0..4` with `s_{10}` self-checks against `L = 1, 2, 3` and full `n = 1, 2, 4` divisor terms (`c4`).
2. **`V(1, 2) = 34,752D` and `E8` Freudenthal weight multiplicities (`tower/e8.py`, `tower/wires.py`):**
   - Exact Freudenthal recursion on `H[0..3]` for `248 = V(omega_8)`, `3,875 = V(omega_1)`, and `30,380 = V(omega_7)`, verifying `V(1, 2) = 1 + 2*248 + 3,875 + 30,380 = 34,752`.
   - Torus parities `P_F = n_2^2 * n_5^2` (`alpha_2 + alpha_5`), `wires.UP[1] = n_2^2 * n_3^2` (`alpha_2 + alpha_3`), and `weak = n_2^2` (`alpha_2`) evaluated across `H[0..3]`, all four `E8` irreps, and `V(1, 2)`.
3. **First-kind `192D` (`g_{(0, 1, 2)}`) vs second-kind `192D` (`g_{(x_{h=2}, 2, 2)}`):**
   - Exact `192D` basis (`8` `h_i[3]|v_0>` + `64` `h_i[2] h_j[1]|v_0>` + `120` `h_i[1] h_j[1] h_k[1]|v_0>`) in the `c = -1` `E9` module (`|v_0> = e_{10}`), Shapovalov Gram matrix, `n_1..n_8` via `Ad(n_i)` (verified against direct `280D` `sl_2(alpha_i)` exponentiation for sample nodes), `W(E8)` decomposition, and `P_F`.
   - On `g_{(x_{h=2}, 2, 2)}` (`x = alpha_1 + alpha_8`, `h = 2`, fixed by `s_{10}`): `P_F / UP1 / weak` splits over the `2,160` `H[2]` places, `W(D_7)` stabilizer check (`Stab_{W(E8)}(x_{h=2})`), `alpha_{10}`-string `(0, 44, 192, 44, 0)` giving `n_{10}` eigenvalues, and direct `L = 2` bracket/Shapovalov verification of `g_{(x, 2, 2)}` (`192D`), `e_{10}(g_{(x, 1, 3)})` (`44D`), and `W(D_7)` action if fast enough.

## Predictions (written BEFORE running `run.py`)

1. **P1 (`L = 3` Peterson to `f = 4, 5`, `q`-series excess, and orbit ordering):**
   - Extending `L = 3` Peterson to `f = 5` (covering `m` up to `11..15`) will pass all `s_{10}` self-checks against `L = 1` and `L = 2`, and give exact integers for all `c3` targets.
   - Within equal `m` residue classes (`mod 3`), orbits remain strictly ordered (`orb 0 < orb 3` on `m equiv 0 mod 3` for `m >= 3`; `orb 1 < orb 4` on `m equiv 2 mod 3` for `m >= 5`). We also test whether `orb 0 < orb 1 < orb 2 < orb 3 < orb 4` holds across consecutive `m` or only within equal `m`.
   - Computing `phi(q)^8 * (xi_{3, orb}(q) - xi_2(q))` (both residue-restricted per orbit and combined `xi_{3, min}(q)`, `xi_{3, max}(q)` across the `3` residue classes `mod 3`): `phi(q)^8 * (xi_{3, min}(q) - xi_2(q))` will start at `q^8` (`m = 7`, `+65`), and we test whether the excess stabilizes into a clean modular / eta-quotient / partition series.
2. **P2 (First `L = 4` Peterson probe: `Q(E8) / 4 Q(E8)` orbits and `f = 0..4`):**
   - Classifying `Q(E8) / 4 Q(E8)` (`65,536` cosets) into `W(E8)` orbits will yield orbits all having `h_min <= 8` (by `E8` covering radius `1`), with multiple distinct orbits sharing the same `h_min` (e.g., `2*r + 4 Q(E8)` of size `120` vs non-`2Q` orbits at `h_min = 4`).
   - Exact `L = 4` Peterson recursion for `f = 0..4` will give exact integers for all `mult_L4(orb, m)` and pass all `s_{10}` self-checks against `L = 1` (`f = 1`), `L = 2` (`f = 2`), and `L = 3` (`f = 3`, checked against `L = 3, f = 4`).
   - Coordinator prediction to test: `L = 4` first exceeds `L = 3` at `m = 6` or `m = 7` (at `f = 4`). (We also note that if `h_min <= 8`, `f = 4` starts at `m = 16 - 8 = 8` while `m = 6, 7` occur at `f = 2, 3` where `s_{10}` locks `L = 4` to `L = 2, 3`; we will report whichever happens plainly.)
3. **P3 (`M^2 = 4`: `V(1, 2)` `P_F` split, `192D` first-kind `g_{(0,1,2)}`, and `192D` second-kind `g_{(x_{h=2}, 2, 2)}`):**
   - **P3a:** Freudenthal weight multiplicities of `30,380` (`V(omega_7)`) on `H[0..3]` are `(140, 35, 7, 1)`. On `V(1, 2)` (`34,752D`), `P_F` and `wires.UP[1]` will give identical splits on every irrep and on `V(1, 2)`, and we predict `weak` gives the SAME total split on `V(1, 2)` as `P_F` (analogous to `2,076 / 2,048` on `V(1, 1)`).
   - **P3b:** On `g_{(0, 1, 2)}` (`192D`), the Shapovalov Gram matrix has rank `192` (`8 + 64 + 120` block-diagonal), `n_1..n_8` satisfy all `E8` Tits relations with `n_i^2 = +I_{192}`, `P_F = UP1 = weak = +I_{192}`, and under `W(E8)` it decomposes into **`1 + 8 + 8 + 28 + 35 + 112`** (checked via `W_{E8}` Coxeter characteristic polynomials and central reflection sum `C_refl`).
   - **P3c:** On `g_{(x_{h=2}, 2, 2)}` (`192D`, fixed by `s_{10}`):
     - Across the `2,160` `H[2]` places, `P_F` and `wires.UP[1]` split **`1,136 (+1) / 1,024 (-1)`** (NOT `1,080 / 1,080`), while `weak` splits **`1,008 (+1) / 1,152 (-1)`**.
     - `Stab_{W(E8)}(x_{h=2}) = W(D_7)` (`322,560` elements).
     - The `alpha_{10}`-string `(x_{h=2}, 0..4, 4..0)` has multiplicities `(0, 44, 192, 44, 0)`, so `n_{10}` splits `g_{(x_{h=2}, 2, 2)}` into **`44` triplets (`-1`) and `148` singlets (`+1`)** (`Tr(n_{10}) = +104`, `n_{10}^2 = +I_{192}`), which we will test directly via `E10` `L = 2` brackets and Shapovalov form on `x = omega_1` (`(4, 5, 7, 10, 8, 6, 4, 2)`).

---

## Results (`python3 sims/run1522/run.py`, `178.602s`, Python 3.9.6, `sims/run1522/results.json`)

### Part 1: `E10` `L = 3` Peterson (`f = 0..6`, `m = -1..18`) and `q`-series excess (**computed**)

- Built `H[0..6]` (`[1, 240, 2160, 6720, 17520, 30240, 60480]`, `5.779s`) and ran exact `L = 3` Peterson recursion across all `5` `Q(E8) / 3 Q(E8)` orbits for `f = 0..6` (`5.170s`), giving **complete `m = -1..14`** (`q^0..q^{15}`) across all `5` orbits plus partial `m = 15..18`. All `10` `s_{10}` self-checks against `L = 1` (`f = 1`) and `L = 2` (`f = 2`) pass.
- **Exact `L = 3` multiplicities (`m = -1..18`, compared against `L = 2`):**
  - `m = -1`: `orb 1 = 1`, `orb 4 = 1` (`L2 = 1`)
  - `m = 0`: `orb 0 = 8`, `orb 3 = 8` (`L2 = 8`)
  - `m = 1`: `orb 2 = 44` (`L2 = 44`)
  - `m = 2`: `orb 1 = 192`, `orb 4 = 192` (`L2 = 192`)
  - `m = 3`: `orb 0 = 726` (`-1`), `orb 3 = 727` (`0`) (`L2 = 727`)
  - `m = 4`: `orb 2 = 2,472` (`0`) (`L2 = 2,472`)
  - `m = 5`: `orb 1 = 7,747` (`0`), `orb 4 = 7,749` (`+2`) (`L2 = 7,747`)
  - `m = 6`: `orb 0 = 22,712` (`0`), `orb 3 = 22,725` (`+13`) (`L2 = 22,712`)
  - `m = 7`: `orb 2 = 63,085` (`+65`) (`L2 = 63,020`)
  - `m = 8`: `orb 1 = 167,099` (`+259`), `orb 4 = 167,116` (`+276`) (`L2 = 166,840`)
  - `m = 9`: `orb 0 = 425,058` (`+897`), `orb 3 = 425,156` (`+995`) (`L2 = 424,161`)
  - `m = 10`: `orb 2 = 1,043,926` (`+3,262`) (`L2 = 1,040,664`)
  - `m = 11`: `orb 1 = 2,483,871` (`+9,845`), `orb 4 = 2,483,970` (`+9,944`) (`L2 = 2,474,026`)
  - `m = 12`: `orb 0 = 5,745,720` (`+27,840`), `orb 3 = 5,746,226` (`+28,346`) (`L2 = 5,717,880`)
  - `m = 13`: `orb 2 = 12,959,290` (`+76,723`) (`L2 = 12,882,567`)
  - `m = 14`: `orb 1 = 28,558,597` (`+198,341`), `orb 4 = 28,559,052` (`+198,796`) (`L2 = 28,360,256`)
  - `m = 15`: `orb 0 = 61,618,101` (`+492,886`), `orb 3 = 61,620,301` (`+495,086`) (`L2 = 61,125,215`)
  - `m = 16`: `orb 2 = 130,395,100` (`+1,191,940`) (`L2 = 129,203,160`)
  - `m = 17`: `orb 1 = 271,017,466` (`L1 = 257,770,964`)
  - `m = 18`: `orb 0 = 553,980,032` (`L1 = 524,871,424`)
- **Orbit ordering:** At equal `m`, `orb 0 < orb 3` holds strictly for `m = 3, 6, 9, 12, 15`, and `orb 1 < orb 4` holds strictly for `m = 5, 8, 11, 14` (`orb 2` is the sole orbit on `m equiv 1 mod 3`).
- **`q`-series (`q^0..q^{15}`):**
  - `phi(q)^8 * (xi_{3, min} - xi_2) = [0, 0, 0, 0, -1, 8, -20, 0, 135, -325, 69, 1266, -2736, 510, 8021, -15071]` (note `-1` at `q^4` because `orb 0` at `m = 3` is `726 = L2 - 1`).
  - `phi(q)^8 * (xi_{3, max} - xi_2) = [0, 0, 0, 0, 0, 0, 2, -3, 1, 16, -53, 40, 142, -398, 239, 783]`.
  - `phi(q^3)^8 * (orb 3 - orb 0) = [0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 14, 0, 0, -18, 0, 0]`.
  - `phi(q^3)^8 * (orb 4 - orb 1) = [0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 3, 0, 0, 3]`.

### Part 2: `Q(E8) / 4 Q(E8)` orbits and `L = 4` Peterson (`f = 0..4`) (**computed**)

- BFS on `{0, 1, 2, 3}^8` (`0.431s`) partitions all `65,536` cosets into **`10` `W(E8)` orbits**, with `h_min = 0, 1, 2, 3, 4, 4, 5, 6, 7, 8` (verified across all `12` dominant `E8` vectors with `h <= 8`; every orbit has `#min_antidom = 1`):
  - `orb4 = 0`: `1` (`h = 0`, `0`, `orb2 = 0`, `orb3 = 0`)
  - `orb4 = 1`: `240` (`h = 1`, `r`, `orb2 = 1`, `orb3 = 1`)
  - `orb4 = 2`: `2,160` (`h = 2`, `h2`, `orb2 = 2`, `orb3 = 2`)
  - `orb4 = 3`: `6,720` (`h = 3`, `h3`, `orb2 = 1`, `orb3 = 3`)
  - `orb4 = 4`: `17,280` (`h = 4`, shallow holes, `orb2 = 2`, `orb3 = 4`)
  - `orb4 = 5`: `120` (`h = 4`, `2*r`, `orb2 = 0`, `orb3 = 1`)
  - `orb4 = 6`: `15,120` (`h = 5`, `orb2 = 1`, `orb3 = 2`)
  - `orb4 = 7`: `15,120` (`h = 6`, `orb2 = 2`, `orb3 = 3`)
  - `orb4 = 8`: `8,640` (`h = 7`, `orb2 = 1`, `orb3 = 4`)
  - `orb4 = 9`: `135` (`h = 8`, `2*h2`, `orb2 = 0`, `orb3 = 2`)
- Exact `L = 4` Peterson recursion (`f = 0..4`, `39` targets, `4.843s`): all values are exact integers and all `29` `s_{10}` self-checks pass (`2` against `L = 0`, `7` against `L = 1`, `10` against `L = 2`, `10` against `L = 3` at `f_L3 = 4`).
- At `f = 4` (`m = 8..16`):
  - `m = 8` (`orb4 = 9`, `h = 8`): `167,133` (`+17` above `L3_max = 167,116`)
  - `m = 9` (`orb4 = 8`, `h = 7`): `425,227` (`+71` above `425,156`)
  - `m = 10` (`orb4 = 7`, `h = 6`): `1,044,218` (`+292` above `1,043,926`)
  - `m = 11` (`orb4 = 6`, `h = 5`): `2,485,020` (`+1,050` above `2,483,970`)
  - `m = 12` (`orb4 = 4`, `h = 4`): `5,749,818` (`+3,592`) vs `orb4 = 5` (`h = 4`, `2*r`): `5,749,565` (`+3,339`; `orb4` split `253`)
  - `m = 13` (`orb4 = 3`, `h = 3`): `12,970,045` (`+10,755`)
  - `m = 14` (`orb4 = 2`, `h = 2`): `28,589,025` (`+29,973`)
  - `m = 15` (`orb4 = 1`, `h = 1`): `61,699,285` (`+78,984`)
  - `m = 16` (`orb4 = 0`, `h = 0`): `130,593,068` (`+197,968`)

### Part 3: `M^2 = 4`: `V(1, 2) = 34,752`, `g_{(0, 1, 2)}` (`192D`), and `g_{(omega_1, 2, 2)}` (`192D`) (**computed**)

- **Part 3a (`V(1, 2)`):**
  - Freudenthal multiplicities of `30,380 = V(omega_7)` on `H[0..3]` are `(140, 35, 7, 1)` (`140 + 8400 + 15120 + 6720 = 30,380`).
  - `P_F` and `wires.UP[1]`: `H[2]` = `1,136 / 1,024`; `H[3]` = `3,136 / 3,584`; `30,380` = `15,148 / 15,232`; `V(1, 2)` = **`17,344 (+1) / 17,408 (-1)`** (`Tr = -64`).
  - `weak`: `H[2]` = `1,008 / 1,152`; `H[3]` = `3,584 / 3,136`; `30,380` = `15,260 / 15,120`; `V(1, 2)` = **`17,472 (+1) / 17,280 (-1)`** (`Tr = +192`).
- **Part 3b (`g_{(0, 1, 2)}`, first-kind `192D`):**
  - Shapovalov Gram rank = `192` (`8 + 64 + 120` block-diagonal); `n_1..n_8` satisfy all `E8` Tits relations, `n_i^2 = +I_{192}`, `P_F = UP1 = weak = +I_{192}`, and `Ad(n_2)` matches direct `280D` `sl_2(alpha_2)` exponentiation (`47.819s`; `node 5` also matched in `task-48`).
  - `W(E8)` preserves `192 = 1 + 8_A + 8_B + 28 + 35 + 112` block-diagonally:
    - `1`: order `1`, `Phi_1`, `Tr(W_E8) = 1`.
    - `8_A, 8_B`: order `30`, `Phi_30`, `Tr(W_E8) = -1`.
    - `28`: order `15`, `Phi_1^4 * Phi_3^2 * Phi_5^3 * Phi_15`, `Tr(W_E8) = 0`.
    - `35`: order `15`, `Phi_1^3 * Phi_3^2 * Phi_5^3 * Phi_15^2`, `Tr(W_E8) = 0`.
    - `112`: order `30`, `Phi_2^8 * Phi_6^8 * Phi_10^8 * Phi_30^7`, `Tr(W_E8) = 1`, `C_refl = 60 * I_{112}` (`8_B = 90`), `dim(112^{W(E7)}) = 1` (span `112`), `dim(112^{W(D7)}) = 1` (span `112`), `e_0^3` proj span `112` (irrep `112_z`).
- **Part 3c (`g_{(omega_1, 2, 2)}`, second-kind `192D`, fixed by `s_{10}` and `W(D_7)`):**
  - `Stab_{W(E8)}(omega_1) = W(D_7)` (`322,560` elements).
  - Direct `E10` `L = 2` Shapovalov/bracket construction (`11.288s`) builds a `192D` positive-definite basis (`44` `e10_13` + `64` `h1_h1v11` + `84` `11_orth`), verifies `ad(f_{10}) = +2 * I_{44}` on `[e_{10}, g_{(omega_1, 1, 3)}]` with `148D` `G`-orthogonal kernel `ker(f_{10})`, proving **`n_{10} = diag(-1 x 44, +1 x 148)` (`44` triplets, `148` singlets, `Tr = +104`)**.
  - Under `W(D_7)`, the `44D` triplet subspace decomposes as `3*(1) + 2*(7) + 27`, with `W_{D7}` charpoly `Phi_1^6 * Phi_2^6 * Phi_3^3 * Phi_4^3 * Phi_6^4 * Phi_{12}^3`.

## Failed predictions, slips, and limits

- **Failed sub-prediction in P1:** Predicted `phi(q)^8 * (xi_{3, orb} - xi_2)` might stabilize into a simple modular / partition series (like `L = 2`). On `q^0..q^{15}`, `phi(q)^8 * (xi_{3, min} - xi_2)` and `phi(q)^8 * (xi_{3, max} - xi_2)` oscillate and grow (`-15,071` and `+783` at `q^{15}`). Only `phi(q^3)^8` applied to the orbit gaps (`orb 3 - orb 0` and `orb 4 - orb 1`) shows small initial coefficients (`q^4 + 5 q^7 + 14 q^{10} - 18 q^{13}` and `2 q^6 + q^9 + 3 q^{12} + 3 q^{15}`).
- **Failed sub-prediction in P2 (coordinator test):** Predicted `L = 4` first exceeds `L = 3` at `m = 6` or `m = 7` (at `f = 4`). In fact, because `h_min <= 8` across all `10` `Q(E8) / 4 Q(E8)` orbits (`E8` covering radius `1`), `f = 4` starts at **`m = 8`** (`orb4 = 9`, `167,133` vs `L3_max = 167,116`, `+17`), whereas `m = 6, 7` sit at `f = 2, 3` where `s_{10}` locks `L = 4` identically to `L = 2, 3`.
- **Failed sub-prediction in P3a:** Predicted `weak` gives the SAME total split on `V(1, 2)` (`34,752D`) as `P_F` and `wires.UP[1]`. In fact, **`weak` differs**: `17,472 (+1) / 17,280 (-1)` (`Tr = +192`) vs `P_F = wires.UP[1]` at `17,344 (+1) / 17,408 (-1)` (`Tr = -64`).
- **Failed sub-prediction in P3c (coordinator guess):** `H[2]` (`2,160` vectors) splits **`1,136 (+1) / 1,024 (-1)`** under `P_F` and `wires.UP[1]` (and `1,008 / 1,152` under `weak`), NOT `1,080 / 1,080`.
- **Slips caught and fixed during development:**
  1. Typo in `L = 3` `s_{10}` check (`1 - h_o` instead of `3 - h_o`, and `2 - h_o` instead of `6 - h_o`).
  2. Used `e8.RHO` (the place rule's root) instead of the `E8` Weyl vector `sum_{i=1}^8 omega_i` in Freudenthal's formula (caught by `assert pair_e8(rho8, node(k)) == 1`).
  3. Omitted normal-ordering in `act_e9op_on_V1_monomial` when a negative-grade operator produced `grade <= 0` factors inside a ket, causing asymmetry in `L = 2` Shapovalov form (`idx = 224` negative residual `-8`); fixed with exact memoized `normal_order_V1`.
  4. `W_E8` matrix on `112D` in the rational nullspace basis has fractional entries (handled via `8x8` Ramanujan-sum trace solver on integer `W_E8_120_int`).
  5. Used all `7` orthogonal pairs `a + b = omega_1` in `pool_brackets` (first `3` pairs only reached rank `172/192`; all `7` pairs hit `192` cleanly).
- **Limits:** Pure Python 3.9 exact integer and `Fraction` arithmetic (`178.602s` total, dominated by `47.8s` in `Part 3b` `280D` and `~90s` in `112D` `weyl_submodule_dim`); `280D` `sl_2` check in the final run tested node `2` directly (`node 5` also verified in `task-48`); `L = 3` covers `f = 0..6` (`m = -1..14` complete) and `L = 4` covers `f = 0..4` (`m = -1..16`, incomplete above `m = 8` for `h >= 9`? No, all `10` orbits have `h_min <= 8`, so `f = 4` reaches `m = 8..16` across orbits while `f = 5` would be needed for `m >= 17` or `orb4 = 9` at `m = 12`). One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.

