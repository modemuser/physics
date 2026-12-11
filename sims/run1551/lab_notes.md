# Run 1551 Lab Notes: `E_{10}` Census to `M^2 = 160` (`E_{22}` Entry), `E_{11}` Rank-10 Siegel-Vinberg Saturation for `m = 1..12`, and `E_{12}` Rank-11 Orthogonal Lattice & `K_{12}^+` Weights (`m = 1..8`)

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, plus exact helpers from `sims/run1525/run.py`, `sims/run1528/run.py`, `sims/run1537/run.py`, `sims/run1540/run.py`, `sims/run1544/run.py`). Pure Python 3.9 stdlib (`int`, `fractions.Fraction`, `math`, `collections`, `json`). No `.venv`, no `numpy`, no `sympy`, no old-map files.

## Searched first

Carried from coordinator pre-run searches:
1. Pre-run searches completed by coordinator: `0` matching records.
2. Prior clean-crystal records built on directly: `CRY-320` (`sims/run1537`), `CRY-325` (`sims/run1540`), and `CRY-333` (`sims/run1544`).

## What is put in

1. **Diagrams, coweights, and web coordinates (`tower/e8.py`, `tower/stack.py`):**
   - `E_8` in Bourbaki order (`EDGES = [(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)]`); node `9` (the closing node, the ninth mirror where the flat stack `E_9` meets `E_8`) hangs on `8`; node `10` hangs on `9`; extensions `E_N` (`N >= 11`) append nodes `11..N` in a chain.
   - `C_{10} = stack.C10` (`det = -1`), fundamental coweights `w_1..w_{10}` = columns of `W_{10} = -C_{10}^{-1}`, fundamental chamber `K_{10} = {sum a_i w_i : a_i >= 0}`.
   - Web coordinates `(x, L, f)` with `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`, `M^2 = -pair_10(v, v) = 2*L*f - pair_8(x, x) = 2*m`, `h_x = pair_8(x, x) / 2 = L*f - m`.
   - Partition cutoff for `E_{10+s}`: lifting `v_{10}` along `d = (d_1 >= ... >= d_s >= 1)` with tail `k_j = sum_{r >= j} d_r` gives `c_N = (v_{10} - k_1 DELTA_{10}, k_1, ..., k_s)` of norm `M^2 + 2 - q_A(k)`. Thus `E_{22}` (`s = 12`) requires `q_A >= 12^2 + 12 = 156` (`M^2 >= 154`). For `M^2 <= 160`, `q_A <= 162 < 13^2 + 13 = 182`, so `E_{22}` is the highest possible entering rung.
2. **`E_{11}` (`det = -2`) and `E_{12}` (`det = -3`) lattices:**
   - `C_{11} = cartan_N(11)` (`det = -2`), `L_{E_{11}} = II_{9,1} (+) Z r_{11}` with `r_{11} = e_{11} - DELTA_{10}` (`r_{11}^2 = 2`).
   - `C_{12} = cartan_N(12)` (`det = -3`), `L_{E_{12}} = II_{9,1} (+) span(r_{11}, r_{12})` where `r_{11}, r_{12}` span the rank-2 positive-definite orthogonal complement of `E_{10}` inside `L_{E_{12}}`.
3. **Textbook inputs:**
   - Weyl group orders of finite ADE diagrams, Nikulin discriminant-form gluing theory, Conway-Sloane `p`-adic Jordan invariants and Smith-Minkowski-Siegel mass formula, generalized Bernoulli numbers `B_{5, chi}`, LLL reduction, and Fincke-Pohst short-vector enumeration (`textbook`).
4. **Physics labels marked as shape, not a result:**
   - "mass shell", "Siegel weight", "body", "orbit", "null wall" (norm-0 boundary vector proportional to `DELTA_{10}`).

## Predictions (stated before running `sims/run1551/run.py`)

- **P2a (`E_{10}` to `M^2 = 160`, `E_{22}` entry, and `CRY-333` unified descent criterion):**
  In `E_{10}`, `Omega(m)/Omega(1) == sigma_4(m)` and `Omega_prim(m)/Omega(1) == m^4 * prod_{p | m} (1 + p^{-4})` hold identically through `M^2 = 160` (`m = 80`), and the very first `E_{22}` entering orbit enters at `M^2 = 154` or `156` (`L = f = 12`). All exceptional `s_{11}` descent failures in `M^2 = 142..160` satisfy `CRY-333`'s unified `d'_1 = L - k_1 < d_2` criterion (Mechanism 1, Mechanism 2, or Mechanism 3 with `d'_1 = L - k_1 < d_2`).
- **P2b (`E_{11}` `y >= 0` vs `10D` det-2 `O^+(L_{E_{11}})` saturation for `m = 7..12`):**
  In `E_{11}` (`m = 7..12`, `M^2 = 14..24`), `y >= 0` (`K_{11}` positive-cone `E_{11}` orbits) either starts missing `10D` det-2 `O^+(L_{E_{11}})` classes (detectable directly against the exact `10D` Siegel-Minkowski mass for `div = 1` and `div = 2` at `m = 7, 11`) or stays `100%` saturated; test directly and separate `k_1 = 0` vs `k_1 > 0`.
- **P2c (`E_{12}` rank-11 orthogonal lattice and `K_{12}^+` orbit weights `m = 1..8`):**
  In `E_{12}` (`det(C_{12}) = -3`), `r_{11} = e_{11} - DELTA_{10}` and `r_{12} = e_{12}` form an unscaled `A_2` Gram matrix `[[2, -1], [-1, 2]]` (`det = 3`), so `L_{E_{12}} = II_{9,1} (+) A_2`. Enumerating `K_{12}` (`y >= 0`, equivalently `k_1 >= 2*k_2 >= 0` with `2*k_1 - k_2 <= L_{10}`) orbits for `m = 1..8` (`M^2 = 2..16`) recovers `(1/2) * sigma_4(m)` (relative to `Omega_{E_{10}}(1)`) on `k_1 = 0` (`k = (0, 0)`), while `k_1 > 0` introduces primes from `A_{11}`, `D_{11}`, `E_8 + A_3`, `E_6 + A_5`, etc. into the denominators of `Omega_{E_{12}}(m) / Omega_{E_{12}}(1)`.

---

## Results (computed by `python3 sims/run1551/run.py`, `14.532s`, exit code `0`)

### Part 1 (P2a): `E_{10}` census `M^2 = 2..160` (`m = 1..80`), first `E_{22}` orbit, and `CRY-333` criterion (`8.963s`)
- **P2a HELD IDENTICALLY (`computed`):**
  - Enumerated `1,952` total `K_{10}` orbits across `M^2 = 2..160` (`m = 1..80`), including `1,429` in `M^2 = 2..140` (matching Run 1544) and `523` new orbits in `M^2 = 142..160` (`m = 71..80`).
  - **`Omega(m) / Omega(1) == sigma_4(m)` and `Omega_prim(m) / Omega(1) == m^4 * prod_{p | m} (1 + p^{-4})` hold identically as exact `Fraction` values for ALL `m = 1..80`** (`m = 71..80` `sigma_4`: `25411682, 29023267, 28398242, 31860754, 32082582, 35577906, 35170084, 39815428, 38950082, 43760530`).
  - Raw orbit counts show `31` drops across `m = 1..80` (`4` new in `m = 71..80`: `m = 73`: `54 -> 44`, `m = 75`: `52 -> 47`, `m = 78`: `56 -> 53`, `m = 79`: `53 -> 49`). `Omega(m)` drops `7` times across `1..80` (`m = 61, 65, 67, 71, 73, 77, 79`), and `Omega_prim(m)` drops `6` times (`m = 61, 67, 71, 73, 77, 79`).
  - Minimum stabilizer order `|W_J|` drops below `240` (`M132_33`, `A_4 + A_1`) for the first time at **`M156_44`** (`m = 78`, `A_3 + A_2`, **`|W_J| = 144`**), matched also at `M160` (`A_2 + A_1 + A_2 + A_1`, `144`), with `192` at `M148` and `M152`.
  - **Very first `E_{22}` entering orbit (`computed`):** Enters right at the `M^2 = 154` (`m = 77`) threshold: **`M154_56`** (`a = [4, 0, 1, 0, 0, 0, 0, 0, 0, 0]` = `4*w_1 + w_3`, `v_{10} = [25, 42, 54, 84, 72, 60, 48, 36, 24, 12]`, `L = 12`, `f = 12`, `h_x = 67`, `gcd = 1`, `u_min = 12`, `|W_J| = |W(A_8)| = 362,880`), entering `E_{22}` via `[1^{12}]` (`k = [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]`, `q_A = 156 = 154 + 2`) to the real root `c_{22} = [1, 6, 6, 12, 12, 12, 12, 12, 12, 12, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]` in **`174` descent steps** to `root_node = 22`. There are `0` new `E_{21}` entering orbits in `M^2 = 142..160`.
  - **Taxonomy and `CRY-333` unified descent criterion (`computed`):** Across `M^2 = 142..160` (`523` orbits): `113` enter, `387` fail `L < min k_1`, `0` fail partition existence, and `23` are exceptional descent failures (total `1..80`: `386` enter, `29` `no_partition`, `1,456` `L_lt_min_k1`, `81` exceptional). Across all `89` valid tail traces in `M^2 = 142..160` (`242` total across `1..80`), `CRY-333`'s unified criterion holds with **`0` fourth-mechanism exceptions**:
    1. Mechanism 1 (`nrm = 0, gcd >= 2`): `4` new (`14` total).
    2. Mechanism 2 (step-1 `s_{11}` drops to locked `K_{10}` orbit): `56` new (`163` total).
    3. Mechanism 3 (unified `d'_1 = L - k_1 < d_2` on entering `K_{10}` target): `29` new (`26` strict `k'_2 > k'_1` with `d'_1 < 0`, `3` flat-head `k'_2 == k'_1` with `d'_1 = 0`, `0` with `0 < d'_1 < d_2`; `65` total = `58` strict + `7` flat-head).

### Part 2 (P2b): `E_{11}` (`det = -2`) positive-cone `y >= 0` vs `10D` Siegel-Vinberg saturation for `m = 1..12` (`5.278s`)
- **`y >= 0` STAYS `100%` SATURATED FOR ALL `m = 1..12` (`computed`):**
  - Across `m = 1..12` (`M^2 = 2..24`), `K_{11}` positive-cone `y >= 0` contains `110` orbits (`99` primitive, `11` non-primitive): counts by `m` are `2, 3, 4, 6, 7, 7, 9, 13, 12, 12, 17, 18` (`k_1 = 0`: `1, 2, 2, 3, 3, 4, 3, 6, 5, 5, 5, 8`; `k_1 > 0`: `1, 1, 2, 3, 4, 3, 6, 7, 7, 7, 12, 10`).
  - Exact `10D` lattice classification of all `99` primitive `y >= 0` orbits shows:
    * `div = 1` class counts `[2, 3, 3, 4, 5, 6, 7, 6, 8, 10, 14, 10]` match the exact `10D` Siegel-Minkowski mass `mass(G_{div1}(m))` (`[5/16, 57/8, 44, 160, 1761/8, 3985/8, 1984, 1824, 24705/8, 39521/8, 15300, 11264]` times `1/|W(E_8)|`) identically for ALL `m = 1..12` (`0` missing `div = 1` classes).
    * `div = 2` (`m == 3 mod 4`) class counts `[1, 2, 3]` at `m = 3, 7, 11` (`m = 3`: `E_8 + A_2`; `m = 7`: `E_8 + A_1`, `D_9`; `m = 11`: `E_8 + A_1`, `E_7 + A_2`, `A_{10}`) match the exact `10D` Siegel-Minkowski mass `mass(G_{div2}(m))` (`[1/12, 4, 1275/44]` times `1/|W(E_8)|`) identically (`0` missing `div = 2` classes).
    * Exact glue-preserving `O^+(L_{E_{11}})`-equivalence checks find `0` duplicate `O^+(L_{E_{11}})` orbits in `y >= 0`, and `sum_{prim y>=0} 1 / |Stab_{O^+}(v)| == |O(D_{glue, div1})| * mass(G_{div1}(m)) + |O(D_{glue, div2})| * mass(G_{div2}(m))` identically for ALL `m = 1..12` (with `|O(D_{glue, div1})| = [2, 2, 2, 2, 4, 4, 2, 4, 4, 4, 2, 4]` and `|O(D_{glue, div2})| = 2` at `m = 3, 7, 11`).
    * Therefore, signed (`y in Z`, gluing `y` and `-y`, i.e., `O^+(L_{E_{11}})`) orbit counts equal `[2, 3, 4, 6, 7, 7, 9, 13, 12, 12, 17, 18]` (primitive `[2, 3, 4, 4, 7, 7, 9, 10, 10, 12, 17, 14]`), with `0` saturation gaps through `m = 12`!
  - **2D genus class-number correction at `m = 11` (`computed`):** `diag(2, 2m)` has `2D` class number `h_{2D} = 1` for `m = 1..10, 12`, but **`h_{2D} = 2`** at `m = 11` (`diag(2, 22)` with `|O| = 4` and `[[6, 2], [2, 8]]` with `|O| = 2`, exact `mass_{2D} = 1/4 + 1/2 = 3/4`, `3x` the single-form value `1/4`).
  - **Stabilizer index and closed-form scaling (`computed`, `by hand`):** On ALL `k_1 = 0` orbits (`m = 1..12`), `R(L_v) = R(W_J) + A_1` and `[Stab_{O^+}(v) : W_J] = 2`. On ALL `k_1 > 0` primitive orbits (`m = 1..12`), `R(L_v) = R(W_J)` and `[Stab_{O^+}(v) : W_J] = 1`. Thus `Omega_{E_{11}}^+(m) - Omega_{10D}(m) == (1/2) * sigma_4(m) * Omega_{E_{10}}(1)` holds identically for ALL `m = 1..12`, where `Omega_{10D}(m) / Omega_{E_{10}}(1) = [5/4, 57/2, 529/3, 2565/4, 1761, 3985, 7952, 29241/2, 98825/4, 39521, 674475/11, 270865/3]`. Unlike `E_{10}` (`sigma_4(m) ~ m^4`), `Omega_{10D, prim}(m)` scales as **`m^{9/2}` (`m^{4.5}`)** (`~ 1.25 * m^{9/2}`, driven by `L(5, chi_{-4m}) * sqrt(det)` for the rank-10 even lattice `L_v`, with `d_1(4m) = 512 * d_1(m)` for `m = 1, 2, 3`).

### Part 3 (P2c): `E_{12}` (`det = -3`) rank-11 orthogonal lattice and `K_{12}^+` weights `m = 1..8` (`0.288s`)
- **P2c HELD EXACTLY (`computed`, `by hand`):**
  - `det(C_{12}) = -3`, `3 * W_{12}` is integer-valued, and the exact `Z`-basis of `E_{10}^\perp \cap L_{E_{12}}` is `r_{11} = e_{11} - DELTA_{10}` and `r_{12} = e_{12}` with Gram matrix **`[[2, -1], [-1, 2]]` (`A_2`, `det = 3`)**, giving the direct orthogonal splitting **`L_{E_{12}} = II_{9,1} (+) A_2`** (`D(L_{E_{12}}) = Z/3Z`).
  - Both `w_{11}^2 = w_{12}^2 = +2/3 > 0` (spacelike), and unrestricted `K_{12}` (`y in Z^{12}`) has an infinite `t`-family at `m = 1` (verified `t = 0..5`), whereas `K_{12}^+` (`y >= 0 <=> k_1 >= 2*k_2 >= 0, 2*k_1 - k_2 <= L_{10}`) has `70` orbits for `m = 1..8` (`51` in `m = 1..7` matching `CRY-320`, plus `19` at `m = 8`).
  - Orbit counts `(total; k_1=0, k_1>0 [k_2=0, k_2>0])`:
    `m=1`: `(2; 1, 1 [1,0])`, `m=2`: `(4; 2, 2 [1,1])`, `m=3`: `(5; 2, 3 [2,1])`, `m=4`: `(7; 3, 4 [3,1])`, `m=5`: `(10; 3, 7 [4,3])`, `m=6`: `(11; 4, 7 [3,4])`, `m=7`: `(12; 3, 9 [6,3])`, `m=8`: `(19; 6, 13 [7,6])`.
  - On `k_1 = 0` (`k = (0, 0)`), `Omega_{E_{12}}^{k_1=0}(m) / Omega_{E_{10}}(1) == (1/2) * sigma_4(m)` identically for `m = 1..8`.
  - Exact `Omega_{E_{12}}(m) / Omega_{E_{12}}(1)` for `m = 1..8`:
    `[1, 1382/55, 2564/15, 657, 9714/5, 500877/110, 9664, 999782/55]` (`Omega_{E_{12}}(1) / Omega_{E_{10}}(1) = 5/4`; `Omega_{E_{12}}(m) / Omega_{E_{10}}(1) = [5/4, 691/22, 641/3, 3285/4, 4857/2, 500877/88, 12080, 499891/22]`).
  - **Denominator primes `{2, 3, 5, 11}`:** `5` enters from `Omega_{E_{12}}(1) / Omega_{E_{10}}(1) = 5/4`; `11` enters from `A_{11}` (`m = 2, 8`), `D_{11}` (`m = 6`, `div = 3`), and `A_{10}` (`m = 8`); `3` enters from `E_8 + A_2` and `E_6 + A_5` (`m = 3`), `E_6 + A_2 + A_2` and `E_8 + A_3` (`m = 6`, `div = 3`); `2` enters from `D_{10}` (`m = 1, 4`), `D_9 + A_1` (`m = 2, 5, 8`), `E_8 + A_3` and `D_{11}` (`m = 6`).
  - `div(v) = 3` (`m == 6 mod 9`) appears at `m = 6` (`E12_M12_8` `E_8 + A_3`, `E12_M12_11` `D_{11}`).
  - Ratio `Omega_{E_{12}}^+(m) / Omega_{E_{11}}^+(m)` rises monotonically across `m = 1..8`: `0.7143, 0.8489, 0.9831, 1.0559, 1.1709, 1.2157, 1.3198, 1.3521`, overtaking `E_{11}^+` between `m = 3` and `m = 4` because the `A_2` tail cone grows faster than `A_1`.

## Failed predictions, slips, and limits

- **Failed predictions:** None of `P2a`, `P2b` (which tested saturation vs gap directly), or `P2c` failed; all three held cleanly.
- **Slips (caught and fixed during development):**
  1. Initial `siegel_mass_10d_div1` inherited Run 1544's `h_{2D} = 1` shortcut for `diag(2, 2m)`, which undercounted `m = 11` (`det = 44`, `h_{2D} = 2`, `mass_{2D} = 3/4`) by a factor of `3`; replaced by exact `2D` genus enumeration (`exact_genus_2d_mass`).
  2. Initial `glue_choices_div1` excluded `(0, 0)` in its subgroup test (`k in range(mod2m)` instead of `range(1, mod2m)`); fixed and verified against all `m = 1..12`.
  3. Also note: `run 1544/lab_notes.md` mentioned `Omega(m)` drops at `m = 65, 67`, whereas exact check across `m = 1..80` shows `m = 61` (`14013636 -> 13845842`) was already the very first `Omega(m)` and `Omega_prim(m)` drop (`7` `Omega(m)` drops total: `61, 65, 67, 71, 73, 77, 79`).
- **Limits:**
  1. `E_{10}` census and `s_{11}` descent taxonomy are verified through `M^2 = 160` (`m = 80`, `1,952` orbits); `E_{23}` cannot enter until `q_A >= 13^2 + 13 = 182` (`M^2 >= 180`).
  2. `E_{11}` `10D` Siegel-Vinberg saturation (`100%`) is verified exhaustively for `m = 1..12`; `E_{12}` positive-cone weights are verified for `m = 1..8` (while unrestricted `K_{12}` is infinite).
  3. All physics analogies remain **shape, not a result**.
