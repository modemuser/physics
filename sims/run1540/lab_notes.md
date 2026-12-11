# Run 1540 Lab Notes: First `E_{20}` Entering Orbit (`M^2 = 102..120`), `E10` `sigma_4(m)` to `m = 60` (`M^2 = 120`), and Exact `II_{9,1}` Siegel-Vinberg Bridge

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, plus exact `K_{10}` and descent helpers from `sims/run1525/run.py`, `sims/run1528/run.py`, and `sims/run1537/run.py`). Pure Python 3.9 stdlib (`int`, `fractions.Fraction`, `math`, `collections`, `json`). No `.venv`, no `numpy`, no `sympy`, no old-map files.

## Searched first

Carried from coordinator pre-run searches:
1. `"chirality revival E9_Phi5 256 cuts Vinberg"` -> 0 records.
2. `"E20 entry spectral dimension return probability E61"` -> 0 records.
3. Prior clean-crystal records used directly: `sims/run1525` (`partition-lockout-sequence-and-higher-siegel-weights.md`: complete zero-partition lockout `{1, 4, 7, 13, 19, 25}` and partition cutoff solver), `sims/run1528` (fast `billiard_reduce` and `to_web`), `sims/run1533` (three `s_{11}` descent-failure mechanisms), and `sims/run1537` (`E10` census, `sigma_4(m)`, and `s_{11}` taxonomy through `M^2 = 100`, `m = 50`, `684` orbits).

## What is put in

1. **Diagrams, coweights, and web coordinates (`tower/e8.py`, `tower/stack.py`):**
   - `E8` in Bourbaki order (`EDGES = [(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)]`); node `9` (the closing node, the ninth mirror where the flat stack `E9` meets `E8`) hangs on `8`; node `10` hangs on `9`; extensions `E_N` (`N >= 11`) append nodes `11..N` in a chain.
   - `C_10 = stack.C10` (`det = -1`), fundamental coweights `w_1..w_10` = columns of `W_10 = -C_10^{-1}`, fundamental chamber `K_10 = {sum a_i w_i : a_i >= 0}`.
   - Web coordinates `(x, L, f)` with `L = v[9]`, `f = v[8] - v[9]`, `x[i] = v[i] - v[8] * DELTA[i]`, `M^2 = -pair_10(v, v) = 2*L*f - pair_8(x, x) = 2*m`, `h_x = pair_8(x, x) / 2 = L*f - m`.
   - Lifting a `K_10` orbit `v10` to `E_N` (`N = 10 + s`) along partition `d = (d_1 >= ... >= d_s >= 1)` with tail `k_j = sum_{r >= j} d_r` gives `c_N = (v10 - k_1 DELTA_10, k_1, ..., k_s)` of norm `M^2 + 2 - q_A(k)`, so `c_N^2 = 2` requires `q_A(k) = M^2 + 2`. For `M^2 <= 120`, `q_A <= 122`, which bounds `s <= 10` (`10^2 + 10 = 110 <= 122 < 11^2 + 11 = 132`), so `E_{20}` is the highest possible entering rung through `M^2 = 120`.
2. **Textbook inputs for Part 2:**
   - `Q(E_{10}) = II_{9,1} = E_8 (+) U`, the unique even unimodular Lorentzian lattice of signature `(9, 1)` (`textbook`).
   - Vinberg (1972): `O^+(II_{9,1}) = W(E_{10})` (since `Aut(Dynkin(E_{10})) = {1}`) (`textbook`), and Tits-Steinberg: `Stab_{W(E_{10})}(v) = W_J` for `v in K_{10}` where `J = {i : a_i = 0}` (`textbook`).
   - Nikulin (1979) discriminant-form gluing (`textbook`): for primitive `v in II_{9,1}` with `v^2 = -2m`, `L_v = v^\perp cap II_{9,1}` is a positive-definite even 9D lattice in the single genus `G_{2m}` with discriminant form `(D(L_v), q_{L_v}) \cong (Z/(2m Z), +1/(2m) mod 2Z)`.
   - Smith-Minkowski-Siegel mass formula and Conway-Sloane local `p`-adic mass factors (`textbook`).
3. **Physics analogies marked as shape, not a result:** "mass shell", "Siegel-Minkowski weight", "Kasner epoch", "null wall" (used strictly as shorthand for a norm-0 boundary vector `y'` with `y'^2 = 0`, proportional to `DELTA_10`, reached on step 1 of `s_{11}` descent).

## Predictions (stated before running `sims/run1540/run.py`)

### P1: `E10` `K_{10}` census, `sigma_4(m)`, `E_{20}` entry, and `s_{11}` descent taxonomy to `M^2 = 120` (`m = 1..60`)
- **P1a (`sigma_4(m)` to `m = 60`):** `Omega(m) / Omega(1) == sigma_4(m)` holds identically as exact `Fraction` values for ALL `m = 1..60` (`M^2 = 2..120`).
- **P1b (First `E_{20}` entry & three-mechanism exhaustiveness):** The first `E_{20}` entering orbit appears at `M^2 = 108` or `110` (`L = 10`, partition `[1^10]`, e.g. `3*w_1 + w_3` or `2*w_1 + w_4` or `4*w_1 + w_8`), and `0` fourth descent-failure mechanisms appear through `M^2 = 120` (all exceptional failures in `M^2 = 102..120` fall into Run 1533/1537's three mechanisms: norm-0 `gcd >= 2` multiple of `DELTA_10`, step-1 `s_{11}` drop to a locked `K_{10}` orbit, or step-1 `s_{11}` drop to an entering `K_{10}` orbit with non-monotonic tail `k'_2 > k'_1`).

### P2: Exact `II_{9,1}` Siegel-Vinberg analytic bridge explaining `Omega(m) = sigma_4(m) / (2 * |W(E_8)|)`
- **P2:** By Vinberg `O^+(II_{9,1}) = W(E_{10})`, Tits-Steinberg `Stab_{W(E_{10})}(v) = W_J`, and Nikulin discriminant-form gluing, `W_J == O^\#(L_v) := ker(O(L_v) -> O(q_{2m}))` (so `|O(L_v)| / |W_J| == |Im(O(L_v) -> O(q_{2m}))|`), `|O(q_{2m})| = 2^{omega(m)}`, and `Omega_prim(m) = |O(q_{2m})| * mass(G_{2m})`, where `mass(G_{2m}) = (1 / (2*|W(E_8)|)) * prod_{p^a || m, a >= 1} (p^{4a} * (1 + p^{-4}) / 2)` is the exact Smith-Minkowski-Siegel mass of the single genus `G_{2m}` of 9D positive-definite even lattices with discriminant form `q_{2m}` (arising from Bernoulli `B_2, B_4, B_6, B_8` and local `p`-adic densities). Verify this explicitly across `m = 1..15` (`L_v` bases, `|O(L_v)|`, `|Im|`, isometry classes, and `mass(G_{2m})`) and `m = 1..60` (`|O(q_{2m})|` and Euler-product identity).

---

## Results (computed by `python3 sims/run1540/run.py`, `3.719s`, exit code `0`)

### Part 1 (P1): `E10` `K_{10}` census, `sigma_4(m)`, first `E_{20}` entry, and `s_{11}` descent taxonomy to `M^2 = 120` (`m = 1..60`) (`2.558s`)
- **P1a HELD IDENTICALLY:**
  - Enumerated `1015` total `K_{10}` orbits across `M^2 = 2..120` (`m = 1..60`), including `684` in `M^2 = 2..100` (matching Run 1537) and `331` new orbits in `M^2 = 102..120` (`m = 51..60`).
  - Raw orbit counts show `3` new drops in `m = 51..60` (`m = 51`: `27 -> 26`, `m = 55`: `34 -> 28`, `m = 57`: `41 -> 32`; `22` drops total across `m = 1..60`: `7, 9, 13, 15, 17, 19, 21, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 46, 49, 51, 55, 57`).
  - `Omega(m)` and `Omega_prim(m)` remain strictly increasing, `Omega(m) = sum_{d^2 | m} Omega_prim(m / d^2)` holds identically, **`Omega(m) / Omega(1) == sigma_4(m)` holds identically as exact `Fraction` values for ALL `m = 1..60`** (`m = 51..60`: `6848804, 7797426, 7890482, 9147428, 9165892, 10494338, 10686404, 12023794, 12117362, 14013636`), and `Omega_prim(m) / Omega(1) == m^4 * prod_{p | m} (1 + p^{-4})` holds identically for ALL `m = 1..60`.
  - Smallest `|W_J|` in `m = 51..60` reached **`432`** (`M120_33`: `A2 + A1 + A2 + A2`).
- **P1b HELD IDENTICALLY (first `E_{20}` orbit at `M^2 = 108`, `0` fourth descent-failure mechanisms):**
  - Across `M^2 = 102..120` (`331` orbits): **`57` enter** real roots, **`261` fail `L < min k_1`**, `0` fail partition existence, and **`13` are exceptional descent failures** (`191` entering, `29` `no_partition`, `756` `L_lt_min_k1`, and `39` exceptional across all `1015` orbits in `M^2 = 2..120`).
  - **FIRST `E_{20}` ENTERING ORBIT (`computed`):** **`M108_34`** at `M^2 = 108` (`m = 54`):
    * `a = [3, 0, 1, 0, 0, 0, 0, 0, 0, 0]` (`3*w_1 + w_3`), `v10 = [21, 35, 45, 70, 60, 50, 40, 30, 20, 10]`
    * `L = 10`, `f = 10`, `h_x = 46`, `gcd = 1`, `u_min = 10`
    * `|Stab| = |W(A_8)| = 362,880` (`A8`)
    * Unique entering partition **`[1^10]`** (`d = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]`, `k = [10, 9, 8, 7, 6, 5, 4, 3, 2, 1]`, `q_A = 110 = 108 + 2`), giving the `E_{20}` real root `(1, 5, 5, 10, 10, 10, 10, 10, 10, 10, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1)`.
    * `M108_34` is the ONLY `E_{20}` entering orbit (and only `E_{20}` witness) in `M^2 = 2..120` (`max_N_min_all = max_N_any_witness = 20`).
  - **Three-mechanism exhaustiveness (`0` fourth mechanisms):** Across all `40` valid tail traces of the `13` new exceptional orbits in `M^2 = 102..120` (`93` total valid traces across `39` exceptional orbits in `M^2 = 2..120`):
    1. `3` new (`9` total) hit `nrm(y') = 0` with `gcd(y') >= 2` (`M112_25 [7,1] -> 2*DELTA_10`, `M112_29 [7,1] -> 2*DELTA_10`, `M112_33 [7,1] -> 4*DELTA_10`),
    2. `29` new (`65` total) drop at step 1 (`s_{11}`) onto a smaller **locked** `K_{10}` orbit (including `M120_40 = 5*w_1 + w_10` with `L = 10, u_min = 11`, where all `5` partitions drop to locked `M40_9, M20_3, M60_14`),
    3. `8` new (`19` total) drop at step 1 (`s_{11}`) onto an **entering** `K_{10}` orbit with non-monotonic post-`s_{11}` tail `k'_2 > k'_1` (`M110_27`, `M112_25`, `M112_29`, `M114_30`, `M118_33`).

### Part 2 (P2): Exact `II_{9,1}` Siegel-Vinberg analytic bridge (`1.158s`)
- **P2 HELD IDENTICALLY:**
  - Verified `|Aut(Dynkin(E_{10}))| = 1`, matching Vinberg `O^+(II_{9,1}) = W(E_{10})` (`textbook`, `computed`).
  - Verified `|O(q_{2m})| = #{u in (Z/2mZ)^* : u^2 == 1 (mod 4m)} == 2^{omega(m)}` identically for ALL `m = 1..60` (`computed`, `by hand`).
  - Verified Minkowski-Siegel constant `C_9 = 2 * pi^{-45/2} * prod_{j=1}^9 Gamma(j/2) * prod_{j=1}^4 zeta(2j) = 1 / 43545600` (from exact `B_2 = 1/6, B_4 = -1/30, B_6 = 1/42, B_8 = -1/30`), and `mass(G_2) = C_9 / 32 = 1 / (2 * |W(E_8)|) = Omega(1)` (`computed`, `textbook`).
  - Across ALL orbits in `m = 1..15` (`M^2 = 2..30`):
    * Non-primitive orbits satisfy `det(L_v) = 2*m / gcd(v)^2`.
    * All `60` primitive orbits satisfy `q_{L_v}(g_0) == 1/(2m) (mod 2Z)` (`L_v in G_{2m}`), **`|O(L_v)| == |W_J| * |Im(O(L_v) -> O(q_{2m}))|`** (proving `Stab_{O^+(II_{9,1})}(v) = W_J = O^\#(L_v)` identically!), and each isometry class `L` in `G_{2m}` produces exactly `|O(q_{2m})| / |Im(O(L) -> O(q_{2m}))|` `K_{10}` orbits.
    * Explicit isometry grouping shows orbit splitting beyond `E_8`: e.g. at `m = 6` (`|O(q_{12})| = 4`, `h(G_{12}) = 3`), `E_8 + <12>` splits into `2` orbits (`M12_1, M12_2`, `|Im|=2`); at `m = 12` (`|O(q_{24})| = 4`, `h(G_{24}) = 4`), both `E_8 + <24>` (`M24_1, M24_4`) and `D_8 + <...>` (`M24_3, M24_8`) split into `2` orbits (`|Im|=2`); at `m = 14` (`h = 6`), `E_8` and `A_8` (`M28_5, M28_8`) split; at `m = 15` (`h = 5`), `E_8` and `E_7 + A_1` (`M30_2, M30_5`) split.
    * For all `m = 1..15`, `|O(q_{2m})| * mass(G_{2m}) == Omega_prim(m)` and `mass(G_{2m}) / mass(G_2) == prod_{p^a || m, a >= 1} (p^{4a} * (1 + p^{-4}) / 2)` hold identically (`computed`, `by hand`).
    * `E_8 + <2m>` (`R = E_8`, or `E_8 + A_1` at `m=1`) primitive orbits in `m = 1..15` match coprime factorizations `m = a * b` (`1 <= a <= b`, `gcd(a, b) = 1`) via `(L, f) = (a, b)`.

## Failed predictions, slips, and limits

- **Failed predictions:** None (`P1a`, `P1b`, and `P2` all held identically).
- **Slips:** None in execution (`exit 0`, `3.719s`, all assertions passed).
- **Limits:**
  1. `E_{10}` `K_{10}` census, `sigma_4(m)`, and `s_{11}` descent taxonomy are verified computationally through `M^2 = 120` (`m = 60`, `1015` orbits); `E_{21}` entering orbits cannot appear until `q_A >= 11^2 + 11 = 132` (`M^2 >= 130`).
  2. Explicit `L_v` Z-basis construction, `|O(L_v)|`, and lattice isometry classification are verified computationally on all `60` primitive orbits (and all non-primitive orbits) in `m = 1..15` (`M^2 = 2..30`); for `m = 16..60`, the algebraic Euler-product identity `Omega_prim(m) / Omega(1) == m^4 * prod_{p | m} (1 + p^{-4})` and `|O(q_{2m})| == 2^{omega(m)}` are verified computationally while `Omega_prim(m) = |O(q_{2m})| * mass(G_{2m})` holds generally by Vinberg + Tits-Steinberg + Nikulin (`textbook`, `by hand`).
  3. All physics comparisons remain **shape, not a result**.

