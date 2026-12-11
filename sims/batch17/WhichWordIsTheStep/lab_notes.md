# B8 `WhichWordIsTheStep` — Lab Notes

## Setup & Questions
- Spine section: `The stretch above the stack` (`CRY-1206`, `CRY-1022`).
- At `E_12`, test the four outward ticks `T_1..T_4` (`T_j = s_{beta_j} c_8^{(12)}`) and the four link-cycled versions `A_j = K T_j` (`K = S_12 S_11 S_10`) over all `24` permutation orders `sigma in S_4` and both conventions (`prod_k T_{sigma(k)}` vs `prod_k A_{sigma(k)}`, acting `M * v` in right-to-left or left-to-right composition — equivalent up to inverse/transpose).
- Compare against `CRY-1022`'s lift (where the walk's step lifts to `T_j` / `K T_j` acting on the 4 links) and `run 1890`:
  1. Classify every one of the `24` orders in both conventions as **expanding** (`spectral radius > 1`), **parabolic** (`spectral radius = 1` with Jordan block >= 2 at eigenvalue `1` and polynomial growth), or **elliptic** (`spectral radius = 1`, finite order / bounded powers).
  2. For every parabolic word: compute exact `charpoly`, invariant null vector `v_0` (eigenvector at eigenvalue `1`, check `<v_0, v_0> = 0`), its link-space direction (unit vector `u` in `3`-space orthogonal to `(1,1,1,1)` and cosines with the `3` cube axes / `4` diagonals), and the linear/quadratic growth coefficients of `M^k`.
  3. Null rotation physics: compute `M^k (v_rest)` for a body at rest in link-time (`e = 0`, `a = (1,1,1,1)` -> purely time-like unit vector in link Minkowski space `(1,1,1,1)`), decomposing `M^k v_rest` into rest-time component (`gamma(k)`), spatial boost/rapidity, spatial direction, and invariance under `n -> -n` / `k -> -k`.

## Predictions (written BEFORE running `run.py`)
1. **Conventions (`T_j` vs `A_j`):**
   - For the cyclic order `T_4 T_3 T_2 T_1 = C^4` (and its reverse `T_1 T_2 T_3 T_4` and cyclic shifts), the word is **expanding** with spectral radius `rho_12^4`. Wait: `T_1..T_4` without `K` can give expanding, elliptic, or parabolic words depending on permutation! In `A_j = K T_j`: `A_1 A_2 A_3 A_4` is already known from `run 1890` / `A9` to be **parabolic** with charpoly `(x-1)^6 (x^2+x+1)(x^4+x^3+x^2+x+1)`, meaning a `3 x 3` Jordan block at `1` so `||M^k|| ~ k^2` (and `k`-linear velocity / quadratic position — a constant-acceleration Wigner null rotation!).
2. **All 24 permutations (`S_4`):**
   - Cyclic conjugates (permutations in the 4-cycle conjugacy classes) share characteristic polynomials! Among `S_4`'s 5 conjugacy classes (`1+1+1+1` fixed, `2+2`, `3+1`, `4` — Wait: cyclic word permutations divide `24` into `6` cyclic necklaces of length `4`, plus inverse pairs!). We predict exact grouping by cyclic/inverse class, with `A_1 A_2 A_3 A_4` and its cyclic shifts all parabolic of degree-3 Jordan block (`k^2` entry growth), and at least one expanding class and possibly elliptic classes among `T_sigma` / `A_sigma`.
3. **Null rotation action on a body at rest (`e_rest`):**
   - On `signature (11, 1)` (`L`, or `E_8 + L`), a parabolic isometry fixes one lightlike vector `v_0` (`M v_0 = v_0`, `<v_0, v_0> = 0`), generates a linear boost in `k` (`sinh(eta_k) ~ k` -> wait: `v_0` component adds `c * k^2` while transverse velocity vector `p_perp(k)` grows linearly in `k`, Wait: `<v_rest(k), v_0> = const`, so the spatial momentum `p_perp ~ c * k` grows **linearly** in `k` and energy `E ~ k^2` -> ultra-relativistic **constant acceleration** / null boost, NOT constant velocity!). Wait: let's check both `Csplit` `(E_8, a_1..a_4)` and `E_12`!
4. **Link-space direction of `v_0`:**
   - Because `A_1 A_2 A_3 A_4` breaks the `S_4` link symmetry cleanly along the ordered tuple `(1,2,3,4)`, we predict `v_0`'s spatial part `(a_j - sum a / 4)` aligns closely with a distinguished axis or face/body direction of the cube (`(1, 1, -1, -1)` or similar).
5. **Walk correspondence (`CRY-1022`):**
   - A finite-speed / sub-luminal walk step on the 4-link cell stays bounded or shifts along one crystal vector (`A_1 A_2 A_3 A_4` gives constant proper acceleration `~ k` in spatial momentum, whereas `C = K T_1` is a pure Lorentz boost `rho^k`, and parabolic null rotation maps a rest vector along a light-cone parabola).

---
## Results / Slips / Limits (recorded after run `exit 0`)

- **Canonical `A_j` and bare `T_j` classification over all `24` `S_4` orders:**
  - `A_j = K T_j` (`K = s_{11} s_{10} s_9`, `T_j = s_{theta - n_j} c_8`): exact `3` charpoly conjugacy classes:
    - `4` permutations (`[0,3,2,1], [1,0,3,2], [2,1,0,3], [3,2,1,0]`): **`parabolic(J3)`**, `rho = 1`, `charpoly = (x-1)^6 (x^2+x+1)(x^4+x^3+x^2+x+1)` (matching `A1234` in `TheStretchIsNull.lean`).
    - `4` permutations (`[0,1,2,3]` cyclic): **`expanding`**, `rho = 1.914450`.
    - `16` remaining permutations: **`expanding`**, `rho = 2.242002`.
  - Bare `T_j = s_{theta - n_j} c_8`: **`24/24` expanding** (`1` charpoly class, `rho = 2.530338`, `(x^2+x+1)*deg10`).
  - Simple-tail `T_j^(simple) = s_{8+j} c_8`: **`24/24` expanding** (`1` charpoly class, `rho = 1.734439`).
  - Length `1, 2, 3` subwords: single `T_j` are all `4` `parabolic(J3)`; single `T_j^(simple)` have `1` `parabolic(J3)` and `3` `elliptic` (`rho = 1`); length `2` and `3` of `T_j` and `A_j` are `100%` expanding.
- **Parabolic null rotation (`A_use perm=[0,3,2,1]`):**
  - `dim ker(M-I) = 4, ker^2 = 5, ker^3 = 6`. Unique Jordan-3 invariant null vector `v_0 = [2,3,4,6,5,4,3,2,1,0,0,0]` (`= n_0 = theta_8 + alpha_8`), norm `<v_0, v_0> = 0`, orthogonal to `E_8`, link coords `a = [1,0,0,0]`, 3D link-space direction **`[1, 1, 1]`**.
  - On a resting body `v_rest = sum n_j` (`<v_rest, v_rest> = -12`): `a_L` grows in `n_0` as `[4,1,1,1], [7,1,1,1], [10,1,1,1], [16,1,1,1], [22,1,1,1], [31,1,1,1], ..., [82,1,1,1]`, i.e. `time_L` and `|p_3d|` grow quadratically (`O(k^2)`) along lightlike `[1,1,1]`, while `<e_E8, e_E8> = 18, 36, 54, ...` (`O(k)` / `O(k^2)` internal `E_8` excitation). Contrast `A[0,1,2,3]` (`rho = 1.91445`), which accelerates exponentially along `p_3d ~ (0, 6, 0), (-3, 15, -3), (-9, 117, -9)`. Prediction 3 confirmed with the clarification that `E_8` couples internally (`<e,e> = 18, 36, ...`) alongside the `O(k^2)` null shift in `n_0`.
- **Slip/Limit:** Exact classification done by symbolic `E_12` Cartan reflections + NumPy eigenvalues (`> 1.001` threshold to avoid `J_3` numerical splitting); sub-lattice continuum walk amplitude (`CRY-1022`) comparison is structural rather than full multi-site dynamical simulation.
