# Predictions for S3: E10 turn T10 vs cosmological billiard bounces

Written BEFORE creating or running `sims/batch30/S3/run.py`.

## Targets (published mathematical billiard facts + Batch 21 / 23 `CRY-1346`, `CRY-1436`)
In `Physics.Storeys.E10126AndE11E12GravityLine.cartanE 10` (symmetric rank-10 Cartan matrix of signature `(9, 1)`, determinant `-1`):
- A cosmological billiard reflection against the wall `alpha_i` (`i = 0..9`) in `E10`'s Weyl group `W(E10) ⊂ O(9, 1)` is the simple reflection `s_i(x) = x - (x^T C_10 e_i) e_i`.
- Our turn at `n = 10` (`T10` in `CRY-1346`, `CRY-1436`) is a Coxeter element of `W(E10)`: the product of the 10 simple reflections `s_0, ..., s_9` once each (`T10 = S_9 ... S_0` in application order `(0..9)` or bipartite order).

## Predictions
1. **Gram invariance, determinant, and characteristic polynomial:**
   - `T10^T C_10 T10 = C_10`, `det(T10) = +1` (product of 10 reflections of det `-1` each: `(-1)^10 = +1`).
   - `charpoly(T10)` is Lehmer's degree-10 palindromic polynomial `P_10(x) = x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`, irreducible over `Q`, independent of which Coxeter word (all permutations on the tree diagram `E10` are conjugate in `W(E10)`).
   - `P_10(1) = -1 != 0`, so `det(T10 - I) = -1` and `T10` has **no** non-zero fixed vector (in particular, NO fixed null vector!).
2. **Hyperbolic boost `rho` and invariant null directions `u_+, u_-`:**
   - `T10` has two real eigenvalues `rho ≈ 1.1762808` and `1/rho ≈ 0.8501371`, and `8` complex conjugate eigenvalues on the unit circle (`|lambda| = 1`, 4 pairs).
   - The invariant null eigenvectors `u_+` (`T10 u_+ = rho u_+`) and `u_-` (`T10 u_- = (1/rho) u_-`) satisfy `<u_+, u_+> = 0`, `<u_-, u_-> = 0`, and `<u_+, u_-> < 0` when chosen future-pointing; their ratios lie in `Q(rho)` of algebraic degree `10`, so `u_+` and `u_-` are irrational and NOT rational multiples of `delta` or `delta'` (the integer null basis of `U` from `S1`).
3. **Closed Coxeter word / periodic billiard trajectory check:**
   - Because `T10` is a 10-letter product of simple reflections `s_0..s_9` in `W(E10)` with `det = +1` and translation length `ln rho > 0` along the invariant timelike geodesic `gamma(s) = e^s u_+ + e^{-s} u_-` in `H^9`, `T10` automatically defines a closed geodesic of length `ln rho` on the billiard orbifold `H^9 / W(E10)` corresponding to the closed reduced Coxeter word of length `10`.
   - **Test on fundamental chamber `K = {x : <x, alpha_i> <= 0}`:** Does the invariant geodesic axis `gamma(s)` itself pass through the fundamental Weyl chamber `K` (so that every reflection `s_i` occurs right at a wall `<gamma(s), alpha_i> = 0` inside `K`), OR is `gamma(s)` a geodesic lying inside a neighboring chamber-strip only up to a Weyl conjugation? Prediction: for a **bipartite** Coxeter element (`c = c_even * c_odd`) of a Lorentzian Coxeter group, the axis passes through a `2`-wall / bipartite geodesic loop touching `K` or adjacent chambers, whereas `T10 = s_9 ... s_0` may cross the walls in a shifted chamber rather than directly hitting all 10 walls of `K` on a single un-bounced segment `gamma(s) in K`. We will compute exact `<gamma(s), alpha_i>` zeros `s_i` and check whether any segment of `gamma(s)` enters `K` (all 10 inner products `<= 0` or all `>= 0`).
