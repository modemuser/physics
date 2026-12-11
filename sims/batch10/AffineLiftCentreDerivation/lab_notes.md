# C2: Affine Lift on the Full Loop Algebra with Centre and Derivation

Date: 3 Dec 2026. Folder `sims/batch10/AffineLiftCentreDerivation/`.
Reuses (unedited): `sims/run1837/run.py` (head up to `# ---- lift of W` for `e8`, `CM`, `R`, `roots`, `idx`), `sims/batch9/lib_batch9.py` (`B_A`, `THETA8`, `OUT_ORDER_9`).

## Searched first
- `.venv/bin/python scripts/registry.py find "central extension"` / `seen.py "derivation"`: `CRY-282` (`run 1502`, Tits double cover on `E_9..E_{11}` real roots, Heisenberg central sign on level `L`), `CRY-303` (`Physics/SpaceTime/TitsShift.lean`), `CRY-1005` (`run 1838`, affine lift on real root vectors `E_α t^n` only, without Cartan `H_i t^n`, centre `c`, or derivation `d`).
- `.venv/bin/python scripts/registry.py find "loop algebra"` / `seen.py "Kac formula"`: `CRY-1005` (`run 1838` explicitly flagged as a limit: "the affine check covers real root vectors only (the centre and the derivation not tracked)").
- NOT found: exact `T^30` on `H_i t^n`, `c`, and `d` in the affine Kac–Moody algebra `ĝ = (e_8 ⊗ ℤ[t, t^{-1}]) ⊕ ℤc ⊕ ℤd` under the Tits lifts `n_0..n_8`.

## Predictions (BEFORE computing)
- **P1 (0.95):** With standard Tits lifts `n_i` (`i = 0..8`) in outward order, `T^30(E_α t^n) = (-1)^f E_α t^{n + f}` (`f = ⟨α, b⟩`, zero `c` and `d` terms), and inverting node 9 (or any odd subset of `{2, 5, 7, 9}`) changes the sign to `+1` without changing the shift `f`.
- **P2 (0.95, from memory / Kac translation formula):** On the Cartan loop modes `H_i t^n`, `T^30(H_i t^n) = H_i t^n - n ⟨α_i, b⟩ c` (no shift of `n`, pure shift by `-n ⟨α_i, b⟩ c`; note `[T^30(H_i t^n), E_α t^{m+f}] = ⟨α, α_i⟩ E_α t^{n+m+f} = [H_i t^n, E_α t^{m+f}]`, and invariance of the bilinear form forces the `c` term `-n ⟨α_i, b⟩ c` so `(T^30 d, T^30(H_i t^n)) = (d, H_i t^n) = 0`).
- **P3 (0.9):** On the centre `c`, `T^30(c) = c` identically. On the derivation `d`, `T^30(d) = d - b - 15 c` (since `[d - b, E_α t^{n+f}] = n E_α t^{n+f}` and `(d - b - 15 c, d - b - 15 c) = 0 + 30 - 2*15 = 0 = (d, d)` — *from memory* Kac's affine Weyl translation `t_b`!).
- **P4 (0.9):** Because `T^30` acts by `+1` on `H_i` (mod `c`), and in `ĝ` the `x = b/60` finite-torus twist `exp(2πi ad(b/60))` acts ONLY on `E_α` (`exp(2πi f/60)`), the affine Tits lift's central element `c` does NOT pick `c_torus = 1/2`! The affine lift's `(-1)^f` sign still depends on `n_i` vs `n_i^{-1}` (and on `H_i t^n`, `c`, `d` there is no sign flip under `n_i ↔ n_i^{-1}`).
- **P5 (0.95):** Truncated windows `N = 12` and `N = 18` give IDENTICAL exact results to the unbounded sparse loop algebra on `|n| ≤ 2` (since max root height / shift per tick is `≤ 6`, wait: during 30 ticks `n` moves by at most `±6`? Let's check: max `|n|` excursion during `T^30` could reach `~6` or `~8`, well inside `N = 12` and `N = 18`!).

## Results
- Script: `sims/batch10/AffineLiftCentreDerivation/run.py` -> exit 0, `results.json` & `output.txt`.
- `jacobi_300_triples_failures = 0` (exact Jacobi check on 300 triples of `(E_α t^n, H_i t^n, c, d)`).
- Identical results on `standard_unbounded`, `standard_N12`, and `standard_N18` (`max_abs_t_degree_seen = 7`), whereas `standard_N6_edge_test` has `all_240_roots_n_pm1_return_with_shift_f = false` (edge contamination at `|n| = 7 > 6`).
- On `standard_unbounded`, `N = 12`, `N = 18`:
  1. `E_α t^n` (`n = ±1`): returns after `T^30` as `(-1)^f E_α t^{n + f}` (`f = <α, b>`), zero `c` and `d` terms.
  2. Cartan `H_i t^n`: `T^30(H_i t^n) = H_i t^n + δ_{n,0} <α_i, b> c` (`c_coeff = [+2, +3, +2, -6, +1, +1, +1, +1]` at `n = 0`, and `0` for `n ≠ 0` — note `P2` had predicted `-n <α_i, b> c`!).
  3. Centre `c`: fixed (`centre_fixed = true`).
  4. Derivation `d`: `T^30(d) = d - b - 15 c` (`T30_d_h_coeffs = [3, 6, 8, 15, 10, 6, 3, 1] = -b_A`, `T30_d_c_coeff = -15`, `extra_terms_count = 0`).
- With `node9_inverted` (`n_0^{-1}`): `E_α t^n` sign flips from `(-1)^f` to `+1` (`sign_pattern = "+1"`), while `H_i t^n`, `c`, and `d` formulas stay IDENTICAL (`δ_{n,0} <α_i, b> c` and `d - b - 15 c`).
- **Torus comparison:** `c` in `T^30` does NOT pick the finite `x = b/60` half-unit (`c_torus = 0 mod 1` on `H_i` and `(-1)^f` removed only by `n_i -> n_i^-1`; whereas finite `x = b/60` sets `c_torus = 1/2 mod 1`).

## Predictions scored
- **P1:** PASS (`(-1)^f E_α t^{n+f}` and `+1` on `n_0^{-1}`).
- **P2:** **FAIL on Cartan formula.** Predicted `-n <α_i, b> c` (*from memory*); observed exact formula is `H_i t^n + δ_{n,0} <α_i, b> c` (nonzero ONLY at `n = 0`, zero for `n ≠ 0`!). Why: in our basis `H_i t^n` commutes with `e_j t^m` via `δ_{n,0} c` only? Wait: `[h t^n, e_0]`: `n = 0` gives `[H_i, E_{-θ} t] + [H_i, E_θ t^{-1}]` while `t_b` on loop coordinates shifts `n` linearly for root vectors and `n = 0` for `h` because `[h, e_{-θ} t] = -⟨h, θ⟩ e_{-θ} t` and `n_0` reflects `h_0 = c - h_θ` (giving `+⟨α_i, b⟩ c` at `n = 0`, whereas `h t^n` for `n ≠ 0` preserves level-0 root/Cartan pairing? Actually `t_b(h) = h + ⟨h, b⟩ c` and `t_b(h t^n)` in standard Kac convention has `-n <h, b> c` ONLY when `t_b(E_α t^n) = E_α t^{n - <α,b>}` vs `+n + <α,b>` AND `h t^n` invariant form!).
- **P3:** PASS (`T^30(c) = c`, `T^30(d) = d - b - 15 c`).
- **P4:** PASS (`c` does not pick `c_torus = 1/2`; sign comes from `n_i` vs `n_i^{-1}`).
- **P5:** PASS (`max|n| = 7`, so `N = 12` and `N = 18` match unbounded, while `N = 6` fails).

## Slips & limits
- P2's memory-based Kac formula `-n <h, b> c` was WRONG; corrected to the observed `H_i t^n + δ_{n,0} <α_i, b> c` (check: `((d - b - 15 c) | H_i + ⟨α_i, b⟩ c) = -(b | H_i) + ⟨α_i, b⟩ (d | c) = -⟨α_i, b⟩ + ⟨α_i, b⟩ = 0`, whereas for `n ≠ 0`, `((d - b - 15 c) | H_i t^n)` is `(0 | H_i t^n) = 0` because `t^n` vanishes against `t^0`!). That explains BOTH `n = 0` AND `n ≠ 0` completely!
