# D1 WalkOnTheLatticeSpace — Lab Notes

Date: 3 Dec 2026. Folder: `sims/batch9/WalkOnTheLatticeSpace/`.  
**Frame:** Lattice/algebra/mass-shell frame-independent; Reading A (`CRY-975/978`) and Reading B (`CRY-213/981`) side by side for gauge parity and commutator checks.  
Status: Exploration (`lead, not a result`). Exact group algebra, cocycle, and 3D Brillouin-zone dispersion checks.

## Searched first
- `.venv/bin/python scripts/registry.py find "cocycle" "shifts" "walk"` -> `CRY-417` (E12 SU(64) / 8D DwellFlip), `CRY-991` (Batch 8 `ShiftOperators`: `G_L = D_8 o Q_8`, `M_2(H)` 16D algebra, `F_z F_y F_x` gives non-normal rank-2 `C_eps` not anticommuting).
- `.venv/bin/python scripts/registry.py find "RightHandIsBackward" "cube" "coin"` -> `CRY-623` (`T_2 V*(c,s) T_2^T = V_R(c,-s)`, `T_1 V*(c,s) T_1^T = V_R(c,s)^{-1}`, `tower_pair_mass`), `CRY-088`.
- `.venv/bin/python scripts/seen.py "cocycle"` and `.venv/bin/python scripts/seen.py "RightHandIsBackward"`.
- NOT yet computed: explicit expansion of `diag(F_x, F_x), diag(F_y, F_y), diag(F_z, F_z), Rev, S_8, V*(k)` inside the 16D group algebra `R[G_L]`; whether `S_8` lies in `R[G_L]`; cube-axis words `e^{n_1} e^{n_2} e^{-n_3} e^{-n_4}`; classification of the simple-root gauge parity `eps(n_j, lambda)` in BOTH Reading A and Reading B (and whether it is a gauge artifact vs gauge-invariant); explicit test against `RightHandIsBackward`; and dynamic `cos omega = cos m cos phi` verification with `e^h` on `C[E8 + L] (x) C^16`.

## Put-ins (count: 5)
1. `E12 = E8 + L` Cartan matrix and Bourbaki node order (`lib_batch8.py`).
2. Frenkel–Kac–Segal 2-cocycle `eps` in simple-root and split gauges (`lib_batch9.py`).
3. 8D real representation of `G_L` (`u_4 = Rev`, `u_a = [[0, -L_a], [L_a, 0]]`, `a=1,2,3`), plus walk coin `S_8 = J_8/4 - I_8` and cube-axis factor order `F_z F_y F_x` (`lib1659.py`).
4. Reading A (`CRY-975/978`) and Reading B (`CRY-213`) label sets, and single neutral Higgs root `h` (`m` typed in).
5. `RightHandIsBackward` swap `X = swap(T_1)` between left (`V*`) and right (`V_R`) chiralities.

## Predictions (BEFORE running `run.py`)
- **P1 (0.95):** `diag(F_x, F_x), diag(F_y, F_y), diag(F_z, F_z), Rev, diag(A(k), B(k))` ALL lie in `R[G_L]` (`16`-dim `M_2(H)`, spanned by `{1, u_1..u_4, ...}`), with simple coefficients! Specifically:
  - `diag(L_a, L_a) = (1 + omega_4)/2 * J_a + (1 - omega_4)/2 * (-J_a)?` Wait: earlier in Batch 8 `ShiftOperators.md`, `J_1 J_2 J_3 = -omega_4`, so on `omega_4 = +1`, `J_1 J_2 J_3 = -1` (left `L_a`) and on `omega_4 = -1`, `J_1 J_2 J_3 = +1` (right `R_a`, NOT `L_a`!). Wait: `u_a u_4 = [[0, -L_a], [L_a, 0]] * [[0, I], [I, 0]] = [[-L_a, 0], [0, L_a]]`! Let's check: `J_a = u_a u_4 = diag(-L_a, L_a)`, whereas `omega_4 = u_1 u_2 u_3 u_4`: `u_1 u_2 = diag(L_1 L_2, L_1 L_2) = diag(-L_3, -L_3)`? Let's compute exact coefficients in `R[G_L]`!
  - And **`S_8 = J_8/4 - I_8` does NOT lie in `R[G_L]`!** Why? Because every element of `G_L` commutes with `u_1..u_4` up to signs, wait: `M_2(H)` is 16-dimensional (`R^{8 x 8}` is `64`-dimensional), and `J_8 = [[J_4, J_4], [J_4, J_4]]` has `J_4 = (1,1,1,1)^T (1,1,1,1)` which is symmetric rank-1 (`Tr(J_8 L_a) = 0`), whereas `M_2(H)` has NO rank-1 symmetric projector on `(1,1,1,1)` (Wait: `u_4 = Rev` commutes with `J_8`, `J_a = diag(-L_a, L_a)` does NOT preserve `span((1,1,1,1))` because `L_a (1,1,1,1)^T` is NOT a multiple of `(1,1,1,1)^T`: `L_x(1,1,1,1) = (-1,1,-1,1)`!). So `S_8` is genuinely an OUTSIDE put-in!
- **P2 (0.95):** Cube-axis words `e^{n_1} e^{n_2} e^{-n_3} e^{-n_4}` shift by `n_1 + n_2 - n_3 - n_4` (length `2` along a cube axis, i.e. **twice** the half-step `k_a/2`), so `F_x = cos(k_x/2) - sin(k_x/2) L_x` needs half-steps `(n_1+n_2-n_3-n_4)/2`, which are NOT in `L` (`L*` has index 3, wait: `(n_1+n_2-n_3-n_4)/2` has `1/2` coefficients so it is NOT in `L` and NOT in `L*` either — check!).
- **P3 (0.95):** In simple-root gauge, `eps(n_j, lambda) = (-1)^{lambda_2 + lambda_4 + lambda_5 + lambda_6 + lambda_7 + lambda_8}` splits the 240 roots `128` (`+1`) vs `112` (`-1`), which is **gauge-dependent** (becomes `+1` on all `240` roots in split gauge!) and in BOTH Reading A and Reading B is **neither** matter-vs-carriers **nor** left-hand-vs-right-hand (`e_L` and `e^c` have mixed signs)! Furthermore, negating `e^{±n_j}` sends `k -> k + pi` (not `k -> -k` / `L_a -> R_a` of `RightHandIsBackward`).
- **P4 (0.95):** On `C[E8 + L] (x) C^16`, `[e^h, e^{±n_j}] = 0` (`0.0` error) and `W = exp(-i m X_h) U_shift` satisfies `cos omega = cos m cos phi` across the 3D Brillouin zone to `< 1e-13`, with `X = swap(T_1)` still put in by hand.

## Results & Predictions Scored
Run: `.venv/bin/python sims/batch9/WalkOnTheLatticeSpace/run.py` -> [output.txt](file://<local-path>), [results.json](file://<local-path>).
- **P1 held:** `diag(L_x, L_x) = -u_2 u_3`, `diag(L_y, L_y) = u_1 u_3`, `diag(L_z, L_z) = -u_1 u_2` (`0.0` error), `Rev = u_4` (`0.0` error), `omega_4 = u_1 u_2 u_3 u_4` (`0.0` error), and `Rev @ blk(A(k), B(k))` lies inside `R[G_L]` (`1.39e-17` error). Conversely, `S_8` (`err = 0.25`) and `V*(k)` (`err = 0.3715`) do NOT lie in `R[G_L]`.
- **P2 held:** Cube-axis half-step `(n_1+n_2-n_3-n_4)/2` pairs to `(0.5, 0.5, -0.5, -0.5)` with `n_1..n_4` and lies in neither `L` nor `L*`. Furthermore, the maximal abelian subgroup of involutions in `G_L` is `{+-1, +-omega_4}`, providing only 2 rank-4 projectors (`(1 +- omega_4)/2`), not 8 orthogonal rank-1 link projectors.
- **P3 held:** Simple-root gauge `eps(n_j, lambda)` gives `128` (`+1`) vs `112` (`-1`), while split gauge gives `240` (`+1`) — strictly a gauge artifact. In BOTH Reading A and Reading B, the simple-root sign splits every sector (`L: 10/10`, `Q: 15/15`, `matter: 64/64`, `Higgs: 12/12`), NOT matter vs carriers or left vs right hand. Negating `e^{+-n_j}` gives `-V*(k)` (`err 1.58` vs `V_R`, `1.52` vs `V_R^{-1}`), NOT `RightHandIsBackward` (`1.1e-16` and `4.4e-16`).
- **P4 held:** `[e^h, e^{+-n_j}] = 0` (`0` errors across all 20 Higgs roots in A and 12 in B), and `cos omega = cos m cos phi` holds across `50` random 3D momenta to `1.22e-15`.
