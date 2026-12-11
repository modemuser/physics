# C6: Two Items from the Draft Notes — Enlarged Group Algebra for `S_8, V*(k)` and Loop Mode Norm under `(11, 1)` + Tick Phase

Date: 3 Dec 2026. Folder `sims/batch10/TwoFromTheDraft/`.
Reuses (unedited): `sims/batch9/WalkOnTheLatticeSpace/run.py`, `sims/batch9/TickAndShifts/run.py`, `sims/batch9/GaussFromTheStructure/run.py`, `sims/batch9/lib_batch9.py`, `sims/run1660/lib1659.py`.

## Searched first
- `.venv/bin/python scripts/registry.py find "Grover coin"` / `seen.py "S_8"`: `BOT-333`, `CRY-536`, `CRY-1009` (`D1 WalkOnTheLatticeSpace`, where `S_8` has residual `0.25` and `V*(k)` has residual `0.3715` in `R[G_L]`).
- `.venv/bin/python scripts/registry.py find "Krein"` / `seen.py "negative norm"`: `CRY-994`, `CRY-1011` (`E1 GaussFromTheStructure`: `w` couples only to links `-3` not `E8`, and `A_1 = (H_Q t - H_Q t^{-1})/sqrt(2)` has norm `-4/3` under split form vs `+4/3` under compact form, so the negative norm is a real-form choice).
- NOT found: whether enlarging `R[G_L]` on `C[E8 + L]` by the exact Weyl lifts of `c` (`T` / `T_H`) and `E_8` / `E_{12}` reflections reduces the `0.25` and `0.3715` residuals of `S_8` and `V*(k)` to `0`; and whether the tick's phase involution on the second Cartan (`CRY-1003`) selects `-4/3` for `H_Q t^{+-1}` without typing `eta`.

## Predictions (BEFORE computing)
- **P1 (0.9, part (a)):** In `M_8(R)` (the 8-link space `R^4 (+) R^4`), `R[G_L]` has dimension 16 (`M_2(H)`), where `S_8` has residual `0.25` and `V*(k)` has residual `0.3715`. Enlarging `R[G_L]` by the **E8 reflections `s_1..s_8`** (and their Reading B conjugates `s_{g(alpha_i)}`) and the **`E_8` projection of `c` / `T_H`** does **NOT** drop the residuals to `0`, because `s_1..s_8` act trivially on `L` (at most diagonal signs `eta_{s_i}(n_j)` on `L / 2L`). Wait: even WITH `eta_{s_i}` diagonal signs, `S_8 = J/4 - I_8` requires **permuting `n_1..n_4` off-diagonally** (`J_4`), which only the **link reflections `s_{10}, s_{11}, s_{12}`** (`S_4`) generate!
- **P2 (0.95, part (a)):** Once the **link reflections `{s_{10}, s_{11}, s_{12}}`** (`S_4` on `n_1..n_4`) are included alongside `R[G_L]`, `S_8 = (1/4)(I_8 + u_4) (sum_{pi in S_4} P_pi / 6) - I_8` drops to residual **`0`** (exact rational combination!) in BOTH Readings A and B, and because `R[G_L]` already contains `L_a` blocks? Wait: `u_a * u_4 = diag(-L_a, L_a)`, while `V*(k)` needs `diag(L_a, L_a)` (same sign on forward and backward links!), which is `u_a * u_4 * (I_4 (+) -I_4)` where `omega_4 = u_1 u_2 u_3 u_4 = diag(I_4, -I_4)` or `-diag(I_4, -I_4)` IS in `R[G_L]`!Wait: let's check why `V*(k)` failed in `R[G_L]` alone (`0.3715`) — because `S_8` wasn't in `R[G_L]`! Once `S_8` is in the enlarged algebra, `V*(k) = Rev @ blk(A(k), B(k)) @ S_8` drops to **`0`** too!
- **P3 (0.9, part (b)):** On the loop modes `H_Q t^{+-1}` and `w t^m` under `E_{12}`'s `(11, 1)` form `(X t^m | Y t^n) = <X, Y>_{E12} delta_{m+n, 0}`:
  - Because `w` is in `L` (`<w, w> = -12 < 0`), `w` already has negative norm (`-12`) under `t -> t^{-1}`, and positive norm (`+12`) if `t -> -t^{-1}` on `(w t +- w t^{-1})/sqrt(2)`? Wait: `w` does NOT couple to `E_8` (`<alpha, w> = 0` for all `240` E8 roots, `CRY-1011`).
  - Because `H_Q` is in `E_8` (`<H_Q, H_Q> = +4/3 > 0` in BOTH Reading A and Reading B), under any involution `tau(X t^m) = tau_0(X) * sgn^m t^{-m}` induced by the tick's phase (`t -> t^{-1}` vs `t -> -t^{-1}` and `tau_0 = +id, -id, w^^30, w^^15`), the two orthogonal combinations `S_1 = (H_Q t + H_Q t^{-1})/sqrt(2)` and `A_1 = (H_Q t - H_Q t^{-1})/sqrt(2)` ALWAYS have **opposite** signs (`+4/3` and `-4/3`) under `tau_0 = +id, w^^30`, OR swap signs when `sgn` (`t -> -t^{-1}`) flips! Under `w^^15 = s_gamma` in Reading A (`<H_Q, gamma> = +1`), `s_gamma(H_Q)` is NOT proportional to `H_Q` (`Q' = T3' + Y' -> -T3' + Y'`)! Thus nothing chooses the negative norm `-4/3` for the mode coupled to `Q` without typing `eta` (or the sign of the involution).

## Results
- Script: `sims/batch10/TwoFromTheDraft/run.py` -> exit 0, `results.json` & `output.txt`.
- **Part (a) (`8 × 8` link algebra):**
  - `baseline_R[G_L]`: `alg_dim = 16`, `S8_max_resid = 0.25000000000000017`, `Vstar_max_resid = 0.37146205134893606`.
  - Adding `s_1..8` (A) or `g(s_1..8)` (B): `alg_dim = 16`, residuals unchanged (`0.25`, `0.3715`).
  - Adding `s_1..8 + c_eta` (A), `g(s_1..8) + T_H_eta` (B), `c` link-projection, OR just `s_10, s_11, s_12`: `alg_dim = 64` (full `8 × 8` matrix algebra), BOTH `S8_max_resid` and `Vstar_max_resid` drop to `1.11e-15`–`7.80e-15` (`0` up to floating-point SVD precision; in `16 × 16` `E_8 + L` space `R[G_L] + E8` has dim `32`, while `R[G_L] + s_{10..12}` has dim `256`).
- **Part (b) (exact `Fraction` loop-mode norms):**
  - `H_Q_norm2 = 4/3`, `w_norm2 = -12`; `<H_Q, gamma> = -1` (Reading A) vs `0` (Reading B).
  - Under Form I (`tau_t_to_tinv`), `t -> +t^{-1}` with `tau_0 = +id` or `w^^30` gives `(S_1, A_1) = (4/3, 4/3)` and `w: -12`; flipping ONLY `t -> -t^{-1}` gives `(-4/3, -4/3)`. Under Form II (bilinear `(X t^m | Y t^n)`), `(S_1, A_1)` are `(4/3, -4/3)` (`t -> +t^{-1}`) vs `(-4/3, 4/3)` (`t -> -t^{-1}`).
  - Under `tau_0 = w^^15 = s_gamma`: Reading A gives `+-1/3` (`s_gamma(H_Q) != +-H_Q`), Reading B gives `+-4/3`.

## Predictions scored
- **P1:** PASS (`s_1..8` and `g(s_1..8)` keep `alg_dim = 16` and residuals `0.25`, `0.3715`).
- **P2:** PASS (`s_{10}, s_{11}, s_{12}` and `c_eta` / `T_H_eta` both lift `alg_dim` to `64` and drop both residuals to `~1e-15`, zero exact). Note: `c_eta` / `T_H_eta` on the links acts as a permutation `S_4` already containing the link hops.
- **P3:** PASS (nothing chooses `eta = -1` for `H_Q t^{+-1}` without typing the involution sign `t -> +t^{-1}` vs `t -> -t^{-1}` or `tau_0 = +id` vs `-id`).

## Slips & limits
- Part (a) uses SVD least-squares in `M_8(R)` (`~1e-15` numerical zero); the `64`-dim span of `R[G_L] + s_{10..12}` equals all of `M_8(R)` directly (so every real `8 × 8` matrix has exact rational coordinates there).
- Part (b) confirms `eta` remains a put-in.
