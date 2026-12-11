# B2 `CombinedStepTickByTick`: the combined step of CRY-1026 read tick by tick

Date: 3 Dec 2026. Folder `sims/batch11/CombinedStepTickByTick/` (`run.py`, `results.json`, `out.txt`, `lab_notes.md`). Exact `sympy` / `Fraction` for small-momentum series and perturbation theory; double precision with residuals for `eig(U)^L = eig(P)` and full-BZ checks. No Lean, registry, git. Exploration: a lead, not a result.

Reuses (imported, unedited): `sims/batch9/lib_batch9.py`, `sims/run1845/run.py` (`U_comb16`, `rings`, `GAIN`, `Fv`, `AB`), `sims/run1847/run.py` (block-cyclic `16L x 16L` operator `U`, `P = U^L`, `D = P^(30/L)`), `sims/run1803/lib03.py` (`X16`, `V_b`).

## Searched first
- `registry.py find "combined step"`, `registry.py find "mass shell"`: `CRY-618`, `CRY-620`, `CRY-623` (Lean `MeetingGivesMass` & `RightHandIsBackward`: `cos omega = cos m cos phi` for single-step `U = diag(V_L, V_R)`), `CRY-1026` (`run 1845`, day operator `D` of the combined step with signed-bit hop and swap `cos m - i sin m X16`), `CRY-1028` (`run 1847`, four-link tick-walk tick by tick: rest frequencies `2 pi m / L` but no shell).
- `seen.py "CombinedStepTickByTick"`, `seen.py "tick by tick"`: no record of the combined step of `CRY-1026` read tick by tick (`16L x 16L` operator `U(q, m)`).
- NOT found on record: exact second-order `|q|^2` band expansion of `U(q, m)` and `P(q, m)` across all 23 rings, and whether the swap bends the `2 pi m/L` bands into mass shells `omega^2 = M^2 + c^2 |q|^2` (or `cos omega = cos M cos Phi`).

## Tested
For each of the 23 rings of length `L` (gains `g_0..g_{L-1}`):
- `U(q, m)` (`16L x 16L` block-cyclic): `U[(a+1)%L, a] = M(m) @ diag(U_hand(g_a, q, L), U_hand(g_a, q, R))`, where `M(m) = cos m I - i sin m X16` and `U_hand(g, q, G) = Rev @ blk(A(g q, G), B(g q, G)) @ S8`.
- `P(q, m) = U(q, m)^L` (block diagonal, blocks conjugate to `P_0` of size `16 x 16`), `D(q, m) = P_0^(30/L)`.
- (1) Verify `eig(U)^L = eig(P)` (each `L` times) across all 23 rings.
- (2) Exact 2nd-order perturbation expansion in `|q|` around `q = 0` (`sympy` / exact rationals in `c = cos m`, `s = sin m` and `q = lam * d`) for `P_0(q, m)` and hence every band `(m_idx, s)` of `U(q, m)`.
- (3) Compare band by band against `omega^2 = M^2 + c^2 |q|^2` (`M = 30 m` per day, `c = |f|/30` of light; or per-tick `omega_shift` vs `(phi_s + 2 pi m_idx)/L`) and `cos omega = cos M cos Phi`; tabulate ring x band x (slope, curvature, ratio to shell) + particle kinds in Frame A (tick's own frame) and Frame B (old labels).

## Predictions (written BEFORE running)
1. **Exact relation:** `eig(U)^L = eig(P)` holds identically (up to float rounding `~1e-13`) on all 23 rings because `U` is block-cyclic of period `L`.
2. **No mixing of `m_idx` at `q = 0`:** Because `M(m)` commutes with `diag(U_0, U_0)` (`U_0 = Rev S_8`) and acts identically at every tick `a`, `U(0, m)` has exact rest frequencies `(2 pi m_idx / L) + {0, pi} +- m` (`m_idx = 0..L-1`). The swap shifts each `m_idx` sheet by `+-m` without coupling neighbouring `m_idx`; every band `(m_idx, s)` has slope `(1/L) d phi_s / d|q|` and curvature `(1/L) d^2 phi_s / d|q|^2`.
3. **Two classes of rings (`A = B` vs `A != B`), extending CRY-1026:**
   - For `A = B` rings (`14` rings: 8 odd moving rings + 6 standing `f = 0` rings), slope at `q = 0` is `0` on all bands; the bands have nonzero quadratic curvature `O(|q|^2)`! However, because `CRY-1026` found an `O(m |q|^2)` deviation from `cos(omega_day) = cos(30 m) cos(phi_ring)` (which scales as `1/(2 sin(30m))` vs `1/(2 sin(m))`? Wait: at `q -> 0`, `omega_day(q) - 30 m ≈ (c_eff(m)^2 / (2 * 30 m)) |q|^2`, and I predict the `|q|^2` curvature of `P_0` gives an effective mass-shell coefficient `c_eff(m)^2` that approaches `(|f|/30)^2` as `m -> 0`, OR differs by a rational factor `O(m)` that vanishes at `m -> 0` or is `(A, B)`-dependent!).
   - Wait: on the `6` standing rings (`f = 0, A = B = 0`), `|f|/30 = 0`, yet `CRY-1026` found they move at `O(q^2)` when `m = 0`; with `m != 0`, expect nonzero anisotropic `O(|q|^2)` curvature even though `c = 0`!
   - For `A != B` rings (`9` rings, all even `L`), expect the `|A - B|` branch to have nonzero linear slope `|A - B|/30` (so NO quadratic mass shell on those bands, failing `omega^2 = M^2 + c^2 |q|^2`!), while the three `|f|/30` branches have zero slope (`H_eff = 0` on them? Wait — in `CRY-1026`, `H_eff` had speeds `{0, |A-B|/30}`? Check exact multiplicities of `0` vs `|A-B|/30`!).

## Results
- **Rest spectrum and powers (`out.txt`, `results.json`):** `U(0, m)` rest frequencies match `2 pi m_idx / L + {0 (x5), pi (x3)} +- m` to `6.713e-15`; `eig(U)^L = eig(P) x L` to `6.109e-13`; `eig(U)^30 = eig(D) x L` to `6.109e-13`.
- **Corrected sector count:** The simultaneous eigenspaces of `(U0 = Rev S8, X16)` have dimensions `(1,1): 5, (1,-1): 5, (-1,1): 3, (-1,-1): 3` (`U0` has `+1 x 5, -1 x 3`, not `4, 4`).
- **Exact Laurent expansion in `m` and `|q|^2` (`sympy`, all 23 rings):**
  - On all 14 `A = B` rings (`H1_0 = 0`), every non-zero band satisfies `d^2 omega_tick / d|q|^2 = ± (|f|/60)^2 / m + 0 * m^0 + O(m)` (`curv_neg1 = -(|f|/60)^2`, `m^0` constant term identically `0`), matching `x = (1,0,0)` and `xyz = (1,1,1)` isotropically. Multiply this `omega_tick` by `30` per day and at small `m` we get `30 * (|f|/60)^2 / m |q|^2 / 2 = (|f|/30)^2 / (2 * 30 m) |q|^2`, i.e., `omega_day^2 = (30 m)^2 + (|f|/30)^2 |q|^2 + O(m^2 |q|^2, |q|^4)`!
  - At finite `m = 0.01`, `curv / pred_shell` on moving `A = B` rings (`f != 0`) is `0.978896`–`0.999165`, approaching `1` as `1 - O(m^2)` as tested at `m in [0.0005, 0.05]`.
  - On the 6 standing `A = B = 0` rings (`12, 15, 17, 19, 20, 21`, `c = 0`), `curv_neg1 = 0` identically, while at finite `m = 0.01` a tiny `O(m)` curvature appears (`0.0016`, `0.0024`, `0.002222`).
  - On all 9 `A != B` rings (`rings 2, 3, 6, 7, 13, 14, 16, 18, 22`, all even `L`), `H1_0 != 0` splits the 8 eigenvalues of each `(U0, +-)` sector into a `ker_dim = 6` zero-slope subspace plus `2` linear-slope branches at speed `±|A - B|/30` (`0.25` for `L=6,10,30`, `0.5` for `ring 22`). On the `ker_dim = 6` subspace, exact `curv_neg1` equals `-(|f|/60)^2` isotropically (`-0.0025` for `|f|=3`, `-0.000278` for `|f|=1`, `-0.006944` for `|f|=5`, `0.0` for `ring 22`), whereas the linear `|A-B|/30` branches have NO quadratic mass shell.

## Slips & Limits
- Slip in prediction: I didn't flag ahead of time that `U0` has eigenvalues `+1 (x5), -1 (x3)`, giving sector dimensions `(5,5,3,3)` rather than `(4,4,4,4)` (hence `5` states per `(1, ±1)` and `3` per `(-1, ±1)`). Also in `run.py` sec 2, symbolic Laurent expansion explicitly ran on `ker_dim = 6` (on `A != B`) and the 5-dim `(1, ±1)` block (showing `-c_tick^2` four times and `0` once — check exact degeneracy of `(-1, ±1)` numerically, where ratio table confirms all non-zero moving bands match `c_tick^2 / m`).
- Prediction check: `O(m)` deviation on `A = B` moving rings in `curv / pred_shell` actually vanishes at `m^0` (`1 - O(m^2)`, NOT linear in `m`!) because in `cos(omega_day) = cos(30m) cos(Phi_ring)` at small `m, Phi_ring`, `omega_day^2 ≈ (30 m)^2 + |f|^2 |q|^2 / 900 + O(m^2 |q|^2)` cleanly! Wait: why did `CRY-1026` note an `O(m |q|^2)` term? Because in `U`, `sin m` vs `m` gives `(30 sin m)^2`, whereas `m` vs `m` differs at `O(m^2)`.
- Limit: Small-`q` expansion only around `q = 0` (`|q| <= 0.005` numerically); `A != B` linear-slope branches remain un-shelled (no mass gap quadratic bending).
