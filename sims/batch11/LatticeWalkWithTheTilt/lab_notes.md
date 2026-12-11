# B1 `LatticeWalkWithTheTilt`: E12 real-root walk with the tilt kept

Date: 3 Dec 2026. Folder `sims/batch11/LatticeWalkWithTheTilt/` (`run.py`, `results.json`, `out.txt`, `lab_notes.md`). Exact integers for root generation and orbits; sparse float64 / `scipy.sparse.linalg` with residuals for spectra and time evolution. No Lean, registry, git. Exploration: a lead, not a result.

Reuses (imported, unedited): `sims/batch9/lib_batch9.py`, `sims/run1842/run.py` conventions (split basis `(e_1..e_8, n_1..n_4)`, `T_1..T_4`), `sims/run1844/run.py` (`C = J/2 - 1`, `GAIN`, `rings`).

## Searched first
- `registry.py find "tilt"`: 51 records (mostly observer tilt `BOT-119`, `CRY-265..268`; `CRY-1024` notes the lattice's own `T_j` moves `alpha + m n_k` (`k != j`) to `W alpha + m theta + ...`, leaving only 0.425, 0.253, 0.25 in E8 root + place at `|m|=1,2,3`).
- `registry.py find "window"`: generic; `registry.py find "real roots"`: `CRY-304` (real root lockouts E11..E24), `CRY-1025` (`M` real roots `5544, 133182, ...`).
- `seen.py "LatticeWalk"`, `seen.py "isotropy"`: `CRY-1024` (run 1844, dropped tilt), `CRY-1026` (run 1845), `CRY-1029` (run 1848).
- NOT found on record: the unitary walk `U` on real roots of E12 in a height window (or boundary-free BFS) with the tilt kept (`psi'(r, j) = sum_k C_{jk} psi(T_j^-1 r, k)`), its orbit structure, spectrum on the closed core, 1-day and 30-day amplitude leakage out of the E8-root sector, and whether ring 22 (`+-gamma`-like) stays isotropic with the tilt.

## Tested (exact operator; guess extending CRY-1024)
States: real roots `r` of E12 (`<r, r> = 2`) with simple-root height `h(r) = sum_{i=1}^{12} r_i` in `|h| <= H`, paired with link wire `j in {1, 2, 3, 4}`: `|r, j>`.
One-tick operator (guess extending CRY-1024 with the tilt kept):
`psi'(r, j) = sum_{k=1}^4 C_{jk} psi(T_j^{-1} r, k)`, where `C = J/2 - 1`.
Because `C^T C = I_4` and each `T_j` permutes the real roots of E12, `U` is unitary on `ell^2(RealRoots(E12) x {1..4})`.
Also compute boundary-free evolution (exact dynamic support BFS from initial state `|r_0, k>`) so window-boundary escapes never corrupt 1-day (30 ticks) or 30-day (900 ticks) leakage or ring-22 isotropy.

## Predictions (written BEFORE running)
1. **Window & orbits:** No finite height window `|h| <= H` is closed under `T_1..T_4`, because `T_j` has infinite order (`T_j^30 = E(n_j, -b)` shifts height quadratically) and a single `T_j` on `alpha` shifts height by `g(alpha) * h(n_j)` (`h(n_j) in {-30..-33}`). Expect nonzero boundary escape fraction per tick (roughly 15%–50%), and expect any closed connected piece inside `|h| <= H` to be small or empty (possibly trivial if no root has `g = 0` everywhere on its W-orbit, or only E7/A-subsystems if any exist — check explicitly!).
2. **Spectrum:** On the infinite root graph, `T_j` have infinite order so the spectrum is continuous on the unit circle; on a truncated/closed component, eigenvalues lie on `|lambda| = 1`.
3. **E8-root sector leakage:** Because `T_j^30(e + m n_k)` shears labels by `-<m, n_j> b` and `T_k T_j` (`k != j`) adds `theta` (immediately leaving `E8 roots + L` with amplitude `1/2` after 2 ticks even for `m = 0`), expect the share of amplitude in the E8-root sector (`l = 0` or `e_root + m`) to drop sharply within 1 day (30 ticks) — likely well below CRY-1024's 25%–43% single-step projection — and continue leaking with day count toward 0 (linearly in initial days or faster because `E8` norm grows quadratically per `CRY-1022`).
4. **Ring 22 (`+-gamma`-like, kind W in A, Higgs_10_6 in B, gains +1, -1):** By hand, `T_j alpha_0 = alpha_1 + n_j`, and then `T_j(alpha_1 + n_j) = alpha_0` (returns to place 0!) while `T_k(alpha_1 + n_j) = alpha_0 + theta + n_j` (`k != j`), picking up `theta` instead of `n_j - n_k`. Thus even ring 22 leaves `E8 roots + L` after 2 ticks; expect its spatial `(n_1..n_4)` variance / spread to deviate from CRY-1024's isotropic `1/2` cube-side/tick cone (or lose the `E8`-root amplitude).

## Results
- **Window `|h| <= 51` (`N_S = 21,042` real roots, `4 N_S = 84,168` DOFs; `results.json`):** All `240/240` E8 roots sit in `S` (max E8 height `29`). Every tick escapes `S` with probability `25320 / 84168 = 0.300827` (`dh` in `[-18,18]` to `[-27,27]`). Closed core inside `S` = `0` roots (peeled in 11 steps); `671` connected components in `S`, largest `19,696` roots. No E8 W-orbit has `g = 0` identically (`e8_zero_g_orbits = []`).
- **Spectrum & localized `-1` modes (`check_modes.py`):** Largest component truncated `U_lc` has 6 unit-magnitude eigenvalues `-1.0` (`|eig| = 1.0`, phase `3.141593`) plus `0.870551`. The `-1` modes sit on the 12 roots `{n_i - n_j}` (`e8_root_count = 0`, purely in `L`), using wires `k not in {i, j}` where `T_k(n_i - n_j) = n_i - n_j`. Projected return `<psi0 | U_win^t | psi0>` on E8 place 0: `0` for `t >= 1` on `ring0_Q` (`sum |c_t|^2 = 1.0`), `c_{2k} = (-1/2)^k` on `ring22_W` (`sum = 4/3`, continuous band), `c_{5k} = (-1/2)^k` on `ring_f0` (`sum = 4/3`).
- **Boundary-free exact evolution (`results.json`, `out.txt`):**
  - `ring0_Q`: at `t=1` `anyplace_e8 = 1.0`; at `t=15` (`norm2 = 1.0`), `place0 = 0.0`, `anyplace_e8 = 0.003807` (`14,907` roots, `uniform_N`) and `0.015684` (`29,630` roots, `link0`).
  - `ring_e`: at `t=10`, `anyplace_e8 = 0.000004` (`3,159` / `4,696` roots).
  - `ring_f0`: at `t=15`, `place0 = 0.160130`, `anyplace_e8 = 0.230540` (`uniform_N`); `0.163425`, `0.284279` (`link0`).
  - `ring22_W`: at `t=15`, `place0 = 0.0`, `anyplace_e8 = 0.003016` (`uniform_N`); `0.006135` (`link0`).
- **Window `S` 1 day (`t=30`) & 30 days (`t=900`):** Escape empties `S`: `t=30` `norm2 = 0.0000` (`ring0_Q`, `ring_e`, `ring22_W`) and `0.0124` (`ring_f0`), conditional `e8_cond = 0.0064`, `0.0000`, `0.2916`, `0.0414`; `t=900` `norm2 <= 2.16e-107` and `e8_cond = 0.0000`.
- **Ring 22 isotropy with tilt (`t=15` exact BFS):** `uniform_N` retains isotropic `L`-covariance eigenvalues `[1.434, 1.434, 1.434]` (`in_e8_root = 0.003016`, `mean_<e8,e8> = 68.1334`), whereas `link0` (`[1.17632, 1.48436, 1.48436]`) and `antisym_space` (`[1.1715, 1.55959, 1.55959]`) are anisotropic (`2:1` axis vs transverse). Exact 2-tick check: `T_j(T_j r0) = r0`, while `T_k(T_j r0) - r0 = theta + n_j` (`k != j`, `<e8, e8> = 2`).

## Slips & Limits
- Boundary-free exact BFS blows up exponentially (~`4^t`) and stops around `t = 13..18` (`~140k..385k` roots), so `t = 30` and `t = 900` E8-leakage numbers are window-conditioned (`S`, `|h| <= 51`) rather than boundary-free.
- Prediction 4 said ring 22's spatial variance would deviate from isotropy; in fact for the `S_4`-symmetric `uniform_N` coin input it stays `[1.434, 1.434, 1.434]` despite losing `99.7%` of E8-root weight, whereas single-link (`link0`) and `antisym_space` initial states are anisotropic.
- Operator `U` is a guess extending `CRY-1024`'s `C = J/2 - 1` onto `T_1..T_4` with the tilt kept; no mass term or spin-flip swap is present.
