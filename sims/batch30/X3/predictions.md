# Predictions for X3 (Class C in full)

Written BEFORE writing or running `sims/batch30/X3/run.py`.

## Context
Canonical Class C of `CRY-1704` (`sims/run1968/out.txt` lines 134–159, Lean `M3`):
- Mirrors `1~2` and `3~4`, left place `X`, joining root `v` on `LB0(1X)`, amounts `a` on `LB0(12)` and `b` on `LB0(34)`.
- Kept generations `(Q, u^c, e^c)`: `[(1~2), (3~4), X]`. Kept five-bars `(d^c, L^-)`: `[12, (1X~2X), 34, (3X~4X)]`.
- `U_C = [[-I*a, 0, -sqrt(2)*v/2], [0, -I*b, 0], [-sqrt(2)*v/2, 0, 0]]`
- `D_C = [[0, -I*b, -sqrt(2)*I*v/2, 0], [0, 0, 0, I*a], [b, 0, -a, 0]]`

## Specific falsifiable predictions before running
1. **Exact `3 × 3` basis mismatch (mixing matrix `U_u^H U_d`) between Up and Down/Lepton:**
   - In `U_C U_C^H`, row `(3~4)` decouples completely with eigenvalue `b²`, leaving a `2 × 2` Hermitian matrix on `{(1~2), X}` with off-diagonal `i√2 a v / 2` and eigenvalues `m₁², m₂²` (`m₁² + m₂² = a² + v²`, `m₁ m₂ = v²/2`).
   - In `D_C D_C^H`, row `(3~4)` ALSO decouples completely with eigenvalue `a²`, leaving a `2 × 2` Hermitian matrix on `{(1~2), X}` with off-diagonal `+i√2 a v / 2` and eigenvalues `b²` and `a² + b² + v²/2`.
   - **Predict:** `U_u^H U_d` is strictly **block-diagonal (`2 × 2` mixing on `{(1~2), X}` ⊕ `1` on `(3~4)`)** — i.e., zero CKM mixing with the decoupled middle generation `(3~4)`, and exact closed-form `|V_{12}|²` in `(a, b, v)`! (Wait: check signs of off-diagonal entries of `U_C U_C^H` and `D_C D_C^H` to see if the `{(1~2), X}` angle difference cancels or differs by `a² vs b²`!)
2. **Neutral `40 × 40` table with Class C mirrors (`1~2, 3~4`) + mover amounts vs `10` seen by `Z`:**
   - Let's build the exact `40 × 40` neutral colourless matrix (`20` `L0/LB0` + `20` `MOV` from `M5`) AND restrict to the Class C amounts (`LB0(12)=a, LB0(34)=b, LB0(1X)=v` plus mirror movers `N_{1>2}=m1, N_{3>4}=m2` and/or joining mover `N_{1>X}=mv`).
   - Also check the `2 × 2`-sector decomposition of the `40` states under `n_{1~2}` and `n_{3~4}`!
   - **Predict:** On the full `40 × 40` with ONLY `(a, b, v)` on `LB0(12, 34, 1X)` (only `3` Higgs pairs vs all `10` in `M5` which gave rank `36`), rank will be **≤ 28** (`≥ 12` zero modes); adding the mover amounts `(m1, m2)` will raise the rank, and projecting to kept sectors / `10` `Z`-coupled pairs will expose strictly how many states stay light vs the `10` `Z`-paired neutral states (`L0_proj_rk` vs `pure_L0_null`).
3. **Class C placements against `W^6`'s `5`-cycle on the ring of 5:**
   - Compute `W^6` explicitly on `PN = ['1','2','3','4','X']` (it acts as a `5`-cycle, defining `5` adjacent/neighbour pairs `d = ±1 mod 5` and `5` non-neighbour pairs `d = ±2 mod 5`).
   - Enumerate all `60` Class C triples `(M1, M2, J)` (`M1, M2` disjoint pairs, `J = {left_place, elem of M1 or M2}`) and classify each by `(M1_adj, M2_adj, J_adj)`.
   - **Predict:** All `60` Class C configurations split into symmetry classes under the dihedral `D₅` symmetry of the `W⁶` `5`-cycle, with uniform spectral properties across all `60` (`CRY-1704`) EXCEPT distinguished by `D₅` edge/chord type (`(M1, M2, J)` neighbour/non-neighbour counts, e.g. `10` or `20` each across `4` or `6` `D₅`-orbits of `(±1, ±2)` types!).
