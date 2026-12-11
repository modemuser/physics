# Lab notes: B12 `TheFourSU3sAndTheTrinification`

## Search first (before computing)
1. `.venv/bin/python scripts/registry.py find "trinification SU3 quad"` and `.venv/bin/python scripts/seen.py trinification SU3 quad`:
   - `CRY-423`, `CRY-437`, `CRY-174` (none directly covering the `A2^4` quad count).
2. `.venv/bin/python scripts/registry.py find "four SU3 orthogonal A2 family"` and `.venv/bin/python scripts/seen.py A2 orthogonal family`:
   - `MAP.md:149` / `CRY-1054` (and `sims/run1857/lab_notes.md`, `sims/run1857/p3.py`, `p4.py`, `quads.pkl`): `E8` has `11200` sets of four orthogonal `A2`s; `C_A` and `C_B` are not orthogonal and generate `D4`; exactly one `A2^4` quad contains the old colour (`C_B`) and the carrier family `A2` among copies `1..3`, with its other two factors being `±α_2` (actually let's check both `α_2`-like / left-like and fourth-copy `e^c, ν^c` vs `γ`).

## Test and predictions (written before running)
Reuse `sims/run1857/common.py` and `sims/run1857/quads.pkl` (`11200` quads).
1. **Prediction P1 (quad count & `C_B + fam` quad)**: Total `A2^4` sub-root-systems in `E8` = `11200`. Exactly `1` quad `Q_old` contains both old colour `C_B` and the copy `1..3` carrier family `A2`; its other two `A2` factors are left-like (one containing `±α_2` or weak-like, let's verify exact roots) and right-like (fourth-copy `e^c, ν^c`).
2. **Prediction P2 (`SU(3)^4` decomposition)**: Under `SU(3)^4` for any `A2^4` quad (since the index is `9` and `E8` has no roots orthogonal to `A2^4`), the `248` decomposes into `4 × 8 = 32` adjoint states (`8` Cartan + `24` roots with `0` nonzero `ℤ_3^4` triality classes) plus `216` roots in `8` irreps of dimension `27` (four conjugate pairs `(t_1, t_2, t_3, t_4) ∈ ℤ_3^4` and `(-t_1, -t_2, -t_3, -t_4)` with three nonzeros and one `0`, `27` roots each, `8 × 27 = 216`). In particular, `Q_old` gives an explicit trinification-like `3 × 3 × 3 × 1 + ...` breakdown on old particle names.
3. **Prediction P3 (`C_A` quads and `C_A` + `C_B`)**: `C_A` and `C_B` are not orthogonal (`24`-root `D4`), so `0` quads contain both (`run1857/p4.py` confirms `0`—wait: `run1857/p4.py` prints `both`; let's check carefully!). Among the `40` quads containing `C_A`, check how many contain the `1..3` family `A2` (`0` or `4`?), how many contain `±γ` (where `W^15 γ = -γ`) or `±α_2`, and their `SU(3)^4` decompositions.
4. **Prediction P4 (`W` and `H` actions)**: Neither `W` nor `H` keeps any of the `11200` `A2^4` quads (`0` fixed by `W`, `0` fixed by `H`), and on the quads containing `C_A` (or `Q_old`) the orbits of `W` and `H` have sizes dividing `30` (such as `5`, `6`, `10`, `15`, `30`).
5. **Failure condition**: Quad enumeration disagrees with `11200` or `248 ≠ 32 + 216` under `ℤ_3^4`.

## Both frames
- Frame A: `C_A` (`W^10 = 1` clock-3 `A2`), five-ring/turning structure (`γ` with `W^15 γ = -γ`).
- Frame B: `C_B` (`H^10 = 1` old-colour `A2`), `α_2`, carrier family `A2` among copies `1..3`.
- Neutral on which frame is physical.

## Observed results (`run.py`, exact integer arithmetic over `quads.pkl`, exit 0)
- **Counts confirmed (`P1`)**: `1120` `A2` sub-root-systems and `11200` orthogonal `A2^4` quads in `E8`. `C_A` (`905`) and `C_B` (`0`) have pairings `{-1: 12, 0: 12, +1: 12}` (generate `D4`), so `0` quads contain both `C_A` and `C_B`.
- **Unique `Q_old = (0, 47, 468, 1091)` (`P1` confirmed)**: Exactly `1` of `11200` quads contains both `C_B = 0` and the copies-`1..3` carrier family `A2 = 1091`. Its other two factors are `47` (Left-like, containing `±α_2` / `W_boson` + copy `±4` `(e, ν)`) and `468` (Right-like, containing copy `±4` `(e^c, ν^c)` + `2` `other_triplet_or_10_6` roots).
- **`SU(3)^4` decomposition (`P2` refined: `8 × 27`, not `4 × 27`)**: Under `ℤ_3^4`, `248` splits into `4 × 8 = 32` adjoint (`8` Cartan + `24` roots in `(0,0,0,0)`) plus `8` representations of dimension `27` (`4` conjugate pairs `27 ⊕ 27bar`, total `216` roots): `[0,1,1,1] (1,3,3,3)` (`3` generations of `e, ν, e^c, ν^c` antimatter + `12` Higgs `10_6` + `3` room carriers) and conjugate; `(3,1,3bar,3)` + `(3bar,1,3,3bar)` (`u^c, d^c` copies `1..3` + `other`); `(3,3,1,3bar)` + `(3bar,3bar,1,3)` (`u, d` copies `1..3` + `other`); and `(3,3bar,3,1)` + `(3bar,3,3bar,1)` (copy `4` quarks/antiquarks + `leptoquark_3_2`). Note the `QUEUE.md` prompt text wrote `"216 = 4 x 27 ... check"`: exact enumeration shows `216 = 8 × 27 = 4 × (27 + 27bar)`.
- **`C_A` quads (`P3`)**: `40` quads contain `C_A`, of which `0` contain `fam` (`1091`), `0` contain `C_B`, `10` contain `±γ` (`W^15 γ = -γ`), and `10` contain `±α_2`. Sample `(51, 353, 528, 905)` has `51 = ⟨α_2, γ⟩` (`L/Lbar/W` in Frame A), `353 = right-like (e^c, ebar, ν^c)`, `528 = all 6 roots nu^c/singlet`, `905 = C_A (gluon)`, decomposing identically as `32 + 8 × 27`.
- **Turn actions (`P4` confirmed with divisor structure)**: Neither `W` nor `H` preserves any of the `11200` quads (`fixed_W = fixed_H = 0` for `k = 1, 2, 3, 6`), while `W^5` and `H^5` each fix `10` quads (`2` orbits of size `5`), `W^10`/`H^10` fix `40` (all `C_A`/`C_B` quads), and `W^15`/`H^15` fix `1120`. Over all `11200` quads, both `W` and `H` have orbit-size histogram `{5: 2, 10: 3, 15: 74, 30: 335}`. `W` orbits on the `40` `C_A` quads and `H` orbits on the `40` `C_B` quads both partition as `[5, 5, 10, 10, 10]`; `Q_old` has `H`-orbit size `5` (hitting `fam` once) and `W`-orbit size `30`.

