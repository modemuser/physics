# Run 2256: The odd half D = W - W^-1 under W <-> W^-1, D4 triality flow, census rungs, and heat reading (Parts 3 and 4)

## Search before writing
- `python3 scripts/registry.py find Landauer heat kT ln 2 phase fibre`
- `python3 scripts/seen.py Landauer heat D4 triality W inverse`

What earlier records already hold:
- `BOT-269` (proven, textbook): any step collapsing `k` states to one needs at least `log2 k` tape entries; noted in second read that the counting half is on the map while Landauer's `kT ln 2` heat cost per bit is missing without a temperature.
- `CRY-1376` (by-hand): global dynamics is bijective; `kT ln 2` per mark/bit is a thermodynamic reading, not derived from the model without a thermal bath.
- `CRY-2045` (computed): fibres of a one-tick snapshot are uniform under equal a priori weight, with bijection on global states.
- `CRY-NEW-4`, `CRY-NEW-12`, `CRY-NEW-13`, `CRY-NEW-14`: 5-fold split `V_5 = V_(5,1) + V_(5,2)` with `K^2 = 5 P_5`; `Sigma` and `Lambda`; the `D4` 25-holon `C_ref44` bound state (`2T` cyclic triality flow); and the 240-root census (`r51/r52 in {phi^0, phi^(+-1), phi^(+-2)}`).
- What is NEW here: (a) systematic check of the odd half `D = W - W^-1` (eigenvalues `2i sin theta`) and whether `W -> W^-1` alters the `D4` triality flow of run 2254 or the 240-root golden rungs; (b) exact fibre growth on the `E_8` ball (`|x|^2 <= 8`) and zero-parameter Landauer-style bit counts and `kT ln 2` readings across phase/tick windows.

## Goal
1. Compute `D = W - W^-1` and verify exact invariance of `Sigma`, `Lambda`, `P1..P5`, `K`, `P5+`, `P5-` under `W -> W^-1` (reversed reflection order).
2. Test `W -> W^-1` and `D` against the `D4` `C_ref44` cyclic triality flow of run 2254 (`24` Hurwitz units `2T`, `192` shell edges).
3. Re-run the 240-root census (`V_(5,1)` / `V_(5,2)` golden rungs `phi^0`, `phi^(+-1)`, `phi^(+-2)`, `round`, `five_chi`) replacing `W` with `W^-1`.
4. Count the fibres of `split(x) = (m, s, c)` across `E_8` balls (`|x|^2 <= 0, 2, 4, 6, 8`) and tabulate exact missing bits `log2(fibre_size)` and Landauer heat reading `(kT ln 2) * bits` across four zero-parameter windows (one root hop in `E_8`, one root reach in phase `A_4`, minimal `A_4` covering ball, and run 2247's cut-and-project window). State plainly that `kT ln 2` per bit is a reading (temperature `T` is not derived from `E_8`).

## Predictions (written BEFORE running `run.py`)
- **P1 (Odd half `D = W - W^-1` and blindness of `Sigma`, `Lambda`, projectors):**
  `D` is skew-adjoint wrt `C_8` (`D^T C_8 = -C_8 D`) with exact eigenvalues `0` on `b` (`P_1`), `0` on `u_2` (`P_2`), `+-i sqrt(3)` on `V_3` (`P_3`), `+-i sqrt((5 + sqrt(5))/2)` on `V_(5,1)`, and `+-i sqrt((5 - sqrt(5))/2)` on `V_(5,2)`. Reversing the reflection order (`W_rev = W^-1`) leaves `b`, `u_2`, `P_1..P_5`, `K`, `P_{5,+-}`, `Sigma`, and `Lambda` strictly identical while flipping `D -> -D`.
- **P2 (`D4` triality flow of run 2254 under `W -> W^-1` and `D`):**
  The `C_ref44` coin depends only on the `E_8` root graph `PR == 1`, not on `W`, so the bound-state eigenspace is untouched by `W -> W^-1`. No non-identity power `W^k` (`k = 1..29`) preserves `D4`; the orthogonal projection `P_{D4} D P_{D4}` has rank 2 with eigenvalues `+-i, 0, 0`; and every odd moment `sum_{edges} psi_tri(u->v) <u, D v>^p` (`p = 1, 3, 5`, and likewise with `D|_{V_3}`, `D|_{V_{5,1}}`, `D|_{V_{5,2}}`) vanishes identically (`<u, D v>` takes identical multisets `{-1: 24, 0: 48, +1: 24}` on cyclic and reverse edges). Thus `W -> W^-1` does not flip or select the `D4` triality flow.
- **P3 (240-root census rungs `phi^0`, `phi^(+-1)`, `phi^(+-2)` under `W -> W^-1`):**
  All six `(r51, r52, rv4)` shells and rung counts (`20` at `0`, `100` at `phi^0`, `20` at `phi^(+-1)`, `100` at `phi^(+-2)`), as well as all causal types, Minkowski norms, `T`, and `s_perp` counts under `round`, remain invariant under `W -> W^-1`. Only the orientation / angular sense flips: `+72 <-> -72` deg on `V_(5,1)`, `+144 <-> -144` deg on `V_(5,2)`, `+120 <-> -120` deg on `V_3` (which swaps the `A_2` link coordinates `n_2 <-> n_3` if `Phi_5` is built from `W_rev r_1`, and reverses the cyclic ordering of `five_chi`).
- **P4 (Heat reading without phase):**
  Because `split(x) = (m, s, c)` is a bijection on `E_8` with fibre `s in (A_4 + k(m) g_{A4})`, the observer who knows only `m` within one root hop (`|x|^2 <= 2`) faces `21` phases over `m = 0` (`4.3923` bits), `10` over `10` points (`3.3219` bits), `5` over `20` points (`2.3219` bits, including `five_chi`), and `1` over `20` points (`0` bits), with uniform-point conditional entropy `~2.7246` bits (`1.8884 kT` on the `241`-ball, `2.7118` bits on the `240` roots) and uniform-spacetime mean `2.2389` bits (`1.5519 kT`). Pure phase windows `(A_4 + k g_{A4})` give `{0: 21, 1: 10, 2: 5, 3: 5, 4: 10}` at `|s|^2 <= 2` (`mean 3.1360` bits) and `{0: 1, 1: 5, 2: 10, 3: 10, 4: 5}` at covering bound `|s|^2 <= 6/5` (`mean 2.2575` bits). This `kT ln 2` per bit value is strictly a reading; temperature `T` is not derived.

## Results (from `out.txt`, `results.json`)

1. **Odd half `D = W - W^-1` and invariance under `W <-> W^-1`:**
   - Verified `W_rev == W^-1` (reversed reflection order): `b(W^-1) == b(W)`, `Sigma(W^-1) == Sigma(W)`, `Lambda(W^-1) == Lambda(W)`, `P1..P5`, `K`, and `P_{5,+-}` are strictly invariant, while `D(W^-1) == -D(W)`.
   - `D` is skew-adjoint wrt `C_8` (`D^T C_8 = -C_8 D`) with exact rational relations `D P_1 = 0`, `D P_2 = 0`, `D^2 P_3 = -3 P_3`, `2 D^2 P_5 = -5 P_5 - K`, and complex eigenvalues:
     - `b`: `0`, `u_2`: `0`,
     - `V_3`: `+-1.732051i` (`+-i sqrt(3)`),
     - `V_(5,1)`: `+-1.902113i` (`+-2i sin(2 pi / 5) = +-i sqrt((5 + sqrt(5))/2)`),
     - `V_(5,2)`: `+-1.175571i` (`+-2i sin(4 pi / 5) = +-i sqrt((5 - sqrt(5))/2)`).

2. **`D4` triality flow of run 2254 under `W -> W^-1` and `D`:**
   - The `C_ref44` bound-state subspace on `D4_ball_25` depends only on the `E_8` root graph `PR == 1`, not on `W`.
   - No power `W^k` (`k = 1..29`) preserves `D4` (`powers_Wk_preserving_D4 = []`).
   - Orthogonal projection `P_{D4} D P_{D4}` has eigenvalues `[+i, 0, 0, -i]`.
   - Over all `192` shell edges of `D4`, `<u, D v>` takes the **exact same multiset** `{-1: 24, 0: 48, 1: 24}` on the cyclic (`+psi_tri`) and reverse (`-psi_tri`) edges.
   - All odd pairings `<psi_tri, <u, Op v>^p>` (`p = 1, 3, 5`) vanish to `0.0` (`< 1e-12`) for `Op in {D, D|_{V_3}, D|_{V_(5,1)}, D|_{V_(5,2)}, W^{10} - W^{-10}}`. The triality flow is unchanged by `W -> W^-1`.

3. **240-root census golden rungs (`phi^0, phi^(+-1), phi^(+-2)`) and `round` under `W -> W^-1`:**
   - All six `(r51, r52, rv4)` shells and rung counts are **100% invariant** under `W -> W^-1`: `20` at `0`, `100` at `r51/r52 = 1 = phi^0` (`0.632456`), `10 + 10` at `phi^(-1)` (`0.743496 / 1.203002`) and `phi` (`1.203002 / 0.743496`), `50 + 50` at `phi^(-2)` (`0.390879 / 1.023335`) and `phi^2` (`1.023335 / 0.390879`).
   - All `round` causal counts (`82` null, `128` space-like, `10` time-like, `20` zero), Minkowski norms, own time `T`, and transverse separation `s_perp` are invariant.
   - What changes under `W -> W^-1`: the orientation axes `e_2 -> -e_2` on `V_(5,1)` and `f_2 -> -f_2` on `V_(5,2)` negate (reversing `+72 <-> -72` and `+144 <-> -144` deg), the cyclic order of `five_chi` reverses (`W^-1 chi_k = chi_{(k-1)%5}`), and the intertwiner `Phi_5`/`Pi_5` swaps links `n_2 <-> n_3` (rows `1 <-> 2` of `Pi_5` and `round`).

4. **Fibres and Landauer heat reading (plainly a reading; `T` is not derived from `E_8`):**
   - `E_8` balls `|x|^2 <= R^2`:
     - `R^2 = 0`: `1` pt, `1` spacetime `m`, `fibre(0) = 1`, `H(X|M) = 0.0000 bits` (`0.0000 kT`).
     - `R^2 = 2` (1-hop ball): `241` pts, `51` `m` (`{1:20, 5:20, 10:10, 21:1}`), `fibre(0) = 21`, `H(X|M) = 2.724582 bits` (`1.888536 kT`); unweighted over `51` `m` points: `1.648042 bits`. For the `240` roots alone: `51` `m`, `fibre(0) = 20`, `H(X|M) = 2.711767 bits` (`1.879654 kT`).
     - `R^2 = 4`: `2401` pts, `191` `m`, `fibre(0) = 51`, `H(X|M) = 4.203854 bits` (`2.913889 kT`).
     - `R^2 = 6`: `9121` pts, `431` `m`, `fibre(0) = 111`, `H(X|M) = 5.099409 bits` (`3.534641 kT`).
     - `R^2 = 8`: `26641` pts, `721` `m`, `fibre(0) = 171`, `H(X|M) = 5.854852 bits` (`4.058274 kT`).
   - Five chi fibre (`m = (-1, -1, -1, 0)` in `|x|^2 <= 2`): `5` phases, `log2(5) = 2.321928 bits` (`1.609438 kT`).
   - Pure phase cosets `A4 + k g_{A4}` (`k = 0..4`):
     - Covering ball `|s|^2 <= 6/5`: counts `{0: 1, 1: 10, 2: 5, 3: 5, 4: 10}`, mean `2.2575 bits` (`1.5648 kT`).
     - One root hop `|s|^2 <= 2`: counts `{0: 21, 1: 10, 2: 5, 3: 5, 4: 10}`, mean `3.1360 bits` (`2.1737 kT`).
   - Run 2247 cut-and-project windows `(R_perp, R_scr)`:
     - `(1.0, sqrt(2))`: `61` pts over `11` `m`, `max_f = 11`, `H(X|M) = 2.5271 bits` (`1.7516 kT`).
     - `(1.0, 4.0)`: `181` pts over `11` `m`, `max_f = 81`, `H(X|M) = 4.6725 bits` (`3.2387 kT`).
     - `(1.0, 7.5)`: `711` pts over `11` `m`, `max_f = 261`, `H(X|M) = 6.4228 bits` (`4.4520 kT`).
     - `(sqrt(2), sqrt(2))`: `251` pts over `51` `m`, `max_f = 31`, `H(X|M) = 2.8604 bits` (`1.9827 kT`).
     - `(sqrt(2), 4.0)`: `2061` pts over `51` `m`, `max_f = 141`, `H(X|M) = 6.0280 bits` (`4.1783 kT`).
     - `(sqrt(2), 7.5)`: `6991` pts over `51` `m`, `max_f = 471`, `H(X|M) = 7.8401 bits` (`5.4344 kT`).

## Verdicts on predictions
- **P1 (`D = W - W^-1` spectrum and `Sigma`/`Lambda`/`P1..P5`/`K` invariance): Confirmed** exactly.
- **P2 (`D4` triality flow untouched by `W -> W^-1` and `D`): Confirmed** (`<psi_tri, <u, D v>^p> = 0` for `p = 1, 3, 5`).
- **P3 (Census rungs `phi^0, phi^(+-1), phi^(+-2)` and `round` invariant under `W -> W^-1`, orientation/links `n_2 <-> n_3` swapped): Confirmed.**
- **P4 (Fibre counts and missing phase bits): Confirmed** up to one minor slip in the coset distribution for `|s|^2 <= 6/5`: actual counts are `{0: 1, 1: 10, 2: 5, 3: 5, 4: 10}` rather than `{0: 1, 1: 5, 2: 10, 3: 10, 4: 5}` (with identical mean `2.2575 bits = 1.5648 kT`).

## Limits
- `kT ln 2` per bit is a thermodynamic **reading** following `BOT-269` and `CRY-1376`: `E_8` supplies exact bit counts `log2(fibre_size)` and conditional entropies `H(X|M)`, while temperature `T` is not derived.
- `run2256` assumes uniform measure over lattice points in the stated ball/window; non-uniform measures would change `H(X|M)` while leaving `log2(fibre_size)` unchanged.

