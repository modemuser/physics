# C5: Standard Model (SU(3) x SU(2) x U(1)) / Z_6 Quotient on All 248 States

Date: 3 Dec 2026. Folder `sims/batch10/StandardModelZ6/`.
Reuses (unedited): `sims/batch9/lib_batch9.py` (`load_reading_a`, `load_reading_b`, `ROOTS`, `ip8`, `C8`), `sims/run1826/frames.json`.

## Searched first
- `.venv/bin/python scripts/registry.py find "Z6"` / `seen.py "triality"`: `BOT-180`/`BOT-300` (80:160 is not a `Z_6` grading), `CRY-975`, `CRY-978`, `CRY-981`, `CRY-1005`.
- `.venv/bin/python scripts/registry.py find "hypercharge"` / `seen.py "quotient"`: `CRY-213`, `CRY-975`, `CRY-978`, `ChargeAbove`.
- NOT found: an explicit check of `f + 2 c_3 + 3 c_2 (mod 6)` (Reading A) and `6Y + 2 c_3 + 3 c_2 (mod 6)` (Reading B) on all 248 states of E8 and the exact subgroup of `Z_6` acting trivially.

## Predictions (BEFORE computing)
- **P1 (0.95):** In **Reading A** (`Y' = f/6`, `c_2 = <alpha, gamma> mod 2`, `c_3` = `A_2` triality of the clock of three), because `c_2 == f (mod 2)` (`A2`), the exponent `e = f + 2 c_3 + 3 c_2` ALWAYS satisfies `e == 0 (mod 2)`! Wait: what about `mod 3`? For the quarks `Q` (`3` of `SU(3)`, `f = 1`), if `c_3 = 1` then `f + 2 c_3 = 3 == 0 (mod 3)`, whereas if `c_3 = 2` (`f - 2 c_3` sign convention), `1 - 4 = -3 == 0 (mod 3)`! Wait: ONE of the two signs `f + 2 c_3 + 3 c_2` or `f - 2 c_3 + 3 c_2` will vanish identically `mod 6` on ALL 240 roots (or wait: what about the `X` carriers with `f = +-5` and colour triplet/singlet, or the `20` `f=0` roots?! Let's check!). Specifically: on the SM particles `(Q, u^c, d^c, L, e^c)` `Y + c_3/3 + c_2/2 in Z`, and in `E_8` the `12` `X` carriers `(f = +-5)` have colour `3` or `3bar` (`c_3 != 0`) and `T_3' = +-1/2` (`c_2 = 1`), so `f = 5`: `5 + 2*2 + 3*1 = 12 == 0 (mod 6)`! Thus ONE sign choice of `c_3` should give `0 mod 6` on ALL 240 roots (all 248 states, since Cartan has `0, 0, 0`)!
- **P2 (0.95):** In **Reading B** (`CRY-213`: `6 Y` hypercharge, `c_2 = <alpha, alpha_2> mod 2`, `c_3` = `A_2` triality on `{alpha_1, alpha_3}`), by the exact same `SU(5) / SM` embedding of `CRY-213` (and since `h == 6 Y (mod 6)` and `h == <alpha, alpha_2> (mod 2)`), ONE sign of `6 Y +- 2 c_3 + 3 c_2 (mod 6)` vanishes identically on all 248 states (`Z_6` quotient!), whereas the opposite sign leaves `Z_2` only (`3 * c_2 + 3 * (6Y mod 2) = 0 mod 2`, failing `mod 3`).
- **P3 (0.85):** For the sign that fails `mod 3`, only the `Z_2` subgroup `{0, 3} subset Z_6` acts trivially (`6 Y + 3 c_2` or `f + 3 c_2` is always even).

## Results
- Script: `sims/batch10/StandardModelZ6/run.py` -> exit 0, `results.json` & `output.txt`.
- **Reading A (`beta1_A2 = [1, 1, 2, 2, 1, 1, 1, 0]`, `beta2_A2 = [-2, -2, -3, -4, -3, -2, -2, -1]`):**
  - Multiset `(f mod 6, c_3, c_2)` over 240 roots: `(0,0,0): 38`, `(1,2,1): 36`, `(2,1,0): 45`, `(3,0,1): 40`, `(4,2,0): 45`, `(5,1,1): 36`.
  - `minus_2c3` (`f - 2 c_3 + 3 c_2 mod 6`): `0` on ALL `240` roots (`trivial_subgroup_of_Z6 = [0,1,2,3,4,5]`, order `6`, `Z_6` quotient acts trivially on all `248` states).
  - `plus_2c3` (`f + 2 c_3 + 3 c_2 mod 6`): `{0: 78, 2: 81, 4: 81}` (`trivial_subgroup_of_Z6 = [0, 3]`, order `2`).
- **Reading B (`Reading_B_6Y` and `Reading_B_h`, `beta1 = alpha_1`, `beta2 = alpha_3`):**
  - Multiset `(6Y mod 6, c_3, c_2)` (identical for `6Y` and `h`): `(0,0,0): 38`, `(1,1,1): 36`, `(2,2,0): 45`, `(3,0,1): 40`, `(4,1,0): 45`, `(5,2,1): 36`.
  - `plus_2c3` (`6Y + 2 c_3 + 3 c_2 mod 6`): `0` on ALL `240` roots (`trivial_subgroup_of_Z6 = [0,1,2,3,4,5]`, order `6`).
  - `minus_2c3` (`6Y - 2 c_3 + 3 c_2 mod 6`): `{0: 78, 2: 81, 4: 81}` (`[0, 3]`, order `2`).

## Predictions scored
- **P1:** PASS (Reading A `f - 2 c_3 + 3 c_2 ≡ 0 (mod 6)` identically on all `248` states).
- **P2:** PASS (Reading B `6Y + 2 c_3 + 3 c_2 ≡ 0 (mod 6)` identically on all `248` states).
- **P3:** PASS (the opposite `c_3` sign leaves only `Z_2 = {0, 3}` trivial, since flipping `beta_1 <-> beta_2` sends `c_3 -> -c_3 mod 3`).

## Slips & limits
- Sign of `2 c_3` depends on the `(beta_1, beta_2)` ordering convention of the `A_2` triality weight; once the orientation of `SU(3)`'s fundamental `3` vs `3bar` is matched, `Z_6` vanishes identically in BOTH Reading A and Reading B.
