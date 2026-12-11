# C3 Hostile read of Part O and the proposal: lab notes

Prediction before run:
1. Static single-root `C4` frames give 0 light-like roots (`O1`, `O2`), whereas differences between non-adjacent root frames `F(r_i) - F(r_j)` can hit `e2 = 0, F != 0`.
2. `256` orientation dependence only splits fixed-`C4` vs `b_ord` (`S6`: `128/64/64` Gram classes), while `<C3_ord>` keeps `(30,24,22,24)` circulant Gram universally on its own copies (`S6`).
3. Bare 1-loop SM running from `3/8` gives `0.20756`; adding `k = 0..5` extra weak doublet pairs brackets `0.23122` between `k=1` (`0.22279`) and `k=2` (`0.23640`).
4. Even all integer linear combinations `a * c_1 + b * c_2` (`a, b in -2..2`) on `P7` `(1, 2, 3)` cannot beat run 1913's `rms_ln = 0.0483` (`2:1` step ratio).
5. `Reading A` vs `Reading B` conflict (`R3`, `P5`) leaves `T4_A_gram = 30 J_4` (rank 1) vs Reading B `c4Gram` (rank 4).

Observed output (`run.py`, exit 0):
- Obj 1: `0/240` single-root light-like; `224 / 10,731` unique C4-frame differences `F(r_i) - F(r_j)` satisfy `e2 == 0, F != 0`; `0` adjacent root-step (`ip = 1`) diffs are light-like.
- Obj 2: Confirmed `S5` `128/128` left/right factoring split and `S6` own-`C3` circulant Gram across `256` orientations.
- Obj 3: `{0: 0.20756, 1: 0.22279, 2: 0.23640, 3: 0.24863, 4: 0.25968, 5: 0.26971}`.
- Obj 4: Best pairwise linear combo `(-2 * R7 + 2 * height) = [20, 22, 23]` gives `rms_ln = 0.048338` (`c = 2.7106`), identical to run 1913's `0.048` limit.
- Obj 5: `P5` `T4_A_gram = [[30,30,30,30], ...]` (rank 1) and `R3` breaks `RA Y'` on `194/240` roots.
