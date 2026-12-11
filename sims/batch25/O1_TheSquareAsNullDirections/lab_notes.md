# O1 The square as null directions: lab notes

Prediction before run:
- Reading the `C4` quartet `(a, a+1, a+2, a+3)` along `E12`'s four null directions (`linkGram = I - J`) gives `T = 4a + 6` and `e2 = 6a^2 + 18a + 11`, which never vanishes on integers (`0` light-like roots), while the 40 `C4`-fixed roots read `(a, a, a, a)` (`38` at rest, `2` zero).

Observed output (`run.py`, exit 0):
- Over all 240 roots: `at_rest: 38`, `zero: 2`, `time_like: 144`, `space_like: 56`, `light_like: 0`.
- All 40 fixed roots read `(a, a, a, a)` (`a in {-6..6}`).
- Every Reading B lepton (`e, e^c, nu, nu^c` and mirrors) is strictly `time_like` (`e2 in {11, 35, 71, 119}`), whereas each quark kind (`u, d, u^c, d^c`) splits `2` colours `time_like` (`e2 in {11, 35, 71, 119}`) and `1` colour `space_like` (`e2 = -1` from `a in {-2, -1}`).
- Matches `G1` latch baseline in having `0` light-like roots (`e2 = 0, F != 0`).
