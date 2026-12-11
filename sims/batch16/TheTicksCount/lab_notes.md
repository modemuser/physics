# B5: TheTicksCount (`sims/batch16/TheTicksCount/`)

## Searched first
- `.venv/bin/python scripts/registry.py find V_k bases Coxeter` -> `CRY-1172` (`run 1878`, 23 W-rings, only two 30-rings span rank 8 with `364, 2^16, 1036800, 1944000`, `S_k/V_k`, minors).
- `.venv/bin/python scripts/seen.py polynomial sides 2^16` -> `sims/run1882/lab_notes.md` (`S_{30n+r}` period 30, 11 classes split into linear sides, `S_{20} = 2^16`, minors at `k=11,20,28,30`).
- Read `sims/run1882/lab_notes.md`, `sims/run1882/out.txt` (lines 1-342), and `sims/run1882/run.py` (all 503 lines).

## What is tested and why
Since `sims/run1882/` already completed Part A (`S_k` to `k=60` factorized, class polynomials `r=0..29` and sides, `S_20 = 2^16`, `8x8` minor counts at `k=11,20,28,30`, and `S_k/V_k` relation to `V_k`), here we verify Part A briefly and **extend `run 1882`** to the second half of `QUEUE.md` B5:
1. Partition all 240 E8 roots into the 23 `W`-rings (`30(2), 15(6), 10(4), 6(2), 5(6), 3(2), 2(1)`), identify each ring's Reading A kind (`Q, u^c, d^c, L, e^c, gluon, W, X, nu^c/singlet`), and check which single rings span rank `8`.
2. Explicitly define unions of each ring `R` with its **hands** (weak-isospin/conjugation reflection `s_{c3-c4}` in Reading A and conjugate `-R`) and **colours** (`S_3` colour reflections `s_{c0-c1}, s_{c1-c2}` on `c_still` in Reading A, and `g8`-conjugate / Reading B analogues), keep every distinct union whose combined span has `rank == 8`.
3. Compute `S_k = det(C_8 sum_{j<k} v_j v_j^T)` for `k = 8..60` on every rank-8 union (in natural time/interleaved order) and test which windows `k` produce **pure prime powers `p^e`** or **small-prime `{2,3,5}`-smooth numbers `2^a 3^b 5^c`** (and check if any non-`Q` union yields powers like `2^16` at distinguished windows).

## Predictions (written BEFORE running)
- **P1:** Among single `W`-rings, ONLY the two 30-rings (`Q` and `Qbar`, wait — wait: let's verify! In `run 1882` lines 114-118, the two 30-rings of `W` are `Q` and `Qbar` = `-r1`!) span rank `8` (all 15-, 10-, 6-, 5-, 3-, 2-rings have rank `<= 7`).
- **P2:** Wait: `W^{10}` IS already in `⟨W⟩`, so every `W`-ring is already `W^{10}`-closed (meaning taking `W^{10}` adds nothing new!); to enlarge `15-, 10-, 6-, 5-`rings to rank `8` takes **either** colour-Weyl `S_3` from `c_still` (when `W` moves places rather than all colours), **and/or** weak-doublet partner `s_{c3-c4}` / conjugate `-R` / hand swap (`c <-> s`). Prediction: uniting a single 15-ring (`d^c` or `u^c`) or 10-ring (`L`) with its **opposite hand / conjugate (`-R` or `c <-> bar`)** keeps rank `<= 7` (`-R` has the exact same span as `R`!), whereas uniting `u^c` with `d^c` or `Q` or uniting `S_3(col)` on `L` / `e^c` (if `e^c` has 5 places -> span 4!) vs weak partner `(L, e^c)` / `(u^c, d^c)`: let's see which exact unions hit rank `8`!
- **P3:** Just as `R_30` hits `S_{20} = 2^16` cleanly at `k = 20` (because the `r = 20` class polynomial has 8 whole linear factors evaluating to `2^16` at `n = 0`), rank-8 unions of length-`N` (`N | 30`) that carry high Weyl symmetry will also hit isolated `{2, 3, 5}`-smooth values or prime powers at symmetry-aligned `k`, though pure single-prime powers `p^e` (`p > 1`, `k >= 9`) will be very rare across `k = 8..60`.
