# Run B8: TheTickAsAProjection

## Search Before Compute
Ran both required searches prior to writing or running `run.py`:
1. `.venv/bin/python scripts/registry.py find "projection" "tick" "248"` & `scripts/seen.py "projection" "tick" "248"`:
   - Found `CRY-1005` (`(-1)^f` after a day on `2`-clock doublets), `CRY-1035` (Kac vector / affine marks), `CRY-1041` (`w^30 = (-1)^f` in all 256 orders), `CRY-1043` (`J = A (-A^2)^(-1/2)` on 248), `the working rules` ("Thirty ticks, and 'projection': there are 30 ticks").
2. `.venv/bin/python scripts/registry.py find "power spectrum" "ring"` & `scripts/seen.py "power spectrum" "ring"`:
   - Found `BOT-015..020`, `BOT-066`, `BOT-092`.

## Pre-Registered Predictions
1. **P1 (Exact `Q(sqrt 5)` `A_k^2` on all 23 rings):**
   Since every ring gain sequence `g_t = <W^{t+1} a, theta>` has period `L | 30`, expanding the DFT `g_tilde(k) = sum_{t=0}^{29} g_t zeta_30^{kt}` gives nonzero modes only where `30 / L | k` (`k in {0, ..., 29}`). Because the characters of `Z_30` live in `Q(zeta_30)` whose maximal real subfield contains `Q(sqrt 5)` (`cos(2 pi / 5) = (sqrt 5 - 1)/4`, `cos(2 pi / 15)` etc.), wait — for `L | 30` (`L in {2, 3, 5, 6, 10, 15, 30}`), the Fourier power `|g_tilde(k)|^2 = A_k^2` ALWAYS lies in the real subfield `Q(cos(2 pi / 15))` (extension of `Q(sqrt 5)`? Actually `Q(zeta_30)^+ = Q(cos pi/15)` has degree `4` over `Q`, containing `Q(sqrt 5)`!). **Prediction**: Notice the `L = 5, 10, 15, 30` rings might ALREADY have `|g_tilde(k)|^2` in **`Q(sqrt 5)` itself** (quadratic!) OR require degree-4 `Q(cos(pi/15))` on `L = 15, 30` (`L = 10`: `2*pi/10` has `cos(pi/5) in Q(sqrt 5)` so ALL `L in {2, 3, 5, 6, 10}` MUST lie in `Q(sqrt 5)` exactly!). Whether `L = 15` and `L = 30` ALSO lie in `Q(sqrt 5)` (or need `sqrt 3` / `cos(2 pi / 15)`) will be checked exactly in SymPy!
2. **P2 (2-point correlation & power spectrum):**
   On each ring `R`, the autocorrelation `C_R(tau) = sum_t g_t g_{t+tau}` is integer-valued and symmetric `C_R(tau) = C_R(-tau)`, with `C_R(0) = sum g_t^2 = 1/30 sum_k A_k^2` and `sum_{tau} C_R(tau) = (-f)^2`.
3. **P3 (Lifted 248-state tick `k/60` modes & `(-1)^f` as `k = 30`):**
   From `CRY-1005` / `CRY-1041` (`w^30 = (-1)^f`), the lifted affine turn `w` on the 248-dim `E_8` Lie algebra (`8` Cartan + `240` roots using Chevalley-Tits signs `eps(r, s)`) has exact order `60`: its eigenphases are `2 pi k / 60` (`k in 0..59`), and `w^30` multiplies every mode `k` by `(e^{2 pi i k / 60})^{30} = (-1)^k`! Since `w^30 = (-1)^f` on all `240` roots (and `+1` on Cartan, where `f = 0`), **modes with eigenvalue `-1` under `(-1)^f` (odd `f`, e.g. `f = +-1, +-3, +-5`) MUST consist purely of odd `k`, NOT `k = 30`!** Specifically, `(-1)^{30} = +1`, whereas `w^{30} = (-1)^f` is the eigenvalue `-1` iff `k` is **ODD** (`k mod 2 = 1`), and `k = 30` gives `e^{i pi} = -1` PER TICK (`w` eigenvalue `-1`, half-period `w^30 = +1`!). Wait: `w` itself has `k/60`, so `(-1)^f = w^30` acts as `(+1)` on even `k` (`k = 0 mod 2`, including `k = 30`!!) and `(-1)` on odd `k` (`k = 1 mod 2`, e.g. `k = 1, 3, ..., 59`)! Let's check both `w` eigenvalues `e^{2 pi i k / 60}` and which modes carry `(-1)^f = -1`.

## Put-ins
- Standard `theta = [2,3,4,6,5,4,3,2]`, Chevalley-Tits cocycle `eps` on `248` (`Tits` lift `w^` from `sims/batch9` / `lib_batch9.py`).
