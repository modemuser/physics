# Run 2000: Predictions (closed before any computation)

Scope: Lead B (B1, B2, B3 from `notes/batch31/QUEUE.md`) at storeys `n = 12, 13, 14, 18, 25, 38`, in orders `c`, `c'`, `b`, `lit`, `bip`, and in both labellings (tick's five places `1,2,3,4,X` via `physics.labels.tick_frame_label`, and older labels via `physics.labels.old_label`).

## B1. The `e^c` theorem and every other kind with an exact ladder

1. **`e^c` (and its opposite `ebar`):**
   - In order `c` (and `c'`), at all six storeys `n = 12, 13, 14, 18, 25, 38`, the five `e^c` roots are in 1-to-1 correspondence between storey `s in {4,5,6,7,8}`, place `p in {3,2,1,X,4}`, first bit `t_0 = s - 3 in {1,2,3,4,5}` (with period-5 bits, `(E,Q) = (24,6)`), and power of `\lambda_n`:
     `k_+(s) = \epsilon \kappa_n \lambda_n^{8-s} / (\lambda_n^5 - 1)`, `y(s) = y(4) - (s-4)\ln\lambda_n`, with constant `\mu^2(e^c)`.
   - We do not know beforehand whether order `b` (`dn + STD`) keeps the exact same `k_+` and `y` ladder for `e^c` or shifts it by one tick (`g_0` vs `g_1`).
   - In orders `lit` and `bip`, we predict `e^c` has NO exact ladder in `k_+` or `y` (5 different `\mu^2` values, as seen at E12..14 in `run1998`).

2. **Other kinds in tick's labels:**
   - `ebar` (opposites of `e^c`) has identical `y` and `\mu^2`, negated `k_+`, hence the same exact `\lambda^1` ladder in `c` (and `c'`).
   - `nu^c/singlet` (20 singlets): `run1996` noted three steps of `\lambda^1` each in `k_+`, and `run1998` noted `1` and `-3/2` turns in `y` (`\mu^2` in 2 values). We expect partial/3-step ladders of `\lambda^1` in `k_+` and `1` or `-3/2` turns in `y`, NOT a single uniform 5-place ladder across all 5 places.
   - `u^c` and `ubar(u)`: `run1998` noted steps `-3/2, -3` turns in `y`; we expect some partial exact ladders in `y`, not uniform 5-place ladders, and no full `k_+` ladder.
   - All other kinds (`Q, L, d^c, X, W, gluon` and conjugates): we expect only isolated 1-step or 2-step exact ratios (`\lambda^{n-3}`, `\lambda^6`, half-integer `y` steps), not full 5-place ladders. We do not know which specific sub-states have length-2, length-3, or length-4 partial ladders, nor what survives in `lit` and `bip`.

3. **Older labels (16 positive-copy states across copies 1..4):**
   - In `c` (and `c'`, `b`), the 6 states `e, e^c, nu^c, u(1,0), u^c(-1,0), d(0,-1)` have `y(2) - y(1) = y(3) - y(2) = -1/2 \ln\lambda_n` at every storey. Because `e`, `e^c`, `nu^c` each have only one state (colour singlet), those three whole kinds have a 3-copy half-turn ladder on copies 1..3; `u`, `u^c`, `d` have it on 1 of 3 colours only; `nu` and `d^c` on none. Copy 4 continues none of them.
   - In `k_+` itself, we expect NO exact 3-copy ladder in older labels (only isolated single-pair hits at special storeys, e.g. E13).
   - In `lit`, we expect a different set of 6 states with `+1/2 \ln\lambda_n` on copies 1..3 (as found in `run1998`); in `bip`, none at E12, E14 and at most 1 at E13. We do not know what happens at E18 and E25 for `lit` and `bip` or for extra isolated hits (like `u(-1,1)` having a 1-turn step at E13).

## B2. The `\lambda^{n-3}` step and the 30 plastic-divisible roots

1. **Count and persistence:**
   - Because `B_a(x) = \sum_{t=1}^{30} g_t(a) x^{30-t}` depends only on `W` (order `c`, shared by `c'` and maybe `b`), the 30 roots divisible by `x^3 - x - 1` and the 20 pairs `(a, b = W^6 a)` satisfying `B_a(x)(x^3+x^2-1) + B_b(x) x(x^3-x-1) = 0` are the SAME 30 roots and 20 pairs at all six storeys `n = 12, 13, 14, 18, 25, 38`.
   - We do not know whether `lit` or `bip` have any roots with `(x^3 - x - 1) | B_a(x)` or any `\lambda^{n-3}` steps.

2. **Why the exponent is `n - 3`:**
   - Algebraically: `k_+(b)/k_+(a) = B_b(\lambda_n)/B_a(\lambda_n) = -(\lambda_n^3 + \lambda_n^2 - 1)/(\lambda_n(\lambda_n^3 - \lambda_n - 1))`. By CRY-1211's identity `(x-1)P_n(x) = x^{n-2}(x^3 - x - 1) + (x^3 + x^2 - 1)` evaluated at `\lambda_n` (a root of `S_n | P_n`, `\lambda_n \ne 1`), `(\lambda_n^3 + \lambda_n^2 - 1)/(\lambda_n^3 - \lambda_n - 1) = -\lambda_n^{n-2}`, so dividing by `-\lambda_n` yields `\lambda_n^{n-3}`.

3. **`\mu^2` behaviour as `n` grows from 12 to 38:**
   - Since `(x^3 - x - 1) | B_a(x)` and `\lambda_n \to \rho` (the plastic number, root of `x^3 - x - 1`), `|\lambda_n^3 - \lambda_n - 1| \sim c \lambda_n^{-(n-2)}`, whereas `\sigma(\lambda_n^3 - \lambda_n - 1) = \lambda_n^{-3} - \lambda_n^{-1} - 1 = O(1)`. Wait: `k_+(a)` also contains `\kappa_n`, which itself scales with `n`, while `\mu^2(a) = 2 k_+(a) k_-(a) \langle u_+, u_- \rangle` is normalised against `u_\pm`. We predict `\mu^2(a)` of all 30 roots decays exponentially toward 0 as `O(\rho^{-n})` (around `10^{-5}` at E38, matching `CRY-1761`'s `1.4e-5` for older `e^c`).

4. **Characterisation (unknown beforehand):**
   - We do not know beforehand the exact breakdown of the 30 roots by older labels (kind, copy, storey), why 20 of the 30 are `this` roots of `\lambda^{n-3}` while 10 are not, or what root sub-system / geometric structure the 30 roots and the 20 steps form.

## B3. `y_i - y_j` in turns as exact elements of `\mathbb{Q}(\lambda_n)` and digits

1. For any two roots `a_i, a_j`, `R_{ij} = \frac{k_+(a_i) k_-(a_j)}{k_-(a_i) k_+(a_j)} = \pm e^{2(y_i - y_j)}` is an exact element of `\mathbb{Q}(\lambda_n)`, computable by exact rational polynomial inversion modulo `S_n(x)`.
2. At all six storeys (`n = 12, 13, 14, 18, 25, 38`) in order `c`, we expect:
   - Whole and half-turn differences (`R_{ij} = \pm \lambda_n^t`) to persist across all storeys for the `e^c`/`ebar` ladder (`t = \pm 2, \pm 4, \pm 6, \pm 8`), the `20` steps of `n - 3` turns (`t = 2(n-3) = 18, 20, 22, 30, 44, 70`), the `2` steps of `6` turns (`t = 12`), the `20` steps of `-3/2` turns (`t = -3`), and the 6 older-label half-turn states on `1->2->3` (`t = -1, -2`).
   - We do not know whether any pair at any storey has an exact quarter-turn (`(y_i - y_j)/\ln\lambda_n = t/4`) or other simple rational turn `(p/q)` (`q \ge 3`), nor the exact counts of whole/half turns at `E18` and `E25`.
