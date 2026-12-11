# Lab notes — B11 `TheLeptonFormOnTheWalk`

**Date:** 2026-12-04  
**Question:** Compare the old-labels Koide lepton construction (`spine/lepton-masses.md`: `M = H_{01}+H_{12}+H_{20}`, balance `1/sqrt(2)`, phase `2/9`, `m = sigma^2`) against Reading A's triangle on `{0, 1, 2}` (`u P + conj(u) P^-1` at `u = i`, `CRY-1114`).
(a) Operation by operation, what supplies `sqrt 2` and the phase in the old-labels construction, and which operations exist on the triple `{0,1,2}` in the tick's frame?
(b) Compute the exact phase accumulated round the triangle by the tick's bit `g` (`exp(i g theta_j)` as in the walk): is it a multiple of `2 pi/3`, of `pi/6`, or momentum-dependent? Can `'alpha omega = 2/9` per tick' (`the working rules`) be realised as a phase per tick on a ring of three with shares `(1/3, 2/3)`? State the rule explicitly and compute the day's phase.

**Searches run first:**
1. `scripts/registry.py find lepton Koide 2/9 circulant triangle` -> `CRY-658`, `CRY-664`, `CRY-703`, `CRY-708`, `CRY-725`, `CRY-731`, `CRY-1112`.
2. `scripts/seen.py lepton Koide 2/9 circulant` -> `CRY-648`, `CRY-658`, `CRY-725`, `CRY-1007`, `CRY-1112`.
3. Read `spine/lepton-masses.md` lines 1–83 in full.

**Pre-registered predictions (before running):**
1. **(a) Old labels vs Reading A triple:**
   - Old labels use four put-ins/theorems (`spine/lepton-masses.md`): `P = s_7 s_8` (order 3) cycling three copies; three balanced `2x2` Hadamard-type mixings `H_{ij}` (`p = 1/2`, identity on the untouched copy so diagonals sum to `n - 2 = 1`, giving `1 + (u P + conj(u) P^-1)/sqrt(2)`); put-in phase `u = e^{i delta}` (`delta = 2/9` inspired by `alpha omega = (2/3)*(1/3)`); and `m = sigma^2`.
   - On Reading A's `{0, 1, 2}` triple:
     - Tree level `{3,4}` gives diagonal `(1, 1, 1)` on `L(Q=-1) x e^c`.
     - Inside `{0, 1, 2}`, neutral `H_{ij}` (`L_{ij}/Lbar_{ij}`) has ZERO matrix elements between `L` and `e^c`, whereas **`1+1 -> 2` singlet steps** `s_{ij}` (connecting `e^c` or `Q`) or `Lbar_{ij}` on `Q x u^c` give `i (P - P^-1)` (`u = i`, `sv = (0, sqrt(3), sqrt(3))`) with coefficient `1` (NOT `1/sqrt(2)`!). Even combining `v_{34} I_3` + `v_tri (u P + conj(u) P^-1)` (with `u = i`): eigenvalues `v_{34} ± sqrt(3) v_tri` or `1 + c (i P - i P^-1)` gives a non-Hermitian / degenerate pair `[1, sqrt(1+3 c^2), sqrt(1+3 c^2)]` (zero diagonal off-phase `pi/2`, never Hermitian `1 + sqrt(2) cos(delta + 2 pi n/3)` unless a Hermitian `H_{ij}` two-copy coin `(1/sqrt(2))` AND a non-Chevalley real part in `u` are put in!).
2. **(b) Tick's bit phase round the triangle & `(1/3, 2/3)` `2/9` rule:**
   - For the closed singlet triangle `s_{01} + s_{12} + s_{20} = 0` inside `{0,1,2}`, linearity of `g(a) = <a, vBit>` gives `g(W^t s_{01}) + g(W^t s_{12}) + g(W^t s_{20}) = 0` identically at every tick `t` (zero net phase if `theta_j = theta` is shared!). If different links carry distinct momentum components `theta_j = q · e_j`, then the loop phase `sum_{cyc} g(W^t s_{ij}) q · e_{ij}` is **momentum-dependent (`O(|q|)`), NOT a constant multiple of `2 pi/3` or `pi/6`**!
   - For `L_{ij}` / `Lbar_{ij}` on `{0, 1, 2}`, `Lbar_{01} + Lbar_{12} - Lbar_{02} != 0`? Wait: `5*y(Lbar_{01}) = (+3,+3,-2,+3,-2)?` Let's check exact `W^t` orbits of `Lbar_{01}, Lbar_{02}, Lbar_{12}` and `e^c_{0,1,2}` in Python! Wait: `(e^c_0, e^c_1, e^c_2)` sits on a `5`-ring of `W` (`e^c` has length 5!), where `e^c_p` carries `g = -1` once per 5 ticks (`1` nonzero bit, `4` zero bits)!
   - For a `Z_3` ring of three with shares `(1/3, 2/3)`: each tick has `alpha * omega = (1/3) * (2/3) = 2/9` radians (`observer-angle`). Over `1` ring period (`3` ticks) the accumulated phase is `3 * (2/9) = 2/3` rad; over a `10`-tick orbit `20/9` rad; over a `30`-tick day `30 * (2/9) = 20/3` rad (`6.6667` rad `≡ 0.38348` rad `mod 2 pi`), NOT `2/9` (unless the phase `2/9` is the `1`-tick increment and the triangle coupling acts once per `3`-tick sub-step with `2/9` per link, giving `2/3` round the triangle and `delta = 2/9` per edge in `H_{ij}`!).
