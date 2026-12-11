# W7 `TheStepAsASquareRoot`: Lab Notes

**New relative to:** `W6 TheSearch`, `CRY-1338` (`TheIsotropicStep`), `DiracWalk.lean`.
**Spine section:** `The tick` / `Half-angle square root`.

## Predictions (Written Before Running)
1. **Is Strang $U_{\text{Strang}}(p, m) = C(m/2)\, F_x(p_0/2)F_y(p_1/2)F_z(p_2)F_y(p_1/2)F_x(p_0/2)\, C(m/2)$ the square $V^2$ of a step in W6's list?**
   - **No** for any literal W6 step (`V = C(m/2) W_fixed(p/2)` or `C(m/2) W_strang(p/2)`):
     - If $V_{\text{fixed}} = C(m/2)\, F_z(p_2/2)F_y(p_1/2)F_x(p_0/2)$, then $V_{\text{fixed}}^2$ retains the odd cubic commutator $O(p^3)$ (`sin p0 sin p1 sin p2`) rather than canceling it: `||U_Strang - V_fixed^2|| ~ O(p^2)` (`[F_x, F_y]` non-commutation).
     - Instead, $U_{\text{Strang}}(p, 0)$ IS the product of two **mutual-reverse** (parity-conjugate) half-steps: $U_{\text{Strang}}(p, 0) = V_{\text{rev}}(p)\, V_{\text{fwd}}(p)$ where $V_{\text{fwd}} = F_z(p_2/2) F_y(p_1/2) F_x(p_0/2)$ and $V_{\text{rev}} = F_x(p_0/2) F_y(p_1/2) F_z(p_2/2) = V_{\text{fwd}}(-p)^\dagger$ (`err < 1e-15`)! With symmetric mass $C(m/2)$ outside (`C(m/2) V_rev V_fwd C(m/2)`), it is equivalent to `(V_fwd C(m/2))^dagger_P ...` (palindromic mirror).
     - Meanwhile, taking $V_{\text{Strang,half}}(p) = C(m/2)\, W_{\text{Strang}}(p/2)$ and squaring gives $V_{\text{Strang,half}}^2 \neq U_{\text{Strang}}(p, m)$ at $O(m p^2)$ unless $[C(m/2), W_{\text{Strang}}(p/2)] = 0$ (which fails because $m$ flips hands while $W$ conjugates hands: $[X_{16}, W] \neq 0$, giving $O(m p^2)$ commutator residual!). Wait: if $V_{\text{Strang,half}}$ uses $m/2$ on `Strang(p/2)`, let's check both `m=0` (where $W_{\text{Strang}}(p/2)^2$ differs from $W_{\text{Strang}}(p)$ ONLY at $O(p^3)$/`O(p^4)`? Wait: $W_{\text{Strang}}(p/2)^2$ equals $W_{\text{Strang}}(p)$ to **$O(p^3)$**!) and `m > 0`!
2. **Is the fixed-order step of the thirds $F_z(p_2) F_y(p_1) F_x(p_0)$ a product of three such half steps?**
   - **No:** three half-steps in fixed order give angle $3p/2$, not $p$; three *third*-steps $(F_z(p_2/3)F_y(p_1/3)F_x(p_0/3))^3$ differ from $F_z(p_2) F_y(p_1) F_x(p_0)$ at $O(p^2)$ (`~11%` cubic cross-term reduced by `1/9` to `~1.3%`!). Wait: could fixed-order thirds equal a product of 3 single-axis half-steps? A single fixed-order tick IS a product of 3 *single-axis* steps `F_z(p_2) F_y(p_1) F_x(p_0)` (each of which is a square of a half-step `F_a(p_a/2)^2`), NOT a cube $(V)^3$!
3. **Isotropy of the square against isotropy of the root:**
   - For the exact spectral square root $V_{\text{spec}} = U_{\text{Strang}}^{1/2}$, eigenvalues satisfy $E_{V} = E_U / 2$ identically, so the $O(p^2)$ anisotropy is identical (`~7e-7` at $q=0.005$).
   - For the fixed-order half-step root $V_{\text{fwd}}(p)$ (whose product $V_{\text{rev}} V_{\text{fwd}}$ IS $U_{\text{Strang}}$!), the root ITSELF has full $O(p^2)$ fixed-order anisotropy **`~11.6%`** while the palindromic composition $V_{\text{rev}} V_{\text{fwd}}$ suppresses anisotropy by $10^5\times$ down to **`~6.9e-7`** (`q=0.005`)!

## Actual Outcomes (Plain Report)
- **Square-root checks (`m = 0.05`):**
  - `||U_strang - V_fixed(p/2)^2|| = 3.218e-4` (`q=0.005`), `1.329e-3` (`0.02`), `3.854e-3` (`0.05`) — **not** a fixed-step square.
  - `||U_strang - V_strang(p/2)^2|| = 4.127e-6` (`q=0.005`), `2.242e-5` (`0.02`), `1.141e-4` (`0.05`) — differs at $O(m p^2)$ from non-commuting mass and shift.
  - `||U_strang - C(m/2) W_fixed(p/2) W_rev(p/2) C(m/2)|| = 2.225e-16` (`q=0.005`), `1.579e-16` (`0.05`) — **exact** palindromic composition $W_{\text{fixed}}(p/2) W_{\text{rev}}(p/2)$, NOT $V^2$!
  - `||U_fixed - V_fixed(p/3)^3|| = 4.294e-4` (`q=0.005`), `5.151e-3` (`0.05`) — fixed-order thirds is **not** a cube of fractional steps.
- **Isotropy comparison (`O(p^2)` relative spread across 4 BCC directions):**
  - Fixed step `U_fixed`: `3.849e-3` (`0.005`), `1.540e-2` (`0.02`), `3.850e-2` (`0.05`) [pure $O(q)$ linear].
  - Fixed half-root `V_fixed(p/2)`: `1.925e-3`, `7.698e-3`, `1.925e-2` [exact half, still $O(q)$].
  - Fixed third-cubed `V_fixed(p/3)^3`: `1.283e-3`, `5.132e-3`, `1.283e-2` [exact third, still $O(q)$].
  - Strang step `U_strang`: `2.778e-6` (`0.005`), `4.445e-5` (`0.02`), `2.778e-4` (`0.05`) [pure $q^2$ scaling].
  - Strang half-squared `V_str(p/2)^2`: `6.945e-7`, `1.111e-5`, `6.945e-5` [matching `CRY-1338`'s `6.939e-7` by `(1/2)^2 = 1/4` factor].
  - Exact spectral square root `U_strang^{1/2}`: `2.778e-6`, `4.445e-5`, `2.778e-4` [identical to `U_strang`].
