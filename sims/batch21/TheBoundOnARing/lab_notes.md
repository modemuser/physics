# G3 — TheBoundOnARing (pre-run prediction)

## Hypothesis & Prediction (written BEFORE running)
Testing Heisenberg's finite-ring inequality `CRY-811` / `CRY-821` on all `23` `W`-rings (`L in {2, 3, 5, 6, 10, 15, 30}`) and the day `N = 30` for:
- **(A) `(tick within day t mod L, phase on coil)`:** circular variance of position/tick `sigma_circ_t = (L/(2 pi)) sqrt(1/|Z|^2 - 1)` vs circular momentum `sigma_circ_p = sqrt(1/|S|^2 - 1)` where `Z = sum |psi_t|^2 exp(i 2 pi t/L)` and `S = sum conj(psi_t) psi_{t+1}` (`CRY-821` exact lower bound: `(L/(2 pi)) tan(pi/L) >= 1/2` for `L >= 3`).
- **(B) `(level m, angle of day 2 pi t / 30)`:** discrete variance / circular bound on the `30`-tick day ring and on lifted E9 levels.

**Pre-run predictions:**
1. Every valid coherent/localized wavepacket satisfies `sigma_circ_t * sigma_circ_p >= (L / (2 pi)) * tan(pi / L) > 1/2`, saturating toward `0.50183` at `L = 30` (and `0.82699` at `L = 3`, `0.57810` at `L = 5`, `0.55133` at `L = 6`, `0.51702` at `L = 10`, `0.50739` at `L = 15`).
2. **Is empty space (`alpha = omega = 1/2` / uniform weight `1/L`) the state of least uncertainty?**
   **NO (predicted):**
   - For the **circular uncertainty product `sigma_circ_t * sigma_circ_p`**, the uniform state `|psi_t|^2 = 1/L` has **`Z = 0`** (`sigma_circ_t = infinity`, maximum position uncertainty) and `S = 1` (`sigma_circ_p = 0`), leaving `inf * 0` undefined (NOT the `~1/2` minimum!). The actual state achieving minimum `sigma_circ_t * sigma_circ_p` is the ground state of `cos(2 pi t / L) + cos(p)` (discrete Mathieu / von Mises soliton), NOT the flat uniform empty-space state!
   - Even for finite linear variance `sigma_x = sqrt(<t^2> - <t>^2)` with uniform `|psi_t|^2 = 1/L`, `sigma_p` vanishes (`0`) unless wrapped or shifted, while empty space sits at `phi = 0` (`Hinge` minimal energy vacuum), NOT minimum `(sigma_x sigma_p)`! We will measure both uniform-`1/2`, E8 ring bit-state `|psi_t| propto |g_t|` / empty-indicator, and lowest-Mathieu packets explicitly.
