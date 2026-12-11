# Run T8: TheSameMapOnTheStack

**Spine section:** `The stack as a time axis` / `The stretch above the stack`
**Searched first:** `registry.py find "stack boost"`, `seen.py "stack boost"`, `CRY-1206`, `CRY-1207`, `batch 18 B12` (`sims/batch18/TheLogarithmOfTheClock`).

## What is tested (predictions before running)
- P1: Exact spectra of `C_n` (`n = 8..13`): `C_8` has 8 unit-circle eigenvalues `exp(2 pi i m_j / 30)` (`m_j in {1,7,11,13,17,19,23,29}`); `C_9` has Jordan block of size 2 at `1` (additive level `n -> n + f`) + 7 eigenvalues on `|z|=1`; `C_10..C_13` have real reciprocal pair `(rho_n, 1/rho_n)` + `(n-2)` unit-circle eigenvalues (`Im w` angles).
- P2: On the hyperbolic plane `span(v_+, v_-)` of `C_n` (`n >= 10`), writing `c_+ rho_n^t v_+ + c_- rho_n^{-t} v_-`, the ratio `(omega - alpha)/(omega + alpha)` of the expanding and contracting amplitudes equals `u_stack(t) = tanh(t ln rho_n + phi_0)` with `phi_0 = (1/2) ln|c_+/c_-|`, `N_stack(t) = exp(-2(t ln rho_n + phi_0))`, and `theta_stack(t) -> pi/2` (the pole `v_+`).
- P3: Comparing `8 pi M = 30` (one day = 30 ticks) gives `M = 15/(4 pi) = 1.193662`, within 1% of `M_11 = 1.20580` and 11% of `M_12 = 1.07718` (a numerical comparison only, not a derivation).
- P4: Compute initial `(c_+, c_-)` and `phi_0 = (1/2) ln|c_+/c_-|` across all 240 `E_8` roots in `E_10..E_12` to test what plays the gradient on the stack against `f(alpha)`.

## Limits
Uses the outward Coxeter word `[4,2,3,5,1,6,...,n]` and `E_8` embedding in components `1..8` (put-in as in `CRY-1206`, `B12`).
