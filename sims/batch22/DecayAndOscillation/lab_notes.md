# Lab Notes — D4 `DecayAndOscillation`

- **Searched first:** `registry.py find "simultaneity" "evanescent"`, `seen.py "evanescent" "walker"`, `sims/run1684/lab_notes.md`.
- **Tested:**
  1. Exact 1-step transfer matrix `M(w, m)` of the 1D Dirac walk (`det M = 1, Tr M = 2 cos(w)/cos(m)`) across passband (`|cos w / cos m| <= 1`) and mass gap (`cos w / cos m > 1`), verifying `|lam_max| = exp(arccosh(cos w / cos m))`.
  2. Barrier tunneling (`w_out = 0.60, V_0 = 0.45, w_in = 0.15 < m = 0.40`) over widths `W in {2, 4, 8, 12, 16, 24}`, verifying `R + T = 1` and decay slope `kappa = arccosh(cos(w_in)/cos(m))`.
- **Predicted BEFORE running:**
  - Inside the gap (`|w| < m`), `k = i * kappa` converts `cos(w) = cos(m) cos(k)` to `cos(w) = cos(m) cosh(kappa)` identically (`|lam| = e^{+- kappa}` to `< 1e-14`), while barrier transmission drops as `e^{-2 kappa W}` with `R + T = 1` to machine precision.
