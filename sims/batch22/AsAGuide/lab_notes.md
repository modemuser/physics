# Lab Notes — K8: AsAGuide (MARKED AS A GUIDE ONLY)

- **Guide disclaimer:** Measured cosmological expansion parameter today is cited `'from memory'` (`~ -0.45` to `-0.47`, no network in sandbox), strictly as a guide.
- **Tested:** Exact SymPy formula for `(dH/d tau)/H^2` in the `(p, a, b)` family (`lengths = (2 omega)^p`, `d omega/dt = c alpha^a omega^b`, `N = alpha/omega`).
- **Prediction:** `(dH/d tau)/H^2 = (b - (a - 1) omega / alpha) / p`; no regular `p > 0, b >= 0` choice yields decelerating-then-accelerating (`b < -p < 0` and `a < 1` is required).
