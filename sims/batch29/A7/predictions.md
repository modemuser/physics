# Predictions for A7: Heights instead of counts

Written BEFORE `run.py` or any execution.

1. **Exact `e^{2φ} = Q/E` and `φ = ½ ln(Q/E)` for all classes `(E, Q)`:**
   - `W (0, 30)`: `φ = +∞` (`e^{2φ}` undefined / `∞`).
   - `gluon (10, 20)`: `e^{2φ} = 2`, `φ = ½ ln 2 ≈ 0.34657`.
   - `Q (14, 16)`: `e^{2φ} = 8/7`, `φ = ½ ln(8/7) ≈ 0.06677`.
   - `L, X (15, 15)`: `e^{2φ} = 1`, `φ = 0`.
   - `d^c (16, 14)`: `e^{2φ} = 7/8`, `φ = ½ ln(7/8) ≈ -0.06677`.
   - `u^c, singlets (18, 12)`: `e^{2φ} = 2/3`, `φ = ½ ln(2/3) ≈ -0.20273`.
   - `e^c (24, 6)`: `e^{2φ} = 1/4`, `φ = -ln 2 ≈ -0.69315`.
2. **Height differences `φ_L - φ_R` and `e^{φ_L - φ_R}` for `e, u, d`:**
   - `e (L vs e^c)`: `φ_L - φ_R = 0 - (-ln 2) = +ln 2 ≈ +0.69315`, `e^{2(φ_L - φ_R)} = 4`, `e^{φ_L - φ_R} = 2`.
   - `u (Q vs u^c)`: `e^{2(φ_L - φ_R)} = (8/7) / (2/3) = 12/7`, `e^{φ_L - φ_R} = √(12/7) ≈ 1.30931`, `φ_L - φ_R = ½ ln(12/7) ≈ 0.26950`.
   - `d (Q vs d^c)`: `e^{2(φ_L - φ_R)} = (8/7) / (7/8) = 64/49`, `e^{φ_L - φ_R} = 8/7 ≈ 1.14286`, `φ_L - φ_R = ln(8/7) ≈ 0.13353`.
3. **Order of kinds and what generations would need:**
   - All three height differences are positive (`d < u < e` in `φ_L - φ_R`: `0.1335 < 0.2695 < 0.6931`), and because `φ` depends only on `(E, Q)`, it is completely blind to generations in `TL` (and in `OLD` via `gN`).
   - What generations would need: distinct `(E, Q)` classes per generation, or an external/body height difference (like `m_τ/m_e ≈ 3477` requiring `Δφ ≈ ln(3477) ≈ 8.15` or `½ ln(...) ≈ 4.08`, whereas all 240 roots have `|φ| ≤ ln 2 ≈ 0.693`).
