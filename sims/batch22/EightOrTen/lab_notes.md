# Lab Notes — P1 `EightOrTen`

- **Searched first:** `registry.py find "Fierz-Pauli" "trace"` (`CRY-1334`, `CRY-1355`, `CRY-1371`), `seen.py "Fierz-Pauli" "trace"`.
- **Tested:** Exact symbolic determinant and all 16 `3x3` minors of `h = (a o b + b o a)/2`, plus numerical Jacobian rank over `Sym10` for unconstrained `(a, b) in R^8` and light-like `(a^2 = b^2 = 0)` pairs.
- **Predicted BEFORE running:**
  - `det(h) = 0` and all `3x3` minors vanish identically (rank `<= 2`).
  - Rescaling invariance `(a, b) -> (lam a, b/lam)` removes 1 DOF, leaving **7** free numbers for unconstrained `(a, b)` and **5** free numbers for two light-like vectors (`3 + 3 - 1 = 5`).
