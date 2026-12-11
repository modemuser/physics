# Lab Notes — P2 `TheTraceFromLightLikeness`

- **Searched first:** `registry.py find "Fierz-Pauli" "trace"` (`CRY-1334`, `CRY-1355`, `CRY-1371`), `seen.py "Fierz-Pauli" "trace"`.
- **Tested:** Exact SymPy algebra of `Tr(eta h)`, `Tr(eta h eta h)`, and `Q_CRY(c) = 2 Tr(eta h eta h) - c (Tr(eta h))^2` on `h = (a o b + b o a)/2` with Minkowski norms `a^2, b^2`, compared against the exact BCC 14-ray conserved breathing monopole average from `CRY-1355`.
- **Predicted BEFORE running:**
  - `Tr(eta h) = a . b` and `Tr(eta h eta h) = (1/2) (a.b)^2 + (1/2) a^2 b^2`.
  - When `a^2 = b^2 = 0`, `2 Tr(eta h eta h) == (Tr(eta h))^2`, so `Q_CRY(c)` vanishes identically at **`c = 1`** (which is relative coefficient **`-1/2`** of `(Tr h)^2 / h^2`), the exact same `c = 1` that cancels the BCC breathing monopole!
  - However, we must honestly note what is NOT derived: vanishing on the null-product cone equates the two scalars (`2 h^2 = Tr^2`) without fixing the sign `-` over `+`, and `CRY-1334/1355`'s `-(Tr)^2` in front of `2 Tr(eta dPsi eta dPsi)` is relative coefficient `-1/2` (trace-reversal `hbar`), not `-1`.
