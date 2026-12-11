# Lab Notes — T7: SumOverTurnsAgain

- **Searched first:** `seen.py "KMS" "image"` (`CRY-1367`, Batch 21 `T3`), Batch 21 `M3` (`TheCoilIsTheStack.lean`).
- **Tested:**
  1. KMS image sum `sum_{n=-N}^{N} (-1)^n G_0(tau + n*beta)` against exact Fermi-Dirac thermal Green's function across 3 `(beta, E)` pairs and `N = 5, 10, 20, 40`.
  2. E9 -> E8 projection (`alpha + n*delta |-> alpha`) over the 240 E8 roots (`28` loops, `182` `±1` coils, `30` `±2` coils).
- **Predictions:**
  - KMS image sum converges exponentially (`O(e^{-beta E N})`) to exact `G_beta(tau)` (`~1e-16` by `N=40` for `beta*E >= 2`).
  - Because `IsRoot9 ≃ rl × Z` (every root has the identical fiber `Z`), summing over `n` with ANY `alpha`-independent weight `w(n)` induces exact uniform `1/240` on E8 (nothing thermal in the fiber sum alone); weighting by day-displacement `exp(-gamma |f(alpha)|)` groups the 240 roots into 3 discrete shells `(28, 182, 30)`.
