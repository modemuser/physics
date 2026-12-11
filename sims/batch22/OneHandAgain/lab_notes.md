# Lab Notes — R4 `OneHandAgain`

- **Searched first:** `registry.py find "hand" "backward"` (`CRY-1203`), `seen.py "anomaly" "three"`.
- **Tested:** Compared two interpretations of "reading a tick from its first half" against `CRY-1203`'s "one closed set of wires (weak force on L)":
  (a) stopping/measuring at the mid-tick (`W_fix(p/2)` alone); vs
  (b) coupling the weak vertex `P_L` only to the closed L wire set across the full `R1` two-half Strang cycle (`m in {0, 0.01, 0.08, 0.25}`).
- **Predicted BEFORE running:**
  - Stopping at the first half-tick alone (`W_fix(p/2)`) inherits the fixed-order `O(q)` anisotropy (`11.6%` at `q=0.05`? Wait: `q/2` gives ~`1.5%`? Let's observe the exact `q*q_0` scaling!).
  - Across the full tick, `L` closes identically at `m = 0` (`leak = 0`) and leaks to `R` as `sin(m)` at finite mass, matching weak gauge chirality + mass-induced L-R mixing.
