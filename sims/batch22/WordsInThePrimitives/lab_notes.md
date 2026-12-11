# Lab Notes — R2 `WordsInThePrimitives`

- **Searched first:** `registry.py find "hand" "backward"` (`CRY-1362` N21 `TheSearch`), `seen.py "words" "primitives"`, `sims/batch21/TheHandfulOfOperations/run.py` (`wire_turn`, `two_wire_hadamard`, `two_wire_exchange`).
- **Tested:** Enumerated all distinct `C^4` unitary words up to length 4 generated directly by W4's adopted primitives (`two_wire_hadamard`, `two_wire_exchange`, `wire_turn(pi, pi/2, +-m)`) combined with BCC Weyl hop steps (`fixed`, `strang`, `sim`), filtered through QUEUE's 6 requirements (`F1..F6`), plus exact length-8 primitive realization of `Cm(m)`.
- **Predicted BEFORE running:**
  - Exact same structural obstructions appear in primitive words as in `CRY-1362`'s irrep library:
    (a) Keeping `F1` (fixed-order 1-link) admits mass-shell solutions (depth-4 H-T-H mass words!), ALL of which fail `F4` (`O(p^2)` isotropy -> `0`).
    (b) Dropping `F1` (`strang` / `sim`) yields massive isotropic words that ALL fail `F6` (`one closed set of wires -> 0`), because every mass-shell operator mixes the two hands (`H(0,2) T(-m) T(m) H(0,2)`).
