# N1: The Phase of a χ (Machine side, continuous `ChiAsATable` check)

- **Searched first:** `registry.py find "complex structure"`, `"clock of four"`; `seen.py "complex structure"`, `"clock of four"`; `ChiAsATable.lean`.
- **Tested:** Continuous unit spinor `v ∈ ℂ²` (`‖v‖ = 1`, quaternion `q ∈ S³` with `chiTable = outer v`) rotated through the four phase steps `i^k v` (`k = 0,1,2,3`) against a fixed reference spinor `r ∈ ℂ²`:
  1. Invariance of `outer (e^{iφ} v) = outer v = chiTable`.
  2. Linear pairing `Re ⟨r, i^k v⟩` vs quadratic interference `‖r + i^k v‖²` and `‖v + i^k r‖²`.
  3. Expressing `A, x, y` in terms of `r` and `v` (and which Bloch / spinor coordinates are recovered vs lost).
- **Predictions (before running):**
  1. `outer (e^{iφ} v) = outer v` identically (`chiTable` is invariant under pure phase).
  2. Linear `Re ⟨r, (-i)^k v⟩` gives `(x, y, -x, -y)` (`A = 0`), while `‖r + (-i)^k v‖²` gives `(A+x, A+y, A-x, A-y)` with `A = ‖r‖² + ‖v‖²`, `x = 2 Re⟨r, v⟩`, `y = 2 Im⟨r, v⟩`.
  3. From `(A, x, y)`, only `‖v‖² = A - ‖r‖²` and the single complex projection `⟨r, v⟩ = (x + iy)/2` are recovered (`|⟨r,v⟩|² = tr(outer r * outer v) = (1 + b_r · b_v)/2`); the orthogonal component `v_⊥` (`2` real DOFs of a general quaternion, or `1` Bloch azimuth around `b_r` on the Bloch sphere) is unrecovered.
- **Results:** All three predictions confirmed to machine precision (`out.txt`): `max_phase_err_outer = 3.35e-16`, `max_lin_err = 0.0`, `max_quad_err = 8.88e-16`, `max_table_overlap_err = 3.61e-16`.
- **Slips & limits:** Notice `(x, y)` from `Re <r, (-i)^k v>` recovers only `2` real coordinates (`<r, v>`), leaving `arg <r_perp, v>` (`1` real DOF on the unit sphere `S³`, or azimuth about `b_r` on the Bloch sphere plus norm if unfixed) completely unrecovered; `chiTable` itself drops overall phase `e^{iφ}`, whereas `(A ± x, A ± y)` sees relative phase against `r` while losing the perpendicular part.
