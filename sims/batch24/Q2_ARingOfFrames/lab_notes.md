# Q2: A Ring of Frames (Machine side, E8 only)

- **Searched first:** `registry.py find "ring of frames"`, `"closed triple"`; `seen.py "ring of frames"`, `"closed triple"`.
- **Tested:** All `23` `W`-rings under `latchFrame`: ring length `L`, `f(χ)`, distinct frames along the ring, whether the frame is constant around the ring, whether the ring sum vanishes (`∑_{ring} F = 0`), and the sequence of `(A, x, y)` along each ring.
- **Predictions (before running):**
  1. Only the `2`-element `γ`-ring (where `W γ = -γ`, `f = 0`, `⟨γ, α₀⟩ = ⟨γ, α₁⟩ = 0`? Let's verify!) or any ring perpendicular to `E2` gives a constant frame `(0,0,0,0)` or `(f,f,f,f)`; rings with turning `(p, q)` oscillate in `(x, y)` with fixed `f = F`.
  2. Ring frame sum vanishes iff `f = 0` (`Q1` identity `ring_sum = (L*f/30)*[30,26,17,21]`).
- **Results (verified):**
  - `total_rings = 23`: `constant = 0`, `turning = 23`, `zero_sum = 7` (`L ∈ {2,3,5,6,10,15,30}`).
  - Prediction 1 **FAILED** on the `2`-element `γ`-ring (`ring 0`, `L=2`, `f=0`): because `W γ = -γ` and `γ` is NOT perpendicular to `E2`, its frame flips sign (`F(γ) ≠ 0`, `uniq = 2`, `sum = [0,0,0,0]`). Every single `W`-ring turns in frame!
  - Prediction 2 CONFIRMED: `sum = [0,0,0,0]` for all `7` rings with `f = 0`; all `16` rings with `f ≠ 0` sum to `(L*f/30) * [30, 26, 17, 21]`.
- **Slips & limits:** None.
