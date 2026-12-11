# F11: One Hundred and Twenty (Machine side; E8 + stack level where needed for affine marks)

- **Searched first:** `registry.py find "squared marks"`; `HalfSteps.lean` (`S_eq`, `Wt`, `marks_sq`).
- **Tested:** Comparison between:
  1. `4 × ⟨dayVec, dayVec⟩ = 4 × 30 = 120` and the `4 × 4` Gram matrices of the fixed vectors `(b₀, b₁, b₂, b₃)` for both Latch (`L2`) and `F9` (`W7_8^3`, `E7_class_7`).
  2. The affine squared marks `∑ m_i² = 1² + 2² + 3² + 4² + 6² + 5² + 4² + 3² + 2² = 120` and the exact mark-weighted count `X = 120 n + Wt(α)` (`Wt(w) = 2w₀+3w₁+4w₂+6w₃+5w₄+4w₅+3w₆+2w₇`, `|Wt(α)| ≤ 119`) after four days of a frame (`U_frame = 1` returns E8 root `α` to `α`, shifting level `n` by `∑ f_j`).
- **Predictions (before running):**
  1. For Latch (`L2`), `F9 W7_8^3`, and `E7_class_7`, `∑_{j=0}^3 ⟨b_j, b_j⟩ = 120`, while the off-diagonal Gram entries differ (`[26,17,21]` vs `[27,26,27]` vs `[19,8,19]`).
  2. After the 4 days of a frame returning `α` to `α`, `ΔWt = 0` and `ΔX = 120 * (f₀ + f₁ + f₂ + f₃)`.
  3. For Latch, `f₀ + f₁ + f₂ + f₃ = 2 * twoA` is always even (`0 mod 2`), so `ΔX / 120 = 1` (`ΔX = 120`) NEVER occurs; in fact `ΔX = 0` on roots with `A = 0` (`twoA = 0`) and is an even multiple of `120` otherwise.
- **Results:**
  - P1 confirmed (`out.txt`): Latch Gram trace = `120` (`||∑ b_j||² = 376`), `F9 W7_8^3` Gram trace = `120` (`||∑ b_j||² = 440`), `∑ m_i² = 120` (`Wt ∈ [-119, 119]`).
  - P2 & P3 confirmed: since `U_frame = 1`, `ΔWt = 0` and `ΔX = 120 * (f₀+f₁+f₂+f₃)`. Both Latch and `F9 W7_8^3` give strictly even 4-day sums `∈ {-24..24}` (`0` roots give `ΔX = 120`; `16` roots in Latch and `20` in `F9` give `ΔX = 0`).
- **Slips & limits:** `4 × 30 = 120` (sum of day-vector norm squares) and `∑ m_i² = 120` (stack frame unit of the mark-weighted count `X`) share the integer `120` but are distinct quantities; after one 4-day frame, `X` shifts by `120 × (4A)`, never by `120 × 1 = 120`.
