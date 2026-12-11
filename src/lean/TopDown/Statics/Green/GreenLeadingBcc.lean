import TopDown.Statics.Green.GreenLeading
import TopDown.Statics.Green.GreenSharpBcc

/-!
# Run 968 step 3 on BCC — the leading term on the all-even sites (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-030
**Shows:**
- Formalises top-down statements including G_expansion_even.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenLeadingBcc

open TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry TopDown.Statics.Green.GreenLeadingStep TopDown.Statics.Green.GreenLeading

noncomputable section

/-- **The leading term on BCC (all-even sites).** For all-even `x` with `|x| ≥ 2000`:
`|G x − (2/π)/|x| − (3 − 5Σxᵢ⁴/|x|⁴)/(2π|x|³)| ≤ 80/|x|⁴`.
On the axis the cubic coefficient is `−1/π = −0.318`; on the diagonal it is `+2/(3π) = +0.212`
(run 933 measured −0.31…−0.32 and +0.21…+0.22). -/
theorem G_expansion_even {x : Z3} (hx : AllEven x) (hr : 2000 ≤ eucl x) :
    |G x - cBCC / eucl x - (3 - 5 * S4 x / eucl x ^ 4) / (2 * Real.pi * eucl x ^ 3)| ≤ 80 / eucl x ^ 4 := by
  set y := half x
  have e1 : eucl x = 2 * eucl y := by
    have := eucl_dbl y; rw [dbl_half hx] at this; exact this
  have e2 : G x = Gz y := by
    have := Gz_eq_G y; rw [dbl_half hx] at this; exact this.symm
  have exy : ∀ i, (x i : ℝ) = 2 * (y i : ℝ) := by
    intro i
    have := congrFun (dbl_half hx) i
    simp only [dbl] at this
    rw [← this]; push_cast; ring
  have e3 : S4 x = 16 * S4 y := by unfold S4; rw [exy 0, exy 1, exy 2]; ring
  have hy : 1000 ≤ eucl y := by linarith
  have hy0 : 0 < eucl y := by linarith
  have h := Gz_expansion hy
  rw [e1, e2, e3]
  have ec : cBCC / (2 * eucl y) = 1 / (Real.pi * eucl y) := by unfold cBCC; field_simp
  have el : (3 - 5 * (16 * S4 y) / (2 * eucl y) ^ 4) / (2 * Real.pi * (2 * eucl y) ^ 3) =
      (3 - 5 * S4 y / eucl y ^ 4) / (16 * Real.pi * eucl y ^ 3) := by field_simp; ring
  rw [ec, el]
  calc _ ≤ 5 / eucl y ^ 4 := h
    _ = 80 / (2 * eucl y) ^ 4 := by field_simp; ring

end

end TopDown.Statics.Green.GreenLeadingBcc
