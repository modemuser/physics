import TopDown.Statics.Bodies.ExtendedMatter

/-!
# Each source is reduced by half the potential of the others (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-045, STA-060
**Shows:**
- Formalises top-down statements including source_half.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.HalfPotential

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter
open Finset

noncomputable section

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

/-- **Half the potential of the others.** With matter on the finite set `S`, the source strength of
a cell `s ∈ S` is its strength alone times `1 − U'/2`, where `U'` is the potential of the other
cells of `S` at `s`. -/
theorem source_half (hs : BCCSteady k lam τ η) (hlam : lam ≠ 0) {S : Finset Z3}
    (hk : ∀ x, x ∉ S → k x = 0) {s : Z3} (hsS : s ∈ S) (hk0 : 0 ≤ k s) :
    srcAt k lam τ s = Qw (k s) * (1 - pot (S.erase s) (srcAt k lam τ) s / 2) := by
  have E := source_system hs hlam hk s
  have hsplit : ∑ t ∈ S, srcAt k lam τ t * avg G (s - t) =
      srcAt k lam τ s * (G 0 - 1) + pot (S.erase s) (srcAt k lam τ) s := by
    rw [← add_sum_erase S _ hsS, sub_self, avg_G, ite_eq_left rfl]
    congr 1
    unfold pot
    refine sum_congr rfl fun t ht => ?_
    have hne : s - t ≠ 0 := sub_ne_zero.mpr (ne_of_mem_erase ht).symm
    rw [avg_G, ite_eq_right hne]; ring
  rw [hsplit] at E
  have hD : 0 < 1 + k s * (G 0 - 1) := by nlinarith [one_le_G0]
  have hw := Qw_mul (k s) hk0
  have h : (1 + k s * (G 0 - 1)) *
      (srcAt k lam τ s - Qw (k s) * (1 - pot (S.erase s) (srcAt k lam τ) s / 2)) = 0 := by
    linear_combination E - (1 - pot (S.erase s) (srcAt k lam τ) s / 2) * hw
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

end

end TopDown.Statics.Bodies.HalfPotential
