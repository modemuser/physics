import Mathlib
import TopDown.Dynamics.Body.DiracWalk

/-!
# Spin on a net: an exploration (nothing adopted) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-050, BOD-051
**Shows:**
- Formalises top-down statements including move_by_links, move_plus, move_minus, turns_do_not_cancel, link_turn_pair, full_turn_is_minus.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- The rest of the argument is by hand; spin is untouched by the bounce (BOD-008).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.SpinOnLinks

open Quaternion

/-- **The move of `DiracWalk`, written out.** -/
theorem move_by_links (a b c : ℝ) :
    ((1 : ℍ[ℝ]) - ⟨0, a, 0, 0⟩) * ((1 : ℍ[ℝ]) - ⟨0, 0, b, 0⟩) * ((1 : ℍ[ℝ]) - ⟨0, 0, 0, c⟩) =
      ⟨1 + a * b * c, -(a - b * c), -(b + a * c), -(c - a * b)⟩ := by
  ext <;> simp <;> ring

/-- On the four with `abc = 1`: a quarter turn about the middle axis (twice it). -/
theorem move_plus (a b c : ℝ) (ha : a ^ 2 = 1) (hc : c ^ 2 = 1) (h : a * b * c = 1) :
    ((1 : ℍ[ℝ]) - ⟨0, a, 0, 0⟩) * ((1 : ℍ[ℝ]) - ⟨0, 0, b, 0⟩) * ((1 : ℍ[ℝ]) - ⟨0, 0, 0, c⟩) =
      ⟨2, 0, -(2 * b), 0⟩ := by
  have hbc : b * c = a := by linear_combination a * h - b * c * ha
  have hab : a * b = c := by linear_combination c * h - a * b * hc
  have hac : a * c = b := by
    have hb : b = a * c := by linear_combination (a * c) * h - b * (a ^ 2 * hc + ha)
    linarith
  rw [move_by_links]
  ext <;> simp <;> nlinarith [h, hbc, hab, hac]

/-- On the four with `abc = −1`: a half turn about a face diagonal (twice it, with a sign). -/
theorem move_minus (a b c : ℝ) (ha : a ^ 2 = 1) (hc : c ^ 2 = 1) (h : a * b * c = -1) :
    ((1 : ℍ[ℝ]) - ⟨0, a, 0, 0⟩) * ((1 : ℍ[ℝ]) - ⟨0, 0, b, 0⟩) * ((1 : ℍ[ℝ]) - ⟨0, 0, 0, c⟩) =
      ⟨0, -(2 * a), 0, -(2 * c)⟩ := by
  have hbc : b * c = -a := by linear_combination a * h - b * c * ha
  have hab : a * b = -c := by linear_combination c * h - a * b * hc
  have hac : a * c = -b := by
    have hb : b = -(a * c) := by linear_combination (a * c) * h - b * ha - b * a ^ 2 * hc
    linarith
  rw [move_by_links]
  ext <;> simp <;> nlinarith [h, hbc, hab, hac]

/-- **Two turns never cancel each other.** -/
theorem turns_do_not_cancel {R : Type*} [Ring R] [StarRing R] [Nontrivial R] (U V : R)
    (hU : U * star U = 1) (hV : star V * V = 1) : star U * V ≠ 0 := by
  intro h
  have hV0 : V = 0 := by
    calc V = (U * star U) * V := by rw [hU, one_mul]
      _ = U * (star U * V) := by rw [mul_assoc]
      _ = 0 := by rw [h, mul_zero]
  rw [hV0, mul_zero] at hV
  exact zero_ne_one hV

/-- **A link and its way back.** -/
theorem link_turn_pair {R : Type*} [Ring R] [Algebra ℂ R] (σ : R) (cx sx ca sa : ℝ) :
    ((cx : ℂ) - Complex.I * sx) • ((ca : ℂ) • (1 : R) - (Complex.I * sa) • σ) +
      ((cx : ℂ) + Complex.I * sx) • ((ca : ℂ) • (1 : R) + (Complex.I * sa) • σ) =
    ((2 : ℂ) * cx * ca) • (1 : R) - ((2 : ℂ) * sx * sa) • σ := by
  set kx : ℂ := Complex.I * sx with hkx
  set ka : ℂ := Complex.I * sa with hka
  have hk : kx * ka = -((sx : ℂ) * sa) := by
    rw [hkx, hka]; linear_combination ((sx : ℂ) * sa) * Complex.I_sq
  have e : ((cx : ℂ) - kx) • ((ca : ℂ) • (1 : R) - ka • σ) +
      ((cx : ℂ) + kx) • ((ca : ℂ) • (1 : R) + ka • σ) =
      ((2 : ℂ) * cx * ca) • (1 : R) + ((2 : ℂ) * (kx * ka)) • σ := by module
  rw [e, hk]; module

/-- **A full turn of a two-state amount is minus one.** -/
theorem full_turn_is_minus {R : Type*} [Ring R] [Algebra ℂ R] (σ : R) :
    ((Real.cos Real.pi : ℝ) : ℂ) • (1 : R) - (Complex.I * ((Real.sin Real.pi : ℝ) : ℂ)) • σ = -1 := by
  simp

/-- **The spin walk's speed against the net's wave speed.** -/
theorem spin_speed_ratio (d : ℝ) (hd : d ≠ 0) : d / 3 / (d / Real.sqrt 3) = 1 / Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

end TopDown.Body.SpinOnLinks
