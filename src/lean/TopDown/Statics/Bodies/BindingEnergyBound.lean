import TopDown.Statics.Green.GreenRateEnd
import TopDown.Statics.Green.LazyWalkCarry

/-!
# Binding energy with a fully explicit finite-distance bound (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-047
**Shows:**
- Formalises top-down statements including C950_pos, one_le_eucl, Qw_nonneg, scale_pair, scale_cell, lazy_binding_explicit.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.BindingEnergyBound

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter TopDown.Statics.Bodies.BindingEnergy
open TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenRateEnd TopDown.Statics.Green.GreenRate
open Finset Filter Topology

noncomputable section

/-- The rate constant. -/
def C950 : ℝ := 3456 * √6 + 16 / Real.pi

lemma C950_pos : 0 < C950 := by unfold C950; positivity

lemma one_le_eucl {x : Z3} (hx : x ≠ 0) : 1 ≤ eucl x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
  exact h1.trans (abs_le_eucl x i)

lemma Qw_nonneg {κ : ℝ} (h0 : 0 ≤ κ) : 0 ≤ Qw κ := by
  unfold Qw
  have := one_le_G0
  apply div_nonneg (by linarith)
  nlinarith

/-- Rescaling the BCC bound (`D = 2d`, `C = 2c`, `δ_B ≤ 2δ`) to the lazy one: pair. -/
lemma scale_pair {d c wa wb X δ δB : ℝ} (hd : 0 < d) (hc : 0 < c) (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (hδB : δB ≤ 2 * δ)
    (h : |2 * d * (2 * c * X) - 2 * c * wa * (2 * c * wb)| ≤
      2 * c * wa * (2 * c * wb) * (δB / (2 * c) + (2 * c + δB) * (wa + wb) / (4 * (2 * d)))) :
    |d * (c * X) - c * wa * (c * wb)| ≤ c * wa * (c * wb) * (δ / c + (c + δ) * (wa + wb) / (4 * d)) := by
  have e : 2 * d * (2 * c * X) - 2 * c * wa * (2 * c * wb) =
      4 * (d * (c * X) - c * wa * (c * wb)) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  have hK : 0 ≤ c * wa * (c * wb) := by positivity
  have hr : δB / (2 * c) + (2 * c + δB) * (wa + wb) / (4 * (2 * d)) ≤
      δ / c + (c + δ) * (wa + wb) / (4 * d) := by
    have h1 : δB / (2 * c) ≤ δ / c := by
      rw [div_le_div_iff₀ (by positivity) hc]; nlinarith
    have h2 : (2 * c + δB) * (wa + wb) / (4 * (2 * d)) ≤ (c + δ) * (wa + wb) / (4 * d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 * c + δB) * (wa + wb) ≤ 2 * ((c + δ) * (wa + wb)) := by nlinarith
      nlinarith
    linarith
  have := mul_le_mul_of_nonneg_left hr hK
  nlinarith

/-- Rescaling, one cell. -/
lemma scale_cell {d c wa wb w X δ δB : ℝ} (hd : 0 < d) (hc : 0 < c) (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (hw : 0 ≤ w) (hδB : δB ≤ 2 * δ)
    (h : |2 * d * (2 * c * X) - 2 * c * wa * (2 * c * wb) / 2| ≤
      2 * c * wa * (2 * c * wb) * (δB / (2 * (2 * c)) + (2 * c + δB) * w / (4 * (2 * d)))) :
    |d * (c * X) - c * wa * (c * wb) / 2| ≤ c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * w / (4 * d)) := by
  have e : 2 * d * (2 * c * X) - 2 * c * wa * (2 * c * wb) / 2 =
      4 * (d * (c * X) - c * wa * (c * wb) / 2) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  have hK : 0 ≤ c * wa * (c * wb) := by positivity
  have hr : δB / (2 * (2 * c)) + (2 * c + δB) * w / (4 * (2 * d)) ≤
      δ / (2 * c) + (c + δ) * w / (4 * d) := by
    have h1 : δB / (2 * (2 * c)) ≤ δ / (2 * c) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : (2 * c + δB) * w / (4 * (2 * d)) ≤ (c + δ) * w / (4 * d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 * c + δB) * w ≤ 2 * ((c + δ) * w) := by nlinarith
      nlinarith
    linarith
  have := mul_le_mul_of_nonneg_left hr hK
  nlinarith

variable {lam : ℝ} {τ η : Z3 → ℝ}

/-- **Binding energy, fully explicit, at every finite separation** (lazy walk, all pairs of ℤ³;
no named hypothesis). `d = |a − b|`, `c = 1/π`, `M_i = c·Qw(k_i)`, `δ = C₉₅₀/d`. -/
theorem lazy_binding_explicit {a b : Z3} (hab : a ≠ b) {k : Z3 → ℝ} (hka0 : 0 < k a)
    (hka1 : k a < 1) (hkb0 : 0 < k b) (hkb1 : k b < 1) (hs : LazySteady (kS {a, b} k) lam τ η)
    (hlam : 0 < lam) :
    let d := eucl (a - b)
    let c := cL
    let wa := Qw (k a)
    let wb := Qw (k b)
    let Qa := srcL (kS {a, b} k) lam τ a
    let Qb := srcL (kS {a, b} k) lam τ b
    let δ := C950 / d
    |d * (c * ((wa - Qa) + (wb - Qb))) - c * wa * (c * wb)| ≤
        c * wa * (c * wb) * (δ / c + (c + δ) * (wa + wb) / (4 * d)) ∧
    |d * (c * (wa - Qa)) - c * wa * (c * wb) / 2| ≤
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wa / (4 * d)) ∧
    |d * (c * (wb - Qb)) - c * wa * (c * wb) / 2| ≤
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wb / (4 * d)) := by
  intro d c wa wb Qa Qb δ
  have hs' := lift_steady hs
  rw [kL_kS, image_pair] at hs'
  have hab' : dbl a ≠ dbl b := fun h => hab (dbl_injective h)
  have h := binding_bound hab' (k := kL k) (by rwa [kL_dbl]) (by rwa [kL_dbl]) (by rwa [kL_dbl])
    (by rwa [kL_dbl]) hs' hlam
  have ea : srcAt (kS {dbl a, dbl b} (kL k)) lam (lift lam τ) (dbl a) = Qa := by
    rw [← image_pair, srcAt_lift_kS]
  have eb : srcAt (kS {dbl a, dbl b} (kL k)) lam (lift lam τ) (dbl b) = Qb := by
    rw [← image_pair, srcAt_lift_kS]
  dsimp only at h
  rw [kL_dbl, kL_dbl, ea, eb, ← dbl_sub, eucl_dbl, cBCC_eq, ← Gz_eq_G] at h
  obtain ⟨h1, h2, h3⟩ := h
  -- the rate
  have hd1 : 1 ≤ d := one_le_eucl (sub_ne_zero.mpr hab)
  have hd : 0 < d := by linarith
  have hc : 0 < c := by show 0 < cL; unfold cL; positivity
  have hrate := lazy_rate (x := a - b) hd1
  have hδB : |Gz (a - b) * (2 * d) - 2 * c| ≤ 2 * δ := by
    have e : Gz (a - b) * (2 * d) - 2 * c = 2 * (d * Gz (a - b) - 1 / Real.pi) := by
      show Gz (a - b) * (2 * d) - 2 * cL = _; unfold cL; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hrate (by norm_num)
  have hwa : 0 ≤ wa := Qw_nonneg hka0.le
  have hwb : 0 ≤ wb := Qw_nonneg hkb0.le
  exact ⟨scale_pair hd hc hwa hwb hδB h3, scale_cell hd hc hwa hwb hwa hδB h1,
    scale_cell hd hc hwa hwb hwb hδB h2⟩

end

end TopDown.Statics.Bodies.BindingEnergyBound
