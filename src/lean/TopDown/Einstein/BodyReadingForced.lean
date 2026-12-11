import TopDown.Einstein.ElectricStressSign
import TopDown.Einstein.RulerByDirection

/-!
# The body's reading is forced; and the source of the ruler by direction is forced (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-021, MAT-019
**Shows:**
- Formalises top-down statements including kept_iff_reading, cross_reading_keeps, reading_forced_plus, reading_forced_minus, reading_is_two_clocks, two_tables_must_write.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.BodyReadingForced

open Finset

section ChiAlgebra

open TopDown.Einstein.RulerRepair TopDown.Einstein.SixEquationsLeftover TopDown.Einstein.RulerByDirection

variable {A : Type*} [CommRing A] (D : Fin 3 → Derivation ℤ A A)

/-- **Momentum is kept exactly when the reading is the cross one, slope by slope.** -/
theorem kept_iff_reading (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v ρp ρm Ap Am : A)
    (hu : RulerRepair.lap D u = -ρp) (hv : RulerRepair.lap D v = -ρm) (i : Fin 3) :
    2 * (D 0 (stress D u v i 0) + D 1 (stress D u v i 1) + D 2 (stress D u v i 2)) +
        (Ap * D i u + Am * D i v) = 0 ↔
      (Ap - 2 * ρm) * D i u + (Am - 2 * ρp) * D i v = 0 := by
  rw [stress_div D hD, hu, hv]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- **The cross reading keeps momentum**, for any fields. -/
theorem cross_reading_keeps (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v ρp ρm : A)
    (hu : RulerRepair.lap D u = -ρp) (hv : RulerRepair.lap D v = -ρm) (i : Fin 3) :
    2 * (D 0 (stress D u v i 0) + D 1 (stress D u v i 1) + D 2 (stress D u v i 2)) +
        (2 * ρm * D i u + 2 * ρp * D i v) = 0 := by
  rw [kept_iff_reading D hD u v ρp ρm (2 * ρm) (2 * ρp) hu hv i]; ring

/-- **Nothing else does, for the first table**: in a direction where `u` slopes by one and `v`
does not slope, kept momentum gives `A₊ = 2ρ₋`. -/
theorem reading_forced_plus (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v ρp ρm Ap Am : A)
    (hu : RulerRepair.lap D u = -ρp) (hv : RulerRepair.lap D v = -ρm) (i : Fin 3)
    (h1 : D i u = 1) (h0 : D i v = 0)
    (hkept : 2 * (D 0 (stress D u v i 0) + D 1 (stress D u v i 1) + D 2 (stress D u v i 2)) +
        (Ap * D i u + Am * D i v) = 0) : Ap = 2 * ρm := by
  have h := (kept_iff_reading D hD u v ρp ρm Ap Am hu hv i).mp hkept
  rw [h1, h0] at h
  linear_combination h

/-- **And for the second**: `A₋ = 2ρ₊`. -/
theorem reading_forced_minus (hD : ∀ a b x, D a (D b x) = D b (D a x)) (u v ρp ρm Ap Am : A)
    (hu : RulerRepair.lap D u = -ρp) (hv : RulerRepair.lap D v = -ρm) (i : Fin 3)
    (h1 : D i v = 1) (h0 : D i u = 0)
    (hkept : 2 * (D 0 (stress D u v i 0) + D 1 (stress D u v i 1) + D 2 (stress D u v i 2)) +
        (Ap * D i u + Am * D i v) = 0) : Am = 2 * ρp := by
  have h := (kept_iff_reading D hD u v ρp ρm Ap Am hu hv i).mp hkept
  rw [h1, h0] at h
  linear_combination h

omit D in
/-- **The forced reading is Friday's two clocks**: with `2ρ₊ = μ + κ` and `2ρ₋ = μ − κ`, a body
reads `μ·(u + v) − κ·(u − v)`: its mass reads `U`, its charge reads `F` with the other sign. -/
theorem reading_is_two_clocks (u v ρp ρm μ κ : A) (hp : 2 * ρp = μ + κ) (hm : 2 * ρm = μ - κ) :
    2 * ρm * u + 2 * ρp * v = μ * (u + v) - κ * (u - v) := by
  rw [hp, hm]; ring

end ChiAlgebra

section MustWrite

open TopDown.Dynamics.Field.LinkWeightsStress

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]

/-- **What the two tables must write into the counts their links read.** -/
theorem two_tables_must_write (S : LinkSetting A ι) {κ : Type*} (counts : Finset κ) (g : ℝ)
    (hg : g ≠ 0) (w : ι → A) (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e)) (b : ι → κ → A)
    (hk : κ → A) (hchain : ∀ e, S.d (w e) = ∑ k ∈ counts, b e k * S.d (hk k))
    {p₀ p₁ p₂ q₀ q₁ q₂ srcU srcF : A}
    (hU : (p₂ + q₂) + (p₀ + q₀) = M S w (p₁ + q₁) + M S w (p₁ + q₁) + (2 * g) • srcU)
    (hF : (p₂ - q₂) + (p₀ - q₀) = M S w (p₁ - q₁) + M S w (p₁ - q₁) + (2 * g) • srcF)
    (ΔP : κ → ℝ)
    (hcount : ∀ k ∈ counts, ΔP k = -S.I (((1 / g) •
      ∑ e, b e k * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁)) * S.d (hk k))) :
    ((Pf S g (p₁ + q₁) (p₂ + q₂) - Pf S g (p₀ + q₀) (p₁ + q₁)) -
        (Pf S g (p₁ - q₁) (p₂ - q₂) - Pf S g (p₀ - q₀) (p₁ - q₁))) + ∑ k ∈ counts, ΔP k =
      -S.I (srcU * S.d (p₁ + q₁)) + S.I (srcF * S.d (p₁ - q₁)) := by
  rw [TopDown.Einstein.ElectricStressSign.link_mom_weighted S g hg w hw hU hF]
  have hA : ∑ e, S.I (S.d (w e) * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁))
      = ∑ e, ∑ k ∈ counts, S.I (b e k * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁) * S.d (hk k)) := by
    refine sum_congr rfl fun e _ => ?_
    rw [hchain e, sum_mul, map_sum]
    refine sum_congr rfl fun k _ => ?_
    congr 1; ring
  have hB : ∑ k ∈ counts, ΔP k
      = -((1 / g) * ∑ k ∈ counts, ∑ e,
          S.I (b e k * (p₁ * S.sh e q₁ + q₁ * S.sh e p₁) * S.d (hk k))) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k hkm => ?_
    rw [hcount k hkm, smul_mul_assoc, map_smul, smul_eq_mul, sum_mul, map_sum]
  rw [hA, hB, sum_comm]
  ring

end MustWrite

end TopDown.Einstein.BodyReadingForced
