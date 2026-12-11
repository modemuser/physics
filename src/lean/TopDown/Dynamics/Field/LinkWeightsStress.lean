import Mathlib

/-!
# A field that reads weights on its links must write its own stress (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-018
**Shows:**
- Formalises top-down statements including I_anti, pair, mean_d, link_field_mom, field_must_write.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.LinkWeightsStress

open Finset

/-- Fields, a sum over space, a derivative, and the shifts along the links. -/
structure LinkSetting (A : Type*) [CommRing A] [Algebra ℝ A] (ι : Type*) where
  I : A →ₗ[ℝ] ℝ
  d : A →+ A
  d_mul : ∀ a b, d (a * b) = d a * b + a * d b
  I_d : ∀ a, I (d a) = 0
  sh : ι → A →+* A
  I_sh : ∀ e a, I (sh e a) = I a
  sh_d : ∀ e a, d (sh e a) = sh e (d a)
  opp : ι → ι
  opp_opp : ∀ e, opp (opp e) = e
  sh_opp : ∀ e a, sh e (sh (opp e) a) = a

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*} [Fintype ι]

/-- The mean over the neighbours with a weight on every link. -/
def M (S : LinkSetting A ι) (w : ι → A) (U : A) : A := ∑ e, w e * S.sh e U

/-- The field's momentum, counted between two of its values. -/
noncomputable def Pf (S : LinkSetting A ι) (g : ℝ) (U₁ U₂ : A) : ℝ :=
  -(1 / (2 * g)) * S.I (U₂ * S.d U₁)

omit [Fintype ι] in
lemma I_anti (S : LinkSetting A ι) (a b : A) : S.I (a * S.d b) = -S.I (S.d a * b) := by
  have h := S.I_d (a * b)
  rw [S.d_mul, map_add] at h
  linarith

omit [Fintype ι] in
/-- A link seen from its other end. -/
lemma pair (S : LinkSetting A ι) (w : ι → A) (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e)) (U : A)
    (e : ι) :
    S.I (w (S.opp e) * S.sh (S.opp e) U * S.d U) = S.I (w e * U * S.d (S.sh e U)) := by
  calc S.I (w (S.opp e) * S.sh (S.opp e) U * S.d U)
      = S.I (S.sh e (w (S.opp e) * S.sh (S.opp e) U * S.d U)) := (S.I_sh e _).symm
    _ = S.I (w e * U * S.d (S.sh e U)) := by
        congr 1
        rw [map_mul (S.sh e), map_mul (S.sh e), hw e, S.sh_opp, S.sh_opp, S.sh_d]

/-- **The weighted mean against the derivative of the field** is a sum over the links of the slope of the
weight times the field at the two ends. -/
theorem mean_d (S : LinkSetting A ι) (w : ι → A) (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e))
    (U : A) :
    S.I (M S w U * S.d U) = -(1 / 2) * ∑ e, S.I (S.d (w e) * (U * S.sh e U)) := by
  unfold M
  rw [sum_mul, map_sum]
  have h1 : ∑ e, S.I (w e * S.sh e U * S.d U) = ∑ e, S.I (w e * U * S.d (S.sh e U)) := by
    have hinv : Function.Involutive S.opp := S.opp_opp
    rw [← Equiv.sum_comp (Function.Involutive.toPerm S.opp hinv)
      (fun e => S.I (w e * S.sh e U * S.d U))]
    refine sum_congr rfl fun e _ => ?_
    show S.I (w (S.opp e) * S.sh (S.opp e) U * S.d U) = _
    exact pair S w hw U e
  have h2 : ∀ e, S.I (w e * S.sh e U * S.d U) + S.I (w e * U * S.d (S.sh e U))
      = -S.I (S.d (w e) * (U * S.sh e U)) := by
    intro e
    have h := S.I_d (w e * (U * S.sh e U))
    rw [S.d_mul, S.d_mul, map_add] at h
    have e1 : w e * (S.d U * S.sh e U + U * S.d (S.sh e U))
        = w e * S.sh e U * S.d U + w e * U * S.d (S.sh e U) := by ring
    rw [e1, map_add] at h
    linarith
  have hsum : ∑ e, S.I (w e * S.sh e U * S.d U) + ∑ e, S.I (w e * U * S.d (S.sh e U))
      = -∑ e, S.I (S.d (w e) * (U * S.sh e U)) := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun e _ => h2 e
  rw [← h1] at hsum
  linarith

/-- **One step of the rule in time with weights on the links.** -/
theorem link_field_mom (S : LinkSetting A ι) (g : ℝ) (hg : g ≠ 0) (w : ι → A)
    (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e)) {U₀ U₁ U₂ src : A}
    (h : U₂ + U₀ = M S w U₁ + M S w U₁ + (2 * g) • src) :
    Pf S g U₁ U₂ - Pf S g U₀ U₁
      = -S.I (src * S.d U₁) + (1 / (2 * g)) * ∑ e, S.I (S.d (w e) * (U₁ * S.sh e U₁)) := by
  have e1 : S.I (U₁ * S.d U₀) = -S.I (U₀ * S.d U₁) := by rw [I_anti, mul_comm]
  have e2 : S.I (U₂ * S.d U₁) + S.I (U₀ * S.d U₁)
      = 2 * S.I (M S w U₁ * S.d U₁) + 2 * g * S.I (src * S.d U₁) := by
    rw [← map_add, ← add_mul, h, add_mul, add_mul, map_add, map_add, smul_mul_assoc, map_smul,
      smul_eq_mul]
    ring
  rw [mean_d S w hw U₁] at e2
  have hgg : (1 / (2 * g)) * (2 * g) = 1 := by field_simp
  unfold Pf
  rw [e1]
  linear_combination (-(1 / (2 * g))) * e2 - (S.I (src * S.d U₁)) * hgg

/-- **What the field must write.** The weights are functions of counts `h k` (`hchain`: the chain rule,
`b e k` the slope of the weight of link `e` in count `k`). If the momentum of count `k` changes by
`−I(σ k · d(h k))` with `σ k` the field's product on the links times those slopes, the field and the counts
together change their momentum by the plain term only. -/
theorem field_must_write (S : LinkSetting A ι) {κ : Type*} (counts : Finset κ) (g : ℝ) (hg : g ≠ 0)
    (w : ι → A) (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e)) (b : ι → κ → A) (hk : κ → A)
    (hchain : ∀ e, S.d (w e) = ∑ k ∈ counts, b e k * S.d (hk k))
    {U₀ U₁ U₂ src : A} (h : U₂ + U₀ = M S w U₁ + M S w U₁ + (2 * g) • src)
    (ΔP : κ → ℝ)
    (hcount : ∀ k ∈ counts, ΔP k
      = -S.I (((1 / (2 * g)) • ∑ e, b e k * (U₁ * S.sh e U₁)) * S.d (hk k))) :
    (Pf S g U₁ U₂ - Pf S g U₀ U₁) + ∑ k ∈ counts, ΔP k = -S.I (src * S.d U₁) := by
  rw [link_field_mom S g hg w hw h]
  have hA : ∑ e, S.I (S.d (w e) * (U₁ * S.sh e U₁))
      = ∑ e, ∑ k ∈ counts, S.I (b e k * (U₁ * S.sh e U₁) * S.d (hk k)) := by
    refine sum_congr rfl fun e _ => ?_
    rw [hchain e, sum_mul, map_sum]
    refine sum_congr rfl fun k _ => ?_
    congr 1; ring
  have hB : ∑ k ∈ counts, ΔP k
      = -((1 / (2 * g)) * ∑ k ∈ counts, ∑ e, S.I (b e k * (U₁ * S.sh e U₁) * S.d (hk k))) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k hkm => ?_
    rw [hcount k hkm, smul_mul_assoc, map_smul, smul_eq_mul, sum_mul, map_sum]
  rw [hA, hB, sum_comm]
  ring

end TopDown.Dynamics.Field.LinkWeightsStress
