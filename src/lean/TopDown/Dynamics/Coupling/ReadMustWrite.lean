import TopDown.Dynamics.Coupling.WalkMomentum

/-!
# What a body reads, it must write (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-015, WAL-082
**Shows:**
- Formalises top-down statements including loop_momentum_many.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Coupling.ReadMustWrite

open Finset TopDown.Dynamics.Coupling.WalkMomentum

variable {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]

/-- **The momentum of bodies joined to several fields.** `a i k` is the slope of body `i`'s angle in
field `k`; `hchain` is the chain rule for an angle that is a function of all the fields. -/
theorem loop_momentum_many (S : Setting A V) {ι κ : Type*} (bodies : Finset ι) (fields : Finset κ)
    (ψ ψ' : ι → V) (c s : ι → A) (a : ι → κ → A) (U₀ U₁ U₂ : κ → A) (g : κ → ℝ)
    (hg : ∀ k ∈ fields, g k ≠ 0)
    (hunit : ∀ i ∈ bodies, c i * c i + s i * s i = 1)
    (hchain : ∀ i ∈ bodies,
      c i * S.dA (s i) - s i * S.dA (c i) = ∑ k ∈ fields, a i k * S.dA (U₁ k))
    (hwalk : ∀ i ∈ bodies, ψ' i = flip S (c i) (s i) (S.move (ψ i)))
    (hfield : ∀ k ∈ fields, U₂ k + U₀ k = S.avg (U₁ k) + S.avg (U₁ k)
      + (2 * g k) • ∑ i ∈ bodies, -(a i k * ov S (S.move (ψ i)))) :
    ∑ i ∈ bodies, mom S (ψ' i) + ∑ k ∈ fields, Pf S (g k) (U₁ k) (U₂ k)
      = ∑ i ∈ bodies, mom S (ψ i) + ∑ k ∈ fields, Pf S (g k) (U₀ k) (U₁ k) := by
  have hb : ∀ i ∈ bodies, mom S (ψ' i) = mom S (ψ i)
      - ∑ k ∈ fields, S.I (a i k * S.dA (U₁ k) * ov S (S.move (ψ i))) := by
    intro i hi
    rw [hwalk i hi, flip_mom S _ _ (hunit i hi), hchain i hi, move_mom, sum_mul, map_sum]
  have hf : ∀ k ∈ fields, Pf S (g k) (U₁ k) (U₂ k) = Pf S (g k) (U₀ k) (U₁ k)
      + ∑ i ∈ bodies, S.I (a i k * S.dA (U₁ k) * ov S (S.move (ψ i))) := by
    intro k hk
    have h1 := field_mom S (g k) (hg k hk) (hfield k hk)
    have e : S.I ((∑ i ∈ bodies, -(a i k * ov S (S.move (ψ i)))) * S.dA (U₁ k))
        = -∑ i ∈ bodies, S.I (a i k * S.dA (U₁ k) * ov S (S.move (ψ i))) := by
      rw [sum_mul, map_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← map_neg]
      congr 1
      ring
    rw [e] at h1
    linarith
  have hc : ∑ i ∈ bodies, ∑ k ∈ fields, S.I (a i k * S.dA (U₁ k) * ov S (S.move (ψ i)))
      = ∑ k ∈ fields, ∑ i ∈ bodies, S.I (a i k * S.dA (U₁ k) * ov S (S.move (ψ i))) :=
    sum_comm
  rw [sum_congr rfl hb, sum_congr rfl hf, sum_sub_distrib, sum_add_distrib, hc]
  ring

end TopDown.Dynamics.Coupling.ReadMustWrite
