import TopDown.Quantum.GridAtRest

/-!
# The grid in time: amounts that move (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-046, QUA-047, QUA-048
**Shows:**
- Formalises top-down statements including symm_swap, count_changes, count_on_rule, readings_agree, pair_part, at_rest.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.GridInTime

open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- The count of a history: what the bodies read, in full, plus the field's own part. -/
noncomputable def count (K : Matrix ι ι ℝ) (s U : ι → ℝ) : ℝ := s ⬝ᵥ U + (1 / 2) * (U ⬝ᵥ K *ᵥ U)

/-- A symmetric table can be moved across. -/
lemma symm_swap (K : Matrix ι ι ℝ) (hK : Kᵀ = K) (v w : ι → ℝ) : v ⬝ᵥ K *ᵥ w = w ⬝ᵥ K *ᵥ v := by
  rw [dotProduct_mulVec, ← hK, vecMul_transpose, hK, dotProduct_comm]

/-- **The count's change** under any change `V` of the field. -/
theorem count_changes (K : Matrix ι ι ℝ) (hK : Kᵀ = K) (s U V : ι → ℝ) :
    count K s (U + V) = count K s U + (s + K *ᵥ U) ⬝ᵥ V + (1 / 2) * (V ⬝ᵥ K *ᵥ V) := by
  have h := symm_swap K hK U V
  have h2 : (K *ᵥ U) ⬝ᵥ V = V ⬝ᵥ K *ᵥ U := dotProduct_comm _ _
  simp only [count, mulVec_add, dotProduct_add, add_dotProduct]
  linarith

/-- **On the field's rule the count is half of what the bodies read.** -/
theorem count_on_rule (K : Matrix ι ι ℝ) (s U : ι → ℝ) (h : K *ᵥ U = -s) :
    count K s U = (1 / 2) * (s ⬝ᵥ U) := by
  rw [count, h, dotProduct_neg, dotProduct_comm U s]
  ring

/-- **Over the whole history, what A reads of B's field is what B reads of A's.** -/
theorem readings_agree (K : Matrix ι ι ℝ) (hK : Kᵀ = K) (sa sb Ua Ub : ι → ℝ)
    (ha : K *ᵥ Ua = -sa) (hb : K *ᵥ Ub = -sb) : sa ⬝ᵥ Ub = sb ⬝ᵥ Ua := by
  have h := symm_swap K hK Ub Ua
  rw [ha, hb, dotProduct_neg, dotProduct_neg] at h
  rw [dotProduct_comm sa Ub, dotProduct_comm sb Ua]
  linarith

/-- **The pair's part.** For two bodies the count is each body's part with its own field, plus
half of what A reads of B's field, plus half of what B reads of A's. -/
theorem pair_part (K : Matrix ι ι ℝ) (sa sb Ua Ub : ι → ℝ)
    (ha : K *ᵥ Ua = -sa) (hb : K *ᵥ Ub = -sb) :
    count K (sa + sb) (Ua + Ub) =
      (1 / 2) * (sa ⬝ᵥ Ua) + (1 / 2) * (sb ⬝ᵥ Ub) + ((1 / 2) * (sa ⬝ᵥ Ub) + (1 / 2) * (sb ⬝ᵥ Ua)) := by
  have h : K *ᵥ (Ua + Ub) = -(sa + sb) := by rw [mulVec_add, ha, hb, neg_add]
  rw [count_on_rule K _ _ h]
  simp only [dotProduct_add, add_dotProduct]
  ring

/-! ## Histories of two bodies, each in two places -/

/-- The turn of the possibility "A in `i`, B in `j`" after `T` ticks: each body's own part, and
half of what each reads of the other's field as it has arrived, tick by tick. -/
noncomputable def turn (a b : Fin 2 → ℕ → ℝ) (ra rb : Fin 2 → Fin 2 → ℕ → ℝ) (i j : Fin 2)
    (T : ℕ) : ℝ :=
  ∑ t ∈ range T, (a i t + b j t + (ra i j t + rb i j t) / 2)

/-- **At rest it is the far mass.** -/
theorem at_rest (ma mb d : ℝ) (T : ℕ) :
    ∑ _t ∈ range T, (ma + mb + (-(ma * mb / d) + -(ma * mb / d)) / 2) =
      T * GridAtRest.farMass ma mb d := by
  simp only [sum_const, card_range, nsmul_eq_mul, GridAtRest.farMass]
  ring

/-- **No sharing before anything has arrived.** If up to tick `T` what A reads does not depend
on B's place, and what B reads does not depend on A's, the yardstick's difference is nothing. -/
theorem no_sharing_before_arrival (a b : Fin 2 → ℕ → ℝ) (ra rb : Fin 2 → Fin 2 → ℕ → ℝ)
    (pa pb : Fin 2 → ℕ → ℝ) (T : ℕ)
    (hA : ∀ t < T, ∀ i j, ra i j t = pa i t) (hB : ∀ t < T, ∀ i j, rb i j t = pb j t) :
    turn a b ra rb 0 0 T + turn a b ra rb 1 1 T - turn a b ra rb 0 1 T - turn a b ra rb 1 0 T
      = 0 := by
  have e : ∀ i j, turn a b ra rb i j T =
      ∑ t ∈ range T, (a i t + b j t + (pa i t + pb j t) / 2) := by
    intro i j
    refine sum_congr rfl fun t ht => ?_
    rw [hA t (mem_range.mp ht), hB t (mem_range.mp ht)]
  rw [e, e, e, e, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_eq_zero fun t _ => ?_
  ring

end TopDown.Quantum.GridInTime
