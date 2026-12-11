import TopDown.Statics.Bodies.TwoBodiesOwnRate
import Mathlib

/-!
# Many bodies at rest, each writing its own rate over the ruler (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-072
**Shows:**
- Formalises top-down statements including per_body_rule, writes_no_more_than_alone, one_body_alone, pull_pair_cancel, shortfall, shortfall_pos.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Proven (TopDown/Statics/Bodies/ManyBodiesOwnRate): for n bodies on any net with symmetric nonnegative table G, the writings w_i(1+u_i)^2=mu_i exist, are positive and no more than the own rate; pulls cancel in pairs; shortfall formula.
**Rests on:** none (mathematics only)
-/

open Finset

namespace TopDown.Statics.Bodies.ManyBodiesOwnRate

variable {n : ℕ}

/-- The field at body `i` from all the others: `∑_{j ≠ i} G i j · w j`. -/
noncomputable def field (G : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, G i j * w j

/-- **The system.** Every body writes its own rate over the ruler: `w i · (1 + u i)² = μ i`. -/
def Writes (G : Fin n → Fin n → ℝ) (μ w : Fin n → ℝ) : Prop :=
  ∀ i, w i * (1 + field G w i) ^ 2 = μ i

/-- **The one-body rule, at each body.** With the total kept (`T + H = 2`, `H = 1 + u`), equal
shares of the two writings are `μ/H²`; that is the same as `w·H² = μ`. -/
theorem per_body_rule (μ w u : ℝ) (hu : 1 + u ≠ 0) (T : ℝ) (hT : T + (1 + u) = 2) :
    (w = (μ / (1 + u) + μ * (T / (1 + u)) / (1 + u)) / 2) ↔ w * (1 + u) ^ 2 = μ := by
  rw [TopDown.Body.TwoWritings.total_kept_own_rate_over_ruler μ T (1 + u) hu hT]
  constructor
  · intro h; rw [h]; field_simp
  · intro h; rw [← h]; field_simp

/-- **Each writes more than nothing and no more than alone, for any number of bodies.** -/
theorem writes_no_more_than_alone (G : Fin n → Fin n → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (μ w : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) (h : Writes G μ w) :
    ∀ i, 0 < w i ∧ w i ≤ μ i ∧ 0 ≤ field G w i := by
  have hpos : ∀ i, 0 < w i := by
    intro i
    have hi := h i
    have hne : (1 + field G w i) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hi
      exact absurd hi.symm (hμ i).ne'
    have hsq : 0 < (1 + field G w i) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    by_contra hneg
    have : w i * (1 + field G w i) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hsq.le
    linarith [hμ i]
  intro i
  have hu : 0 ≤ field G w i :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hG i j) (hpos j).le)
  have h1 : (1 : ℝ) ≤ (1 + field G w i) ^ 2 := by nlinarith
  refine ⟨hpos i, ?_, hu⟩
  have := h i
  nlinarith [hpos i]

/-- **One body alone is unchanged**: nothing laid down there, it writes its own rate. -/
theorem one_body_alone (G : Fin n → Fin n → ℝ) (μ w : Fin n → ℝ) (h : Writes G μ w) (i : Fin n)
    (h0 : field G w i = 0) : w i = μ i := by
  have := h i
  rw [h0] at this
  simpa using this

/-- **The pull is the product of the writings, pair by pair, and the pulls cancel.** The pull
on `i` from `j` is `μ i · (2/(1+u i)²) · (G i j · w j)`: own rate times minus the slope of the
clock (`TwoBodiesOwnRate.clock_slope`) times what `j` lays down at `i`. -/
theorem pull_pair_cancel (G : Fin n → Fin n → ℝ) (hsymm : ∀ i j, G i j = G j i)
    (μ w : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) (hG : ∀ i j, 0 ≤ G i j) (h : Writes G μ w)
    (i j : Fin n) :
    μ i * (2 / (1 + field G w i) ^ 2) * (G i j * w j)
      = μ j * (2 / (1 + field G w j) ^ 2) * (G j i * w i) := by
  have hb := writes_no_more_than_alone G hG μ w hμ h
  have hi : 1 + field G w i ≠ 0 := by linarith [(hb i).2.2]
  have hj : 1 + field G w j ≠ 0 := by linarith [(hb j).2.2]
  have e1 := TopDown.Statics.Bodies.TwoBodiesOwnRate.pull_is_product_of_writings (μ i) (w i) (G i j * w j)
    (field G w i) hi (h i)
  have e2 := TopDown.Statics.Bodies.TwoBodiesOwnRate.pull_is_product_of_writings (μ j) (w j) (G j i * w i)
    (field G w j) hj (h j)
  rw [e1, e2, hsymm i j]
  ring

/-- **The shortfall of the sum.** The rates exceed the writings by `∑ w i (2 u i + u i²)`:
for two bodies `4kσ₁σ₂ + k²σ₁σ₂(σ₁+σ₂)`. It is not below nothing, and positive once some body feels a field, so a field
always leaves the whole short. -/
theorem shortfall (G : Fin n → Fin n → ℝ) (μ w : Fin n → ℝ) (h : Writes G μ w) :
    (∑ i, μ i) - ∑ i, w i = ∑ i, w i * (2 * field G w i + field G w i ^ 2) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← h i]; ring

theorem shortfall_pos (G : Fin n → Fin n → ℝ) (hG : ∀ i j, 0 ≤ G i j) (μ w : Fin n → ℝ)
    (hμ : ∀ i, 0 < μ i) (h : Writes G μ w) :
    0 ≤ ∑ i, w i * (2 * field G w i + field G w i ^ 2) := by
  have hb := writes_no_more_than_alone G hG μ w hμ h
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (hb i).1.le (by nlinarith [(hb i).2.2]))

/-! ### Existence -/

/-- The table with its diagonal set to zero. -/
noncomputable def K (G : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ := if i = j then 0 else G i j

theorem field_eq (G : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n) :
    field G w i = ∑ j, K G i j * w j := by
  unfold field
  have h0 : K G i i * w i = 0 := by simp [K]
  rw [← Finset.sum_erase Finset.univ (f := fun j => K G i j * w j) h0]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have : i ≠ j := fun e => (Finset.mem_erase.mp hj).1 e.symm
  simp [K, this]

/-- The function whose critical point gives the writings (`v i` is the square root of `w i`). -/
noncomputable def F (G : Fin n → Fin n → ℝ) (m : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i, v i ^ 2 + (1 / 4) * ∑ i, ∑ j, K G i j * v i ^ 2 * v j ^ 2 - ∑ i, m i * v i

theorem F_continuous (G : Fin n → Fin n → ℝ) (m : Fin n → ℝ) : Continuous (F G m) := by
  unfold F
  fun_prop

/-- Changing one coordinate: the change of `F` is that of a quadratic in that coordinate. -/
theorem F_update (G : Fin n → Fin n → ℝ) (hsymm : ∀ i j, G i j = G j i) (m v : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    F G m (Function.update v i t) - F G m v
      = (1 / 2) * (1 + ∑ j, K G i j * v j ^ 2) * (t ^ 2 - v i ^ 2) - m i * (t - v i) := by
  have hKs : ∀ a b, K G a b = K G b a := by
    intro a b; unfold K
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h, hsymm a b]
  have hKi : K G i i = 0 := by simp [K]
  set d := t ^ 2 - v i ^ 2 with hd
  set A := ∑ j, K G i j * v j ^ 2 with hA
  have s1 : ∑ l, (Function.update v i t l) ^ 2 - ∑ l, v l ^ 2 = d := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ l, (Function.update v i t l) ^ 2 - v l ^ 2 = if l = i then d else 0 := by
      intro l
      by_cases hl : l = i
      · subst hl; simp [hd]
      · simp [hl]
    simp [this]
  have s3 : ∑ l, m l * Function.update v i t l - ∑ l, m l * v l = m i * (t - v i) := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ l, m l * Function.update v i t l - m l * v l = if l = i then m i * (t - v i) else 0 := by
      intro l
      by_cases hl : l = i
      · subst hl; simp; ring
      · simp [hl]
    simp [this]
  have s2 : ∑ l, ∑ j, K G l j * (Function.update v i t l) ^ 2 * (Function.update v i t j) ^ 2
      - ∑ l, ∑ j, K G l j * v l ^ 2 * v j ^ 2 = 2 * d * A := by
    rw [← Finset.sum_sub_distrib]
    have key : ∀ l j, K G l j * (Function.update v i t l) ^ 2 * (Function.update v i t j) ^ 2
        - K G l j * v l ^ 2 * v j ^ 2
        = d * ((if l = i then K G l j * v j ^ 2 else 0)
              + (if j = i then K G l j * v l ^ 2 else 0)) := by
      intro l j
      by_cases hl : l = i <;> by_cases hj : j = i
      · subst hl; subst hj; simp [hKi]
      · subst hl; simp [hd, hj]; ring
      · subst hj; simp [hd, hl]; ring
      · simp [hl, hj]
    have : ∀ l, ∑ j, K G l j * (Function.update v i t l) ^ 2 * (Function.update v i t j) ^ 2
        - ∑ j, K G l j * v l ^ 2 * v j ^ 2 = d * ((if l = i then A else 0) + K G l i * v l ^ 2) := by
      intro l
      rw [← Finset.sum_sub_distrib]
      simp_rw [key]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      congr 1
      · by_cases hl : l = i
        · subst hl; simp [hA]
        · simp [hl]
      · simp
    rw [Finset.sum_congr rfl (fun l _ => this l)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have e1 : ∑ l, (if l = i then A else 0) = A := by simp
    have e2 : ∑ l, K G l i * v l ^ 2 = A := by
      rw [hA]; exact Finset.sum_congr rfl (fun l _ => by rw [hKs l i])
    rw [e1, e2]; ring
  unfold F
  linarith

/-- **The writings exist**, for any `n`, any symmetric `G ≥ 0`, any positive rates. -/
theorem exists_writings (G : Fin n → Fin n → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hsymm : ∀ i j, G i j = G j i) (μ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) :
    ∃ w : Fin n → ℝ, Writes G μ w := by
  set m : Fin n → ℝ := fun i => Real.sqrt (μ i) with hm
  have hm0 : ∀ i, 0 < m i := fun i => Real.sqrt_pos.mpr (hμ i)
  have hm2 : ∀ i, m i ^ 2 = μ i := fun i => Real.sq_sqrt (hμ i).le
  have hK0 : ∀ i j, 0 ≤ K G i j := by
    intro i j; unfold K; split_ifs
    · exact le_refl _
    · exact hG i j
  let S : Set (Fin n → ℝ) := Set.pi Set.univ (fun i => Set.Icc 0 (m i))
  have hS : IsCompact S := isCompact_univ_pi (fun i => isCompact_Icc)
  have hSne : S.Nonempty := ⟨0, fun i _ => ⟨le_refl _, (hm0 i).le⟩⟩
  obtain ⟨v, hvS, hvmin⟩ := hS.exists_isMinOn hSne (F_continuous G m).continuousOn
  have hvS' : ∀ i, 0 ≤ v i ∧ v i ≤ m i := fun i => hvS i (Set.mem_univ i)
  have hcrit : ∀ i, v i * (1 + ∑ j, K G i j * v j ^ 2) = m i := by
    intro i
    set A := ∑ j, K G i j * v j ^ 2 with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg (fun j _ => mul_nonneg (hK0 i j) (sq_nonneg _))
    have hc : 0 < 1 + A := by linarith
    set t := m i / (1 + A) with ht
    have ht0 : 0 ≤ t := div_nonneg (hm0 i).le hc.le
    have htm : t ≤ m i := by
      rw [ht, div_le_iff₀ hc]; nlinarith [hm0 i]
    have hmem : Function.update v i t ∈ S := by
      intro l _
      by_cases hl : l = i
      · subst hl; simpa using ⟨ht0, htm⟩
      · rw [Function.update_of_ne hl]; exact hvS' l
    have hle := hvmin hmem
    have hle : F G m v ≤ F G m (Function.update v i t) := hle
    have hd := F_update G hsymm m v i t
    have hct : (1 + A) * t = m i := by rw [ht]; field_simp
    have : (1 / 2) * (1 + A) * (t ^ 2 - v i ^ 2) - m i * (t - v i) ≥ 0 := by
      rw [← hd]; linarith
    have e : (1 / 2) * (1 + A) * (t ^ 2 - v i ^ 2) - m i * (t - v i)
        = -((1 / 2) * (1 + A) * (t - v i) ^ 2) := by
      rw [← hct]; ring
    rw [e] at this
    have h2 : (1 + A) * (t - v i) ^ 2 ≤ 0 := by linarith
    have h3 : (t - v i) ^ 2 ≤ 0 := by
      by_contra hh
      have : 0 < (t - v i) ^ 2 := not_le.mp hh
      nlinarith
    have h4 : t - v i = 0 := by nlinarith [sq_nonneg (t - v i)]
    have : v i = t := by linarith
    rw [this, mul_comm]; exact hct
  refine ⟨fun i => v i ^ 2, fun i => ?_⟩
  have e : field G (fun i => v i ^ 2) i = ∑ j, K G i j * v j ^ 2 := field_eq G _ i
  show (v i ^ 2) * (1 + field G (fun i => v i ^ 2) i) ^ 2 = μ i
  rw [e, ← hm2 i, ← hcrit i]; ring

end TopDown.Statics.Bodies.ManyBodiesOwnRate
