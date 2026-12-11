import Mathlib
import TopDown.Body.Handedness

/-!
# `n` lines carry `n − 3` hand angles (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-048
**Shows:**
- Take `n` lines with directions `d 0, …, d (n−1)` in three dimensions. A phase on each line is a point of `ℝⁿ`. A shift of the wave number by `k` changes the phases by `(k·d 0, …, k·d (n−1))` (the dot of `LinesFrame`, the one `Handedness.shift_is_no_hand` uses). That is a linear map `shiftMap d : ℝ³ → ℝⁿ`.
- `shiftMap_injective_iff_span`: `shiftMap d` is injective exactly when the directions span three-dimensional space.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Body.HandCount

open Module

/-- The shift of the wave number by `k`, as the change of the phase on each of `n` lines. -/
noncomputable def shiftMap {n : ℕ} (d : Fin n → Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun k := fun i => TopDown.Chi.LinesFrame.dot k (d i)
  map_add' k l := by
    funext i; simp only [TopDown.Chi.LinesFrame.dot, Pi.add_apply]; ring
  map_smul' c k := by
    funext i; simp only [TopDown.Chi.LinesFrame.dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The hand angles: the phases on the lines, modulo shifts of the wave number. -/
abbrev HandSpace {n : ℕ} (d : Fin n → Fin 3 → ℝ) : Type :=
  (Fin n → ℝ) ⧸ LinearMap.range (shiftMap d)

/-- The directions span three-dimensional space. -/
def Spans {n : ℕ} (d : Fin n → Fin 3 → ℝ) : Prop :=
  Submodule.span ℝ (Set.range d) = ⊤

theorem shiftMap_apply {n : ℕ} (d : Fin n → Fin 3 → ℝ) (k : Fin 3 → ℝ) (i : Fin n) :
    shiftMap d k i = TopDown.Chi.LinesFrame.dot k (d i) := rfl

/-- If the directions span, a shift that changes no phase is no shift. -/
theorem injective_of_spans {n : ℕ} {d : Fin n → Fin 3 → ℝ} (h : Spans d) :
    Function.Injective (shiftMap d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro k hk
  have hk' : ∀ i, TopDown.Chi.LinesFrame.dot k (d i) = 0 := fun i => by
    have := congrFun hk i
    simpa [shiftMap_apply] using this
  -- the linear form `v ↦ k·v` kills every direction, hence the span, hence everything
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => TopDown.Chi.LinesFrame.dot k v
      map_add' := fun v w => by simp only [TopDown.Chi.LinesFrame.dot, Pi.add_apply]; ring
      map_smul' := fun c v => by
        simp only [TopDown.Chi.LinesFrame.dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle : Submodule.span ℝ (Set.range d) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : TopDown.Chi.LinesFrame.dot k (d i) = 0 := hk' i
    have h2 : f (d i) = 0 := by
      show TopDown.Chi.LinesFrame.dot k (d i) = 0
      exact this
    exact h2
  rw [h] at hle
  have hkk : f k = 0 := hle (Submodule.mem_top)
  have hkk' : k 0 * k 0 + k 1 * k 1 + k 2 * k 2 = 0 := hkk
  have h0 : k 0 = 0 := by nlinarith [mul_self_nonneg (k 0), mul_self_nonneg (k 1), mul_self_nonneg (k 2)]
  have h1 : k 1 = 0 := by nlinarith [mul_self_nonneg (k 0), mul_self_nonneg (k 1), mul_self_nonneg (k 2)]
  have h2 : k 2 = 0 := by nlinarith [mul_self_nonneg (k 0), mul_self_nonneg (k 1), mul_self_nonneg (k 2)]
  funext j
  fin_cases j <;> simp [h0, h1, h2]

/-- If no shift changes all phases but zero, the directions span. -/
theorem spans_of_injective {n : ℕ} {d : Fin n → Fin 3 → ℝ}
    (h : Function.Injective (shiftMap d)) : Spans d := by
  by_contra hne
  have hlt : Submodule.span ℝ (Set.range d) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  -- the form `f` is `v ↦ k·v` with `k j = f (e_j)`
  let k : Fin 3 → ℝ := fun j => f (Pi.single j 1)
  have hfk : ∀ v : Fin 3 → ℝ, f v = TopDown.Chi.LinesFrame.dot k v := by
    intro v
    have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin 3 → ℝ) := by
      funext m; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Fin.sum_univ_three, TopDown.Chi.LinesFrame.dot, k]
    ring
  have hker : shiftMap d k = shiftMap d 0 := by
    funext i
    have hi : f (d i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
    rw [hfk] at hi
    simp [shiftMap_apply, TopDown.Chi.LinesFrame.dot] at hi ⊢
    linarith
  have hk0 : k = 0 := h hker
  apply hf0
  refine LinearMap.ext fun v => ?_
  rw [hfk, hk0]
  simp [TopDown.Chi.LinesFrame.dot]

/-- **The shift of the wave number is injective exactly when the directions span.** -/
theorem shiftMap_injective_iff_span {n : ℕ} (d : Fin n → Fin 3 → ℝ) :
    Function.Injective (shiftMap d) ↔ Spans d :=
  ⟨spans_of_injective, injective_of_spans⟩

/-- **`n` lines whose directions span carry `n − 3` hand angles** (as `finrank + 3 = n`). -/
theorem hand_angles_count {n : ℕ} {d : Fin n → Fin 3 → ℝ} (h : Spans d) :
    finrank ℝ (HandSpace d) + 3 = n := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (shiftMap d))
  have h2 : finrank ℝ (LinearMap.range (shiftMap d)) = 3 := by
    rw [LinearMap.finrank_range_of_inj (injective_of_spans h)]
    simp
  simpa [h2] using h1

/-- The same, as a subtraction. -/
theorem hand_angles_eq_sub {n : ℕ} {d : Fin n → Fin 3 → ℝ} (h : Spans d) :
    finrank ℝ (HandSpace d) = n - 3 := by
  have := hand_angles_count h
  omega

/-- Fewer than three lines cannot span three-dimensional space. -/
theorem fewer_than_three_no_span {n : ℕ} (hn : n < 3) (d : Fin n → Fin 3 → ℝ) :
    ¬ Spans d := by
  intro h
  have h1 := hand_angles_count h
  omega

/-- The four lines of `Handedness.four_lines_one_hand`. -/
def fourLines : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem fourLines_spans : Spans fourLines := by
  apply spans_of_injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro k hk
  have h0 := congrFun hk 0
  have h1 := congrFun hk 1
  have h2 := congrFun hk 2
  simp [shiftMap_apply, TopDown.Chi.LinesFrame.dot, fourLines] at h0 h1 h2
  funext j
  fin_cases j <;> simp <;> linarith

/-- **Four lines: one hand angle** (the parent's case, recovered). -/
theorem four_lines_count : finrank ℝ (HandSpace fourLines) = 1 := by
  have := hand_angles_count fourLines_spans
  omega

/-- The three axis lines. -/
def threeAxes : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

theorem threeAxes_spans : Spans threeAxes := by
  apply spans_of_injective
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro k hk
  have h0 := congrFun hk 0
  have h1 := congrFun hk 1
  have h2 := congrFun hk 2
  simp [shiftMap_apply, TopDown.Chi.LinesFrame.dot, threeAxes] at h0 h1 h2
  funext j
  fin_cases j <;> simp [h0, h1, h2]

/-- **Three axis lines: no hand angle** (the parent's case, recovered). -/
theorem three_axes_count : finrank ℝ (HandSpace threeAxes) = 0 := by
  have := hand_angles_count threeAxes_spans
  omega

end TopDown.Body.HandCount
