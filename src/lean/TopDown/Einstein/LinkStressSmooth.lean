import Mathlib

/-!
# The second count over the eight links, for a smooth field (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-013
**Shows:**
- Formalises top-down statements including S_eq, second_count, second_count_main, main_diag_is_energy, diag_blind, main_off.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.LinkStressSmooth

open Filter Topology

noncomputable section

/-- The two signs. -/
def pm : Finset ℝ := {1, -1}

/-- The sum over the eight links `(±1, ±1, ±1)`. -/
def S (F : (Fin 3 → ℝ) → ℝ) : ℝ := ∑ a ∈ pm, ∑ b ∈ pm, ∑ c ∈ pm, F ![a, b, c]

lemma S_eq (F : (Fin 3 → ℝ) → ℝ) :
    S F = F ![1, 1, 1] + F ![1, 1, -1] + F ![1, -1, 1] + F ![1, -1, -1]
      + F ![-1, 1, 1] + F ![-1, 1, -1] + F ![-1, -1, 1] + F ![-1, -1, -1] := by
  have h : (1 : ℝ) ≠ -1 := by norm_num
  simp only [S, pm, Finset.sum_pair h]
  ring

/-- The slope part of a mover: `e · g`. -/
def dot (e g : Fin 3 → ℝ) : ℝ := e 0 * g 0 + e 1 * g 1 + e 2 * g 2

/-- The main part of the second count. -/
def main (A : ℝ) (g : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = j then 8 * (A ^ 2 + (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2)) else 16 * g i * g j

/-- **The second count with its remainder written out.** -/
theorem second_count (A : ℝ) (g : Fin 3 → ℝ) (r : (Fin 3 → ℝ) → ℝ) (i j : Fin 3) :
    S (fun e => e i * e j * (A - dot e g + r e) ^ 2)
      = main A g i j + S (fun e => e i * e j * (2 * (A - dot e g) * r e + r e ^ 2)) := by
  have h : ∀ e : Fin 3 → ℝ, e i * e j * (A - dot e g + r e) ^ 2
      = e i * e j * (A - dot e g) ^ 2 + e i * e j * (2 * (A - dot e g) * r e + r e ^ 2) := by
    intro e; ring
  have hS : ∀ F G : (Fin 3 → ℝ) → ℝ, S (fun e => F e + G e) = S F + S G := by
    intro F G; simp only [S_eq]; ring
  rw [show (fun e : Fin 3 → ℝ => e i * e j * (A - dot e g + r e) ^ 2) = _ from funext h, hS]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [S_eq, main, dot] <;> ring

/-- The remainder-free part: the second count of the plain slopes. -/
theorem second_count_main (A : ℝ) (g : Fin 3 → ℝ) (i j : Fin 3) :
    S (fun e => e i * e j * (A - dot e g) ^ 2) = main A g i j := by
  have := second_count A g (fun _ => 0) i j
  simpa [S_eq] using this

/-- **The diagonal part is the energy count**: the sum of the squares of the movers. -/
theorem main_diag_is_energy (A : ℝ) (g : Fin 3 → ℝ) (i : Fin 3) :
    S (fun e => (A - dot e g) ^ 2) = main A g i i := by
  fin_cases i <;> simp [S_eq, main, dot] <;> ring

/-- **The three diagonal places are equal.** -/
theorem diag_blind (A : ℝ) (g : Fin 3 → ℝ) (i j : Fin 3) : main A g i i = main A g j j := by
  simp [main]

/-- The off-diagonal part is `16` times the off-diagonal product of the slopes. -/
theorem main_off (A : ℝ) (g : Fin 3 → ℝ) (i j : Fin 3) (h : i ≠ j) :
    main A g i j = 16 * g i * g j := by
  simp [main, h]

/-- **False as briefed.** The Maxwell-type diagonal `gᵢ² − ½|g|²` separates the axes where the count
does not: for slopes `(1, 0, 0)` the `xx` and `yy` parts of the Maxwell stress differ, those of the
second count over the eight links are equal. -/
theorem maxwell_diag_differs :
    let g : Fin 3 → ℝ := ![1, 0, 0]
    (g 0 ^ 2 - (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) / 2) ≠ (g 1 ^ 2 - (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) / 2)
      ∧ main 0 g 0 0 = main 0 g 1 1 := by
  refine ⟨?_, diag_blind _ _ _ _⟩
  simp

/-! ## A smooth field -/

/-- The mover on the link `e` for links of size `h`: `W(t + h, x) − W(t, x + h e)`, at `p = (t, x)`. -/
def mover (W : ℝ × (Fin 3 → ℝ) → ℝ) (p : ℝ × (Fin 3 → ℝ)) (h : ℝ) (e : Fin 3 → ℝ) : ℝ :=
  W (p + (h, 0)) - W (p + (0, h • e))

lemma slope_tendsto (W : ℝ × (Fin 3 → ℝ) → ℝ) (p : ℝ × (Fin 3 → ℝ)) (hW : DifferentiableAt ℝ W p)
    (v : ℝ × (Fin 3 → ℝ)) :
    Tendsto (fun h : ℝ => h⁻¹ * (W (p + h • v) - W p)) (𝓝[≠] 0) (𝓝 (fderiv ℝ W p v)) := by
  have h1 : HasDerivAt (fun h : ℝ => p + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasFDerivAt W (fderiv ℝ W p) (p + (0 : ℝ) • v) := by
    simpa using hW.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 := (hasDerivAt_iff_tendsto_slope_zero.mp h3)
  simpa using h4

lemma mover_tendsto (W : ℝ × (Fin 3 → ℝ) → ℝ) (p : ℝ × (Fin 3 → ℝ)) (hW : DifferentiableAt ℝ W p)
    (e : Fin 3 → ℝ) :
    Tendsto (fun h : ℝ => h⁻¹ * mover W p h e) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ W p (1, 0) - fderiv ℝ W p (0, e))) := by
  have a := slope_tendsto W p hW ((1 : ℝ), (0 : Fin 3 → ℝ))
  have b := slope_tendsto W p hW ((0 : ℝ), e)
  refine (a.sub b).congr (fun h => ?_)
  simp only [mover, Prod.smul_mk, smul_zero, mul_sub]
  simp

lemma fderiv_split (L : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ) (e : Fin 3 → ℝ) :
    L (0, e) = dot e (fun k => L (0, Pi.single k 1)) := by
  have : ((0 : ℝ), e) = e 0 • ((0 : ℝ), (Pi.single 0 1 : Fin 3 → ℝ))
      + e 1 • ((0 : ℝ), (Pi.single 1 1 : Fin 3 → ℝ)) + e 2 • ((0 : ℝ), (Pi.single 2 1 : Fin 3 → ℝ)) := by
    refine Prod.ext (by simp) (funext fun k => ?_)
    fin_cases k <;> simp
  rw [this]; simp only [map_add, map_smul, smul_eq_mul]; simp [dot]

/-- **The second count of a smooth field.** For `W` differentiable at `p` (so for any `C¹` field,
`ContDiff ℝ 1 W`), with links of size `h`, the second count over the eight links divided by `h²`
tends to `main i j` of the time slope `A` and the space slopes `g`, as `h → 0`: `16 gᵢgⱼ` off the
diagonal, the energy count `8 (A² + |g|²)` on every diagonal place. -/
theorem second_count_smooth (W : ℝ × (Fin 3 → ℝ) → ℝ) (p : ℝ × (Fin 3 → ℝ))
    (hW : DifferentiableAt ℝ W p) (i j : Fin 3) :
    Tendsto (fun h : ℝ => h⁻¹ ^ 2 * S (fun e => e i * e j * mover W p h e ^ 2)) (𝓝[≠] 0)
      (𝓝 (main (fderiv ℝ W p (1, 0)) (fun k => fderiv ℝ W p (0, Pi.single k 1)) i j)) := by
  set A := fderiv ℝ W p (1, 0)
  set g : Fin 3 → ℝ := fun k => fderiv ℝ W p (0, Pi.single k 1)
  have key : ∀ e : Fin 3 → ℝ, Tendsto (fun h : ℝ => e i * e j * (h⁻¹ * mover W p h e) ^ 2) (𝓝[≠] 0)
      (𝓝 (e i * e j * (A - dot e g) ^ 2)) := by
    intro e
    have := (mover_tendsto W p hW e)
    rw [fderiv_split] at this
    exact (this.pow 2).const_mul _
  have hS : Tendsto (fun h : ℝ => S (fun e => e i * e j * (h⁻¹ * mover W p h e) ^ 2)) (𝓝[≠] 0)
      (𝓝 (S (fun e => e i * e j * (A - dot e g) ^ 2))) := by
    unfold S
    refine tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ =>
      tendsto_finsetSum _ (fun c _ => key _)))
  rw [second_count_main] at hS
  refine hS.congr (fun h => ?_)
  simp only [S]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  ring

end

end TopDown.Einstein.LinkStressSmooth
