import TopDown.Statics.Green.GreenTail
import TopDown.Statics.Green.LazyWalkCarry

/-!
# Run 933's F is a theorem (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-028
**Shows:**
- Formalises top-down statements including BCC_even_or_odd, far_le, tendsto_eucl_farE, tendsto_eucl_farO, eventually_even, eventually_odd.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenFar

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry
open TopDown.Statics.Green.GreenTail
open Finset Filter Topology

noncomputable section

/-- Far out on the all-even sites. -/
def farE : Filter Z3 := comap eucl atTop ⊓ 𝓟 {x | AllEven x}

/-- Far out on the all-odd sites. -/
def farO : Filter Z3 := comap eucl atTop ⊓ 𝓟 {x | AllOdd x}

lemma BCC_even_or_odd {x : Z3} (h : BCC x) : AllEven x ∨ AllOdd x := by
  unfold BCC at h; unfold AllEven AllOdd
  obtain ⟨h1, h2⟩ := h
  rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
  · left; intro i; match i with | 0 => omega | 1 => omega | 2 => omega
  · right; intro i; match i with | 0 => omega | 1 => omega | 2 => omega

lemma far_le : far ≤ farE ⊔ farO := by
  unfold far farE farO
  rw [← inf_sup_left, sup_principal]
  exact inf_le_inf_left _ (principal_mono.2 (fun x hx => BCC_even_or_odd hx))

lemma tendsto_eucl_farE : Tendsto eucl farE atTop := tendsto_comap.mono_left inf_le_left

lemma tendsto_eucl_farO : Tendsto eucl farO atTop := tendsto_comap.mono_left inf_le_left

lemma eventually_even : ∀ᶠ x in farE, AllEven x := mem_inf_of_right (mem_principal_self _)

lemma eventually_odd : ∀ᶠ x in farO, AllOdd x := mem_inf_of_right (mem_principal_self _)

lemma tendsto_half : Tendsto half farE (comap eucl atTop) := by
  rw [tendsto_comap_iff]
  have h : Tendsto (fun x => eucl x / 2) farE atTop := tendsto_eucl_farE.atTop_div_const (by norm_num)
  refine h.congr' ?_
  filter_upwards [eventually_even] with x hx
  have e := eucl_dbl (half x)
  rw [dbl_half hx] at e
  show eucl x / 2 = eucl (half x)
  rw [e]; ring

/-- **Even sites.** `G x·|x| → 2/π` on the all-even sites. -/
theorem even_tendsto : Tendsto (fun x => G x * eucl x) farE (𝓝 cBCC) := by
  have h := (lazy_tail.comp tendsto_half).const_mul 2
  have hc : 2 * (1 / Real.pi) = cBCC := by unfold cBCC; ring
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_even] with x hx
  simp only [Function.comp]
  have e1 := eucl_dbl (half x); rw [dbl_half hx] at e1
  have e2 := Gz_eq_G (half x); rw [dbl_half hx] at e2
  rw [e1, e2]; ring

lemma eucl_add_le (x e : Z3) : |eucl x - eucl (x + e)| ≤ eucl (-e) := by
  have := eucl_sub_le x (-e); rwa [sub_neg_eq_add] at this

lemma tendsto_add_odd {e : Z3} (he : e ∈ steps) : Tendsto (fun x => x + e) farO farE := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have h1 : Tendsto (fun x => eucl x + -eucl (-e)) farO atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_eucl_farO
    refine tendsto_atTop_mono (fun x => ?_) h1
    have := eucl_add_le x e
    show eucl x + -eucl (-e) ≤ eucl (x + e)
    linarith [le_abs_self (eucl x - eucl (x + e))]
  · filter_upwards [eventually_odd] with x hx
    exact even_of_odd_add hx he

lemma ratio_odd {e : Z3} (he : e ∈ steps) :
    Tendsto (fun x => eucl x / eucl (x + e)) farO (𝓝 1) := by
  have hd : Tendsto (fun x => eucl (x + e)) farO atTop := tendsto_eucl_farE.comp (tendsto_add_odd he)
  have h0 : Tendsto (fun x => eucl (-e) / eucl (x + e)) farO (𝓝 0) := tendsto_const_nhds.div_atTop hd
  have h1 : Tendsto (fun x => eucl x / eucl (x + e) - 1) farO (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with x hx
    rw [Real.norm_eq_abs, show eucl x / eucl (x + e) - 1 = (eucl x - eucl (x + e)) / eucl (x + e) by
      field_simp, abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right (eucl_add_le x e) hx.le
  simpa using h1.add_const 1

/-- **Odd sites.** `G x·|x| → 2/π` on the all-odd sites (`G x` is the mean of 8 even neighbours). -/
theorem odd_tendsto : Tendsto (fun x => G x * eucl x) farO (𝓝 cBCC) := by
  have hterm : ∀ e ∈ steps, Tendsto (fun x => G (x + e) * eucl x / 8) farO (𝓝 (cBCC / 8)) := by
    intro e he
    have h := ((even_tendsto.comp (tendsto_add_odd he)).mul (ratio_odd he)).div_const 8
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [(tendsto_eucl_farE.comp (tendsto_add_odd he)).eventually
      (eventually_gt_atTop 0)] with x hx
    simp only [Function.comp] at hx ⊢
    field_simp
  have hs := tendsto_finsetSum steps hterm
  rw [sum_const, card_steps, nsmul_eq_mul] at hs
  have hc : ((8 : ℕ) : ℝ) * (cBCC / 8) = cBCC := by push_cast; ring
  rw [hc] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_odd] with x hx
  have hx0 : x ≠ 0 := fun h => by have := hx 0; rw [h] at this; simp at this
  show ∑ e ∈ steps, G (x + e) * eucl x / 8 = G x * eucl x
  rw [G_eq x]
  simp only [hx0, ite_false, zero_add]
  unfold avg
  rw [← sum_div, ← sum_mul]; ring

/-- **Run 933's F, proved.** `G x = (2/π)/|x| + o(1/|x|)` on BCC: for every `ε > 0` there is `R` with
`|G x − (2/π)/|x|| ≤ ε/|x|` at every BCC site with `|x| ≥ R`. No named hypothesis. -/
theorem F_proved : BCCGreenAsymptotics cBCC := by
  intro ε hε
  have hb : Tendsto (fun x => G x * eucl x) far (𝓝 cBCC) :=
    (even_tendsto.sup odd_tendsto).mono_left far_le
  obtain ⟨R, hR⟩ := exists_R_of_tendsto hb hε
  refine ⟨max R 1, fun x hx hRx => ?_⟩
  have h := hR x hx (le_trans (le_max_left _ _) hRx)
  have hpos : 0 < eucl x := by linarith [le_max_right R 1]
  have e : G x - cBCC / eucl x = (G x * eucl x - cBCC) / eucl x := by field_simp
  rw [e, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right h hpos.le

end

end TopDown.Statics.Green.GreenFar
