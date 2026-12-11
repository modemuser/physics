import TopDown.Statics.Green.GreenConstants
import TopDown.Statics.Green.GreenSlopeBcc
import TopDown.Statics.Bodies.BindingEnergyBound

/-!
# Run 968 step 4 — the sharp constant on BCC and in the binding bound (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-029, STA-047
**Shows:**
- Formalises top-down statements including even_sharp, odd_of_even, F_prime_sharp, F_prime_sharp', lazy_binding_sharp, F_prime_sharp_at.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenSharpBcc

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter TopDown.Statics.Bodies.BindingEnergy
open TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry TopDown.Statics.Green.GreenTail TopDown.Statics.Green.GreenRateEnd TopDown.Statics.Green.GreenRate TopDown.Statics.Bodies.BindingEnergyBound
open TopDown.Statics.Green.GreenSlopeLazy TopDown.Statics.Green.GreenFar TopDown.Statics.Green.GreenSlopeBcc TopDown.Statics.Green.GreenConstants
open Finset

noncomputable section

/-- **Even sites, sharp.** `|G x − (2/π)/|x|| ≤ (8·11/10)/|x|³` for all-even `x` with `|x| ≥ 1458`. -/
theorem even_sharp {x : Z3} (hx : AllEven x) (hr : 1458 ≤ eucl x) :
    |G x - cBCC / eucl x| ≤ 8 * (11 / 10) / eucl x ^ 3 := by
  have e1 : eucl x = 2 * eucl (half x) := by
    have := eucl_dbl (half x); rw [dbl_half hx] at this; exact this
  have e2 : G x = Gz (half x) := by
    have := Gz_eq_G (half x); rw [dbl_half hx] at this; exact this.symm
  have hy : 729 ≤ eucl (half x) := by linarith
  have hy0 : 0 < eucl (half x) := by linarith
  have h := F_prime_lazy_sharp hy
  rw [e1, e2]
  have ec : cBCC / (2 * eucl (half x)) = (1 / Real.pi) / eucl (half x) := by
    unfold cBCC; field_simp
  rw [ec]
  calc _ ≤ (11 / 10) / eucl (half x) ^ 3 := h
    _ = 8 * (11 / 10) / (2 * eucl (half x)) ^ 3 := by field_simp; ring

theorem odd_of_even {K R₁ : ℝ} (hK : 0 ≤ K)
    (heven : ∀ y, AllEven y → R₁ ≤ eucl y → |G y - cBCC / eucl y| ≤ K / eucl y ^ 3)
    {x : Z3} (hx : AllOdd x) (hr8 : 8 ≤ eucl x) (hr : 2 * R₁ ≤ eucl x) :
    |G x - cBCC / eucl x| ≤ (8 * K + 405 / Real.pi) / eucl x ^ 3 := by
  set a := eucl x with hadef
  have ha : 0 < a := by linarith
  have ha3 : 0 < a ^ 3 := by positivity
  have hx0 : x ≠ 0 := fun h => by have := hx 0; rw [h] at this; simp at this
  have hG : G x = (∑ e ∈ steps, G (x + e)) / 8 := by
    rw [G_eq x]; simp only [hx0, ite_false, zero_add]; rfl
  have hπ := Real.pi_pos
  -- each neighbour: far enough, and even
  have hb : ∀ e ∈ steps, a / 2 ≤ eucl (x + e) := by
    intro e he
    have h1 := eucl_add_sq he x
    have h2 := abs_dot_le he x
    rw [← hadef] at h1 h2
    have h3 := (abs_le.mp h2).1
    have hb0 := eucl_nonneg (x + e)
    nlinarith
  have hE : ∀ e ∈ steps, |G (x + e) - cBCC / eucl (x + e)| ≤ 8 * K / a ^ 3 := by
    intro e he
    have hbe := hb e he
    have hb0 : 0 < eucl (x + e) := by linarith
    have h := heven _ (even_of_odd_add hx he) (by linarith)
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) ha3]
    have : (a / 2) ^ 3 ≤ eucl (x + e) ^ 3 := pow_le_pow_left₀ (by positivity) hbe 3
    nlinarith [mul_le_mul_of_nonneg_left this hK]
  -- the second-order remainder of `1/|x+e|`
  set Q : Z3 → ℝ := fun e => 1 / eucl (x + e) - 1 / a + (2 * dot x e + 3) / (2 * a ^ 3) with hQ
  have hQb : ∀ e ∈ steps, 0 ≤ Q e ∧ Q e ≤ 405 / (2 * a ^ 3) := by
    intro e he
    have h1 := eucl_add_sq he x
    rw [← hadef] at h1
    obtain ⟨l, u⟩ := inv_second ha (hb e he) h1
    refine ⟨l, u.trans ?_⟩
    have h2 := abs_dot_le he x
    rw [← hadef] at h2
    have hh : (2 * dot x e + 3) ^ 2 ≤ 81 * a ^ 2 := by
      have := abs_le.mp h2
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 2 * a ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hh this]
  have hsumQ : ∑ e ∈ steps, Q e = ∑ e ∈ steps, 1 / eucl (x + e) - 8 / a + 12 / a ^ 3 := by
    simp only [hQ]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_steps, ← sum_div, sum_add_distrib,
      ← mul_sum, sum_dot, sum_const, card_steps]
    simp only [nsmul_eq_mul]; push_cast; field_simp; ring
  have hQ0 : 0 ≤ ∑ e ∈ steps, Q e := sum_nonneg (fun e he => (hQb e he).1)
  have hQ1 : ∑ e ∈ steps, Q e ≤ 1620 / a ^ 3 := by
    calc ∑ e ∈ steps, Q e ≤ ∑ _e ∈ steps, 405 / (2 * a ^ 3) := sum_le_sum (fun e he => (hQb e he).2)
      _ = 1620 / a ^ 3 := by rw [sum_const, card_steps]; simp only [nsmul_eq_mul]; push_cast; field_simp; ring
  -- assemble
  set S := ∑ e ∈ steps, (G (x + e) - cBCC / eucl (x + e)) with hS
  have hSb : |S| ≤ 8 * (8 * K / a ^ 3) := by
    calc |S| ≤ ∑ e ∈ steps, |G (x + e) - cBCC / eucl (x + e)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ steps, 8 * K / a ^ 3 := sum_le_sum hE
      _ = 8 * (8 * K / a ^ 3) := by rw [sum_const, card_steps]; simp
  have hsplit : G x - cBCC / a = S / 8 + cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3) := by
    rw [hG, hS, sum_sub_distrib, hsumQ]
    have : ∑ e ∈ steps, cBCC / eucl (x + e) = cBCC * ∑ e ∈ steps, 1 / eucl (x + e) := by
      rw [mul_sum]; refine sum_congr rfl (fun e _ => ?_); ring
    rw [this]; field_simp; ring
  rw [hsplit]
  have hc : cBCC = 2 / Real.pi := rfl
  have hcp : 0 < cBCC := by rw [hc]; positivity
  have hT : |cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3)| ≤ 405 / Real.pi / a ^ 3 := by
    have e405 : 405 / Real.pi / a ^ 3 = cBCC / 8 * (1620 / a ^ 3) := by rw [hc]; field_simp; ring
    rw [e405, abs_le]
    constructor
    · have : cBCC * 12 / (8 * a ^ 3) ≤ cBCC / 8 * (1620 / a ^ 3) := by
        rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
      nlinarith [mul_nonneg hcp.le hQ0]
    · have : 0 ≤ cBCC * 12 / (8 * a ^ 3) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hQ1 (by positivity : (0 : ℝ) ≤ cBCC / 8)]
  calc |S / 8 + cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3)|
      = |S / 8 + (cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3))| := by ring_nf
    _ ≤ |S / 8| + |cBCC / 8 * (∑ e ∈ steps, Q e) - cBCC * 12 / (8 * a ^ 3)| := abs_add_le _ _
    _ ≤ 8 * K / a ^ 3 + 405 / Real.pi / a ^ 3 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have : |S| / 8 ≤ 8 * K / a ^ 3 := by rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
    _ = (8 * K + 405 / Real.pi) / a ^ 3 := by ring


/-- **F′ on BCC with the sharp constant.** `|G x − (2/π)/|x|| ≤ (64·11/10 + 405/π)/|x|³` at every BCC site
with `|x| ≥ 2916`. -/
theorem F_prime_sharp : ∃ R, ∀ x, BCC x → R ≤ eucl x →
    |G x - cBCC / eucl x| ≤ (64 * (11 / 10) + 405 / Real.pi) / eucl x ^ 3 := by
  refine ⟨2916, fun x hx hR => ?_⟩
  have hπ := Real.pi_pos
  have hr0 : 0 < eucl x := by linarith
  rcases BCC_even_or_odd hx with he | ho
  · refine (even_sharp he (by linarith)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ 405 / Real.pi := by positivity
    linarith
  · have h := odd_of_even (K := 8 * (11 / 10)) (R₁ := 1458) (by norm_num)
      (fun y hy hR => even_sharp hy hR) ho (by linarith) (by linarith)
    have e : 8 * (8 * (11 / 10 : ℝ)) = 64 * (11 / 10) := by norm_num
    rwa [e] at h

/-- F′ in run 933's form, with the sharp constant. -/
theorem F_prime_sharp' : BCCGreenAsymptotics3 cBCC := by
  obtain ⟨R, hR⟩ := F_prime_sharp
  exact ⟨_, R, hR⟩

variable {lam : ℝ} {τ η : Z3 → ℝ}

/-- **Binding energy with the sharp rate** (lazy walk, `d = |a − b| ≥ 729`): run 950's explicit bound with
`δ = (11/10)/d²` in place of `δ = C₉₅₀/d`. -/
theorem lazy_binding_sharp {a b : Z3} (hab : 729 ≤ eucl (a - b)) {k : Z3 → ℝ} (hka0 : 0 < k a)
    (hka1 : k a < 1) (hkb0 : 0 < k b) (hkb1 : k b < 1) (hs : LazySteady (kS {a, b} k) lam τ η)
    (hlam : 0 < lam) :
    let d := eucl (a - b)
    let c := cL
    let wa := Qw (k a)
    let wb := Qw (k b)
    let Qa := srcL (kS {a, b} k) lam τ a
    let Qb := srcL (kS {a, b} k) lam τ b
    let δ := (11 / 10) / d ^ 2
    |d * (c * ((wa - Qa) + (wb - Qb))) - c * wa * (c * wb)| ≤
        c * wa * (c * wb) * (δ / c + (c + δ) * (wa + wb) / (4 * d)) ∧
    |d * (c * (wa - Qa)) - c * wa * (c * wb) / 2| ≤
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wa / (4 * d)) ∧
    |d * (c * (wb - Qb)) - c * wa * (c * wb) / 2| ≤
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wb / (4 * d)) := by
  intro d c wa wb Qa Qb δ
  have hab' : a ≠ b := by
    intro h; rw [h, sub_self] at hab
    have : eucl (0 : Z3) = 0 := by unfold eucl; simp
    rw [this] at hab; norm_num at hab
  have hs' := lift_steady hs
  rw [kL_kS, image_pair] at hs'
  have hdab : dbl a ≠ dbl b := fun h => hab' (dbl_injective h)
  have h := binding_bound hdab (k := kL k) (by rwa [kL_dbl]) (by rwa [kL_dbl]) (by rwa [kL_dbl])
    (by rwa [kL_dbl]) hs' hlam
  have ea : srcAt (kS {dbl a, dbl b} (kL k)) lam (lift lam τ) (dbl a) = Qa := by
    rw [← image_pair, srcAt_lift_kS]
  have eb : srcAt (kS {dbl a, dbl b} (kL k)) lam (lift lam τ) (dbl b) = Qb := by
    rw [← image_pair, srcAt_lift_kS]
  dsimp only at h
  rw [kL_dbl, kL_dbl, ea, eb, ← dbl_sub, eucl_dbl, cBCC_eq, ← Gz_eq_G] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hd : 0 < d := by show 0 < eucl (a - b); linarith
  have hc : 0 < c := by show 0 < cL; unfold cL; positivity
  have hrate := step2 (x := a - b) hab
  have hδB : |Gz (a - b) * (2 * d) - 2 * c| ≤ 2 * δ := by
    have e : Gz (a - b) * (2 * d) - 2 * c = 2 * (d * Gz (a - b) - 1 / Real.pi) := by
      show Gz (a - b) * (2 * d) - 2 * cL = _; unfold cL; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hrate (by norm_num)
  have hwa : 0 ≤ wa := Qw_nonneg hka0.le
  have hwb : 0 ≤ wb := Qw_nonneg hkb0.le
  exact ⟨scale_pair hd hc hwa hwb hδB h3, scale_cell hd hc hwa hwb hwa hδB h1,
    scale_cell hd hc hwa hwb hwb hδB h2⟩

/-- F′ with the sharp constant, the distance stated: every site of the lattice with `|x| ≥ 2916`. -/
theorem F_prime_sharp_at {x : Z3} (hx : BCC x) (hR : 2916 ≤ eucl x) :
    |G x - cBCC / eucl x| ≤ (64 * (11 / 10) + 405 / Real.pi) / eucl x ^ 3 := by
  have hπ := Real.pi_pos
  have hr0 : 0 < eucl x := by linarith
  rcases BCC_even_or_odd hx with he | ho
  · refine (even_sharp he (by linarith)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ 405 / Real.pi := by positivity
    linarith
  · have h := odd_of_even (K := 8 * (11 / 10)) (R₁ := 1458) (by norm_num)
      (fun y hy hR => even_sharp hy hR) ho (by linarith) (by linarith)
    have e : 8 * (8 * (11 / 10 : ℝ)) = 64 * (11 / 10) := by norm_num
    rwa [e] at h

lemma BCC_sub {a b : Z3} (ha : BCC a) (hb : BCC b) : BCC (a - b) := by
  unfold BCC at *
  simp only [Pi.sub_apply]
  omega

/-- **Binding energy with an explicit rate, for any two sites** (`d = |a − b| ≥ 2916` sites):
`binding_bound` with `δ = C/d²`, `C = 64·(11/10) + 405/π`. The two matter cells may sit on sites of
either parity; nothing refers to the walk watched at every second step. -/
theorem binding_sharp {a b : Z3} (ha : BCC a) (hb : BCC b) (hab : 2916 ≤ eucl (a - b)) {k : Z3 → ℝ}
    (hka0 : 0 < k a) (hka1 : k a < 1) (hkb0 : 0 < k b) (hkb1 : k b < 1)
    (hs : BCCSteady (kS {a, b} k) lam τ η) (hlam : 0 < lam) :
    let d := eucl (a - b)
    let c := cBCC
    let wa := Qw (k a)
    let wb := Qw (k b)
    let Qa := srcAt (kS {a, b} k) lam τ a
    let Qb := srcAt (kS {a, b} k) lam τ b
    let δ := (64 * (11 / 10) + 405 / Real.pi) / d ^ 2
    |d * (c * (wa - Qa)) - c * wa * (c * wb) / 2| ≤
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wa / (4 * d)) ∧
    |d * (c * (wb - Qb)) - c * wa * (c * wb) / 2| ≤
        c * wa * (c * wb) * (δ / (2 * c) + (c + δ) * wb / (4 * d)) ∧
    |d * (c * ((wa - Qa) + (wb - Qb))) - c * wa * (c * wb)| ≤
        c * wa * (c * wb) * (δ / c + (c + δ) * (wa + wb) / (4 * d)) := by
  intro d c wa wb Qa Qb δ
  have hd : 0 < d := by show 0 < eucl (a - b); linarith
  have hab' : a ≠ b := by
    intro h
    have h2 := hab
    rw [h, sub_self] at h2
    have : eucl (0 : Z3) = 0 := by unfold eucl; simp
    rw [this] at h2; norm_num at h2
  have hc : 0 < c := by show 0 < cBCC; unfold cBCC; positivity
  have hwa : 0 ≤ wa := Qw_nonneg hka0.le
  have hwb : 0 ≤ wb := Qw_nonneg hkb0.le
  have hπ := Real.pi_pos
  -- the rate
  have hrate := F_prime_sharp_at (BCC_sub ha hb) hab
  set δ₀ := |G (a - b) * d - c| with hδ₀
  have hδ : δ₀ ≤ δ := by
    have e : G (a - b) * d - c = (G (a - b) - cBCC / eucl (a - b)) * d := by
      show G (a - b) * d - cBCC = (G (a - b) - cBCC / d) * d
      field_simp
    rw [hδ₀, e, abs_mul, abs_of_pos hd]
    calc |G (a - b) - cBCC / eucl (a - b)| * d
        ≤ (64 * (11 / 10) + 405 / Real.pi) / d ^ 3 * d := mul_le_mul_of_nonneg_right hrate hd.le
      _ = δ := by show _ = (64 * (11 / 10) + 405 / Real.pi) / d ^ 2; field_simp
  have hδ0 : 0 ≤ δ₀ := abs_nonneg _
  have hP : 0 ≤ c * wa * (c * wb) := by positivity
  obtain ⟨h1, h2, h3⟩ := binding_bound hab' hka0 hka1 hkb0 hkb1 hs hlam
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
  · apply mul_le_mul_of_nonneg_left _ hP
    have e1 : δ₀ / (2 * cBCC) ≤ δ / (2 * c) := div_le_div_of_nonneg_right hδ (by positivity)
    have e2 : (cBCC + δ₀) * Qw (k a) / (4 * eucl (a - b)) ≤ (c + δ) * wa / (4 * d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hwa) (by positivity)
    exact add_le_add e1 e2
  · apply mul_le_mul_of_nonneg_left _ hP
    have e1 : δ₀ / (2 * cBCC) ≤ δ / (2 * c) := div_le_div_of_nonneg_right hδ (by positivity)
    have e2 : (cBCC + δ₀) * Qw (k b) / (4 * eucl (a - b)) ≤ (c + δ) * wb / (4 * d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hwb) (by positivity)
    exact add_le_add e1 e2
  · apply mul_le_mul_of_nonneg_left _ hP
    have e1 : δ₀ / cBCC ≤ δ / c := div_le_div_of_nonneg_right hδ hc.le
    have e2 : (cBCC + δ₀) * (Qw (k a) + Qw (k b)) / (4 * eucl (a - b)) ≤ (c + δ) * (wa + wb) / (4 * d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    exact add_le_add e1 e2

end

end TopDown.Statics.Green.GreenSharpBcc
