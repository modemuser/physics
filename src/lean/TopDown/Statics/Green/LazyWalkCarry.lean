import TopDown.Statics.Green.LazyWalk
import TopDown.Statics.Bodies.ExtendedMatter
import TopDown.Statics.Bodies.BindingEnergy

/-!
# Runs 933–934 carried over to the lazy walk (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-027, STA-048, STA-051
**Shows:**
- Formalises top-down statements including half_dbl, even_dbl, dbl_half, dbl_sub, odd_of_even_add, even_of_odd_add.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.LazyWalkCarry

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter TopDown.Statics.Green.LazyWalk
open Finset Filter Topology

noncomputable section

/-! ### Parity classes of `ℤ³` -/

/-- All three coordinates even: the image of `x ↦ 2x`. -/
def AllEven (y : Z3) : Prop := ∀ i, y i % 2 = 0

/-- All three coordinates odd: the other half of the BCC copy of the origin. -/
def AllOdd (y : Z3) : Prop := ∀ i, y i % 2 = 1

instance : DecidablePred AllEven := fun y => by unfold AllEven; infer_instance
instance : DecidablePred AllOdd := fun y => by unfold AllOdd; infer_instance

/-- Halving (exact on even sites). -/
def half (y : Z3) : Z3 := fun i => y i / 2

lemma half_dbl (x : Z3) : half (dbl x) = x := funext fun i => by simp [half, dbl]

lemma even_dbl (x : Z3) : AllEven (dbl x) := fun i => by simp [dbl]

lemma dbl_half {y : Z3} (h : AllEven y) : dbl (half y) = y :=
  funext fun i => by simp only [dbl, half]; have := h i; omega

lemma dbl_sub (x y : Z3) : dbl (x - y) = dbl x - dbl y := by funext i; simp [dbl]; ring

lemma odd_of_even_add {y e : Z3} (h : AllEven y) (he : e ∈ steps) : AllOdd (y + e) := fun i => by
  have := h i; show (y i + e i) % 2 = 1
  rcases steps_mem he i with h' | h' <;> rw [h'] <;> omega

lemma even_of_odd_add {y e : Z3} (h : AllOdd y) (he : e ∈ steps) : AllEven (y + e) := fun i => by
  have := h i; show (y i + e i) % 2 = 0
  rcases steps_mem he i with h' | h' <;> rw [h'] <;> omega

lemma not_odd_of_even {y : Z3} (h : AllEven y) : ¬ AllOdd y := fun h' => by
  have := h 0; have := h' 0; omega

lemma mixed_add {y e : Z3} (h1 : ¬ AllEven y) (h2 : ¬ AllOdd y) (he : e ∈ steps) :
    ¬ AllEven (y + e) ∧ ¬ AllOdd (y + e) := by
  unfold AllEven at h1; unfold AllOdd at h2
  push Not at h1 h2
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  constructor
  · intro h; have : (y j + e j) % 2 = 0 := h j
    rcases steps_mem he j with h' | h' <;> rw [h'] at this <;> omega
  · intro h; have : (y i + e i) % 2 = 1 := h i
    rcases steps_mem he i with h' | h' <;> rw [h'] at this <;> omega

lemma BCC_dbl (x : Z3) : BCC (dbl x) := ⟨by simp [dbl], by simp [dbl]⟩

lemma eucl_dbl (x : Z3) : eucl (dbl x) = 2 * eucl x := by
  unfold eucl
  have h : ∑ i, ((dbl x i : ℤ) : ℝ) ^ 2 = 2 ^ 2 * ∑ i, ((x i : ℤ) : ℝ) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_); simp only [dbl]; push_cast; ring
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

lemma avg_congr {f g : Z3 → ℝ} {y : Z3} (h : ∀ e ∈ steps, f (y + e) = g (y + e)) :
    avg f y = avg g y := by
  unfold avg; rw [sum_congr rfl h]

/-! ### The lift: lazy world → BCC world -/

/-- **The lift.** `f x` at `2x`; at all-odd sites the BCC mean of the even neighbours; `c` on the
other three BCC copies. -/
def lift (c : ℝ) (f : Z3 → ℝ) (y : Z3) : ℝ :=
  if AllEven y then f (half y) else if AllOdd y then avg (fun z => f (half z)) y else c

variable {c : ℝ} {f : Z3 → ℝ}

lemma lift_dbl (c : ℝ) (f : Z3 → ℝ) (x : Z3) : lift c f (dbl x) = f x := by
  simp [lift, even_dbl, half_dbl]

lemma lift_even {y : Z3} (h : AllEven y) : lift c f y = f (half y) := by simp [lift, h]

lemma lift_odd {y : Z3} (h : AllOdd y) : lift c f y = avg (fun z => f (half z)) y := by
  have : ¬ AllEven y := fun h' => not_odd_of_even h' h
  simp [lift, h, this]

lemma lift_mixed {y : Z3} (h1 : ¬ AllEven y) (h2 : ¬ AllOdd y) : lift c f y = c := by
  simp [lift, h1, h2]

/-- **The bridge on the lift.** The BCC mean of the lift at `2x` is the lazy mean at `x`. -/
lemma avg_lift_dbl (c : ℝ) (f : Z3 → ℝ) (x : Z3) : avg (lift c f) (dbl x) = avgL f x := by
  rw [avg_congr (g := avg (fun z => f (half z)))
    (fun e he => lift_odd (odd_of_even_add (even_dbl x) he)), avg_avg]
  unfold avgL
  exact sum_congr rfl (fun d _ => by rw [← dbl_add, half_dbl])

/-- Off the even sites the lift equals its BCC mean (no sources there). -/
lemma avg_lift_off {y : Z3} (h : ¬ AllEven y) : avg (lift c f) y = lift c f y := by
  by_cases ho : AllOdd y
  · rw [lift_odd ho]; exact avg_congr (fun e he => lift_even (even_of_odd_add ho he))
  · rw [lift_mixed h ho, avg_congr (g := fun _ => c)
      (fun e he => lift_mixed (mixed_add h ho he).1 (mixed_add h ho he).2), avg_const]

lemma eventually_lift {L : ℝ} {P : ℝ → Prop} (hc : P L)
    (havg : ∀ (g : Z3 → ℝ) (y : Z3), (∀ e ∈ steps, P (g (y + e))) → P (avg g y))
    (hf : ∀ᶠ x in cofinite, P (f x)) : ∀ᶠ y in cofinite, P (lift L f y) := by
  rw [eventually_cofinite] at hf ⊢
  refine ((hf.image dbl).union (steps.finite_toSet.biUnion
    (fun e _ => hf.image (fun x => dbl x - e)))).subset (fun y hy => ?_)
  by_contra hout
  apply hy
  have h1 : ∀ x, ¬ P (f x) → dbl x ≠ y := fun x hx h => hout (Or.inl ⟨x, hx, h⟩)
  have h2 : ∀ e ∈ steps, ∀ x, ¬ P (f x) → dbl x - e ≠ y := fun e he x hx h =>
    hout (Or.inr (Set.mem_biUnion (x := e) he ⟨x, hx, h⟩))
  by_cases he : AllEven y
  · rw [lift_even he]; by_contra hp; exact h1 _ hp (dbl_half he)
  · by_cases ho : AllOdd y
    · rw [lift_odd ho]
      refine havg _ _ (fun e hes => ?_)
      by_contra hp
      exact h2 e hes _ hp (by rw [dbl_half (even_of_odd_add ho hes)]; abel)
    · rw [lift_mixed he ho]; exact hc

/-- The lift of a function with limit `L` (filled with `L`) has limit `L`. -/
lemma tendsto_lift {L : ℝ} (h : Tendsto f cofinite (𝓝 L)) : Tendsto (lift L f) cofinite (𝓝 L) := by
  have hne : steps.Nonempty := ⟨_, one_mem_steps⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_lift (P := (a < ·)) ha (fun g y hg => ?_)
    ((tendsto_order.1 h).1 a ha), fun a ha => eventually_lift (P := (· < a)) ha (fun g y hg => ?_)
    ((tendsto_order.1 h).2 a ha)⟩
  · have := sum_lt_sum_of_nonempty hne hg
    rw [sum_const, card_steps] at this
    unfold avg; rw [lt_div_iff₀ (by norm_num)]; simp at this; linarith
  · have := sum_lt_sum_of_nonempty hne hg
    rw [sum_const, card_steps] at this
    unfold avg; rw [div_lt_iff₀ (by norm_num)]; simp at this; linarith

/-! ### Theorem 2: harmonic and the maximum/minimum principles transfer -/

/-- **Harmonic transfers.** A lazy-harmonic function lifts to a BCC-harmonic one. -/
theorem harmonic_lift (hf : ∀ x, f x = avgL f x) (c : ℝ) : ∀ y, lift c f y = avg (lift c f) y := by
  intro y
  by_cases he : AllEven y
  · rw [← dbl_half he, lift_dbl, avg_lift_dbl]; exact hf _
  · exact (avg_lift_off he).symm

/-- **Maximum principle for the lazy walk.** Lazy-harmonic and `→ 0` at infinity ⇒ `0`. -/
theorem lazy_harmonic_tendsto_zero (hf : ∀ x, f x = avgL f x) (hlim : Tendsto f cofinite (𝓝 0)) :
    ∀ x, f x = 0 := by
  intro x
  have := harmonic_tendsto_zero (harmonic_lift hf 0) (tendsto_lift hlim) (dbl x)
  rwa [lift_dbl] at this

/-- **Damped minimum principle for the lazy walk** (run 934's, transferred). -/
theorem lazy_min_principle {cf : Z3 → ℝ} {L : ℝ} (hc0 : ∀ x, 0 ≤ cf x) (hc1 : ∀ x, cf x ≤ 1)
    (hf : ∀ x, cf x * avgL f x ≤ f x) (hL : 0 ≤ L) (hlim : Tendsto f cofinite (𝓝 L)) :
    ∀ x, 0 ≤ f x := by
  set c' : Z3 → ℝ := fun y => if AllEven y then cf (half y) else 1 with hc'
  have h := min_principle (f := lift L f) (c := c') (L := L)
    (fun y => by simp only [hc']; split_ifs; exacts [hc0 _, zero_le_one])
    (fun y => by simp only [hc']; split_ifs; exacts [hc1 _, le_rfl])
    (fun y => by
      by_cases he : AllEven y
      · rw [← dbl_half he]; simp only [hc', even_dbl, half_dbl, ite_true]
        rw [avg_lift_dbl, lift_dbl]; exact hf _
      · simp only [hc', he, ite_false, one_mul]; exact (avg_lift_off he).le)
    hL (tendsto_lift hlim)
  intro x
  have := h (dbl x)
  rwa [lift_dbl] at this

/-- **Poisson for the lazy Green's function.** `Gz − avgL Gz = δ₀`. -/
theorem Gz_poisson (x : Z3) : Gz x - avgL Gz x = if x = 0 then 1 else 0 := by
  have hG : Gz = fun z => G (dbl z) := funext Gz_eq_G
  have h1 : avgL Gz x = avg G (dbl x) := by
    rw [hG, avgL_comp_dbl]
    refine avg_congr (fun e he => ?_)
    have hne : dbl x + e ≠ 0 := by
      intro h0; have := odd_of_even_add (even_dbl x) he 0; rw [h0] at this; simp at this
    rw [avg_G, ite_eq_right hne, sub_zero]
  rw [h1, Gz_eq_G, G_poisson]
  by_cases hx : x = 0
  · rw [ite_eq_left (dbl_eq_zero.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx (dbl_eq_zero.mp h)), ite_eq_right hx]

/-- `avgL Gz z = avg G (2z)`: the source systems of the two worlds agree. -/
lemma avgL_Gz (z : Z3) : avgL Gz z = avg G (dbl z) := by
  have h1 := Gz_poisson z
  have h2 := avg_G (dbl z)
  rw [Gz_eq_G] at h1
  by_cases hz : z = 0
  · rw [ite_eq_left hz] at h1; rw [ite_eq_left (dbl_eq_zero.mpr hz)] at h2; linarith
  · rw [ite_eq_right hz] at h1; rw [ite_eq_right (fun h => hz (dbl_eq_zero.mp h))] at h2; linarith

lemma Gz_zero : Gz 0 = G 0 := by
  rw [Gz_eq_G, dbl_eq_zero.mpr rfl]

lemma Gz_nonneg (x : Z3) : 0 ≤ Gz x := by rw [Gz_eq_G]; exact G_nonneg _

lemma Gz_tendsto_zero : Tendsto Gz cofinite (𝓝 0) := by
  rw [show Gz = G ∘ dbl from funext Gz_eq_G]
  exact G_tendsto_zero.comp dbl_injective.tendsto_cofinite

/-- **`Gz` is largest at the source.** -/
theorem Gz_le_Gz0 (x : Z3) : Gz x ≤ Gz 0 := by rw [Gz_zero, Gz_eq_G]; exact G_le_G0 _

/-- **Uniqueness for the lazy walk.** Lazy-harmonic off `0`, source `Q` at `0`, `→ 0`: `U = Q·Gz`. -/
theorem lazy_eq_smul_Gz {U : Z3 → ℝ} {Q : ℝ} (hharm : ∀ x, x ≠ 0 → U x = avgL U x)
    (hsrc : U 0 - avgL U 0 = Q) (hlim : Tendsto U cofinite (𝓝 0)) : ∀ x, U x = Q * Gz x := by
  have hd := lazy_harmonic_tendsto_zero (f := fun y => U y - Q * Gz y) (fun x => by
      have hlin : avgL (fun y => U y - Q * Gz y) x = avgL U x - Q * avgL Gz x := by
        unfold avgL; rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl (fun d _ => by ring)
      rw [hlin]
      have hg := Gz_poisson x
      by_cases hx : x = 0
      · subst hx; rw [ite_eq_left rfl] at hg
        have : Q * Gz 0 - Q * avgL Gz 0 = Q := by rw [← mul_sub, hg, mul_one]
        linarith
      · rw [ite_eq_right hx] at hg
        have := hharm x hx
        have : Q * Gz x - Q * avgL Gz x = 0 := by rw [← mul_sub, hg, mul_zero]
        linarith)
    (by simpa using hlim.sub (Gz_tendsto_zero.const_mul Q))
  intro x
  have := hd x
  linarith

/-! ### Steady states: lift and descent -/

/-- **Mean steady state of the lazy walk** (run 933's `BCCSteady` with the lazy step). -/
structure LazySteady (k : Z3 → ℝ) (lam : ℝ) (τ η : Z3 → ℝ) : Prop where
  ticks : ∀ x, τ x = (1 - k x) * avgL τ x
  heat : ∀ x, η x = avgL η x + k x * avgL τ x
  far_ticks : Tendsto τ cofinite (𝓝 lam)
  far_heat : Tendsto η cofinite (𝓝 lam)

/-- Matter lifted: `k x` at `2x`, none elsewhere. -/
def kL (k : Z3 → ℝ) (y : Z3) : ℝ := if AllEven y then k (half y) else 0

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

lemma kL_dbl (k : Z3 → ℝ) (x : Z3) : kL k (dbl x) = k x := by simp [kL, even_dbl, half_dbl]

lemma kL_off {y : Z3} (h : ¬ AllEven y) : kL k y = 0 := by simp [kL, h]

lemma kL_nonneg (hk0 : ∀ x, 0 ≤ k x) (y : Z3) : 0 ≤ kL k y := by
  unfold kL; split_ifs; exacts [hk0 _, le_rfl]

lemma kL_lt (hk1 : ∀ x, k x < 1) (y : Z3) : kL k y < 1 := by
  unfold kL; split_ifs; exacts [hk1 _, one_pos]

lemma kL_le (hk1 : ∀ x, k x ≤ 1) (y : Z3) : kL k y ≤ 1 := by
  unfold kL; split_ifs; exacts [hk1 _, zero_le_one]

lemma kL_vanish {S : Finset Z3} (hk : ∀ x, x ∉ S → k x = 0) :
    ∀ y, y ∉ S.image dbl → kL k y = 0 := by
  intro y hy
  by_cases he : AllEven y
  · rw [← dbl_half he, kL_dbl]; exact hk _ (fun h => hy (mem_image.mpr ⟨_, h, dbl_half he⟩))
  · exact kL_off he

lemma kL_kS (S : Finset Z3) (k : Z3 → ℝ) : kL (kS S k) = kS (S.image dbl) (kL k) := by
  funext y
  by_cases he : AllEven y
  · rw [← dbl_half he, kL_dbl]
    unfold kS
    by_cases hs : half y ∈ S
    · rw [ite_eq_left hs, ite_eq_left (mem_image_of_mem dbl hs), kL_dbl]
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs (by
        obtain ⟨t, ht, htd⟩ := mem_image.mp h; rwa [← dbl_injective htd]))]
  · rw [kL_off he]; unfold kS
    rw [ite_eq_right (fun h => he (by obtain ⟨t, _, rfl⟩ := mem_image.mp h; exact even_dbl t))]

lemma kS_vanish {S : Finset Z3} (k : Z3 → ℝ) : ∀ x, x ∉ S → kS S k x = 0 := fun _ hx => kS_off hx

lemma image_pair (a b : Z3) : ({a, b} : Finset Z3).image dbl = {dbl a, dbl b} := by
  simp [image_insert]

/-- **Lift.** Lazy steady states lift to BCC steady states. -/
theorem lift_steady (hs : LazySteady k lam τ η) :
    BCCSteady (kL k) lam (lift lam τ) (lift lam η) where
  ticks y := by
    by_cases he : AllEven y
    · rw [← dbl_half he, lift_dbl, avg_lift_dbl, kL_dbl]; exact hs.ticks _
    · rw [kL_off he, avg_lift_off he]; ring
  heat y := by
    by_cases he : AllEven y
    · rw [← dbl_half he, lift_dbl, avg_lift_dbl, avg_lift_dbl, kL_dbl]; exact hs.heat _
    · rw [kL_off he, avg_lift_off he]; ring
  far_ticks := tendsto_lift hs.far_ticks
  far_heat := tendsto_lift hs.far_heat

/-- **Descent.** A BCC steady state with matter only on even sites, read at `2x`, is a lazy one. -/
theorem descend_steady {k' τ' η' : Z3 → ℝ} (hs : BCCSteady k' lam τ' η')
    (hk : ∀ y, ¬ AllEven y → k' y = 0) :
    LazySteady (fun x => k' (dbl x)) lam (fun x => τ' (dbl x)) (fun x => η' (dbl x)) := by
  have hodd : ∀ x, ∀ e ∈ steps, ¬ AllEven (dbl x + e) := fun x e he h =>
    not_odd_of_even h (odd_of_even_add (even_dbl x) he)
  have hτ : ∀ x, avgL (fun z => τ' (dbl z)) x = avg τ' (dbl x) := fun x => by
    rw [avgL_comp_dbl]
    refine avg_congr (fun e he => ?_)
    have := hs.ticks (dbl x + e); rw [hk _ (hodd x e he)] at this; linarith
  have hη : ∀ x, avgL (fun z => η' (dbl z)) x = avg η' (dbl x) := fun x => by
    rw [avgL_comp_dbl]
    refine avg_congr (fun e he => ?_)
    have := hs.heat (dbl x + e); rw [hk _ (hodd x e he)] at this; linarith
  exact
    { ticks := fun x => by rw [hτ]; exact hs.ticks _
      heat := fun x => by rw [hτ, hη]; exact hs.heat _
      far_ticks := hs.far_ticks.comp dbl_injective.tendsto_cofinite
      far_heat := hs.far_heat.comp dbl_injective.tendsto_cofinite }

/-! ### Reading the BCC world back at `2x` -/

/-- The source strength read off the lazy counts: `Q_x = 2·k_x·avgL τ(x)/λ`. -/
def srcL (k : Z3 → ℝ) (lam : ℝ) (τ : Z3 → ℝ) (x : Z3) : ℝ := 2 * k x * avgL τ x / lam

/-- The lazy superposed potential `Σ_s Q_s·Gz(x − s)`. -/
def potL (S : Finset Z3) (Q : Z3 → ℝ) (x : Z3) : ℝ := ∑ s ∈ S, Q s * Gz (x - s)

/-- **The lazy far-field constant** `c = 1/π` (BCC's `2/π` at `|2x|`). -/
def cL : ℝ := 1 / Real.pi

lemma cBCC_eq : cBCC = 2 * cL := by unfold cBCC cL; ring

lemma cL_pos : 0 < cL := by unfold cL; positivity

lemma potential_lift (x : Z3) :
    potential lam (lift lam τ) (lift lam η) (dbl x) = potential lam τ η x := by
  simp [potential, lift_dbl]

lemma srcAt_lift (x : Z3) : srcAt (kL k) lam (lift lam τ) (dbl x) = srcL k lam τ x := by
  unfold srcAt srcL; rw [kL_dbl, avg_lift_dbl]

lemma srcAt_lift_kS (S : Finset Z3) (x : Z3) :
    srcAt (kS (S.image dbl) (kL k)) lam (lift lam τ) (dbl x) = srcL (kS S k) lam τ x := by
  rw [← kL_kS, srcAt_lift]

lemma clockAt_lift (x : Z3) : clockAt (lift lam τ) (lift lam η) (dbl x) = clockAt τ η x := by
  simp [clockAt, lift_dbl]

lemma rulerAt_lift (n₀ : ℝ) (x : Z3) :
    rulerAt n₀ (lift lam τ) (lift lam η) (dbl x) = rulerAt n₀ τ η x := by
  simp [rulerAt, lift_dbl]

lemma pot_image (S : Finset Z3) (Q' : Z3 → ℝ) (x : Z3) :
    pot (S.image dbl) Q' (dbl x) = potL S (fun s => Q' (dbl s)) x := by
  unfold pot potL
  rw [sum_image (fun a _ b _ h => dbl_injective h)]
  exact sum_congr rfl (fun s _ => by rw [← dbl_sub, Gz_eq_G])

/-! ### Theorem 3: the end theorems of runs 933–934 for the lazy walk -/

/-- **Superposition (run 934, goal 1).** `U = Σ_s Q_s·Gz(· − s)`. -/
theorem lazy_superposition (hs : LazySteady k lam τ η) (hlam : lam ≠ 0) {S : Finset Z3}
    (hk : ∀ x, x ∉ S → k x = 0) : ∀ x, potential lam τ η x = potL S (srcL k lam τ) x := by
  intro x
  have h := superposition (lift_steady hs) hlam (S := S.image dbl) (kL_vanish hk) (dbl x)
  rw [potential_lift, pot_image] at h
  simp only [srcAt_lift] at h
  exact h

/-- **One cell (run 933, `U_eq_QG`).** `U = Q·Gz`, `Q = 2k(0)·avgL τ(0)/λ`. -/
theorem lazy_U_eq_QG (hs : LazySteady k lam τ η) (hlam : lam ≠ 0) (hk : ∀ x, x ≠ 0 → k x = 0) :
    ∀ x, potential lam τ η x = srcL k lam τ 0 * Gz x := by
  intro x
  rw [lazy_superposition hs hlam (S := {0}) (fun x hx => hk x (by simpa using hx)) x]
  simp [potL]

/-- **The source system (run 934, goal 2a).** `Q_s = 2k_s(1 − ½·Σ_t Q_t·avgL Gz(s − t))`. -/
theorem lazy_source_system (hs : LazySteady k lam τ η) (hlam : lam ≠ 0) {S : Finset Z3}
    (hk : ∀ x, x ∉ S → k x = 0) (s : Z3) :
    srcL k lam τ s = 2 * k s * (1 - (∑ t ∈ S, srcL k lam τ t * avgL Gz (s - t)) / 2) := by
  have h := source_system (lift_steady hs) hlam (S := S.image dbl) (kL_vanish hk) (dbl s)
  rw [srcAt_lift, kL_dbl, sum_image (fun a _ b _ h => dbl_injective h)] at h
  rw [h]
  congr 3
  exact sum_congr rfl (fun t _ => by rw [srcAt_lift, ← dbl_sub, avgL_Gz])

/-- **No horizon (run 934).** With `0 ≤ k < 1`: `0 ≤ U < 2` at every cell. -/
theorem lazy_potential_bounds (hs : LazySteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) (x : Z3) : 0 ≤ potential lam τ η x ∧ potential lam τ η x < 2 := by
  have h := potential_bounds (lift_steady hs) hlam (kL_nonneg hk0) (kL_lt hk1) (dbl x)
  rwa [potential_lift] at h

theorem lazy_srcL_pos (hs : LazySteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x < 1) {s : Z3} (hks : 0 < k s) : 0 < srcL k lam τ s := by
  have h := srcAt_pos (lift_steady hs) hlam (kL_nonneg hk0) (kL_lt hk1) (s := dbl s)
    (by rwa [kL_dbl])
  rwa [srcAt_lift] at h

theorem lazy_srcL_nonneg (hs : LazySteady k lam τ η) (hlam : 0 < lam) (hk0 : ∀ x, 0 ≤ k x)
    (hk1 : ∀ x, k x ≤ 1) (s : Z3) : 0 ≤ srcL k lam τ s := by
  have h := srcAt_nonneg (lift_steady hs) hlam (kL_nonneg hk0) (kL_le hk1) (dbl s)
  rwa [srcAt_lift] at h

/-- **The lazy steady state is unique.** -/
theorem lazy_steady_unique {τ' η' : Z3 → ℝ} (hs : LazySteady k lam τ η)
    (hs' : LazySteady k lam τ' η') (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x ≤ 1) :
    τ = τ' ∧ η = η' := by
  obtain ⟨h1, h2⟩ := steady_unique (lift_steady hs) (lift_steady hs') (kL_nonneg hk0) (kL_le hk1)
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · have := congrFun h1 (dbl x); rwa [lift_dbl, lift_dbl] at this
  · have := congrFun h2 (dbl x); rwa [lift_dbl, lift_dbl] at this

/-- **Existence** of a lazy steady state for any finite matter set with `0 ≤ k_s ≤ 1`. -/
theorem lazy_steady_exists {S : Finset Z3} (hk0 : ∀ s ∈ S, 0 ≤ k s) (hk1 : ∀ s ∈ S, k s ≤ 1)
    (lam : ℝ) : ∃ τ η : Z3 → ℝ, LazySteady (kS S k) lam τ η := by
  have hk0' : ∀ s ∈ S.image dbl, 0 ≤ kL k s := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs; rw [kL_dbl]; exact hk0 t ht
  have hk1' : ∀ s ∈ S.image dbl, kL k s ≤ 1 := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs; rw [kL_dbl]; exact hk1 t ht
  obtain ⟨τ', η', hs⟩ := steady_exists hk0' hk1' lam
  rw [← kL_kS] at hs
  have h := descend_steady hs (fun y hy => kL_off hy)
  simp only [kL_dbl] at h
  exact ⟨_, _, h⟩

/-- **Unique positive sources (run 934, goal 2).** For a finite matter set with `0 < k_s < 1`, the
lazy source system `Q_s + k_s·Σ_t Q_t·avgL Gz(s − t) = 2k_s` has a solution, it is positive, its
potential satisfies `0 ≤ U < 2` everywhere, and any two solutions agree on `S`. -/
theorem lazy_sources_unique_pos {S : Finset Z3} (hk0 : ∀ s ∈ S, 0 < k s) (hk1 : ∀ s ∈ S, k s < 1) :
    let sys := fun d : Z3 → ℝ => ∀ s ∈ S, d s + k s * ∑ t ∈ S, d t * avgL Gz (s - t) = 2 * k s
    (∃ d, sys d ∧ (∀ s ∈ S, 0 < d s) ∧ ∀ x, 0 ≤ potL S d x ∧ potL S d x < 2) ∧
    ∀ d d', sys d → sys d' → ∀ s ∈ S, d s = d' s := by
  intro sys
  have hkS0 : ∀ x, 0 ≤ kS S k x := kS_nonneg (fun s hs => (hk0 s hs).le)
  have hkS1 : ∀ x, kS S k x < 1 := kS_lt hk1
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, η, hs⟩ := lazy_steady_exists (fun s hs => (hk0 s hs).le) (fun s hs => (hk1 s hs).le) 1
    refine ⟨srcL (kS S k) 1 τ, fun s hsS => ?_, fun s hsS => ?_, fun x => ?_⟩
    · have h := lazy_source_system hs one_ne_zero (kS_vanish k) s
      have hks : kS S k s = k s := by simp [kS, hsS]
      rw [hks] at h
      rw [h]; ring
    · exact lazy_srcL_pos hs one_pos hkS0 hkS1 (by simp [kS, hsS, hk0 s hsS])
    · rw [← lazy_superposition hs one_ne_zero (kS_vanish k)]
      exact lazy_potential_bounds hs one_pos hkS0 hkS1 x
  · intro d d' hd hd' s hsS
    set S' := S.image dbl
    have hk0' : ∀ s ∈ S', 0 ≤ kL k s := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hs; rw [kL_dbl]; exact (hk0 t ht).le
    have hk1' : ∀ s ∈ S', kL k s ≤ 1 := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hs; rw [kL_dbl]; exact (hk1 t ht).le
    have hcoup : ∀ g : Z3 → ℝ, sys g →
        coupling S' (kL k) (fun t : S' => g (half t)) = fun t : S' => 2 * kL k t := by
      intro g hg
      funext ⟨t', ht'⟩
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht'
      show g (half (dbl u)) + kL k (dbl u) *
          ∑ t : S', g (half t) * avg G (dbl u - t) = 2 * kL k (dbl u)
      rw [sum_coe_sort S' (fun t => g (half t) * avg G (dbl u - t)),
        sum_image (fun a _ b _ h => dbl_injective h), half_dbl, kL_dbl]
      rw [← hg u hu]
      congr 2
      exact sum_congr rfl (fun t _ => by rw [half_dbl, ← dbl_sub, avgL_Gz])
    have := coupling_injective hk0' hk1' ((hcoup d hd).trans (hcoup d' hd').symm)
    have := congrFun this ⟨dbl s, mem_image_of_mem dbl hsS⟩
    simpa [half_dbl] using this

/-- **Shielding (run 934, goal 3).** Each cell's source is at most its value alone,
`Q_s ≤ Qw(k_s)` (with `Qw` using `G(0) = Gz(0)`), so the total, and `M_total = (1/π)·Σ_s Q_s`,
is at most the sum of the separate ones. -/
theorem lazy_shielding {S : Finset Z3} (hs : LazySteady (kS S k) lam τ η) (hlam : 0 < lam)
    (hk0 : ∀ s ∈ S, 0 ≤ k s) (hk1 : ∀ s ∈ S, k s ≤ 1) :
    (∀ s ∈ S, srcL (kS S k) lam τ s ≤ Qw (k s)) ∧
    ∑ s ∈ S, srcL (kS S k) lam τ s ≤ ∑ s ∈ S, Qw (k s) ∧
    cL * ∑ s ∈ S, srcL (kS S k) lam τ s ≤ ∑ s ∈ S, cL * Qw (k s) := by
  have hs' := lift_steady hs
  rw [kL_kS] at hs'
  have hk0' : ∀ s ∈ S.image dbl, 0 ≤ kL k s := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs; rw [kL_dbl]; exact hk0 t ht
  have hk1' : ∀ s ∈ S.image dbl, kL k s ≤ 1 := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs; rw [kL_dbl]; exact hk1 t ht
  have h1 := (shielding hs' hlam hk0' hk1').1
  have hone : ∀ s ∈ S, srcL (kS S k) lam τ s ≤ Qw (k s) := fun s hsS => by
    have := h1 (dbl s) (mem_image_of_mem dbl hsS)
    rwa [srcAt_lift_kS, kL_dbl] at this
  have hsum := sum_le_sum hone
  refine ⟨hone, hsum, ?_⟩
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hsum cL_pos.le

/-- **Two cells, exactly (run 934, goal 5).** Same algebra as BCC with `g = Gz(a − b)` and
`G(0) = Gz(0)`; the deficit is strictly positive for **every** pair `a ≠ b` (one copy). -/
theorem lazy_two_cells {a b : Z3} (hab : a ≠ b) (hka0 : 0 < k a) (hka1 : k a < 1)
    (hkb0 : 0 < k b) (hkb1 : k b < 1) (hs : LazySteady (kS {a, b} k) lam τ η) (hlam : 0 < lam) :
    let Qa := srcL (kS {a, b} k) lam τ a
    let Qb := srcL (kS {a, b} k) lam τ b
    let g := Gz (a - b)
    let det := (1 + k a * (Gz 0 - 1)) * (1 + k b * (Gz 0 - 1)) - k a * k b * g ^ 2
    0 < det ∧
    Qa = 2 * k a * (1 - k b + k b * (Gz 0 - g)) / det ∧
    Qb = 2 * k b * (1 - k a + k a * (Gz 0 - g)) / det ∧
    Qw (k a) - Qa = g / 2 * Qw (k a) * Qb ∧
    Qw (k b) - Qb = g / 2 * Qw (k b) * Qa ∧
    (Qw (k a) + Qw (k b)) - (Qa + Qb) = g / 2 * (Qw (k a) * Qb + Qw (k b) * Qa) ∧
    Qa + Qb < Qw (k a) + Qw (k b) := by
  intro Qa Qb g det
  have hs' := lift_steady hs
  rw [kL_kS, image_pair] at hs'
  have hab' : dbl a ≠ dbl b := fun h => hab (dbl_injective h)
  have h := two_cells hab' (by rwa [kL_dbl]) (by rwa [kL_dbl]) (by rwa [kL_dbl]) (by rwa [kL_dbl])
    hs' hlam
  have ea : srcAt (kS {dbl a, dbl b} (kL k)) lam (lift lam τ) (dbl a) = Qa := by
    rw [← image_pair, srcAt_lift_kS]
  have eb : srcAt (kS {dbl a, dbl b} (kL k)) lam (lift lam τ) (dbl b) = Qb := by
    rw [← image_pair, srcAt_lift_kS]
  have eg : G (dbl a - dbl b) = g := by rw [← dbl_sub, ← Gz_eq_G]
  simp only [ea, eb, eg, kL_dbl, ← Gz_zero] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7 (by rw [← dbl_sub]; exact BCC_dbl _)⟩

/-- **F transferred** (not a new hypothesis): from run 933's F on BCC,
`Gz x = (1/π)/|x| + o(1/|x|)` on **all** of `ℤ³`. Check: `(2/π)/|2x| = (1/π)/|x|`. -/
theorem lazy_F (hF : BCCGreenAsymptotics cBCC) :
    ∀ ε > 0, ∃ R, ∀ x, R ≤ eucl x → |Gz x - cL / eucl x| ≤ ε / eucl x := by
  intro ε hε
  obtain ⟨R, hR⟩ := hF ε hε
  refine ⟨max (R / 2) 1, fun x hx => ?_⟩
  have hr1 : 1 ≤ eucl x := le_trans (le_max_right _ _) hx
  have hr0 : 0 < eucl x := by linarith
  have h := hR (dbl x) (BCC_dbl x) (by rw [eucl_dbl]; linarith [le_max_left (R / 2) 1])
  rw [eucl_dbl, ← Gz_eq_G, cBCC_eq, mul_div_mul_left _ _ two_ne_zero] at h
  refine h.trans ?_
  rw [div_le_div_iff_of_pos_left hε (by positivity) hr0]
  linarith

/-- **End theorem (runs 933–934 for the lazy walk).** In a lazy steady state with matter on a finite
set `S`, `0 ≤ k < 1`, given F (run 933's, for BCC), with `Q_s = 2k_s·avgL τ(s)/λ` and
`M_total = (1/π)·Σ_s Q_s`:

1. `U = Σ_s Q_s·Gz(· − s)`;
2. `Q_s ≥ 0` and `0 ≤ U < 2` (no horizon);
3. clock = `N(U)`, ruler = `L(U)` at every cell;
4. exactly, at every cell with `0 < U < 2`, S1 and S2 hold at `u = U(x)`;
5. far field at **every** point of `ℤ³` (one copy): `U(x)·|x| → M_total`, and clock and ruler are
   within `ε/|x|` of `N(M_total/|x|)`, `L(M_total/|x|)` and of `1 ∓ M_total/|x|`. -/
theorem schwarzschild_lazy (hs : LazySteady k lam τ η) (hlam : 0 < lam) {S : Finset Z3}
    (hk : ∀ x, x ∉ S → k x = 0) (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1)
    {n₀ : ℝ} (hn₀ : 0 < n₀) (hF : BCCGreenAsymptotics cBCC) :
    let Q := srcL k lam τ
    let M := cL * ∑ s ∈ S, Q s
    (∀ x, potential lam τ η x = potL S Q x) ∧
    (∀ s, 0 ≤ Q s) ∧
    (∀ x, 0 ≤ potential lam τ η x ∧ potential lam τ η x < 2) ∧
    (∀ x, clockAt τ η x = Nr (potential lam τ η x) ∧
      rulerAt n₀ τ η x = Lr (potential lam τ η x)) ∧
    (∀ x, 0 < M → 0 < potential lam τ η x → potential lam τ η x < 2 →
      S1 M Nr Lr (potential lam τ η x) ∧ S2 M Lr (potential lam τ η x)) ∧
    (∀ ε > 0, ∃ R, ∀ x, R ≤ eucl x →
      |potential lam τ η x * eucl x - M| ≤ ε ∧
      |clockAt τ η x - Nr (M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - Lr (M / eucl x)| ≤ ε / eucl x ∧
      |clockAt τ η x - (1 - M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - (1 + M / eucl x)| ≤ ε / eucl x) := by
  intro Q M
  have hB := schwarzschild_extended (lift_steady hs) hlam (S := S.image dbl)
    (fun s hs => by obtain ⟨t, _, rfl⟩ := mem_image.mp hs; exact BCC_dbl t)
    (kL_vanish hk) (kL_nonneg hk0) (kL_lt hk1) hn₀ hF
  simp only at hB
  obtain ⟨-, hQ, hb, hcr, hfar⟩ := hB
  have hMB : cBCC * ∑ s ∈ S.image dbl, srcAt (kL k) lam (lift lam τ) s = 2 * M := by
    rw [sum_image (fun a _ b _ h => dbl_injective h)]
    simp only [srcAt_lift, cBCC_eq, M, Q]; ring
  rw [hMB] at hfar
  refine ⟨lazy_superposition hs hlam.ne' hk, fun s => by have := hQ (dbl s); rwa [srcAt_lift] at this,
    fun x => by have := hb (dbl x); rwa [potential_lift] at this,
    fun x => by have := hcr (dbl x); rwa [potential_lift, clockAt_lift, rulerAt_lift] at this,
    fun x hM h0 h2 => rule_is_schwarzschild hM h0 h2, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := hfar ε hε
  refine ⟨max (R / 2) 1, fun x hx => ?_⟩
  have hr1 : 1 ≤ eucl x := le_trans (le_max_right _ _) hx
  have hr0 : 0 < eucl x := by linarith
  have h := hR (dbl x) (BCC_dbl x) (by rw [eucl_dbl]; linarith [le_max_left (R / 2) 1])
  rw [eucl_dbl, potential_lift, clockAt_lift, rulerAt_lift,
    mul_div_mul_left _ _ two_ne_zero] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hhalf : ε / (2 * eucl x) ≤ ε / eucl x := by
    rw [div_le_div_iff_of_pos_left hε (by positivity) hr0]; linarith
  refine ⟨?_, h2.trans hhalf, h3.trans hhalf, h4.trans hhalf, h5.trans hhalf⟩
  have : |potential lam τ η x * (2 * eucl x) - 2 * M| = 2 * |potential lam τ η x * eucl x - M| := by
    rw [show potential lam τ η x * (2 * eucl x) - 2 * M = 2 * (potential lam τ η x * eucl x - M) by
      ring, abs_mul, abs_two]
  rw [this] at h1
  linarith

/-- **Binding energy (run 941) for the lazy walk.** Given F (for BCC), with `M_i = (1/π)·Qw(κ_i)` the
masses alone: for every `ε > 0` there is `R` such that every pair of cells with `d = |a − b| ≥ R` (no
copy condition: one copy), in any lazy steady state, has `|d·ΔM − M_aM_b| ≤ ε` and, per cell,
`|d·(1/π)(Qw_i − Q_i) − M_aM_b/2| ≤ ε`. Same law `ΔM = M_aM_b/d + o(1/d)` as on BCC. -/
theorem lazy_binding_energy (hF : BCCGreenAsymptotics cBCC) {κa κb : ℝ} (ha0 : 0 < κa)
    (ha1 : κa < 1) (hb0 : 0 < κb) (hb1 : κb < 1) :
    ∀ ε > 0, ∃ R, ∀ (a b : Z3) (k τ η : Z3 → ℝ) (lam : ℝ), 0 < lam → k a = κa → k b = κb →
      R ≤ eucl (a - b) → LazySteady (kS {a, b} k) lam τ η →
      |eucl (a - b) * (cL * ((Qw κa - srcL (kS {a, b} k) lam τ a) +
          (Qw κb - srcL (kS {a, b} k) lam τ b))) - cL * Qw κa * (cL * Qw κb)| ≤ ε ∧
      |eucl (a - b) * (cL * (Qw κa - srcL (kS {a, b} k) lam τ a)) -
          cL * Qw κa * (cL * Qw κb) / 2| ≤ ε ∧
      |eucl (a - b) * (cL * (Qw κb - srcL (kS {a, b} k) lam τ b)) -
          cL * Qw κa * (cL * Qw κb) / 2| ≤ ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := TopDown.Statics.Bodies.BindingEnergy.binding_energy hF ha0 ha1 hb0 hb1 (4 * ε) (by positivity)
  refine ⟨R / 2, fun a b k τ η lam hlam hka hkb hd hs => ?_⟩
  have hs' := lift_steady hs
  rw [kL_kS, image_pair] at hs'
  have h := hR (dbl a) (dbl b) (kL k) (lift lam τ) (lift lam η) lam hlam (by rwa [kL_dbl])
    (by rwa [kL_dbl]) (by rw [← dbl_sub]; exact BCC_dbl _)
    (by rw [← dbl_sub, eucl_dbl]; linarith) hs'
  have ea : srcAt (kS {dbl a, dbl b} (kL k)) lam (lift lam τ) (dbl a) =
      srcL (kS {a, b} k) lam τ a := by rw [← image_pair, srcAt_lift_kS]
  have eb : srcAt (kS {dbl a, dbl b} (kL k)) lam (lift lam τ) (dbl b) =
      srcL (kS {a, b} k) lam τ b := by rw [← image_pair, srcAt_lift_kS]
  rw [ea, eb, ← dbl_sub, eucl_dbl, cBCC_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  set d := eucl (a - b)
  set Qa := srcL (kS {a, b} k) lam τ a
  set Qb := srcL (kS {a, b} k) lam τ b
  have e1 : 2 * d * (2 * cL * (Qw κa - Qa + (Qw κb - Qb))) - 2 * cL * Qw κa * (2 * cL * Qw κb) =
      4 * (d * (cL * (Qw κa - Qa + (Qw κb - Qb))) - cL * Qw κa * (cL * Qw κb)) := by ring
  have e2 : 2 * d * (2 * cL * (Qw κa - Qa)) - 2 * cL * Qw κa * (2 * cL * Qw κb) / 2 =
      4 * (d * (cL * (Qw κa - Qa)) - cL * Qw κa * (cL * Qw κb) / 2) := by ring
  have e3 : 2 * d * (2 * cL * (Qw κb - Qb)) - 2 * cL * Qw κa * (2 * cL * Qw κb) / 2 =
      4 * (d * (cL * (Qw κb - Qb)) - cL * Qw κa * (cL * Qw κb) / 2) := by ring
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  rw [e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
  rw [e3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h3
  exact ⟨by linarith, by linarith, by linarith⟩

end

end TopDown.Statics.Green.LazyWalkCarry
