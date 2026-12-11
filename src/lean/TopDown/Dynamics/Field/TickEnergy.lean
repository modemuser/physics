import TopDown.Dynamics.Field.Tick
import TopDown.Statics.Green.GreenSlopeBcc

/-!
# The rule in time with matter on any sites: an energy, labels, no wake (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-011
**Shows:**
- Formalises top-down statements including fs_avg, Ba_eq_cor, Ba_comm, fs_sq, two_cor_le, two_Ba_le.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.TickEnergy

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Field.WaveEnergyBound TopDown.Statics.Bodies.PotentialOnMatter TopDown.Dynamics.Field.Tick
open Finset Function

noncomputable section

/-! ## The kernel as a form -/

lemma fs_avg {f : Z3 → ℝ} (hf : FS f) : FS (avg f) := by
  have e : avg f = fun x => ∑ d ∈ steps, (1 / 8 : ℝ) * f (x + d) := by
    funext x; unfold avg; rw [sum_div]; exact sum_congr rfl fun d _ => by ring
  rw [e]
  refine FS.sum steps _ fun d _ => ?_
  have := (hf.shift d).smul (1 / 8 : ℝ)
  exact this

/-- The kernel as a form: `∑ₓ f(x)·avg g(x)`. -/
def Ba (f g : Z3 → ℝ) : ℝ := ∑' x, f x * avg g x

/-- The kernel form as a mean of correlations over the eight steps. -/
lemma Ba_eq_cor {f : Z3 → ℝ} (hf : FS f) (g : Z3 → ℝ) : Ba f g = (∑ d ∈ steps, cor d f g) / 8 := by
  unfold Ba cor avg
  have h : ∀ x, f x * ((∑ d ∈ steps, g (x + d)) / 8) = ∑ d ∈ steps, f x * g (x + d) / 8 := by
    intro x; rw [mul_div_assoc', mul_sum, sum_div]
  simp_rw [h]
  rw [Summable.tsum_finsetSum, sum_div]
  · refine sum_congr rfl fun d _ => ?_
    rw [tsum_div_const]
  · intro d _
    exact ((hf.mul_left (fun x => g (x + d))).summable).div_const 8

/-- **The kernel is symmetric**: `∑ₓ f·avg g = ∑ₓ g·avg f`. -/
theorem Ba_comm {f g : Z3 → ℝ} (hf : FS f) (hg : FS g) : Ba f g = Ba g f := by
  rw [Ba_eq_cor hf, Ba_eq_cor hg]
  congr 1
  refine Finset.sum_nbij' (fun d => -d) (fun d => -d) (fun d hd => TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps hd)
    (fun d hd => TopDown.Statics.Green.GreenSlopeBcc.neg_mem_steps hd) (fun d _ => neg_neg d) (fun d _ => neg_neg d) fun d _ => ?_
  exact (cor_neg d f g).symm

lemma fs_sq {f : Z3 → ℝ} (hf : FS f) : FS (fun x => f x ^ 2) := by
  have := hf.mul_left f
  simpa [pow_two] using this

/-- `2 ∑ₓ f(x)·g(x+d) ≤ ∑ₓ f² + ∑ₓ g²`. -/
lemma two_cor_le {f g : Z3 → ℝ} (hf : FS f) (hg : FS g) (d : Z3) :
    2 * cor d f g ≤ ∑' x, f x ^ 2 + ∑' x, g x ^ 2 := by
  have hs1 : Summable fun x => f x ^ 2 := (fs_sq hf).summable
  have hs2 : Summable fun x => g (x + d) ^ 2 := (fs_sq (hg.shift d)).summable
  have hs3 : Summable fun x => 2 * (f x * g (x + d)) := ((hf.mul_left _).summable).mul_left 2
  have h : ∑' x, 2 * (f x * g (x + d)) ≤ ∑' x, (f x ^ 2 + g (x + d) ^ 2) := by
    refine Summable.tsum_le_tsum (fun x => ?_) hs3 (hs1.add hs2)
    nlinarith [sq_nonneg (f x - g (x + d))]
  rw [tsum_mul_left, Summable.tsum_add hs1 hs2, tsum_sq_shift] at h
  exact h

/-- The kernel form is at most the mean of the two squares: `2 ∑ₓ f·avg g ≤ ∑ₓ f² + ∑ₓ g²`. -/
lemma two_Ba_le {f g : Z3 → ℝ} (hf : FS f) (hg : FS g) : 2 * Ba f g ≤ ∑' x, f x ^ 2 + ∑' x, g x ^ 2 := by
  rw [Ba_eq_cor hf]
  have h : ∑ d ∈ steps, 2 * cor d f g ≤ ∑ _d ∈ steps, (∑' x, f x ^ 2 + ∑' x, g x ^ 2) :=
    sum_le_sum fun d _ => two_cor_le hf hg d
  rw [← mul_sum, sum_const, card_steps] at h
  simp only [nsmul_eq_mul] at h
  push_cast at h
  linarith

/-! ## The energy of the rule -/

/-- The energy of two successive fields under the rule:
`∑ₓ [u₁² + u₀²]/(1 − k) − 2 ∑ₓ u₁·avg u₀`. -/
def tickEnergy (k : Z3 → ℝ) (u1 u0 : Z3 → ℝ) : ℝ := wip k u1 u1 + wip k u0 u0 - 2 * Ba u1 u0

lemma fs_tickStep (k : Z3 → ℝ) {u1 u0 : Z3 → ℝ} (h1 : FS u1) (h0 : FS u0) : FS (tickStep k u1 u0) := by
  have e : tickStep k u1 u0 = (fun x => avg u1 x * (2 * (1 - k x))) - u0 := by
    funext x; simp only [tickStep, Pi.sub_apply]; ring
  rw [e]
  exact ((fs_avg h1).mul_left _).sub h0

/-- **The rule conserves its energy**, for matter on any sites, fixed in time, with `k < 1`. -/
theorem tick_energy_conserved {k : Z3 → ℝ} (hk1 : ∀ x, k x < 1) {u1 u0 : Z3 → ℝ} (h1 : FS u1) (h0 : FS u0) :
    tickEnergy k (tickStep k u1 u0) u1 = tickEnergy k u1 u0 := by
  set u2 := tickStep k u1 u0 with hu2
  have h2 : FS u2 := fs_tickStep k h1 h0
  have key : ∀ x, u2 x * (u2 x / (1 - k x)) - u0 x * (u0 x / (1 - k x)) =
      2 * (u2 x * avg u1 x) - 2 * (u0 x * avg u1 x) := by
    intro x
    have hne : 1 - k x ≠ 0 := by have := hk1 x; linarith
    have hx : u2 x = 2 * (1 - k x) * avg u1 x - u0 x := rfl
    rw [hx]
    field_simp
    ring
  have s1 : Summable fun x => u2 x * (u2 x / (1 - k x)) := (h2.mul_left _).summable
  have s2 : Summable fun x => u0 x * (u0 x / (1 - k x)) := (h0.mul_left _).summable
  have s3 : Summable fun x => 2 * (u2 x * avg u1 x) := ((h2.mul_left _).summable).mul_left 2
  have s4 : Summable fun x => 2 * (u0 x * avg u1 x) := ((h0.mul_left _).summable).mul_left 2
  have hsum : ∑' x, (u2 x * (u2 x / (1 - k x)) - u0 x * (u0 x / (1 - k x))) =
      ∑' x, (2 * (u2 x * avg u1 x) - 2 * (u0 x * avg u1 x)) := tsum_congr key
  rw [Summable.tsum_sub s1 s2, Summable.tsum_sub s3 s4, tsum_mul_left, tsum_mul_left] at hsum
  have hc := Ba_comm h1 h0
  unfold tickEnergy wip
  unfold Ba at hc ⊢
  linarith

/-- **The energy bounds the field on the matter**: for `0 ≤ k < 1`,
`∑ₓ k/(1 − k)·(u₁² + u₀²) ≤ E`. -/
theorem tick_energy_lower {k : Z3 → ℝ} (hk1 : ∀ x, k x < 1) {u1 u0 : Z3 → ℝ}
    (h1 : FS u1) (h0 : FS u0) :
    ∑' x, k x / (1 - k x) * (u1 x ^ 2 + u0 x ^ 2) ≤ tickEnergy k u1 u0 := by
  have hpt : ∀ x, u1 x * (u1 x / (1 - k x)) + u0 x * (u0 x / (1 - k x)) =
      k x / (1 - k x) * (u1 x ^ 2 + u0 x ^ 2) + (u1 x ^ 2 + u0 x ^ 2) := by
    intro x
    have hne : 1 - k x ≠ 0 := by have := hk1 x; linarith
    field_simp
    ring
  have hsq : FS (fun x => u1 x ^ 2 + u0 x ^ 2) := (fs_sq h1).add (fs_sq h0)
  have s1 : Summable fun x => u1 x * (u1 x / (1 - k x)) := (h1.mul_left _).summable
  have s2 : Summable fun x => u0 x * (u0 x / (1 - k x)) := (h0.mul_left _).summable
  have s3 : Summable fun x => k x / (1 - k x) * (u1 x ^ 2 + u0 x ^ 2) :=
    (hsq.mul_right (fun x => k x / (1 - k x))).summable
  have s4 : Summable fun x => u1 x ^ 2 + u0 x ^ 2 := hsq.summable
  have hsum : ∑' x, (u1 x * (u1 x / (1 - k x)) + u0 x * (u0 x / (1 - k x))) =
      ∑' x, (k x / (1 - k x) * (u1 x ^ 2 + u0 x ^ 2) + (u1 x ^ 2 + u0 x ^ 2)) := tsum_congr hpt
  rw [Summable.tsum_add s1 s2, Summable.tsum_add s3 s4,
    Summable.tsum_add (fs_sq h1).summable (fs_sq h0).summable] at hsum
  have hB := two_Ba_le h1 h0
  unfold tickEnergy wip
  linarith

/-- **On every matter site the field is bounded for ever**, for matter on any sites, fixed in time,
with `0 ≤ k < 1`, and a deviation that vanishes outside finitely many sites at the start. -/
theorem tick_matter_bounded {k : Z3 → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (u : ℕ → Z3 → ℝ)
    (hu : ∀ t, u (t + 2) = tickStep k (u (t + 1)) (u t)) (h0 : FS (u 0)) (h1 : FS (u 1))
    (t : ℕ) (x : Z3) : k x / (1 - k x) * u t x ^ 2 ≤ tickEnergy k (u 1) (u 0) := by
  have hfs : ∀ t, FS (u t) ∧ FS (u (t + 1)) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih => exact ⟨ih.2, by rw [hu t]; exact fs_tickStep k ih.2 ih.1⟩
  have hE : ∀ t, tickEnergy k (u (t + 1)) (u t) = tickEnergy k (u 1) (u 0) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hu t, tick_energy_conserved hk1 (hfs t).2 (hfs t).1, ih]
  have hlow := tick_energy_lower hk1 (hfs t).2 (hfs t).1
  rw [hE t] at hlow
  have hsq : FS (fun y => u (t + 1) y ^ 2 + u t y ^ 2) := (fs_sq (hfs t).2).add (fs_sq (hfs t).1)
  have hnn : ∀ y, 0 ≤ k y / (1 - k y) * (u (t + 1) y ^ 2 + u t y ^ 2) := by
    intro y
    have : 0 < 1 - k y := by have := hk1 y; linarith
    have := hk0 y
    positivity
  have hterm := (hsq.mul_right (fun y => k y / (1 - k y))).summable.le_tsum x fun j _ => hnn j
  have hx : k x / (1 - k x) * u t x ^ 2 ≤ k x / (1 - k x) * (u (t + 1) x ^ 2 + u t x ^ 2) := by
    have : 0 < 1 - k x := by have := hk1 x; linarith
    have hkx := hk0 x
    have : 0 ≤ k x / (1 - k x) := by positivity
    nlinarith [sq_nonneg (u (t + 1) x)]
  linarith

/-! ## Labels -/

/-- **Labels follow the field under the rule.** Let the field `E` and the label `W` obey the rule,
with matter that may change in time, driven by sources `s` and `v·s`. If they start in proportion,
then `W = v·E` at every step and every site. -/
theorem labels_follow_tick (v : ℝ) (k : ℕ → Z3 → ℝ) (E W s : ℕ → Z3 → ℝ)
    (hE : ∀ t x, E (t + 2) x = tickStep (k (t + 2)) (E (t + 1)) (E t) x + s t x)
    (hW : ∀ t x, W (t + 2) x = tickStep (k (t + 2)) (W (t + 1)) (W t) x + v * s t x)
    (h0 : ∀ x, W 0 x = v * E 0 x) (h1 : ∀ x, W 1 x = v * E 1 x) :
    ∀ t x, W t x = v * E t x := by
  have key : ∀ t, (∀ x, W t x = v * E t x) ∧ (∀ x, W (t + 1) x = v * E (t + 1) x) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      refine ⟨ih.2, fun x => ?_⟩
      have e : W (t + 1) = fun y => v * E (t + 1) y := funext ih.2
      rw [hW t x, hE t x]
      unfold tickStep
      rw [e, avg_smul, ih.1 x]
      ring
  exact fun t => (key t).1

/-! ## No wake -/

/-- **No wave is slower than matter moving along an axis.** In empty space, for `|q₀| ≤ π/2`, a
frequency `ν ∈ [0, π]` with `cos ν = cos q₀·cos q₁·cos q₂` is at least `|q₀|`. -/
theorem no_wake (q : Fin 3 → ℝ) (hq : |q 0| ≤ Real.pi / 2) {ν : ℝ} (h0 : 0 ≤ ν) (hπ : ν ≤ Real.pi)
    (hν : Real.cos ν = csym q) : |q 0| ≤ ν := by
  obtain ⟨hq1, hq2⟩ := abs_le.mp hq
  have hc0 : 0 ≤ Real.cos (q 0) := Real.cos_nonneg_of_mem_Icc ⟨hq1, hq2⟩
  have hprod : Real.cos (q 1) * Real.cos (q 2) ≤ 1 := by
    have a1 := Real.cos_le_one (q 1); have a2 := Real.neg_one_le_cos (q 1)
    have b1 := Real.cos_le_one (q 2); have b2 := Real.neg_one_le_cos (q 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr a1) (by linarith : (0 : ℝ) ≤ 1 + Real.cos (q 2)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.cos (q 1)) (sub_nonneg.mpr b1)]
  have hcos : Real.cos ν ≤ Real.cos |q 0| := by
    rw [Real.cos_abs, hν]
    unfold csym
    rw [Fin.prod_univ_three, mul_assoc]
    calc Real.cos (q 0) * (Real.cos (q 1) * Real.cos (q 2)) ≤ Real.cos (q 0) * 1 :=
          mul_le_mul_of_nonneg_left hprod hc0
      _ = Real.cos (q 0) := mul_one _
  have hpi := Real.pi_pos
  by_contra hlt
  push Not at hlt
  have := Real.strictAntiOn_cos ⟨h0, hπ⟩ ⟨abs_nonneg _, by linarith⟩ hlt
  linarith

end

end TopDown.Dynamics.Field.TickEnergy
