import TopDown.Dynamics.Field.LazyWave
import TopDown.Statics.Bodies.DeepInsideMatter
import TopDown.Statics.Bodies.DriftCutOff

/-!
# An energy bound for the wave with matter present (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-011
**Shows:**
- Formalises top-down statements including FS.summable, FS.add, FS.smul, FS.sub, FS.mul_left, FS.mul_right.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.WaveEnergyBound

open TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Statics.Green.LazyWalk TopDown.Dynamics.Field.LazyWave
open Finset Function

noncomputable section

/-! ## Finitely supported fields -/

/-- A field that vanishes outside finitely many cells. -/
def FS (f : Z3 → ℝ) : Prop := (support f).Finite

lemma FS.summable {f : Z3 → ℝ} (hf : FS f) : Summable f := summable_of_hasFiniteSupport hf

lemma FS.add {f g : Z3 → ℝ} (hf : FS f) (hg : FS g) : FS (f + g) := by
  refine (hf.union hg).subset fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, mem_support, not_or, not_not] at h
  exact hx (by simp [h.1, h.2])

lemma FS.smul {f : Z3 → ℝ} (c : ℝ) (hf : FS f) : FS (c • f) := by
  refine hf.subset fun x hx => ?_
  intro h
  exact hx (by simp [h])

lemma FS.sub {f g : Z3 → ℝ} (hf : FS f) (hg : FS g) : FS (f - g) := by
  have e : f - g = f + (-1 : ℝ) • g := by funext x; simp [sub_eq_add_neg]
  rw [e]; exact hf.add (hg.smul _)

lemma FS.mul_left {f : Z3 → ℝ} (hf : FS f) (g : Z3 → ℝ) : FS (fun x => f x * g x) := by
  refine hf.subset fun x hx => ?_
  intro h
  exact hx (by simp [h])

lemma FS.mul_right {g : Z3 → ℝ} (hg : FS g) (f : Z3 → ℝ) : FS (fun x => f x * g x) := by
  refine hg.subset fun x hx => ?_
  intro h
  exact hx (by simp [h])

lemma FS.shift {f : Z3 → ℝ} (hf : FS f) (d : Z3) : FS (fun x => f (x + d)) :=
  Set.Finite.preimage (Set.injOn_of_injective (add_left_injective d)) hf

lemma FS.sum {ι : Type*} (s : Finset ι) (F : ι → Z3 → ℝ) (h : ∀ i ∈ s, FS (F i)) :
    FS (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FS]
  | insert a s ha ih =>
    have e : (fun x => ∑ i ∈ insert a s, F i x) = F a + fun x => ∑ i ∈ s, F i x := by
      funext x; simp [sum_insert ha]
    rw [e]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma FS.avgL {f : Z3 → ℝ} (hf : FS f) : FS (TopDown.Statics.Green.LazyWalk.avgL f) := by
  have e : TopDown.Statics.Green.LazyWalk.avgL f = fun x => ∑ d ∈ lsteps, wt d * f (x + d) := rfl
  rw [e]
  refine FS.sum lsteps _ fun d _ => ?_
  have := (hf.shift d).smul (wt d)
  exact this

/-! ## The forms -/

/-- Correlation at offset `d`: `∑ₓ f(x)·g(x+d)`. -/
def cor (d : Z3) (f g : Z3 → ℝ) : ℝ := ∑' x, f x * g (x + d)

/-- The kernel as a form: `∑ₓ f(x)·avgL g(x)`. -/
def B (f g : Z3 → ℝ) : ℝ := ∑' x, f x * avgL g x

/-- The weighted product `⟨f, g⟩ = ∑ₓ f(x)·g(x)/(1 − k(x))`. -/
def wip (k : Z3 → ℝ) (f g : Z3 → ℝ) : ℝ := ∑' x, f x * (g x / (1 - k x))

/-- The operator `L = 1 − (1 − k)·avgL`. -/
def Lop (k : Z3 → ℝ) (g : Z3 → ℝ) : Z3 → ℝ := fun x => g x - (1 - k x) * avgL g x

/-- The form `⟨f, L g⟩ = ⟨f, g⟩ − ∑ₓ f·avgL g`. -/
def Lf (k : Z3 → ℝ) (f g : Z3 → ℝ) : ℝ := wip k f g - B f g

/-- The energy of two successive fields `u1` (present) and `u0` (previous). -/
def energy (k : Z3 → ℝ) (c2 : ℝ) (u1 u0 : Z3 → ℝ) : ℝ :=
  wip k (u1 - u0) (u1 - u0) + c2 * Lf k u1 u0

lemma wip_self (k f : Z3 → ℝ) : wip k f f = ∑' x, f x ^ 2 / (1 - k x) :=
  tsum_congr fun x => by ring

lemma FS.Lop {g : Z3 → ℝ} (hg : FS g) (k : Z3 → ℝ) : FS (WaveEnergyBound.Lop k g) := by
  have e : WaveEnergyBound.Lop k g = g - fun x => TopDown.Statics.Green.LazyWalk.avgL g x * (1 - k x) := by
    funext x; simp [WaveEnergyBound.Lop, mul_comm]
  rw [e]
  exact hg.sub (hg.avgL.mul_left _)

/-! ## Linearity -/

lemma tsum_add_mul {f f' : Z3 → ℝ} (hf : FS f) (hf' : FS f') (h : Z3 → ℝ) :
    ∑' x, (f + f') x * h x = ∑' x, f x * h x + ∑' x, f' x * h x := by
  simp only [Pi.add_apply, add_mul]
  exact Summable.tsum_add (hf.mul_left h).summable (hf'.mul_left h).summable

lemma tsum_smul_mul (c : ℝ) (f h : Z3 → ℝ) :
    ∑' x, (c • f) x * h x = c * ∑' x, f x * h x := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma wip_comm (k f g : Z3 → ℝ) : wip k f g = wip k g f :=
  tsum_congr fun x => by ring

lemma wip_add_left (k : Z3 → ℝ) {f f' : Z3 → ℝ} (hf : FS f) (hf' : FS f') (g : Z3 → ℝ) :
    wip k (f + f') g = wip k f g + wip k f' g :=
  tsum_add_mul hf hf' _

lemma wip_smul_left (k : Z3 → ℝ) (c : ℝ) (f g : Z3 → ℝ) : wip k (c • f) g = c * wip k f g :=
  tsum_smul_mul c f _

lemma wip_add_right (k : Z3 → ℝ) (f : Z3 → ℝ) {g g' : Z3 → ℝ} (hg : FS g) (hg' : FS g') :
    wip k f (g + g') = wip k f g + wip k f g' := by
  rw [wip_comm, wip_add_left k hg hg', wip_comm k g, wip_comm k g']

lemma wip_smul_right (k : Z3 → ℝ) (c : ℝ) (f g : Z3 → ℝ) : wip k f (c • g) = c * wip k f g := by
  rw [wip_comm, wip_smul_left, wip_comm]

lemma B_add_left {f f' : Z3 → ℝ} (hf : FS f) (hf' : FS f') (g : Z3 → ℝ) :
    B (f + f') g = B f g + B f' g :=
  tsum_add_mul hf hf' _

lemma B_smul_left (c : ℝ) (f g : Z3 → ℝ) : B (c • f) g = c * B f g :=
  tsum_smul_mul c f _

/-! ## The kernel is symmetric -/

/-- Shifting both factors: `∑ₓ f(x+a)·g(x+b) = cor (b − a) f g`. -/
lemma cor_shift (a b : Z3) (f g : Z3 → ℝ) : ∑' x, f (x + a) * g (x + b) = cor (b - a) f g := by
  unfold cor
  have h := (Equiv.addRight a).tsum_eq (fun y => f y * g (y + (b - a)))
  rw [← h]
  refine tsum_congr fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [show x + a + (b - a) = x + b by abel]

lemma cor_neg (d : Z3) (f g : Z3 → ℝ) : cor (-d) g f = cor d f g := by
  have h := cor_shift d 0 g f
  rw [zero_sub] at h
  rw [← h]
  unfold cor
  exact tsum_congr fun x => by rw [add_zero, mul_comm]

lemma neg_mem_lsteps {d : Z3} (hd : d ∈ lsteps) : -d ∈ lsteps := by
  rw [lsteps_mem_iff] at hd ⊢
  intro i
  have e : (-d) i = -d i := rfl
  rw [e]
  rcases hd i with h | h | h <;> rw [h] <;> norm_num

/-- The kernel form as a sum of correlations over the 27 hops. -/
lemma B_eq_cor {f : Z3 → ℝ} (hf : FS f) (g : Z3 → ℝ) :
    B f g = ∑ d ∈ lsteps, wt d * cor d f g := by
  unfold B cor TopDown.Statics.Green.LazyWalk.avgL
  simp only [mul_sum]
  rw [Summable.tsum_finsetSum]
  · refine sum_congr rfl fun d _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by ring
  · intro d _
    have := (hf.mul_left (fun x => wt d * g (x + d))).summable
    exact this

/-- **The kernel is symmetric**: `∑ₓ f·avgL g = ∑ₓ g·avgL f`. -/
theorem B_comm {f g : Z3 → ℝ} (hf : FS f) (hg : FS g) : B f g = B g f := by
  rw [B_eq_cor hf, B_eq_cor hg]
  refine Finset.sum_nbij' (fun d => -d) (fun d => -d) (fun d hd => neg_mem_lsteps hd)
    (fun d hd => neg_mem_lsteps hd) (fun d _ => neg_neg d) (fun d _ => neg_neg d) fun d _ => ?_
  rw [TopDown.Statics.Bodies.DriftCutOff.wt_neg, cor_neg]

/-! ## The kernel is a contraction -/

lemma tsum_sq_shift (d : Z3) (f : Z3 → ℝ) : ∑' x, f (x + d) ^ 2 = ∑' x, f x ^ 2 :=
  (Equiv.addRight d).tsum_eq (fun y => f y ^ 2)

lemma cor_le {f : Z3 → ℝ} (hf : FS f) (d : Z3) : cor d f f ≤ ∑' x, f x ^ 2 := by
  have hs1 : Summable fun x => f x ^ 2 := by
    have := (hf.mul_left f).summable
    simpa [pow_two] using this
  have hs2 : Summable fun x => f (x + d) ^ 2 := by
    have := ((hf.shift d).mul_left (fun x => f (x + d))).summable
    simpa [pow_two] using this
  have hs3 : Summable fun x => f x * f (x + d) := (hf.mul_left _).summable
  have h : cor d f f ≤ ∑' x, (f x ^ 2 + f (x + d) ^ 2) / 2 := by
    unfold cor
    refine Summable.tsum_le_tsum (fun x => ?_) hs3 ((hs1.add hs2).div_const 2)
    nlinarith [sq_nonneg (f x - f (x + d))]
  rw [tsum_div_const, Summable.tsum_add hs1 hs2, tsum_sq_shift] at h
  linarith

/-- **The kernel is a contraction**: `∑ₓ f·avgL f ≤ ∑ₓ f²`. -/
theorem B_le {f : Z3 → ℝ} (hf : FS f) : B f f ≤ ∑' x, f x ^ 2 := by
  rw [B_eq_cor hf]
  calc ∑ d ∈ lsteps, wt d * cor d f f
      ≤ ∑ d ∈ lsteps, wt d * ∑' x, f x ^ 2 :=
        sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (cor_le hf d) (TopDown.Statics.Bodies.DeepInsideMatter.wt_nonneg d)
    _ = ∑' x, f x ^ 2 := by rw [← sum_mul, TopDown.Statics.Bodies.DeepInsideMatter.sum_wt, one_mul]

/-! ## The kernel is positive -/

/-- The eight corners `{0, 1}³`. -/
def cube : Finset Z3 := Fintype.piFinset (fun _ : Fin 3 => ({0, 1} : Finset ℤ))

/-- `1` when `b − a = t`. -/
def indc (a b t : ℤ) : ℝ := if b - a = t then 1 else 0

lemma cube_mem {e : Z3} (he : e ∈ cube) (i : Fin 3) : e i = 0 ∨ e i = 1 := by
  have := Fintype.mem_piFinset.mp he i
  simpa using this

lemma indc_count {t : ℤ} (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    ∑ a ∈ ({0, 1} : Finset ℤ), ∑ b ∈ ({0, 1} : Finset ℤ), indc a b t = 4 * w1 t := by
  rw [sum_pair (by norm_num : (0 : ℤ) ≠ 1), sum_pair (by norm_num : (0 : ℤ) ≠ 1),
    sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
  rcases ht with rfl | rfl | rfl <;> norm_num [indc, w1]

/-- The difference of two corners is exactly one lazy hop. -/
lemma split_cube {e e' : Z3} (he : e ∈ cube) (he' : e' ∈ cube) (G : Z3 → ℝ) :
    G (e' - e) = ∑ d ∈ lsteps, (∏ i, indc (e i) (e' i) (d i)) * G d := by
  have hm : e' - e ∈ lsteps := by
    rw [lsteps_mem_iff]; intro i
    have e1 : (e' - e) i = e' i - e i := rfl
    rw [e1]
    rcases cube_mem he i with h | h <;> rcases cube_mem he' i with h' | h' <;> rw [h, h'] <;> norm_num
  rw [sum_eq_single (e' - e)]
  · have h1 : ∏ i, indc (e i) (e' i) ((e' - e) i) = 1 :=
      prod_eq_one fun i _ => by simp [indc]
    rw [h1, one_mul]
  · intro d _ hne
    obtain ⟨i, hi⟩ : ∃ i, e' i - e i ≠ d i := by
      by_contra h; push Not at h; apply hne; funext i; exact (h i).symm
    rw [prod_eq_zero (mem_univ i) (by simp [indc, hi]), zero_mul]
  · intro h; exact absurd hm h

lemma count_cube (d : Z3) :
    ∑ e ∈ cube, ∑ e' ∈ cube, ∏ i, indc (e i) (e' i) (d i) =
      ∏ i, ∑ a ∈ ({0, 1} : Finset ℤ), ∑ b ∈ ({0, 1} : Finset ℤ), indc a b (d i) := by
  rw [prod_univ_sum]
  unfold cube
  refine sum_congr rfl fun e _ => ?_
  rw [prod_univ_sum]

/-- Pairs of corners count the lazy hops: `∑_{e,e'} G(e' − e) = 64·∑_d wt d·G(d)`. -/
lemma cube_pairs (G : Z3 → ℝ) :
    ∑ e ∈ cube, ∑ e' ∈ cube, G (e' - e) = 64 * ∑ d ∈ lsteps, wt d * G d := by
  have h2 : ∑ e ∈ cube, ∑ e' ∈ cube, G (e' - e) =
      ∑ d ∈ lsteps, (∑ e ∈ cube, ∑ e' ∈ cube, ∏ i, indc (e i) (e' i) (d i)) * G d := by
    calc ∑ e ∈ cube, ∑ e' ∈ cube, G (e' - e)
        = ∑ e ∈ cube, ∑ e' ∈ cube, ∑ d ∈ lsteps, (∏ i, indc (e i) (e' i) (d i)) * G d :=
          sum_congr rfl fun e he => sum_congr rfl fun e' he' => split_cube he he' G
      _ = ∑ e ∈ cube, ∑ d ∈ lsteps, ∑ e' ∈ cube, (∏ i, indc (e i) (e' i) (d i)) * G d :=
          sum_congr rfl fun e _ => sum_comm
      _ = ∑ d ∈ lsteps, ∑ e ∈ cube, ∑ e' ∈ cube, (∏ i, indc (e i) (e' i) (d i)) * G d := sum_comm
      _ = _ := sum_congr rfl fun d _ => by
          rw [sum_mul]; exact sum_congr rfl fun e _ => by rw [sum_mul]
  rw [h2, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [count_cube]
  have h3 : ∏ i, ∑ a ∈ ({0, 1} : Finset ℤ), ∑ b ∈ ({0, 1} : Finset ℤ), indc a b (d i) =
      64 * wt d := by
    rw [prod_congr rfl fun i _ => indc_count (lsteps_mem_iff.mp hd i), prod_mul_distrib]
    simp [wt]; norm_num
  rw [h3]; ring

/-- **`avgL = CᵀC`.** With `C f x = ∑_{e ∈ {0,1}³} f(x+e)` (eight times the corner average),
`∑ₓ (C f x)² = 64·∑ₓ f·avgL f`. -/
theorem sq_cube {f : Z3 → ℝ} (hf : FS f) :
    ∑' x, (∑ e ∈ cube, f (x + e)) ^ 2 = 64 * B f f := by
  have h1 : ∀ x, (∑ e ∈ cube, f (x + e)) ^ 2 =
      ∑ e ∈ cube, ∑ e' ∈ cube, f (x + e) * f (x + e') := by
    intro x; rw [pow_two, sum_mul_sum]
  simp only [h1]
  have hsum : ∀ e e' : Z3, Summable fun x => f (x + e) * f (x + e') := fun e e' =>
    ((hf.shift e).mul_left _).summable
  rw [Summable.tsum_finsetSum fun e _ => summable_sum fun e' _ => hsum e e']
  have h2 : ∀ e ∈ cube, ∑' x, ∑ e' ∈ cube, f (x + e) * f (x + e') =
      ∑ e' ∈ cube, cor (e' - e) f f := by
    intro e _
    rw [Summable.tsum_finsetSum fun e' _ => hsum e e']
    exact sum_congr rfl fun e' _ => cor_shift e e' f f
  rw [sum_congr rfl h2, cube_pairs fun d => cor d f f, B_eq_cor hf]

/-- **The kernel is positive**: `0 ≤ ∑ₓ f·avgL f`. -/
theorem B_nonneg {f : Z3 → ℝ} (hf : FS f) : 0 ≤ B f f := by
  have h := sq_cube hf
  have h0 : 0 ≤ ∑' x, (∑ e ∈ cube, f (x + e)) ^ 2 := tsum_nonneg fun x => sq_nonneg _
  linarith

/-! ## The form `⟨f, L g⟩` -/

lemma Lf_comm (k : Z3 → ℝ) {f g : Z3 → ℝ} (hf : FS f) (hg : FS g) : Lf k f g = Lf k g f := by
  unfold Lf; rw [wip_comm, B_comm hf hg]

lemma Lf_add_left (k : Z3 → ℝ) {f f' : Z3 → ℝ} (hf : FS f) (hf' : FS f') (g : Z3 → ℝ) :
    Lf k (f + f') g = Lf k f g + Lf k f' g := by
  unfold Lf; rw [wip_add_left k hf hf', B_add_left hf hf']; ring

lemma Lf_smul_left (k : Z3 → ℝ) (c : ℝ) (f g : Z3 → ℝ) : Lf k (c • f) g = c * Lf k f g := by
  unfold Lf; rw [wip_smul_left, B_smul_left]; ring

lemma sub_eq_add_smul (f g : Z3 → ℝ) : f - g = f + (-1 : ℝ) • g := by
  funext x; simp [sub_eq_add_neg]

lemma Lf_sub_left (k : Z3 → ℝ) {f f' : Z3 → ℝ} (hf : FS f) (hf' : FS f') (g : Z3 → ℝ) :
    Lf k (f - f') g = Lf k f g - Lf k f' g := by
  rw [sub_eq_add_smul, Lf_add_left k hf (hf'.smul _), Lf_smul_left]; ring

/-- `⟨f, L g⟩` is the weighted product of `f` with `L g`. -/
lemma wip_Lop {k : Z3 → ℝ} (hk1 : ∀ x, k x < 1) {f : Z3 → ℝ} (hf : FS f) (g : Z3 → ℝ) :
    wip k f (Lop k g) = Lf k f g := by
  unfold Lf wip B
  rw [← Summable.tsum_sub (hf.mul_left _).summable (hf.mul_left _).summable]
  refine tsum_congr fun x => ?_
  have h : 1 - k x ≠ 0 := by have := hk1 x; intro h0; linarith
  unfold Lop
  field_simp

/-- Weights are at least one: `∑ₓ f² ≤ ⟨f, f⟩`. -/
lemma sq_le_wip {k : Z3 → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {f : Z3 → ℝ} (hf : FS f) :
    ∑' x, f x ^ 2 ≤ wip k f f := by
  have hs1 : Summable fun x => f x ^ 2 := by
    have := (hf.mul_left f).summable
    simpa [pow_two] using this
  refine Summable.tsum_le_tsum (fun x => ?_) hs1 (hf.mul_left _).summable
  have h : 0 < 1 - k x := by have := hk1 x; linarith
  rw [← mul_div_assoc, le_div_iff₀ h]
  nlinarith [sq_nonneg (f x), hk0 x]

lemma Lf_nonneg {k : Z3 → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {f : Z3 → ℝ} (hf : FS f) :
    0 ≤ Lf k f f := by
  unfold Lf
  have := sq_le_wip hk0 hk1 hf
  have := B_le hf
  linarith

lemma Lf_le_wip (k : Z3 → ℝ) {f : Z3 → ℝ} (hf : FS f) : Lf k f f ≤ wip k f f := by
  unfold Lf
  have := B_nonneg hf
  linarith

/-- Polarisation with `0 ≤ L ≤ 1`: `⟨a, L b⟩ ≥ −¼·⟨a − b, a − b⟩`. -/
lemma Lf_ge {k : Z3 → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {a b : Z3 → ℝ}
    (ha : FS a) (hb : FS b) : -(1 / 4) * wip k (a - b) (a - b) ≤ Lf k a b := by
  have hp := Lf_nonneg hk0 hk1 (ha.add hb)
  have hm := Lf_le_wip k (ha.sub hb)
  have e1 : Lf k (a + b) (a + b) = Lf k a a + 2 * Lf k a b + Lf k b b := by
    rw [Lf_add_left k ha hb, Lf_comm k ha (ha.add hb), Lf_comm k hb (ha.add hb),
      Lf_add_left k ha hb, Lf_add_left k ha hb, Lf_comm k hb ha]
    ring
  have e2 : Lf k (a - b) (a - b) = Lf k a a - 2 * Lf k a b + Lf k b b := by
    rw [Lf_sub_left k ha hb, Lf_comm k ha (ha.sub hb), Lf_comm k hb (ha.sub hb),
      Lf_sub_left k ha hb, Lf_sub_left k ha hb, Lf_comm k hb ha]
    ring
  linarith

/-! ## The energy -/

lemma waveStep_eq (c2 : ℝ) (k u1 u0 : Z3 → ℝ) :
    waveStep c2 k u1 u0 = u1 + ((u1 - u0) + (-c2) • Lop k u1) := by
  funext x
  simp only [waveStep, Lop, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma FS.waveStep {u1 u0 : Z3 → ℝ} (h1 : FS u1) (h0 : FS u0) (c2 : ℝ) (k : Z3 → ℝ) :
    FS (LazyWave.waveStep c2 k u1 u0) := by
  rw [waveStep_eq]
  exact h1.add ((h1.sub h0).add ((h1.Lop k).smul _))

/-- **One tick keeps the energy.** -/
theorem energy_step {k : Z3 → ℝ} (hk1 : ∀ x, k x < 1) (c2 : ℝ) {u1 u0 : Z3 → ℝ}
    (h1 : FS u1) (h0 : FS u0) :
    energy k c2 (waveStep c2 k u1 u0) u1 = energy k c2 u1 u0 := by
  have hd : FS (u1 - u0) := h1.sub h0
  have hw : FS (Lop k u1) := h1.Lop k
  have hsw : FS ((-c2) • Lop k u1) := hw.smul _
  have hdiff : waveStep c2 k u1 u0 - u1 = (u1 - u0) + (-c2) • Lop k u1 := by
    rw [waveStep_eq]; funext x; simp
  unfold energy
  rw [hdiff, waveStep_eq]
  set d := u1 - u0 with hddef
  set w := Lop k u1 with hwdef
  have a1 : wip k (d + (-c2) • w) (d + (-c2) • w) =
      wip k d d - 2 * c2 * wip k d w + c2 ^ 2 * wip k w w := by
    rw [wip_add_left k hd hsw, wip_add_right k _ hd hsw, wip_add_right k _ hd hsw,
      wip_smul_left, wip_smul_left, wip_smul_right, wip_smul_right, wip_comm k w d]
    ring
  have a2 : wip k d w = Lf k d u1 := wip_Lop hk1 hd u1
  have a3 : wip k w w = Lf k w u1 := wip_Lop hk1 hw u1
  have a4 : Lf k (u1 + (d + (-c2) • w)) u1 = Lf k u1 u1 + Lf k d u1 - c2 * Lf k w u1 := by
    rw [Lf_add_left k h1 (hd.add hsw), Lf_add_left k hd hsw, Lf_smul_left]
    ring
  have a5 : Lf k d u1 = Lf k u1 u1 - Lf k u0 u1 := Lf_sub_left k h1 h0 u1
  have a6 : Lf k u0 u1 = Lf k u1 u0 := Lf_comm k h0 h1
  rw [a1, a2, a3, a4, a5, a6]
  ring

/-- **The energy bounds the change per tick**: `(1 − c²/4)·⟨d, d⟩ ≤ E`, `d = u1 − u0`. -/
theorem energy_ge {k : Z3 → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) {c2 : ℝ} (hc : 0 ≤ c2)
    {u1 u0 : Z3 → ℝ} (h1 : FS u1) (h0 : FS u0) :
    (1 - c2 / 4) * wip k (u1 - u0) (u1 - u0) ≤ energy k c2 u1 u0 := by
  unfold energy
  have h := Lf_ge hk0 hk1 h1 h0
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-! ## The wave from finitely supported data -/

section Sequence

variable {k : Z3 → ℝ} {c2 : ℝ} {u : ℕ → Z3 → ℝ}

/-- Finite support is kept. -/
theorem fs_all (h0 : FS (u 0)) (h1 : FS (u 1))
    (hstep : ∀ t, u (t + 2) = waveStep c2 k (u (t + 1)) (u t)) : ∀ t, FS (u t) := by
  have key : ∀ t, FS (u t) ∧ FS (u (t + 1)) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih => exact ⟨ih.2, by rw [hstep t]; exact ih.2.waveStep ih.1 c2 k⟩
  exact fun t => (key t).1

/-- **The energy is conserved**, for every `c²` and every matter with `k < 1`. -/
theorem energy_conserved (hk1 : ∀ x, k x < 1) (h0 : FS (u 0)) (h1 : FS (u 1))
    (hstep : ∀ t, u (t + 2) = waveStep c2 k (u (t + 1)) (u t)) (t : ℕ) :
    energy k c2 (u (t + 1)) (u t) = energy k c2 (u 1) (u 0) := by
  have hfs := fs_all h0 h1 hstep
  induction t with
  | zero => rfl
  | succ t ih => rw [← ih, hstep t]; exact energy_step hk1 c2 (hfs (t + 1)) (hfs t)

/-- **The change per tick stays bounded for ever**, with any matter `0 ≤ k < 1`, for
`0 ≤ c² ≤ 4`. -/
theorem step_bounded (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (hc : 0 ≤ c2)
    (h0 : FS (u 0)) (h1 : FS (u 1))
    (hstep : ∀ t, u (t + 2) = waveStep c2 k (u (t + 1)) (u t)) (t : ℕ) :
    (1 - c2 / 4) * ∑' x, (u (t + 1) x - u t x) ^ 2 / (1 - k x) ≤ energy k c2 (u 1) (u 0) := by
  have hfs := fs_all h0 h1 hstep
  rw [← energy_conserved hk1 h0 h1 hstep t]
  have h := energy_ge hk0 hk1 hc (hfs (t + 1)) (hfs t)
  rw [wip_self] at h
  exact h

/-- For `0 ≤ c² ≤ 4` the energy is not negative. At `c² = 4` this is all `step_bounded` says. -/
theorem energy_nonneg (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (hc : 0 ≤ c2) (hc4 : c2 ≤ 4)
    {u1 u0 : Z3 → ℝ} (h1 : FS u1) (h0 : FS u0) : 0 ≤ energy k c2 u1 u0 := by
  have h := energy_ge hk0 hk1 hc h1 h0
  have h2 : 0 ≤ wip k (u1 - u0) (u1 - u0) := by
    have := sq_le_wip hk0 hk1 (h1.sub h0)
    have h3 : 0 ≤ ∑' x, (u1 - u0) x ^ 2 := tsum_nonneg fun x => sq_nonneg _
    linarith
  nlinarith

/-- **Pointwise**: for `0 ≤ c² < 4` the field changes by at most `√(E(0)/(1 − c²/4))` per tick,
at every cell and every time. -/
theorem step_pointwise (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (hc : 0 ≤ c2) (hc4 : c2 < 4)
    (h0 : FS (u 0)) (h1 : FS (u 1))
    (hstep : ∀ t, u (t + 2) = waveStep c2 k (u (t + 1)) (u t)) (t : ℕ) (x : Z3) :
    |u (t + 1) x - u t x| ≤ Real.sqrt (energy k c2 (u 1) (u 0) / (1 - c2 / 4)) := by
  have hfs := fs_all h0 h1 hstep
  have hb := step_bounded hk0 hk1 hc h0 h1 hstep t
  have hpos : 0 < 1 - c2 / 4 := by linarith
  apply Real.abs_le_sqrt
  rw [le_div_iff₀ hpos]
  have hd : FS (u (t + 1) - u t) := (hfs (t + 1)).sub (hfs t)
  have hterm : (u (t + 1) x - u t x) ^ 2 ≤ ∑' y, (u (t + 1) y - u t y) ^ 2 / (1 - k y) := by
    have hsum : Summable fun y => (u (t + 1) y - u t y) ^ 2 / (1 - k y) := by
      have := (hd.mul_left (fun y => (u (t + 1) - u t) y / (1 - k y))).summable
      refine this.congr fun y => ?_
      simp only [Pi.sub_apply]; ring
    have hnn : ∀ y, 0 ≤ (u (t + 1) y - u t y) ^ 2 / (1 - k y) := fun y =>
      div_nonneg (sq_nonneg _) (by have := hk1 y; linarith)
    have hle : (u (t + 1) x - u t x) ^ 2 ≤ (u (t + 1) x - u t x) ^ 2 / (1 - k x) := by
      have h : 0 < 1 - k x := by have := hk1 x; linarith
      rw [le_div_iff₀ h]
      nlinarith [sq_nonneg (u (t + 1) x - u t x), hk0 x]
    exact hle.trans (hsum.le_tsum x fun y _ => hnn y)
  calc (u (t + 1) x - u t x) ^ 2 * (1 - c2 / 4)
      ≤ (∑' y, (u (t + 1) y - u t y) ^ 2 / (1 - k y)) * (1 - c2 / 4) :=
        mul_le_mul_of_nonneg_right hterm hpos.le
    _ ≤ energy k c2 (u 1) (u 0) := by rw [mul_comm]; exact hb

/-- **At most linear growth**: `|u(t,x)| ≤ |u(0,x)| + t·√(E(0)/(1 − c²/4))`. -/
theorem field_linear (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (hc : 0 ≤ c2) (hc4 : c2 < 4)
    (h0 : FS (u 0)) (h1 : FS (u 1))
    (hstep : ∀ t, u (t + 2) = waveStep c2 k (u (t + 1)) (u t)) (t : ℕ) (x : Z3) :
    |u t x| ≤ |u 0 x| + t * Real.sqrt (energy k c2 (u 1) (u 0) / (1 - c2 / 4)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs := step_pointwise hk0 hk1 hc hc4 h0 h1 hstep t x
    have h : |u (t + 1) x| ≤ |u t x| + |u (t + 1) x - u t x| := by
      have := abs_add_le (u t x) (u (t + 1) x - u t x)
      rwa [add_sub_cancel] at this
    push_cast
    linarith

end Sequence

/-! ## Ticks around a fixed point -/

section Ticks

variable {k : Z3 → ℝ} {c2 : ℝ} {τ : ℕ → Z3 → ℝ} {τs : Z3 → ℝ}

/-- The deviation from a fixed point obeys the same wave. -/
lemma dev_step (hfix : waveStep c2 k τs τs = τs)
    (hstep : ∀ t, τ (t + 2) = waveStep c2 k (τ (t + 1)) (τ t)) (t : ℕ) :
    (fun s => τ s - τs) (t + 2) =
      waveStep c2 k ((fun s => τ s - τs) (t + 1)) ((fun s => τ s - τs) t) := by
  funext x
  have hx := congrFun hfix x
  have ht := congrFun (hstep t) x
  have e := avgL_add (τ (t + 1) - τs) τs x
  have e' : (fun y => (τ (t + 1) - τs) y + τs y) = τ (t + 1) := by funext y; simp
  rw [e'] at e
  simp only [waveStep, Pi.sub_apply] at hx ht ⊢
  rw [ht, e]
  linarith

/-- The energy of the deviation from a fixed point is conserved. -/
theorem ticks_energy_conserved (hk1 : ∀ x, k x < 1) (hfix : waveStep c2 k τs τs = τs)
    (h0 : FS (τ 0 - τs)) (h1 : FS (τ 1 - τs))
    (hstep : ∀ t, τ (t + 2) = waveStep c2 k (τ (t + 1)) (τ t)) (t : ℕ) :
    energy k c2 (τ (t + 1) - τs) (τ t - τs) = energy k c2 (τ 1 - τs) (τ 0 - τs) :=
  energy_conserved (u := fun s => τ s - τs) hk1 h0 h1 (dev_step hfix hstep) t

/-- Around a fixed point the change of the ticks per tick stays bounded for ever. -/
theorem ticks_step_bounded (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (hc : 0 ≤ c2)
    (hfix : waveStep c2 k τs τs = τs) (h0 : FS (τ 0 - τs)) (h1 : FS (τ 1 - τs))
    (hstep : ∀ t, τ (t + 2) = waveStep c2 k (τ (t + 1)) (τ t)) (t : ℕ) :
    (1 - c2 / 4) * ∑' x, (τ (t + 1) x - τ t x) ^ 2 / (1 - k x) ≤
      energy k c2 (τ 1 - τs) (τ 0 - τs) := by
  have h := step_bounded (u := fun s => τ s - τs) hk0 hk1 hc h0 h1 (dev_step hfix hstep) t
  simpa using h

/-- Around a fixed point the ticks change by at most `√(E(0)/(1 − c²/4))` per tick. -/
theorem ticks_step_pointwise (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (hc : 0 ≤ c2)
    (hc4 : c2 < 4) (hfix : waveStep c2 k τs τs = τs) (h0 : FS (τ 0 - τs)) (h1 : FS (τ 1 - τs))
    (hstep : ∀ t, τ (t + 2) = waveStep c2 k (τ (t + 1)) (τ t)) (t : ℕ) (x : Z3) :
    |τ (t + 1) x - τ t x| ≤
      Real.sqrt (energy k c2 (τ 1 - τs) (τ 0 - τs) / (1 - c2 / 4)) := by
  have h := step_pointwise (u := fun s => τ s - τs) hk0 hk1 hc hc4 h0 h1 (dev_step hfix hstep) t x
  simpa using h

/-- **Ticks leave a fixed point at most linearly**:
`|τ(t,x) − τ*(x)| ≤ |τ(0,x) − τ*(x)| + t·√(E(0)/(1 − c²/4))`. -/
theorem ticks_linear (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (hc : 0 ≤ c2)
    (hc4 : c2 < 4) (hfix : waveStep c2 k τs τs = τs) (h0 : FS (τ 0 - τs)) (h1 : FS (τ 1 - τs))
    (hstep : ∀ t, τ (t + 2) = waveStep c2 k (τ (t + 1)) (τ t)) (t : ℕ) (x : Z3) :
    |τ t x - τs x| ≤ |τ 0 x - τs x| +
      t * Real.sqrt (energy k c2 (τ 1 - τs) (τ 0 - τs) / (1 - c2 / 4)) :=
  field_linear (u := fun s => τ s - τs) hk0 hk1 hc hc4 h0 h1 (dev_step hfix hstep) t x

/-- The same around a steady state of the static theory. -/
theorem steady_ticks_linear {lam : ℝ} {η : Z3 → ℝ} (hs : TopDown.Statics.Green.LazyWalkCarry.LazySteady k lam τs η)
    (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1) (hc : 0 ≤ c2) (hc4 : c2 < 4)
    (h0 : FS (τ 0 - τs)) (h1 : FS (τ 1 - τs))
    (hstep : ∀ t, τ (t + 2) = waveStep c2 k (τ (t + 1)) (τ t)) (t : ℕ) (x : Z3) :
    |τ t x - τs x| ≤ |τ 0 x - τs x| +
      t * Real.sqrt (energy k c2 (τ 1 - τs) (τ 0 - τs) / (1 - c2 / 4)) :=
  ticks_linear hk0 hk1 hc hc4 (steady_fixed hs c2) h0 h1 hstep t x

end Ticks

end

end TopDown.Dynamics.Field.WaveEnergyBound
