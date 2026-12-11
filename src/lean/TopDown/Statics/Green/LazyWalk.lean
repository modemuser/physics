import TopDown.Statics.Green.GreenFunction

/-!
# The lazy cubic walk is the BCC walk halved (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-027
**Shows:**
- Formalises top-down statements including dbl_add, dbl_eq_zero, dbl_injective, q_two, q_lazy, q_odd_even.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.LazyWalk

open TopDown.Statics.Green.GreenFunction Finset Filter Topology

noncomputable section

/-! ### The lazy step -/

/-- One lazy axis: `+1, 0, −1` with chances `¼, ½, ¼`. -/
def w1 (t : ℤ) : ℝ := if t = 0 then 1 / 2 else if t = 1 ∨ t = -1 then 1 / 4 else 0

/-- The 27 lazy hops `{−1, 0, 1}³`. -/
def lsteps : Finset Z3 := Fintype.piFinset (fun _ : Fin 3 => ({-1, 0, 1} : Finset ℤ))

/-- Chance of the lazy hop `d`: the three axes are independent. -/
def wt (d : Z3) : ℝ := ∏ i, w1 (d i)

/-- **The lazy mean step.** -/
def avgL (f : Z3 → ℝ) (x : Z3) : ℝ := ∑ d ∈ lsteps, wt d * f (x + d)

/-- **The lazy kernel** `PL n x = Pⁿ_lazy(0, x)`, from the step alone. -/
def PL : ℕ → Z3 → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n + 1, x => avgL (PL n) x

/-- **The lazy Green's function** (expected visits to `x` from `0`). -/
def Gz (x : Z3) : ℝ := ∑' n, PL n x

/-- The doubling map `x ↦ 2x`. -/
def dbl (x : Z3) : Z3 := fun i => 2 * x i

lemma dbl_add (x y : Z3) : dbl (x + y) = dbl x + dbl y := by
  funext i; simp [dbl]; ring

lemma dbl_eq_zero {x : Z3} : dbl x = 0 ↔ x = 0 := by
  constructor
  · intro h; funext i; have := congrFun h i; simp [dbl] at this; simpa using this
  · rintro rfl; funext i; simp [dbl]

lemma dbl_injective : Function.Injective dbl := by
  intro x y h; funext i; have := congrFun h i; simp [dbl] at this; exact this

/-! ### The bridge on one axis -/

/-- Two fair `±1` steps: `q (m+2) k = (q m (k+2) + 2 q m k + q m (k−2)) / 4`. -/
lemma q_two (m : ℕ) (k : ℤ) : q (m + 2) k = (q m (k + 2) + 2 * q m k + q m (k - 2)) / 4 := by
  rw [q_succ (m + 1), q_succ m (k + 1), q_succ m (k - 1)]
  rw [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring, show k - 1 + 1 = k by ring,
    show k - 1 - 1 = k - 2 by ring]
  ring

/-- **One lazy axis step = two BCC axis steps, halved.** -/
lemma q_lazy (n : ℕ) (k : ℤ) :
    q (2 * (n + 1)) (2 * k) = ∑ s ∈ ({-1, 0, 1} : Finset ℤ), w1 s * q (2 * n) (2 * (k + s)) := by
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, q_two]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [w1]
  norm_num
  rw [show 2 * (k + -1) = 2 * k - 2 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
  ring

/-- Odd times never reach an even point. -/
lemma q_odd_even (n : ℕ) (k : ℤ) : q (2 * n + 1) (2 * k) = 0 := by
  unfold q
  refine sum_eq_zero (fun j _ => ?_)
  rw [ite_eq_right_iff]
  intro h; exfalso; push_cast at h; omega

/-! ### Theorem 1: the bridge -/

/-- **Kernel bridge.** `Pⁿ_lazy(0, x) = P²ⁿ_BCC(0, 2x)`. -/
theorem PL_eq (n : ℕ) (x : Z3) : PL n x = Pn (2 * n) (dbl x) := by
  induction n generalizing x with
  | zero =>
    rw [PL, mul_zero, Pn_zero]
    by_cases hx : x = 0
    · rw [ite_eq_left hx, ite_eq_left (dbl_eq_zero.mpr hx)]
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx (dbl_eq_zero.mp h))]
  | succ n ih =>
    rw [PL, avgL]
    simp only [ih]
    unfold Pn
    simp only [dbl, q_lazy]
    rw [prod_univ_sum]
    unfold lsteps
    refine sum_congr rfl (fun d _ => ?_)
    unfold wt
    rw [← prod_mul_distrib]
    simp [Pi.add_apply]

/-- The lazy kernel is a probability law at each time and nonnegative. -/
lemma PL_nonneg (n : ℕ) (x : Z3) : 0 ≤ PL n x := by rw [PL_eq]; exact Pn_nonneg _ _

lemma Pn_odd_dbl (n : ℕ) (x : Z3) : Pn (2 * n + 1) (dbl x) = 0 :=
  prod_eq_zero (mem_univ 0) (by simp only [dbl]; exact q_odd_even n (x 0))

lemma PL_summable (x : Z3) : Summable (fun n => PL n x) := by
  simp only [PL_eq]
  exact (Pn_summable (dbl x)).comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))

/-- **Theorem 1 (the bridge).** `G_lazy(x) = G_BCC(2x)` for every `x ∈ ℤ³`. -/
theorem Gz_eq_G (x : Z3) : Gz x = G (dbl x) := by
  show ∑' n, PL n x = ∑' n, Pn n (dbl x)
  have he : Summable (fun n => Pn (2 * n) (dbl x)) :=
    (Pn_summable (dbl x)).comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun n => Pn (2 * n + 1) (dbl x)) :=
    (Pn_summable (dbl x)).comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hs := tsum_even_add_odd (f := fun m => Pn m (dbl x)) he ho
  simp only [Pn_odd_dbl, tsum_zero, add_zero] at hs
  rw [← hs]
  exact tsum_congr (fun n => PL_eq n x)


/-! ### The bridge on operators: two BCC steps from an even site are one lazy step -/

/-- Indicator that `a + b = 2t` on one axis. -/
def ind1 (a b t : ℤ) : ℝ := if a + b = 2 * t then 1 else 0

lemma steps_mem {e : Z3} (he : e ∈ steps) (i : Fin 3) : e i = 1 ∨ e i = -1 := by
  have := Fintype.mem_piFinset.mp he i
  simpa using this

lemma lsteps_mem_iff {d : Z3} : d ∈ lsteps ↔ ∀ i, d i = -1 ∨ d i = 0 ∨ d i = 1 := by
  simp [lsteps, Fintype.mem_piFinset]

lemma ind1_count {t : ℤ} (ht : t = -1 ∨ t = 0 ∨ t = 1) :
    ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ), ind1 a b t = 4 * w1 t := by
  rw [sum_pair (by norm_num : (1 : ℤ) ≠ -1), sum_pair (by norm_num : (1 : ℤ) ≠ -1),
    sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  rcases ht with rfl | rfl | rfl <;> norm_num [ind1, w1]

/-- Two BCC hops `e + e'` are twice exactly one lazy hop. -/
lemma split_pair {e e' : Z3} (he : e ∈ steps) (he' : e' ∈ steps) (F : Z3 → ℝ) (y : Z3) :
    F (y + (e + e')) = ∑ d ∈ lsteps, (∏ i, ind1 (e i) (e' i) (d i)) * F (y + dbl d) := by
  set d0 : Z3 := fun i => (e i + e' i) / 2 with hd0def
  have hd0 : ∀ i, 2 * d0 i = e i + e' i := by
    intro i; simp only [hd0def]
    rcases steps_mem he i with h | h <;> rcases steps_mem he' i with h' | h' <;> rw [h, h'] <;> norm_num
  have hd0m : d0 ∈ lsteps := by
    rw [lsteps_mem_iff]; intro i; simp only [hd0def]
    rcases steps_mem he i with h | h <;> rcases steps_mem he' i with h' | h' <;> rw [h, h'] <;> norm_num
  rw [sum_eq_single d0]
  · have h1 : ∏ i, ind1 (e i) (e' i) (d0 i) = 1 :=
      prod_eq_one (fun i _ => by unfold ind1; rw [ite_eq_left_iff.mpr (fun h => absurd (hd0 i).symm h)])
    have h2 : dbl d0 = e + e' := funext fun i => by simp only [dbl, Pi.add_apply]; exact hd0 i
    rw [h1, one_mul, h2]
  · intro d _ hne
    obtain ⟨i, hi⟩ : ∃ i, e i + e' i ≠ 2 * d i := by
      by_contra h; push Not at h; apply hne; funext i; have := hd0 i; have := h i; omega
    rw [prod_eq_zero (mem_univ i) (by simp [ind1, hi]), zero_mul]
  · intro h; exact absurd hd0m h

lemma count_pairs (d : Z3) :
    ∑ e ∈ steps, ∑ e' ∈ steps, ∏ i, ind1 (e i) (e' i) (d i) =
      ∏ i, ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ), ind1 a b (d i) := by
  rw [prod_univ_sum]
  unfold steps
  refine sum_congr rfl (fun e _ => ?_)
  rw [prod_univ_sum]

/-- **Operator bridge.** Two BCC mean steps are one lazy mean step with doubled hops:
`avg (avg F) y = ∑_d wt d · F (y + 2d)`. -/
theorem avg_avg (F : Z3 → ℝ) (y : Z3) : avg (avg F) y = ∑ d ∈ lsteps, wt d * F (y + dbl d) := by
  have h1 : avg (avg F) y = (∑ e ∈ steps, ∑ e' ∈ steps, F (y + (e + e'))) / 64 := by
    unfold avg
    rw [← sum_div]
    simp only [add_assoc]
    ring
  rw [h1]
  have h2 : ∑ e ∈ steps, ∑ e' ∈ steps, F (y + (e + e')) =
      ∑ d ∈ lsteps, (∑ e ∈ steps, ∑ e' ∈ steps, ∏ i, ind1 (e i) (e' i) (d i)) * F (y + dbl d) := by
    calc ∑ e ∈ steps, ∑ e' ∈ steps, F (y + (e + e'))
        = ∑ e ∈ steps, ∑ e' ∈ steps, ∑ d ∈ lsteps,
            (∏ i, ind1 (e i) (e' i) (d i)) * F (y + dbl d) :=
          sum_congr rfl (fun e he => sum_congr rfl (fun e' he' => split_pair he he' F y))
      _ = ∑ e ∈ steps, ∑ d ∈ lsteps, ∑ e' ∈ steps,
            (∏ i, ind1 (e i) (e' i) (d i)) * F (y + dbl d) :=
          sum_congr rfl (fun e _ => sum_comm)
      _ = ∑ d ∈ lsteps, ∑ e ∈ steps, ∑ e' ∈ steps,
            (∏ i, ind1 (e i) (e' i) (d i)) * F (y + dbl d) := sum_comm
      _ = _ := sum_congr rfl (fun d _ => by rw [sum_mul]; exact sum_congr rfl (fun e _ => by rw [sum_mul]))
  rw [h2, sum_div]
  refine sum_congr rfl (fun d hd => ?_)
  rw [count_pairs]
  have h3 : ∏ i, ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ), ind1 a b (d i) = 64 * wt d := by
    rw [prod_congr rfl (fun i _ => ind1_count (lsteps_mem_iff.mp hd i)), prod_mul_distrib]
    simp [wt]; norm_num
  rw [h3]; ring

/-- `x ↦ 2x` sends the lazy step to two BCC steps: `avgL (F ∘ dbl) x = avg (avg F) (2x)`. -/
theorem avgL_comp_dbl (F : Z3 → ℝ) (x : Z3) : avgL (fun z => F (dbl z)) x = avg (avg F) (dbl x) := by
  rw [avg_avg]; unfold avgL
  exact sum_congr rfl (fun d _ => by simp only [dbl_add])

/-! ### Theorem 4: one copy — irreducible and aperiodic -/

/-- **The lazy walk reaches every point at every time `n ≥ max |xᵢ|`.** -/
theorem PL_pos {x : Z3} {n : ℕ} (hn : ∀ i, |x i| ≤ n) : 0 < PL n x := by
  rw [PL_eq]
  unfold Pn
  refine prod_pos (fun i _ => q_pos ?_ ?_)
  · simp only [dbl]; rw [abs_mul]; push_cast; have := hn i; norm_num; linarith
  · simp only [dbl]; push_cast; omega

/-- **Irreducible (one copy).** Every point of `ℤ³` is reached from `0` (so from anywhere, by translation). -/
theorem lazy_irreducible (x : Z3) : ∃ n, 0 < PL n x :=
  ⟨(|x 0| + |x 1| + |x 2|).toNat, PL_pos (fun i => by
    have h0 := abs_nonneg (x 0); have h1 := abs_nonneg (x 1); have h2 := abs_nonneg (x 2)
    rw [Int.toNat_of_nonneg (by positivity)]
    fin_cases i <;> simp <;> omega)⟩

/-- **Aperiodic (no even/odd tick split).** Every point is reached at *every* late enough time; in
particular the walker can stay put: `PL 1 0 > 0`. -/
theorem lazy_aperiodic (x : Z3) : ∃ N, ∀ n ≥ N, 0 < PL n x := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, |x i| ≤ N :=
    ⟨(|x 0| + |x 1| + |x 2|).toNat, fun i => by
      have h0 := abs_nonneg (x 0); have h1 := abs_nonneg (x 1); have h2 := abs_nonneg (x 2)
      rw [Int.toNat_of_nonneg (by positivity)]
      fin_cases i <;> simp <;> omega⟩
  exact ⟨N, fun n hn => PL_pos (fun i => (hN i).trans (by exact_mod_cast hn))⟩

lemma PL_stay : 0 < PL 1 0 := PL_pos (fun i => by simp)

/-- **The BCC walk, by contrast, has the even/odd tick split**: it is never back at `0` after an odd
number of ticks. -/
theorem bcc_odd_return (n : ℕ) : Pn (2 * n + 1) 0 = 0 := by
  have := Pn_odd_dbl n 0
  rwa [show dbl 0 = 0 from funext fun i => by simp [dbl]] at this

/-- `Gz > 0` everywhere (one copy), while `G > 0` was proved only on the BCC copy of the origin. -/
theorem Gz_pos (x : Z3) : 0 < Gz x := by
  rw [Gz_eq_G]; exact G_pos ⟨by simp [dbl], by simp [dbl]⟩

end

end TopDown.Statics.Green.LazyWalk
