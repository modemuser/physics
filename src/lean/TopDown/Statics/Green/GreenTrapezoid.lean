import TopDown.Statics.Green.GreenFunction

/-!
# Run 968 step 3 probe — one trapezoid cell for `φ_p(s) = s^p·e^{−c/s}` (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including hasDerivAt_φ, hasDerivAt_g, hasDerivAt_g1, iterated_eq, φ_nonneg, φ_le_cell.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Green.GreenTrapezoid

open Set MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

/-- `φ_p(s) = s^p·e^{−c/s}`. -/
def φ (p c s : ℝ) : ℝ := s ^ p * Real.exp (-c / s)

lemma hasDerivAt_φ (p c : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (φ p c) (p * φ (p - 1) c s + c * φ (p - 2) c s) s := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ p) (p * s ^ (p - 1)) s := Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun y : ℝ => -c / y) (c / s ^ 2) s := by
    have := (hasDerivAt_inv hs.ne').const_mul (-c)
    convert this using 1
    · funext y; ring
    · field_simp
  have h3 := h2.exp
  have h := h1.mul h3
  unfold φ
  convert h using 1
  have e : s ^ (p - 2) = s ^ p / s ^ 2 := by
    rw [Real.rpow_sub hs, Real.rpow_two]
  rw [e]; field_simp

/-- The second derivative of `g = φ_{−a}`. -/
def g2 (a c s : ℝ) : ℝ :=
  a * (a + 1) * φ (-a - 2) c s - 2 * (a + 1) * c * φ (-a - 3) c s + c ^ 2 * φ (-a - 4) c s

/-- The first derivative of `g = φ_{−a}`. -/
def g1 (a c s : ℝ) : ℝ := -a * φ (-a - 1) c s + c * φ (-a - 2) c s

lemma hasDerivAt_g (a c : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (φ (-a) c) (g1 a c s) s := by
  have h := hasDerivAt_φ (-a) c hs
  unfold g1; convert h using 2

lemma hasDerivAt_g1 (a c : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (g1 a c) (g2 a c s) s := by
  have h1 := (hasDerivAt_φ (-a - 1) c hs).const_mul (-a)
  have h2 := (hasDerivAt_φ (-a - 2) c hs).const_mul c
  have h := h1.add h2
  unfold g1 g2
  convert h using 1
  rw [show -a - 1 - 1 = -a - 2 by ring, show -a - 1 - 2 = -a - 3 by ring, show -a - 2 - 1 = -a - 3 by ring,
    show -a - 2 - 2 = -a - 4 by ring]
  ring

/-- On a cell `[n, n+1] ⊂ (0, ∞)`, Mathlib's `iteratedDerivWithin 2` is our `g2`. -/
lemma iterated_eq (a c : ℝ) {n : ℝ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc n (n + 1)) :
    iteratedDerivWithin 2 (φ (-a) c) (Icc n (n + 1)) x = g2 a c x := by
  have hu : UniqueDiffOn ℝ (Icc n (n + 1)) := uniqueDiffOn_Icc (by linarith)
  have hpos : ∀ y ∈ Icc n (n + 1), 0 < y := fun y hy => lt_of_lt_of_le hn hy.1
  have heq : EqOn (derivWithin (φ (-a) c) (Icc n (n + 1))) (g1 a c) (Icc n (n + 1)) := fun y hy =>
    (hasDerivAt_g a c (hpos y hy)).hasDerivWithinAt.derivWithin (hu y hy)
  simp only [iteratedDerivWithin_succ', iteratedDerivWithin_zero]
  rw [derivWithin_congr heq (heq hx)]
  exact (hasDerivAt_g1 a c (hpos x hx)).hasDerivWithinAt.derivWithin (hu x hx)

lemma φ_nonneg (p c : ℝ) {s : ℝ} (hs : 0 < s) : 0 ≤ φ p c s := by unfold φ; positivity

/-- On `[n, n+1]` with `n > 0`, `c ≥ 0`, `q ≥ 0`: `φ_{−q}(x) ≤ n^{−q}·e^{−c/(n+1)}`. -/
lemma φ_le_cell {q c n x : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (hn : 0 < n) (hx : x ∈ Icc n (n + 1)) :
    φ (-q) c x ≤ n ^ (-q) * Real.exp (-c / (n + 1)) := by
  have hx0 : 0 < x := lt_of_lt_of_le hn hx.1
  unfold φ
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_nonpos hn hx.1 (by linarith)
  · apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hc hx0 hx.2
  · positivity
  · positivity

/-- The cell bound on `|g''|`. -/
def ζ (a c n : ℝ) : ℝ :=
  (a * (a + 1) * n ^ (-a - 2) + 2 * (a + 1) * c * n ^ (-a - 3) + c ^ 2 * n ^ (-a - 4)) *
    Real.exp (-c / (n + 1))

lemma g2_le_cell {a c n x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hn : 0 < n) (hx : x ∈ Icc n (n + 1)) :
    |g2 a c x| ≤ ζ a c n := by
  have hx0 : 0 < x := lt_of_lt_of_le hn hx.1
  have e2 : -a - 2 = -(a + 2) := by ring
  have e3 : -a - 3 = -(a + 3) := by ring
  have e4 : -a - 4 = -(a + 4) := by ring
  have b2 := φ_le_cell (q := a + 2) (by linarith) hc hn hx
  have b3 := φ_le_cell (q := a + 3) (by linarith) hc hn hx
  have b4 := φ_le_cell (q := a + 4) (by linarith) hc hn hx
  have p2 := φ_nonneg (-(a + 2)) c hx0
  have p3 := φ_nonneg (-(a + 3)) c hx0
  have p4 := φ_nonneg (-(a + 4)) c hx0
  unfold g2 ζ
  rw [e2, e3, e4]
  have k1 : 0 ≤ a * (a + 1) := by positivity
  have k2 : 0 ≤ 2 * (a + 1) * c := by positivity
  have k3 : 0 ≤ c ^ 2 := by positivity
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_left b3 k2, mul_nonneg k1 p2, mul_nonneg k3 p4]
  · nlinarith [mul_le_mul_of_nonneg_left b2 k1, mul_le_mul_of_nonneg_left b4 k3, mul_nonneg k2 p3]

/-- **One trapezoid cell.** For `n > 0`, `a, c ≥ 0`:
`|(g(n) + g(n+1))/2 − ∫ₙ^{n+1} g| ≤ ζ(a, c, n)/12`. -/
theorem trap_cell {a c n : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hn : 0 < n) :
    |(φ (-a) c n + φ (-a) c (n + 1)) / 2 - ∫ x in n..(n + 1), φ (-a) c x| ≤ ζ a c n / 12 := by
  have hlt : n < n + 1 := by linarith
  have hI : [[n, n + 1]] = Icc n (n + 1) := uIcc_of_le hlt.le
  have hpos : ∀ y ∈ Icc n (n + 1), 0 < y := fun y hy => lt_of_lt_of_le hn hy.1
  have hu : UniqueDiffOn ℝ (Icc n (n + 1)) := uniqueDiffOn_Icc hlt
  have hdf : DifferentiableOn ℝ (φ (-a) c) [[n, n + 1]] := by
    rw [hI]; exact fun y hy => (hasDerivAt_g a c (hpos y hy)).differentiableAt.differentiableWithinAt
  have heq : EqOn (derivWithin (φ (-a) c) (Icc n (n + 1))) (g1 a c) (Icc n (n + 1)) := fun y hy =>
    (hasDerivAt_g a c (hpos y hy)).hasDerivWithinAt.derivWithin (hu y hy)
  have hddf : DifferentiableOn ℝ (derivWithin (φ (-a) c) [[n, n + 1]]) [[n, n + 1]] := by
    rw [hI]
    refine DifferentiableOn.congr (fun y hy => ?_) heq
    exact (hasDerivAt_g1 a c (hpos y hy)).differentiableAt.differentiableWithinAt
  have hζ0 : 0 ≤ ζ a c n := by
    unfold ζ
    have : 0 ≤ a * (a + 1) * n ^ (-a - 2) + 2 * (a + 1) * c * n ^ (-a - 3) + c ^ 2 * n ^ (-a - 4) := by
      positivity
    positivity
  have hbound : ∀ x, |iteratedDerivWithin 2 (φ (-a) c) [[n, n + 1]] x| ≤ ζ a c n := by
    intro x
    rw [hI]
    by_cases hx : x ∈ Icc n (n + 1)
    · rw [iterated_eq a c hn hx]; exact g2_le_cell ha hc hn hx
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]), abs_zero]
      exact hζ0
  have h := trapezoidal_error_le hdf hddf hbound (N := 1) one_pos
  unfold trapezoidal_error at h
  rw [trapezoidal_integral_one, show n + 1 - n = 1 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 1)] at h
  norm_num at h ⊢
  convert h using 2
  ring

end

end TopDown.Statics.Green.GreenTrapezoid
