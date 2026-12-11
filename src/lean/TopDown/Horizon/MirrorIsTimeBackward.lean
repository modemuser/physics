import TopDown.Horizon.MirrorFourLinks
import TopDown.Horizon.WrittenOnWires

/-!
# The mirrored rule is the plain rule run backward with every link reversed (WAL-169), and the (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-167, WAL-169
**Shows:**
- The net has links `L`, places `P`, `src`, `dst`, and `rev` (the link back along a link). `R` is the reversal of links: the amount on the link from `x` to `y` is put onto the link from `y` to `x`, `(R ψ) l = ψ (rev l)`.
- `step_R_step_neg`: `step θ ∘ R ∘ step (−θ) = R`, and `step_neg_R_step`: `step (−θ) ∘ R ∘ step θ = R`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.MirrorIsTimeBackward

set_option linter.unusedSectionVars false

open Complex Matrix TopDown.Body.SymmetricMix TopDown.Horizon.MirrorFourLinks

/-! ## Any net: the mirrored step is the inverse with the links reversed -/

section Net

variable {P L : Type*} [Fintype L] [DecidableEq P] (src dst : L → P) (rev : L → L)

/-- `R`: reverse the links. The amount on the link from `x` to `y` goes onto the link from `y`
to `x`. -/
def R (ψ : L → ℂ) : L → ℂ := fun l => ψ (rev l)

/-- The number of links that reach `x`. -/
noncomputable def nIn (x : P) : ℕ := (Finset.univ.filter (fun m => dst m = x)).card

theorem R_R (hinv : ∀ l, rev (rev l) = l) (ψ : L → ℂ) : R rev (R rev ψ) = ψ := by
  funext l; simp [R, hinv]

theorem R_cj (ψ : L → ℂ) : R rev (cj ψ) = cj (R rev ψ) := rfl

/-- What arrives at `x` from the reversed result of a tick at `−θ`. -/
theorem arrive_R_step (hsr : ∀ l, src (rev l) = dst l) (hinv : ∀ l, rev (rev l) = l)
    (q θ : P → ℝ) (ψ : L → ℂ) (x : P) :
    arrive dst (R rev (step src dst rev q (fun y => -θ y) ψ)) x =
      ((nIn dst x : ℂ) * ((2 * Real.cos (θ x) / q x : ℝ) : ℂ) - exp (((-θ x : ℝ) : ℂ) * I)) *
        arrive dst ψ x := by
  have e : arrive dst (R rev (step src dst rev q (fun y => -θ y) ψ)) x =
      ∑ m ∈ Finset.univ.filter (fun m => dst m = x),
        step src dst rev q (fun y => -θ y) ψ (rev m) := rfl
  rw [e]
  have : ∀ m ∈ Finset.univ.filter (fun m => dst m = x),
      step src dst rev q (fun y => -θ y) ψ (rev m) =
      ((2 * Real.cos (θ x) / q x : ℝ) : ℂ) * (∑ k ∈ Finset.univ.filter (fun k => dst k = x), ψ k) -
        exp (((-θ x : ℝ) : ℂ) * I) * ψ m := by
    intro m hm
    have h := (Finset.mem_filter.mp hm).2
    simp only [step]
    rw [hsr, h, hinv, Real.cos_neg]
    rfl
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum]
  unfold nIn arrive
  rw [nsmul_eq_mul]
  ring

/-- **`step θ ∘ R ∘ step (−θ) = R`.** Needs `q x` to be the number of links reaching `x`
(`q` any real where no link reaches `x`: then nothing arrives there). -/
theorem step_R_step_neg (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (ψ : L → ℂ) :
    step src dst rev q θ (R rev (step src dst rev q (fun y => -θ y) ψ)) = R rev ψ := by
  funext l
  have hA := arrive_R_step src dst rev hsr hinv q θ ψ (src l)
  have hB : step src dst rev q (fun y => -θ y) ψ l =
      ((2 * Real.cos (θ (src l)) / q (src l) : ℝ) : ℂ) * arrive dst ψ (src l) -
        exp (((-θ (src l) : ℝ) : ℂ) * I) * ψ (rev l) := by
    simp only [step, Real.cos_neg]
  have hRrev : R rev (step src dst rev q (fun y => -θ y) ψ) (rev l) =
      step src dst rev q (fun y => -θ y) ψ l := by simp [R, hinv]
  have hout : step src dst rev q θ (R rev (step src dst rev q (fun y => -θ y) ψ)) l =
      ((2 * Real.cos (θ (src l)) / q (src l) : ℝ) : ℂ) *
          arrive dst (R rev (step src dst rev q (fun y => -θ y) ψ)) (src l) -
        exp ((θ (src l) : ℂ) * I) * R rev (step src dst rev q (fun y => -θ y) ψ) (rev l) := rfl
  rw [hout, hA, hRrev, hB]
  set x := src l
  have hex : exp ((θ x : ℂ) * I) * exp (((-θ x : ℝ) : ℂ) * I) = 1 := by
    rw [← exp_add]; push_cast; ring_nf; simp
  by_cases hn : nIn dst x = 0
  · have h0 : arrive dst ψ x = 0 := by
      unfold arrive
      have : Finset.univ.filter (fun m => dst m = x) = ∅ := by
        apply Finset.card_eq_zero.mp; exact hn
      rw [this]; simp
    rw [h0]
    have : exp ((θ x : ℂ) * I) * (exp (((-θ x : ℝ) : ℂ) * I) * ψ (rev l)) = ψ (rev l) := by
      rw [← mul_assoc, hex, one_mul]
    simp only [mul_zero, zero_sub]
    rw [show (R rev ψ) l = ψ (rev l) from rfl]
    linear_combination this
  · have hq' : (q x : ℂ) = (nIn dst x : ℂ) := by rw [hq x]; push_cast; rfl
    have hq0 : (q x : ℂ) ≠ 0 := by rw [hq']; exact_mod_cast hn
    have hcos : (2 * Real.cos (θ x) : ℂ) = exp ((θ x : ℂ) * I) + exp (((-θ x : ℝ) : ℂ) * I) := by
      have e1 := exp_I_re_im (θ x)
      have e2 := exp_I_re_im (-θ x)
      rw [Real.cos_neg, Real.sin_neg] at e2
      rw [e1, e2]; push_cast; ring
    set u := exp ((θ x : ℂ) * I)
    set w := exp (((-θ x : ℝ) : ℂ) * I)
    rw [show (R rev ψ) l = ψ (rev l) from rfl]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hq']
    have hn' : (nIn dst x : ℂ) ≠ 0 := by rw [← hq']; exact hq0
    have key : (2 * ((Real.cos (θ x) : ℂ)) / (nIn dst x : ℂ)) * (nIn dst x : ℂ) = u + w := by
      rw [← hcos]; field_simp
    have hw : u * w = 1 := hex
    linear_combination (arrive dst ψ x * (2 * (Real.cos (θ x) : ℂ) / (nIn dst x : ℂ))) * key +
      (ψ (rev l)) * hw

/-- **`step (−θ) ∘ R ∘ step θ = R`** (the same with `θ` and `−θ` swapped). -/
theorem step_neg_R_step (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (ψ : L → ℂ) :
    step src dst rev q (fun y => -θ y) (R rev (step src dst rev q θ ψ)) = R rev ψ := by
  have h := step_R_step_neg src dst rev hsr hinv q (fun y => -θ y) hq ψ
  simpa only [neg_neg] using h

/-- **`R ∘ step (−θ) ∘ R` is a right inverse of `step θ`.** -/
theorem time_back_right (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (φ : L → ℂ) :
    step src dst rev q θ (R rev (step src dst rev q (fun y => -θ y) (R rev φ))) = φ := by
  rw [step_R_step_neg src dst rev hsr hinv q θ hq, R_R rev hinv]

/-- **`R ∘ step (−θ) ∘ R` is a left inverse of `step θ`.** -/
theorem time_back_left (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (ψ : L → ℂ) :
    R rev (step src dst rev q (fun y => -θ y) (R rev (step src dst rev q θ ψ))) = ψ := by
  rw [step_neg_R_step src dst rev hsr hinv q θ hq, R_R rev hinv]

/-- **The plain step is a bijection on the amounts.** -/
theorem step_bijective (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) :
    Function.Bijective (step src dst rev q θ) := by
  constructor
  · intro a b h
    have := congrArg (fun ψ => R rev (step src dst rev q (fun y => -θ y) (R rev ψ))) h
    simpa only [time_back_left src dst rev hsr hinv q θ hq] using this
  · intro φ
    exact ⟨_, time_back_right src dst rev hsr hinv q θ hq φ⟩

/-- **The mirrored step is the plain step run backward with every link reversed**, for any real
field of turns: for any inverse `g` of the plain step (left and right), `step (−θ) = R ∘ g ∘ R`. -/
theorem step_neg_eq_R_inv_R (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x)
    (g : (L → ℂ) → (L → ℂ)) (hg : ∀ ψ, g (step src dst rev q θ ψ) = ψ) (ψ : L → ℂ) :
    step src dst rev q (fun y => -θ y) ψ = R rev (g (R rev ψ)) := by
  have h := step_R_step_neg src dst rev hsr hinv q θ hq ψ
  rw [← h, hg, R_R rev hinv]

/-- `C`: reverse every link and conjugate every amount. -/
noncomputable def C (ψ : L → ℂ) : L → ℂ := cj (R rev ψ)

/-- **A time reversal of the plain rule**: `C ∘ step θ ∘ C` is a two-sided inverse of `step θ`
(so it is `(step θ)⁻¹`). -/
theorem time_reversal (hsr : ∀ l, src (rev l) = dst l)
    (hinv : ∀ l, rev (rev l) = l) (q θ : P → ℝ) (hq : ∀ x, q x = nIn dst x) (φ : L → ℂ) :
    step src dst rev q θ (C rev (step src dst rev q θ (C rev φ))) = φ ∧
      C rev (step src dst rev q θ (C rev (step src dst rev q θ φ))) = φ := by
  constructor
  · have h := time_back_right src dst rev hsr hinv q θ hq φ
    rw [step_neg_conj] at h
    exact h
  · have h := time_back_left src dst rev hsr hinv q θ hq φ
    rw [step_neg_conj] at h
    exact h

end Net

/-! ## One place: a phase and a table, exactly at the quarter and half turns -/

section Place

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem mixM_mul (x y x' y' : ℂ) :
    (mixM x y : Matrix κ κ ℂ) * mixM x' y' =
      mixM (x * x') (x * y' + y * x' + (Fintype.card κ : ℂ) * (y * y')) := by
  ext i j
  simp only [mixM, Matrix.mul_apply, Matrix.of_apply, add_mul, mul_add, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_const, mul_comm]
  split_ifs <;> ring

theorem smul_mixM (c x y : ℂ) : c • (mixM x y : Matrix κ κ ℂ) = mixM (c * x) (c * y) := by
  ext i j; simp [mixM]; split_ifs <;> ring

theorem one_eq_mixM : (1 : Matrix κ κ ℂ) = mixM 1 0 := by
  ext i j; simp [mixM, Matrix.one_apply]

theorem mixM_eq_zero (h2 : 2 ≤ Fintype.card κ) (x y : ℂ) (h : (mixM x y : Matrix κ κ ℂ) = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp h2
  have h1 := congrFun (congrFun h i) j
  have h2 := congrFun (congrFun h i) i
  simp [mixM, hij] at h1 h2
  refine ⟨?_, h1⟩
  rw [h1] at h2; simpa using h2

/-- The two numbers: `u = e^{iθ}` and `w = e^{−iθ}`. -/
theorem uw_facts (θ : ℝ) :
    exp ((θ : ℂ) * I) * exp (((-θ : ℝ) : ℂ) * I) = 1 ∧
      exp ((θ : ℂ) * I) + exp (((-θ : ℝ) : ℂ) * I) = ((2 * Real.cos θ : ℝ) : ℂ) := by
  have e1 := exp_I_re_im θ
  have e2 := exp_I_re_im (-θ)
  rw [Real.cos_neg, Real.sin_neg] at e2
  constructor
  · rw [← exp_add]; push_cast; ring_nf; simp
  · rw [e1, e2]; push_cast; ring

/-- **The rule at a place satisfies `(T − e^{−iθ})(T + e^{iθ}) = 0`.** -/
theorem poly_T (θ : ℝ) :
    (mixM (-exp ((θ : ℂ) * I) - exp (((-θ : ℝ) : ℂ) * I)) (((2 * Real.cos θ / (Fintype.card κ : ℝ) : ℝ)) : ℂ)
        : Matrix κ κ ℂ) *
      mixM 0 (((2 * Real.cos θ / (Fintype.card κ : ℝ) : ℝ)) : ℂ) = 0 := by
  by_cases h0 : Fintype.card κ = 0
  · have hE : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    ext i; exact hE.elim i
  obtain ⟨huw, hsum⟩ := uw_facts θ
  rw [mixM_mul]
  set u := exp ((θ : ℂ) * I)
  set w := exp (((-θ : ℝ) : ℂ) * I)
  set a : ℂ := (((2 * Real.cos θ / (Fintype.card κ : ℝ) : ℝ)) : ℂ) with ha
  have hc : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast h0
  have han : a * (Fintype.card κ : ℂ) = u + w := by
    rw [hsum, ha]
    push_cast
    field_simp
  have : mixM ((-u - w) * 0) ((-u - w) * a + a * 0 + (Fintype.card κ : ℂ) * (a * a)) =
      (mixM 0 0 : Matrix κ κ ℂ) := by
    congr 1
    · ring
    · linear_combination (a) * han
  rw [this]
  ext i j; simp [mixM]

theorem an_eq (hn : Fintype.card κ ≠ 0) (θ : ℝ) :
    (((2 * Real.cos θ / (Fintype.card κ : ℝ) : ℝ)) : ℂ) * (Fintype.card κ : ℂ) =
      exp ((θ : ℂ) * I) + exp (((-θ : ℝ) : ℂ) * I) := by
  rw [(uw_facts θ).2]
  have hc : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp

theorem T_eq_mixM (q θ : ℝ) :
    (T q θ : Matrix κ κ ℂ) = mixM (-exp ((θ : ℂ) * I)) ((2 * Real.cos θ / q : ℝ) : ℂ) := rfl

theorem T_neg_eq_mixM (q θ : ℝ) :
    (T q (-θ) : Matrix κ κ ℂ) = mixM (-exp (((-θ : ℝ) : ℂ) * I)) ((2 * Real.cos θ / q : ℝ) : ℂ) := by
  simp only [T, Real.cos_neg]

theorem mixM_sub_smul_one (x y w : ℂ) :
    (mixM x y : Matrix κ κ ℂ) - w • (1 : Matrix κ κ ℂ) = mixM (x - w) y := by
  ext i j; simp [mixM, Matrix.one_apply]; split_ifs <;> ring

theorem mixM_add_smul_one (x y u : ℂ) :
    (mixM x y : Matrix κ κ ℂ) + u • (1 : Matrix κ κ ℂ) = mixM (x + u) y := by
  ext i j; simp [mixM, Matrix.one_apply]; split_ifs <;> ring

theorem conj_mul_conj (M M' : Matrix κ κ ℂ) (h : M' * M = 1) (A B : Matrix κ κ ℂ) :
    (M * A * M') * (M * B * M') = M * (A * B) * M' := by
  calc (M * A * M') * (M * B * M') = M * A * (M' * M) * B * M' := by simp only [Matrix.mul_assoc]
    _ = M * (A * B) * M' := by rw [h]; simp [Matrix.mul_assoc]

theorem exp_four (θ : ℝ) :
    exp (4 * (θ : ℂ) * I) = exp ((θ : ℂ) * I) ^ 4 := by
  rw [show 4 * (θ : ℂ) * I = ((4 : ℕ) : ℂ) * ((θ : ℂ) * I) by push_cast; ring, exp_nat_mul]

/-- **The way in**: a common number `c` and a table `M` with `M·T(θ)·M⁻¹ = c·T(−θ)`, for `q ≥ 3`
links, force `e^{4iθ} = 1`. -/
theorem phase_necessary (hκ : 3 ≤ Fintype.card κ) (θ : ℝ) (c : ℂ) (M M' : Matrix κ κ ℂ)
    (h : M' * M = 1) (hS : M * T (Fintype.card κ : ℝ) θ * M' = c • T (Fintype.card κ : ℝ) (-θ)) :
    exp (4 * (θ : ℂ) * I) = 1 := by
  have h0 : Fintype.card κ ≠ 0 := by omega
  have hMM' : M * M' = 1 := mul_eq_one_comm.mp h
  obtain ⟨huw, hsum⟩ := uw_facts θ
  have han := an_eq (κ := κ) h0 θ
  rw [exp_four]
  set u := exp ((θ : ℂ) * I) with hu
  set w := exp (((-θ : ℝ) : ℂ) * I) with hw
  set a : ℂ := (((2 * Real.cos θ / (Fintype.card κ : ℝ) : ℝ)) : ℂ) with ha
  set n : ℂ := (Fintype.card κ : ℂ) with hn
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huw
  have hw0 : w ≠ 0 := right_ne_zero_of_mul_eq_one huw
  -- the closing steps
  have fin_sum : u + w = 0 → u ^ 4 = 1 := by
    intro h1
    have h2 : u * u = -1 := by linear_combination u * h1 - huw
    linear_combination (u * u - 1) * h2
  have fin_eq : w = u → u ^ 4 = 1 := by
    intro h1
    have h2 : u * u = 1 := by rw [h1] at huw; exact huw
    linear_combination (u * u + 1) * h2
  -- the polynomial identity
  have hT1 : (T (Fintype.card κ : ℝ) θ : Matrix κ κ ℂ) - w • 1 = mixM (-u - w) a := by
    rw [T_eq_mixM, mixM_sub_smul_one]
  have hT2 : (T (Fintype.card κ : ℝ) θ : Matrix κ κ ℂ) + u • 1 = mixM 0 a := by
    rw [T_eq_mixM, mixM_add_smul_one]; congr 1; ring
  have hP : (mixM (-u - w) a : Matrix κ κ ℂ) * mixM 0 a = 0 := poly_T θ
  have hSa : M * T (Fintype.card κ : ℝ) θ * M' = mixM (-(c * w)) (c * a) := by
    rw [hS, T_neg_eq_mixM, smul_mixM]; congr 1; ring
  have e1 : M * T (Fintype.card κ : ℝ) θ * M' - w • 1 = M * (mixM (-u - w) a) * M' := by
    rw [← hT1]
    simp [Matrix.mul_sub, Matrix.sub_mul, hMM']
  have e2 : M * T (Fintype.card κ : ℝ) θ * M' + u • 1 = M * (mixM 0 a) * M' := by
    rw [← hT2]
    simp [Matrix.mul_add, Matrix.add_mul, hMM']
  have hprod : (mixM (-(c * w) - w) (c * a) : Matrix κ κ ℂ) * mixM (-(c * w) + u) (c * a) = 0 := by
    have f1 : M * T (Fintype.card κ : ℝ) θ * M' - w • 1 = mixM (-(c * w) - w) (c * a) := by
      rw [hSa, mixM_sub_smul_one]
    have f2 : M * T (Fintype.card κ : ℝ) θ * M' + u • 1 = mixM (-(c * w) + u) (c * a) := by
      rw [hSa, mixM_add_smul_one]
    rw [← f1, ← f2, e1, e2, conj_mul_conj M M' h, hP]
    simp
  rw [mixM_mul] at hprod
  obtain ⟨hX, hY⟩ := mixM_eq_zero (by omega) _ _ hprod
  have hX' : w * (c + 1) * (c * w - u) = 0 := by linear_combination hX
  rcases mul_eq_zero.mp hX' with hX1 | hX2
  · rcases mul_eq_zero.mp hX1 with h1 | h1
    · exact absurd h1 hw0
    · -- c = -1
      have hc : c = -1 := by linear_combination h1
      rw [hc, neg_one_smul] at hS
      have := minus_similarity_needs_two (κ := κ) (Fintype.card κ : ℝ) θ rfl
        (by exact_mod_cast h0) M M' h hS
      rcases this with h3 | h3
      · have : (Fintype.card κ : ℝ) ≥ 3 := by exact_mod_cast hκ
        linarith
      · apply fin_sum
        rw [hsum, h3]; simp
  · have hcw : c * w = u := by linear_combination hX2
    rw [hcw] at hY
    have hY' : c * a * (c - 1) * (u + w) = 0 := by
      linear_combination hY - (c ^ 2 * a) * han
    have hc : c = u * u := by linear_combination (-c) * huw + u * hcw
    rcases mul_eq_zero.mp hY' with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exfalso; rw [h3] at hcw; apply hu0; rw [← hcw]; ring
        · apply fin_sum; rw [← han, h3]; ring
      · have hc1 : c = 1 := by linear_combination h2
        apply fin_eq; rw [hc1, one_mul] at hcw; exact hcw
    · exact fin_sum h1

end Place

/-! ## The way out, and the iff -/

section Out

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem T_neg_of_sin (q θ : ℝ) (hs : Real.sin θ = 0) :
    (T q (-θ) : Matrix κ κ ℂ) = T q θ := by
  have e1 := exp_I_re_im θ
  have e2 := exp_I_re_im (-θ)
  rw [Real.cos_neg, Real.sin_neg, hs] at e2
  rw [hs] at e1
  simp only [T, Real.cos_neg, e1, e2]
  simp

theorem T_of_cos (q θ : ℝ) (hc : Real.cos θ = 0) :
    (T q θ : Matrix κ κ ℂ) = (-1 : ℂ) • T q (-θ) := by
  have e1 := exp_I_re_im θ
  have e2 := exp_I_re_im (-θ)
  rw [Real.cos_neg, Real.sin_neg, hc] at e2
  rw [hc] at e1
  ext i j
  simp only [T, mixM, Real.cos_neg, hc, e1, e2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **At a half turn** (`sin θ = 0`): `c = 1`, `M = 1`. -/
theorem exists_phase_half_turn (q θ : ℝ) (hs : Real.sin θ = 0) :
    ∃ (c : ℂ) (M M' : Matrix κ κ ℂ), M' * M = 1 ∧ M * T q θ * M' = c • T q (-θ) :=
  ⟨1, 1, 1, by simp, by rw [T_neg_of_sin q θ hs]; simp⟩

/-- **At a quarter turn** (`cos θ = 0`): `c = −1`, `M = 1`. -/
theorem exists_phase_quarter_turn (q θ : ℝ) (hc : Real.cos θ = 0) :
    ∃ (c : ℂ) (M M' : Matrix κ κ ℂ), M' * M = 1 ∧ M * T q θ * M' = c • T q (-θ) :=
  ⟨-1, 1, 1, by simp, by rw [T_of_cos q θ hc]; simp⟩

theorem sin_or_cos_of_four (θ : ℝ) (h : exp (4 * (θ : ℂ) * I) = 1) :
    Real.sin θ = 0 ∨ Real.cos θ = 0 := by
  rw [exp_four] at h
  obtain ⟨huw, hsum⟩ := uw_facts θ
  have e1 := exp_I_re_im θ
  have e2 := exp_I_re_im (-θ)
  rw [Real.cos_neg, Real.sin_neg] at e2
  set u := exp ((θ : ℂ) * I) with hu
  set w := exp (((-θ : ℝ) : ℂ) * I) with hw
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huw
  have h4 : (u * u - 1) * (u * u + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h4 with h1 | h1
  · left
    have : w = u := by
      have : u * (w - u) = 0 := by linear_combination huw - h1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hu0
      · linear_combination h
    have h3 : (Real.sin θ : ℂ) * (2 * I) = 0 := by
      rw [e1, e2] at this; simp only [Complex.ofReal_neg] at this; linear_combination -this
    rcases mul_eq_zero.mp h3 with h | h
    · exact_mod_cast h
    · exfalso; simp at h
  · right
    have : u + w = 0 := by
      have : u * (u + w) = 0 := by linear_combination h1 + huw
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hu0
      · exact h
    rw [hsum] at this
    have h5 := Complex.ofReal_eq_zero.mp this
    linarith

/-- **For `q ≥ 3` links, a common number and a table at one place turn the rule at `θ` into the
rule at `−θ` exactly when `e^{4iθ} = 1`** (a quarter or a half turn, up to full turns). -/
theorem phase_similarity_iff (hκ : 3 ≤ Fintype.card κ) (θ : ℝ) :
    (∃ (c : ℂ) (M M' : Matrix κ κ ℂ), M' * M = 1 ∧
        M * T (Fintype.card κ : ℝ) θ * M' = c • T (Fintype.card κ : ℝ) (-θ)) ↔
      exp (4 * (θ : ℂ) * I) = 1 := by
  constructor
  · rintro ⟨c, M, M', h, hS⟩
    exact phase_necessary hκ θ c M M' h hS
  · intro h
    rcases sin_or_cos_of_four θ h with hs | hc
    · exact exists_phase_half_turn _ θ hs
    · exact exists_phase_quarter_turn _ θ hc

/-- **So at any other angle there is no table and no common number**, for `q ≥ 3`. -/
theorem mirror_not_a_table (hκ : 3 ≤ Fintype.card κ) (θ : ℝ) (h : exp (4 * (θ : ℂ) * I) ≠ 1)
    (c : ℂ) (M M' : Matrix κ κ ℂ) (hMM : M' * M = 1) :
    M * T (Fintype.card κ : ℝ) θ * M' ≠ c • T (Fintype.card κ : ℝ) (-θ) :=
  fun hS => h (phase_necessary hκ θ c M M' hMM hS)

end Out

/-! ## The written amount at four links is WAL-085's expression -/

section Written

variable {P L : Type*} [Fintype L] [DecidableEq P] [DecidableEq L] (dst : L → P)

open TopDown.Rule.FourLinks in
/-- **At a place that exactly four links reach, with real amounts on them, four times
`MirrorFourLinks.written` at `q = 4` is `WrittenOnWires`' time wire squared less the three space
wires squared** (`2·(sum)² − 4·(sum of squares)`, as in `written_in_the_amounts`). -/
theorem written_four_links (x : P) (a b c d : L)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hF : Finset.univ.filter (fun m => dst m = x) = {a, b, c, d}) (r : L → ℝ) :
    4 * written dst (fun _ => (4 : ℝ)) (fun m => ((r m : ℝ) : ℂ)) x =
      (round2 (round1 ((r a, r b, r c, r d) : Four ℝ))).1 ^ 2 -
        ((round2 (round1 ((r a, r b, r c, r d) : Four ℝ))).2.1 ^ 2 +
          (round2 (round1 ((r a, r b, r c, r d) : Four ℝ))).2.2.1 ^ 2 +
          (round2 (round1 ((r a, r b, r c, r d) : Four ℝ))).2.2.2 ^ 2) := by
  rw [TopDown.Horizon.WrittenOnWires.written_in_the_amounts]
  unfold written arrive
  rw [hF]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hab, hac, had, hbc, hbd,
    hcd, not_false_eq_true, or_self, Finset.sum_singleton, Complex.normSq_ofReal]
  simp only [total]
  rw [show ((r a : ℂ) + ((r b : ℂ) + ((r c : ℂ) + (r d : ℂ)))) =
    ((r a + r b + r c + r d : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
  ring

end Written

end TopDown.Horizon.MirrorIsTimeBackward
