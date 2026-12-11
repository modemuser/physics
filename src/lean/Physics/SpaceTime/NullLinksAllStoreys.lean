import Mathlib
import Physics.E8.Basic
import Physics.PutIns

/-!
# Null links in every storey: the abstract link lattice `N = 1 - J`

**Records:** CRY-541
**Shows:**
- Let `ι` be a finite type with `q` elements, `J` the all-ones matrix and `N = 1 - J` (zero on the diagonal, `-1` off it). For the model's storey `E_{9+d}` the lattice orthogonal to E8 is read as spanned by `q = d + 1` null links with Gram matrix `N`.
- `interval_formula`: `aᵀ N a = Σ a_i² - (Σ a_i)²` over any commutative ring; `interval_formula_two`: `= -2 Σ_{i<j} a_i a_j` (over `Fin q`, as a corollary).
- `time_self`, `N_mulVec_w`, `link_pair_w`: `wᵀ N w = q - q²`, `N w = (1 - q) w`, each link pairs with `w` to `1 - q`.
- `S_sq`, `S_pres`, `S_eq_neg_reflection`: over `ℚ` (`q ≥ 2`), `S = (2/q) J - 1` satisfies `S S = 1`, `Sᵀ N S = N`, and `S = -(reflection in w)`.
- `det_N`: `det N = 1 - q` (matrix determinant lemma).
**Does not show:**
- That the E8-orthogonal lattice in `E_{9+d}` *is* this lattice for general `d` (only `d = 3` is tied to the Cartan matrix, in `FourNullLinks.lean`; `d = 1..8` was checked in Python only, run 1612); nothing about amounts or dynamics. The words link, tick, light, scattering and shares are readings, not results.
**Rests on:** ShareBudget
-/

namespace Physics.SpaceTime.NullLinksAllStoreys

open Matrix Finset Physics.PutIns

set_option linter.unusedSectionVars false

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All-ones matrix. -/
def J (R : Type*) [Ring R] : Matrix ι ι R := Matrix.of fun _ _ => 1

/-- The link Gram matrix `N = 1 - J`. -/
def N (R : Type*) [Ring R] : Matrix ι ι R := 1 - J R

/-- The time vector: all ones. -/
def w (R : Type*) [Ring R] : ι → R := fun _ => 1

lemma J_mulVec {R : Type*} [CommRing R] (a : ι → R) (i : ι) :
    (J R *ᵥ a) i = ∑ j, a j := by
  simp [J, Matrix.mulVec, dotProduct]

lemma N_mulVec {R : Type*} [CommRing R] (a : ι → R) (i : ι) :
    (N R *ᵥ a) i = a i - ∑ j, a j := by
  simp [N, Matrix.sub_mulVec, J_mulVec]

/-- Interval formula: `aᵀ N a = Σ a_i² - (Σ a_i)²`. -/
theorem interval_formula {R : Type*} [CommRing R] (a : ι → R) :
    a ⬝ᵥ (N R *ᵥ a) = ∑ i, a i ^ 2 - (∑ i, a i) ^ 2 := by
  simp only [dotProduct, N_mulVec, mul_sub, sum_sub_distrib]
  rw [← sum_mul, sq]
  simp [sq]

/-- Corollary: over `Fin q`, `aᵀ N a = -2 Σ_{i<j} a_i a_j`. -/
theorem interval_formula_two {R : Type*} [CommRing R] {q : ℕ} (a : Fin q → R) :
    a ⬝ᵥ (N R *ᵥ a) = -2 * ∑ i, ∑ j ∈ Finset.Ioi i, a i * a j := by
  rw [interval_formula, sq, Finset.sum_mul_sum]
  have h : ∀ i j : Fin q, a i * a j = a j * a i := fun i j => mul_comm _ _
  have key : ∑ i, ∑ j, a i * a j
      = ∑ i, a i ^ 2 + 2 * ∑ i, ∑ j ∈ Finset.Ioi i, a i * a j := by
    have e1 : ∀ i : Fin q, ∑ j, a i * a j
        = a i ^ 2 + ∑ j ∈ Finset.Iio i, a i * a j + ∑ j ∈ Finset.Ioi i, a i * a j := by
      intro i
      have : (Finset.univ : Finset (Fin q))
          = Finset.Iio i ∪ {i} ∪ Finset.Ioi i := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton,
          Finset.mem_Ioi, true_iff]
        rcases lt_trichotomy j i with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      rw [this, Finset.sum_union, Finset.sum_union]
      · simp [sq]; ring
      · simp
      · rw [Finset.disjoint_left]
        intro j hj
        simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_Ioi] at hj ⊢
        rcases hj with h | h
        · exact not_lt.mpr h.le
        · rw [h]; exact lt_irrefl _
    have e2 : ∑ i : Fin q, ∑ j ∈ Finset.Iio i, a i * a j
        = ∑ i : Fin q, ∑ j ∈ Finset.Ioi i, a i * a j := by
      simp only [Finset.sum_sigma']
      refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp at hx ⊢; exact hx
      · intro x hx; simp at hx ⊢; exact hx
      · intro x _; rfl
      · intro x _; rfl
      · intro x _; simp [mul_comm]
    simp only [e1, sum_add_distrib]
    rw [e2]; ring
  rw [key]; ring

/-- The time vector pairs with itself to `q - q²`. -/
theorem time_self {R : Type*} [CommRing R] :
    (w R : ι → R) ⬝ᵥ ((N R : Matrix ι ι R) *ᵥ (w R : ι → R)) = (Fintype.card ι : R) - (Fintype.card ι : R) ^ 2 := by
  rw [interval_formula]
  simp [w]

/-- `N w = (1 - q) w`. -/
theorem N_mulVec_w {R : Type*} [CommRing R] :
    (N R : Matrix ι ι R) *ᵥ (w R : ι → R) = (1 - (Fintype.card ι : R)) • (w R : ι → R) := by
  funext i
  rw [N_mulVec]
  simp [w]

/-- Each link `e_i` pairs with `w` to `1 - q`. -/
theorem link_pair_w {R : Type*} [CommRing R] (i : ι) :
    (Pi.single i (1 : R) : ι → R) ⬝ᵥ ((N R : Matrix ι ι R) *ᵥ (w R : ι → R)) = 1 - (Fintype.card ι : R) := by
  rw [N_mulVec_w]
  simp [w]

/-! ### Scattering -/

/-- Scattering `S = (2/q) J - 1` over `ℚ`. -/
def S : Matrix ι ι ℚ := (2 / (Fintype.card ι : ℚ)) • J ℚ - 1

lemma J_mul_J : (J ℚ : Matrix ι ι ℚ) * J ℚ = (Fintype.card ι : ℚ) • J ℚ := by
  ext i j; simp [J, Matrix.mul_apply]

lemma J_symm : (J ℚ : Matrix ι ι ℚ)ᵀ = J ℚ := by ext i j; simp [J]

lemma N_symm : (N ℚ : Matrix ι ι ℚ)ᵀ = N ℚ := by
  ext i j; simp [N, J, Matrix.one_apply, eq_comm]

lemma card_ne (h : 2 ≤ Fintype.card ι) : (Fintype.card ι : ℚ) ≠ 0 := by
  have : 0 < Fintype.card ι := by omega
  exact_mod_cast this.ne'

lemma hcq (h : 2 ≤ Fintype.card ι) :
    (2 / (Fintype.card ι : ℚ)) * (Fintype.card ι : ℚ) = 2 := by
  have hq := card_ne (ι := ι) h
  field_simp

lemma S_J (h : 2 ≤ Fintype.card ι) : (S : Matrix ι ι ℚ) * J ℚ = J ℚ := by
  unfold S
  rw [sub_mul, smul_mul_assoc, J_mul_J, smul_smul, hcq h, one_mul, two_smul]
  abel

lemma J_S (h : 2 ≤ Fintype.card ι) : (J ℚ : Matrix ι ι ℚ) * S = J ℚ := by
  unfold S
  rw [mul_sub, mul_smul_comm, J_mul_J, smul_smul, hcq h, mul_one, two_smul]
  abel

theorem S_sq (h : 2 ≤ Fintype.card ι) : (S : Matrix ι ι ℚ) * S = 1 := by
  have hSd : (S : Matrix ι ι ℚ) = (2 / (Fintype.card ι : ℚ)) • J ℚ - 1 := rfl
  calc (S : Matrix ι ι ℚ) * S = S * ((2 / (Fintype.card ι : ℚ)) • J ℚ - 1) := by rw [← hSd]
    _ = (2 / (Fintype.card ι : ℚ)) • (S * J ℚ) - S := by
        rw [mul_sub, mul_smul_comm, mul_one]
    _ = 1 := by rw [S_J h, hSd]; abel

theorem S_pres (h : 2 ≤ Fintype.card ι) :
    (S : Matrix ι ι ℚ)ᵀ * N ℚ * S = N ℚ := by
  have hS : (S : Matrix ι ι ℚ)ᵀ = S := by
    unfold S; rw [transpose_sub, transpose_smul, J_symm, transpose_one]
  rw [hS]
  unfold N
  rw [mul_sub, mul_one, sub_mul, S_sq h, mul_assoc, J_S h, S_J h]

/-- Reflection in `w` as a matrix: `1 - (2/(wᵀNw)) (w wᵀ N)`. -/
def refl : Matrix ι ι ℚ :=
  1 - (2 / ((w ℚ : ι → ℚ) ⬝ᵥ ((N ℚ : Matrix ι ι ℚ) *ᵥ (w ℚ : ι → ℚ)))) • (Matrix.vecMulVec (w ℚ : ι → ℚ) (w ℚ : ι → ℚ) * (N ℚ : Matrix ι ι ℚ))

theorem S_eq_neg_reflection (h : 2 ≤ Fintype.card ι) :
    (S : Matrix ι ι ℚ) = -refl := by
  have hq := card_ne (ι := ι) h
  have hq1 : (Fintype.card ι : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ Fintype.card ι := by exact_mod_cast h
    intro h0; linarith
  have hw : (w ℚ : ι → ℚ) ⬝ᵥ ((N ℚ : Matrix ι ι ℚ) *ᵥ (w ℚ : ι → ℚ)) = -((Fintype.card ι : ℚ) * ((Fintype.card ι : ℚ) - 1)) := by
    rw [time_self]; ring
  unfold refl S
  rw [hw]
  ext i j
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.one_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.vecMulVec_apply, w, N]
  simp only [Matrix.sub_apply, J, Matrix.one_apply, Matrix.of_apply, one_mul, sum_const]
  have hs : ∀ j : ι, ∑ k, (if k = j then (1:ℚ) else 0) = 1 := fun j => by simp
  have : ∑ k : ι, ((if k = j then (1:ℚ) else 0) - 1) = 1 - Fintype.card ι := by
    simp [sum_sub_distrib]
  simp only [this]
  by_cases hij : i = j
  · subst hij; simp
    field_simp; ring
  · simp [hij]
    field_simp; ring

/-! ### Determinant -/

theorem det_N : (N ℤ : Matrix ι ι ℤ).det = 1 - (Fintype.card ι : ℤ) := by
  have hJ : (J ℤ : Matrix ι ι ℤ)
      = Matrix.replicateCol Unit (fun _ : ι => (1:ℤ)) * Matrix.replicateRow Unit (fun _ : ι => (1:ℤ)) := by
    ext i j; simp [J, Matrix.mul_apply]
  unfold N
  rw [hJ, Matrix.det_one_sub_mul_comm]
  simp [Matrix.det_unique, Matrix.mul_apply]

/-! ### Signature in elementary form -/

theorem space_pos (a : ι → ℝ) (ha : ∑ i, a i = 0) :
    0 ≤ a ⬝ᵥ (N ℝ *ᵥ a) ∧ (a ⬝ᵥ (N ℝ *ᵥ a) = 0 ↔ a = 0) := by
  rw [interval_formula, ha]
  refine ⟨by simp; positivity, ?_⟩
  constructor
  · intro h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).1 h i (mem_univ i)
    simpa using this
  · intro h; subst h; simp

theorem time_neg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (h : 2 ≤ Fintype.card ι) :
    (w R : ι → R) ⬝ᵥ ((N R : Matrix ι ι R) *ᵥ (w R : ι → R)) < 0 := by
  rw [time_self]
  have : (2 : R) ≤ Fintype.card ι := by exact_mod_cast h
  nlinarith

/-! ### Null vectors with non-negative coefficients -/

theorem interval_nonpos (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    a ⬝ᵥ (N ℝ *ᵥ a) ≤ 0 := by
  rw [interval_formula]
  have : ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc a i ^ 2 = a i * a i := sq _
      _ ≤ ∑ j, a i * a j :=
        Finset.single_le_sum (f := fun j => a i * a j) (fun j _ => mul_nonneg (ha i) (ha j))
          (mem_univ i)
  linarith

/-- Light is a single link: a null vector with non-negative coefficients has at most one
non-zero coefficient. -/
theorem null_nonneg_single (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h0 : a ⬝ᵥ (N ℝ *ᵥ a) = 0) : ∀ i j, i ≠ j → a i = 0 ∨ a j = 0 := by
  intro i j hij
  rw [interval_formula] at h0
  by_contra hc
  push Not at hc
  have hi : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hc.1)
  have hj : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm hc.2)
  have hle : ∀ k, a k ≤ ∑ l, a l := fun k =>
    Finset.single_le_sum (f := a) (fun l _ => ha l) (mem_univ k)
  have hpair : a i + a j ≤ ∑ l, a l := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := a) (subset_univ ({i, j} : Finset ι))
      (fun l _ _ => ha l)
    rwa [Finset.sum_pair hij] at this
  have key : (∑ l, a l) ^ 2 - ∑ l, a l ^ 2 = ∑ k, a k * ((∑ l, a l) - a k) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sq]
  have hterm : a i * a j ≤ a i * ((∑ l, a l) - a i) :=
    mul_le_mul_of_nonneg_left (by linarith) (ha i)
  have hsum : a i * ((∑ l, a l) - a i) ≤ ∑ k, a k * ((∑ l, a l) - a k) :=
    Finset.single_le_sum (f := fun k => a k * ((∑ l, a l) - a k))
      (fun k _ => mul_nonneg (ha k) (sub_nonneg.2 (hle k))) (mem_univ i)
  nlinarith [mul_pos hi hj]

/-! ### Shares -/

/-- With shares `p_i = a_i / τ`: `-aᵀ N a / τ² = 1 - Σ p_i²`. -/
theorem shares_form (a : ι → ℝ) (hτ : ∑ i, a i ≠ 0) :
    -(a ⬝ᵥ (N ℝ *ᵥ a)) / (∑ i, a i) ^ 2
      = 1 - ∑ i, (a i / ∑ j, a j) ^ 2 := by
  rw [interval_formula]
  simp only [div_pow]
  rw [← sum_div]
  field_simp
  ring

/-- Two counts: `1 - α² - ω² = 2 α ω` when `α + ω = 1`. -/
theorem shares_two (α ω : ℝ) (h : ShareBudget α ω) : 1 - α ^ 2 - ω ^ 2 = 2 * α * ω := by
  have : (α + ω) ^ 2 = 1 := by rw [h]; norm_num
  nlinarith

/-! ### The mirror link -/

/-- The mirror of the link `e_i`. -/
def mirror (i : ι) : ι → ℚ := S *ᵥ (Pi.single i 1)

theorem mirror_apply (h : 2 ≤ Fintype.card ι) (i j : ι) :
    mirror i j = 2 / (Fintype.card ι : ℚ) - (if j = i then 1 else 0) := by
  unfold mirror S
  simp [Matrix.mulVec, dotProduct, J, Matrix.one_apply, Pi.single_apply, Matrix.sub_apply]
  

theorem mirror_null (h : 2 ≤ Fintype.card ι) (i : ι) :
    mirror i ⬝ᵥ (N ℚ *ᵥ mirror i) = 0 := by
  rw [interval_formula]
  have hq := card_ne (ι := ι) h
  have hs : ∑ j, mirror i j = 2 - 1 := by
    simp only [mirror_apply h]
    simp [sum_sub_distrib]
    field_simp
  have hs2 : ∑ j, mirror i j ^ 2 = 1 := by
    simp only [mirror_apply h]
    have : ∀ j : ι, (2 / (Fintype.card ι : ℚ) - (if j = i then 1 else 0)) ^ 2
        = (2 / (Fintype.card ι : ℚ)) ^ 2 - (if j = i then 4 / (Fintype.card ι : ℚ) - 1 else 0) := by
      intro j; split_ifs <;> ring
    simp only [this, sum_sub_distrib]
    simp
    field_simp
    ring
  rw [hs, hs2]; norm_num

theorem mirror_pair_w (h : 2 ≤ Fintype.card ι) (i : ι) :
    mirror i ⬝ᵥ ((N ℚ : Matrix ι ι ℚ) *ᵥ (w ℚ : ι → ℚ)) = 1 - (Fintype.card ι : ℚ) := by
  rw [N_mulVec_w]
  have hq := card_ne (ι := ι) h
  simp only [w, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
  have hs : ∑ j, mirror i j = 1 := by
    simp only [mirror_apply h]
    simp [sum_sub_distrib]
    field_simp; norm_num
  rw [← sum_mul, hs]; ring

theorem mirror_not_int (h : 3 ≤ Fintype.card ι) (i : ι) :
    ¬ ∀ j, ∃ z : ℤ, mirror i j = z := by
  intro hall
  have h2 : 2 ≤ Fintype.card ι := by omega
  have hq := card_ne (ι := ι) h2
  have hlt : (3 : ℚ) ≤ Fintype.card ι := by exact_mod_cast h
  obtain ⟨z, hz⟩ := hall i
  rw [mirror_apply h2] at hz
  simp at hz
  -- 2/q - 1 = z with 0 < 2/q < 1
  have h0 : 0 < 2 / (Fintype.card ι : ℚ) := by positivity
  have h1 : 2 / (Fintype.card ι : ℚ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hz1 : (-1 : ℚ) < z := by linarith
  have hz2 : (z : ℚ) < 0 := by linarith
  have a1 : (-1 : ℤ) < z := by exact_mod_cast hz1
  have a2 : z < 0 := by exact_mod_cast hz2
  omega

end General

/-! ### The case q = 2: the mirror link is the other link -/

theorem mirror_two_swap (i j : Fin 2) (hij : i ≠ j) :
    mirror i = Pi.single j (1 : ℚ) := by
  have h : 2 ≤ Fintype.card (Fin 2) := by simp
  funext k
  rw [mirror_apply h]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Pi.single_apply]

/-- The `q = 4` instance: coordinates `±1/2`. -/
theorem mirror_four (i j : Fin 4) :
    mirror i j = if j = i then -1/2 else 1/2 := by
  have h : 2 ≤ Fintype.card (Fin 4) := by simp
  rw [mirror_apply h]
  simp only [Fintype.card_fin]
  split_ifs <;> norm_num

/-! ### Instances -/

/-- E10: `q = 2`, the hyperbolic plane. -/
theorem N2_eq : (N ℤ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [N, J, Matrix.one_apply]

theorem det_N2 : (N ℤ : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  rw [N2_eq]; simp [Matrix.det_fin_two_of]

/-- E12: `q = 4`, det `-3`. -/
theorem det_N4 : (N ℤ : Matrix (Fin 4) (Fin 4) ℤ).det = -3 := by
  rw [det_N]; simp

/-- E13: `q = 5`, det `-4`. -/
theorem det_N5 : (N ℤ : Matrix (Fin 5) (Fin 5) ℤ).det = -4 := by
  rw [det_N]; simp

end Physics.SpaceTime.NullLinksAllStoreys
