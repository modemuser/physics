import Mathlib
import Physics.SpaceTime.BellOnThePair
import Physics.SpaceTime.CombinedTick
import Physics.SpaceTime.FourNullLinks
import Physics.Billiard.Ten
import Physics.E8.Roof
import Reached.Z2GaugeLoops

/-!
# Cheap re-bases: six named laws stated for the model's own objects

**Records:** CRY-078, CRY-097, CRY-098, CRY-100, CRY-161, CRY-740
**Shows:**
- Proves the main results (chsh_pointwise, chain chsh local bound, chain chsh pm one, sym inv norm, sym_dot, cs_sq, tsirelson_vec, corr_eq_kron) on the module's objects.
**Does not show:**
- CRY-066 (Landauer) and CRY-168 (the leading Lorentz violation of the walk law) have no theorem here: see a working note of the archive for the missing lemmas.
**Rests on:** none (mathematics only)
-/

namespace Reached.CheapRebases

open Matrix Physics.SpaceTime.BellOnThePair Physics.SpaceTime.CombinedTick
open scoped Kronecker

set_option linter.unusedSectionVars false

noncomputable section

/-! ### 1. The local bound `|S| ≤ 2` (Bell, CHSH) -/

/-- Four numbers of modulus at most one (in particular `±1`): the bilinear bound at each hidden
variable. -/
theorem chsh_pointwise (a b c d : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a * c + a * d + b * c - b * d| ≤ 2 := by
  have e : a * c + a * d + b * c - b * d = a * (c + d) + b * (c - d) := by ring
  have h1 : |c + d| + |c - d| ≤ 2 := by
    rcases abs_cases (c + d) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (c - d) with ⟨h', _⟩ | ⟨h', _⟩ <;>
      rw [h, h'] <;> rw [abs_le] at hc hd <;> linarith [hc.1, hc.2, hd.1, hd.2]
  calc |a * c + a * d + b * c - b * d| = |a * (c + d) + b * (c - d)| := by rw [e]
    _ ≤ |a * (c + d)| + |b * (c - d)| := abs_add_le _ _
    _ = |a| * |c + d| + |b| * |c - d| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |c + d| + 1 * |c - d| := by
        gcongr
    _ ≤ 2 := by linarith

/-- **Bell's inequality in CHSH form, local bound** (CRY-100, local half): for any finite hidden
variable space `Λ`, weights `p ≥ 0` with `Σ p = 1`, and local responses `A0, A1, B0, B1` with values
in `[-1, 1]` (in particular `±1`), `|E(A0,B0) + E(A0,B1) + E(A1,B0) - E(A1,B1)| ≤ 2`. Assumed:
measurement independence and factorisability (the weights do not depend on the settings; each
response depends on its own setting only), which is what the product form `A i λ * B j λ` states. -/
theorem tower_chsh_local_bound {Λ : Type*} [Fintype Λ] (p : Λ → ℝ) (hp0 : ∀ l, 0 ≤ p l)
    (hp1 : ∑ l, p l = 1) (A0 A1 B0 B1 : Λ → ℝ)
    (hA0 : ∀ l, |A0 l| ≤ 1) (hA1 : ∀ l, |A1 l| ≤ 1) (hB0 : ∀ l, |B0 l| ≤ 1) (hB1 : ∀ l, |B1 l| ≤ 1) :
    |∑ l, p l * (A0 l * B0 l) + ∑ l, p l * (A0 l * B1 l) + ∑ l, p l * (A1 l * B0 l)
      - ∑ l, p l * (A1 l * B1 l)| ≤ 2 := by
  have h : ∑ l, p l * (A0 l * B0 l) + ∑ l, p l * (A0 l * B1 l) + ∑ l, p l * (A1 l * B0 l)
      - ∑ l, p l * (A1 l * B1 l) =
      ∑ l, p l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [h]
  calc |∑ l, p l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)|
      ≤ ∑ l, |p l * (A0 l * B0 l + A0 l * B1 l + A1 l * B0 l - A1 l * B1 l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, p l * 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_of_nonneg (hp0 l)]
        exact mul_le_mul_of_nonneg_left (chsh_pointwise _ _ _ _ (hA0 l) (hA1 l) (hB0 l) (hB1 l))
          (hp0 l)
    _ = 2 := by rw [← Finset.sum_mul, hp1, one_mul]

/-- The same for four numbers `±1` (one hidden variable). -/
theorem tower_chsh_pm_one (a a' b b' : ℝ) (ha : a = 1 ∨ a = -1) (ha' : a' = 1 ∨ a' = -1)
    (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    |a * b + a * b' + a' * b - a' * b'| ≤ 2 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hb' with rfl | rfl <;> norm_num

/-! ### 2. Tsirelson's bound `|S| ≤ 2 √2` for any `±1` observables on the tower's links -/

section Tsirelson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sym_inv_norm (P : Matrix ι ι ℝ) (hP : Pᵀ = P) (hP2 : P * P = 1) (ψ : ι → ℝ) :
    (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = ψ ⬝ᵥ ψ := by
  have h1 : ((P *ᵥ ψ) ᵥ* P) = ψ := by
    have : (P *ᵥ ψ) ᵥ* Pᵀ = P *ᵥ (P *ᵥ ψ) := Matrix.vecMul_transpose _ _
    rw [hP] at this
    rw [this, Matrix.mulVec_mulVec, hP2, Matrix.one_mulVec]
  calc (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = ((P *ᵥ ψ) ᵥ* P) ⬝ᵥ ψ := Matrix.dotProduct_mulVec _ _ _
    _ = ψ ⬝ᵥ ψ := by rw [h1]

lemma sym_dot (P Q : Matrix ι ι ℝ) (hP : Pᵀ = P) (ψ : ι → ℝ) :
    ψ ⬝ᵥ ((P * Q) *ᵥ ψ) = (P *ᵥ ψ) ⬝ᵥ (Q *ᵥ ψ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have : ψ ᵥ* P = P *ᵥ ψ := by
    have := Matrix.vecMul_transpose P ψ
    rwa [hP] at this
  rw [this]

lemma cs_sq (u v : ι → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [dotProduct, sq] using this

/-- **Tsirelson's bound for vectors**: for symmetric involutions `P, P', Q, Q'` and any real
vector `ψ`, `|⟨ψ, (PQ + PQ' + P'Q - P'Q') ψ⟩| ≤ 2 √2 ‖ψ‖²`. -/
theorem tsirelson_vec (P P' Q Q' : Matrix ι ι ℝ) (hP : Pᵀ = P) (hP2 : P * P = 1)
    (hP' : P'ᵀ = P') (hP'2 : P' * P' = 1) (hQ : Qᵀ = Q) (hQ2 : Q * Q = 1)
    (hQ' : Q'ᵀ = Q') (hQ'2 : Q' * Q' = 1) (ψ : ι → ℝ) :
    |ψ ⬝ᵥ ((P * Q + P * Q' + P' * Q - P' * Q') *ᵥ ψ)| ≤ 2 * Real.sqrt 2 * (ψ ⬝ᵥ ψ) := by
  set N := ψ ⬝ᵥ ψ with hN
  have hN0 : 0 ≤ N := by
    simp only [hN, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set w1 := (Q *ᵥ ψ) + (Q' *ᵥ ψ) with hw1
  set w2 := (Q *ᵥ ψ) - (Q' *ᵥ ψ) with hw2
  have hS : ψ ⬝ᵥ ((P * Q + P * Q' + P' * Q - P' * Q') *ᵥ ψ) =
      ((P *ᵥ ψ) ⬝ᵥ w1) + ((P' *ᵥ ψ) ⬝ᵥ w2) := by
    simp only [hw1, hw2, dotProduct_add, dotProduct_sub, Matrix.add_mulVec, Matrix.sub_mulVec,
      sym_dot P Q hP, sym_dot P Q' hP, sym_dot P' Q hP', sym_dot P' Q' hP', Matrix.add_mulVec,
      dotProduct_add, dotProduct_sub]
    ring
  have hW : (w1 ⬝ᵥ w1) + (w2 ⬝ᵥ w2) = 4 * N := by
    have n1 := sym_inv_norm Q hQ hQ2 ψ
    have n2 := sym_inv_norm Q' hQ' hQ'2 ψ
    simp only [hw1, hw2, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
      dotProduct_comm (Q' *ᵥ ψ) (Q *ᵥ ψ)]
    rw [n1, n2]; ring
  have c1 := cs_sq (P *ᵥ ψ) w1
  have c2 := cs_sq (P' *ᵥ ψ) w2
  rw [sym_inv_norm P hP hP2 ψ] at c1
  rw [sym_inv_norm P' hP' hP'2 ψ] at c2
  rw [hS]
  set t1 := (P *ᵥ ψ) ⬝ᵥ w1
  set t2 := (P' *ᵥ ψ) ⬝ᵥ w2
  have hsq : (t1 + t2) ^ 2 ≤ (2 * Real.sqrt 2 * N) ^ 2 := by
    have : (2 * Real.sqrt 2 * N) ^ 2 = 8 * N ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hW' : N * (w1 ⬝ᵥ w1) + N * (w2 ⬝ᵥ w2) = 4 * N ^ 2 := by
      rw [← mul_add, hW]; ring
    rw [this]
    nlinarith [sq_nonneg (t1 - t2), c1, c2, hW']
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

end Tsirelson

/-! ### 3. Tsirelson and the violation for the tower's rebits -/

section TowerBell

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The two-rebit vector `ψ p q` as a vector on `n × n`. -/
def flat (ψ : n → n → ℝ) : n × n → ℝ := fun x => ψ x.1 x.2

/-- `corr` of `BellOnThePair` is `⟨ψ, (A ⊗ B) ψ⟩`. -/
theorem corr_eq_kron (ψ : n → n → ℝ) (A B : Matrix n n ℝ) :
    corr ψ A B = flat ψ ⬝ᵥ ((A ⊗ₖ B) *ᵥ flat ψ) := by
  unfold corr
  simp only [dotProduct, Matrix.mulVec, flat, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
  ring

theorem kron_split (A B : Matrix n n ℝ) : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ B) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem kron_left_sym (A : Matrix n n ℝ) (hA : Aᵀ = A) : (A ⊗ₖ (1 : Matrix n n ℝ))ᵀ = A ⊗ₖ 1 := by
  have := (Matrix.kroneckerMap_transpose (· * ·) A (1 : Matrix n n ℝ)).symm
  simpa [Matrix.kronecker, hA] using this

theorem kron_right_sym (B : Matrix n n ℝ) (hB : Bᵀ = B) : ((1 : Matrix n n ℝ) ⊗ₖ B)ᵀ = 1 ⊗ₖ B := by
  have := (Matrix.kroneckerMap_transpose (· * ·) (1 : Matrix n n ℝ) B).symm
  simpa [Matrix.kronecker, hB] using this

theorem kron_left_inv (A : Matrix n n ℝ) (hA : A * A = 1) :
    (A ⊗ₖ (1 : Matrix n n ℝ)) * (A ⊗ₖ (1 : Matrix n n ℝ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hA, Matrix.mul_one, Matrix.one_kronecker_one]

theorem kron_right_inv (B : Matrix n n ℝ) (hB : B * B = 1) :
    ((1 : Matrix n n ℝ) ⊗ₖ B) * ((1 : Matrix n n ℝ) ⊗ₖ B) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hB, Matrix.mul_one, Matrix.one_kronecker_one]

/-- **Tsirelson's bound on two sides of the tower's links** (CRY-097): for any real vector `ψ` on
two copies of the eight links and ANY symmetric `±1`-valued observables `A, A'` on the first
copy and `B, B'` on the second (symmetric involutions), the CHSH value is at most `2 √2 ‖ψ‖²`
in modulus. -/
theorem tsirelson_corr (ψ : n → n → ℝ) (A A' B B' : Matrix n n ℝ)
    (hA : Aᵀ = A) (hA2 : A * A = 1) (hA' : A'ᵀ = A') (hA'2 : A' * A' = 1)
    (hB : Bᵀ = B) (hB2 : B * B = 1) (hB' : B'ᵀ = B') (hB'2 : B' * B' = 1) :
    |corr ψ A B + corr ψ A B' + corr ψ A' B - corr ψ A' B'| ≤
      2 * Real.sqrt 2 * ∑ p, ∑ q, ψ p q * ψ p q := by
  have key := tsirelson_vec (A ⊗ₖ (1 : Matrix n n ℝ)) (A' ⊗ₖ (1 : Matrix n n ℝ))
    ((1 : Matrix n n ℝ) ⊗ₖ B) ((1 : Matrix n n ℝ) ⊗ₖ B')
    (kron_left_sym A hA) (kron_left_inv A hA2) (kron_left_sym A' hA') (kron_left_inv A' hA'2)
    (kron_right_sym B hB) (kron_right_inv B hB2) (kron_right_sym B' hB') (kron_right_inv B' hB'2)
    (flat ψ)
  have e : corr ψ A B + corr ψ A B' + corr ψ A' B - corr ψ A' B' =
      flat ψ ⬝ᵥ ((((A ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ B)) +
        ((A ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ B')) +
        ((A' ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ B)) -
        ((A' ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ B'))) *ᵥ flat ψ) := by
    rw [corr_eq_kron, corr_eq_kron, corr_eq_kron, corr_eq_kron, ← kron_split, ← kron_split,
      ← kron_split, ← kron_split]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
  have hN : flat ψ ⬝ᵥ flat ψ = ∑ p, ∑ q, ψ p q * ψ p q := by
    simp only [dotProduct, flat, Fintype.sum_prod_type]
  rw [e, ← hN]
  exact key

/-- The state `ψ = (e0 ⊗ e0 + e1 ⊗ e1)/√2` of the tower's two hands has norm one. -/
theorem ebit_norm (r r' : Rebit n) :
    ∑ p, ∑ q, ebit r.vec r'.vec p q * ebit r.vec r'.vec p q = 1 := by
  have h := corr_ebit r.vec r'.vec (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)
  have hc : corr (ebit r.vec r'.vec) 1 1 = ∑ p, ∑ q, ebit r.vec r'.vec p q * ebit r.vec r'.vec p q := by
    unfold corr
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp [Matrix.one_apply]
  have b : ∀ u v : n → ℝ, bil u 1 v = u ⬝ᵥ v := by
    intro u v; simp [bil]
  rw [← hc, h]
  simp only [Rebit.vec, Matrix.cons_val_zero, Matrix.cons_val_one, b, r.he0, r.dot_01, r.dot_10,
    r.dot_e1, r'.he0, r'.dot_01, r'.dot_10, r'.dot_e1]
  norm_num

/-- The tower's analyser is a symmetric involution (a `±1` observable). -/
theorem obs_symm (r : Rebit n) (a : ℝ) : (r.obs a)ᵀ = r.obs a := by
  have hJZ : (r.J * r.Z)ᵀ = r.J * r.Z := by
    rw [Matrix.transpose_mul, r.hZt, r.hJt, Matrix.mul_neg, r.hZJ, neg_neg]
  unfold Rebit.obs
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, r.hZt, hJZ]

/-- **Tsirelson's bound and its saturation on the tower's pair** (CRY-097; CRY-100, quantum half).
For `ψ` the two-rebit state of the tower's left and right hand turns `J_L, J_R` on the eight links
(`BellOnThePair`), `ψ` has norm one;
* (bound) for ALL real `±1`-valued symmetric observables on the links, in particular all analyser
  angles `a, a', b, b'` of the tower, `|S| ≤ 2 √2`;
* (saturation) at `a = 0, a' = π/4, b = π/8, b' = -π/8`, `S = 2 √2 > 2`, so the local bound of
  `tower_chsh_local_bound` is violated and the upper bound is attained.
Assumed (listed, as in `BellOnThePair`): the state `ψ` is the state of the light pair (source
forced by `J_z = 0` and parity on 256 dimensions: computed, CRY-650; only its rebit form in Lean);
the analyser `A(a) = cos 2a Z + sin 2a JZ` as a `±1` observable and `E` as its expectation. -/
theorem tower_tsirelson :
    (∑ p, ∑ q, ebit rebitL.vec rebitR.vec p q * ebit rebitL.vec rebitR.vec p q = 1) ∧
    (∀ A A' B B' : Matrix W8 W8 ℝ,
      Aᵀ = A → A * A = 1 → A'ᵀ = A' → A' * A' = 1 → Bᵀ = B → B * B = 1 → B'ᵀ = B' → B' * B' = 1 →
      |corr (ebit rebitL.vec rebitR.vec) A B + corr (ebit rebitL.vec rebitR.vec) A B' +
        corr (ebit rebitL.vec rebitR.vec) A' B - corr (ebit rebitL.vec rebitR.vec) A' B'| ≤
        2 * Real.sqrt 2) ∧
    (∀ a a' b b' : ℝ,
      |corr (ebit rebitL.vec rebitR.vec) (rebitL.obs a) (rebitR.obs b) +
        corr (ebit rebitL.vec rebitR.vec) (rebitL.obs a) (rebitR.obs b') +
        corr (ebit rebitL.vec rebitR.vec) (rebitL.obs a') (rebitR.obs b) -
        corr (ebit rebitL.vec rebitR.vec) (rebitL.obs a') (rebitR.obs b')| ≤ 2 * Real.sqrt 2) ∧
    (corr (ebit rebitL.vec rebitR.vec) (rebitL.obs 0) (rebitR.obs (Real.pi / 8)) +
      corr (ebit rebitL.vec rebitR.vec) (rebitL.obs 0) (rebitR.obs (-(Real.pi / 8))) +
      corr (ebit rebitL.vec rebitR.vec) (rebitL.obs (Real.pi / 4)) (rebitR.obs (Real.pi / 8)) -
      corr (ebit rebitL.vec rebitR.vec) (rebitL.obs (Real.pi / 4)) (rebitR.obs (-(Real.pi / 8)))
        = 2 * Real.sqrt 2) ∧ (2 : ℝ) < 2 * Real.sqrt 2 := by
  have hn := ebit_norm rebitL rebitR
  have hb : ∀ A A' B B' : Matrix W8 W8 ℝ, Aᵀ = A → A * A = 1 → A'ᵀ = A' → A' * A' = 1 →
      Bᵀ = B → B * B = 1 → B'ᵀ = B' → B' * B' = 1 →
      |corr (ebit rebitL.vec rebitR.vec) A B + corr (ebit rebitL.vec rebitR.vec) A B' +
        corr (ebit rebitL.vec rebitR.vec) A' B - corr (ebit rebitL.vec rebitR.vec) A' B'| ≤
        2 * Real.sqrt 2 := by
    intro A A' B B' h1 h2 h3 h4 h5 h6 h7 h8
    have := tsirelson_corr (ebit rebitL.vec rebitR.vec) A A' B B' h1 h2 h3 h4 h5 h6 h7 h8
    rwa [hn, mul_one] at this
  refine ⟨hn, hb, fun a a' b b' => hb _ _ _ _ (obs_symm _ a) (rebitL.obs_sq a) (obs_symm _ a')
    (rebitL.obs_sq a') (obs_symm _ b) (rebitR.obs_sq b) (obs_symm _ b') (rebitR.obs_sq b'),
    chsh_two_sqrt_two rebitL rebitR, ?_⟩
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end TowerBell

/-! ### 4. No signalling (CRY-098) -/

section NoSignalling

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma quad_conj {ι : Type*} [Fintype ι] (K M : Matrix ι ι ℝ) (ψ : ι → ℝ) :
    (K *ᵥ ψ) ⬝ᵥ (M *ᵥ (K *ᵥ ψ)) = ψ ⬝ᵥ ((Kᵀ * M * K) *ᵥ ψ) := by
  have h : ∀ y : ι → ℝ, (K *ᵥ ψ) ⬝ᵥ y = ψ ⬝ᵥ (Kᵀ *ᵥ y) := by
    intro y
    rw [Matrix.dotProduct_mulVec ψ Kᵀ y, Matrix.vecMul_transpose]
  rw [h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **No signalling** (CRY-098): for ANY real state `ψ` of two copies of the eight links, any
observable `A` on the first copy and any orthogonal (real unitary) operation `U` done on the
second copy only, the expectation of `A ⊗ 1` in the state `(1 ⊗ U) ψ` equals that in `ψ`. The
reduced state of the first copy does not depend on what is done to the second; and symmetrically.
Assumed: operations on a copy are real orthogonal maps of its links (the tower's tick is one,
`Vs_orthogonal`); a state is a real vector (mixed states by linearity). -/
theorem no_signalling_right (ψ : n → n → ℝ) (A U : Matrix n n ℝ) (hU : Uᵀ * U = 1) :
    (((1 : Matrix n n ℝ) ⊗ₖ U) *ᵥ flat ψ) ⬝ᵥ
      ((A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ (((1 : Matrix n n ℝ) ⊗ₖ U) *ᵥ flat ψ)) = corr ψ A 1 := by
  rw [quad_conj, corr_eq_kron]
  have ht : ((1 : Matrix n n ℝ) ⊗ₖ U)ᵀ = (1 : Matrix n n ℝ) ⊗ₖ Uᵀ := by
    have := (Matrix.kroneckerMap_transpose (· * ·) (1 : Matrix n n ℝ) U).symm
    simpa [Matrix.kronecker] using this
  have hm : ((1 : Matrix n n ℝ) ⊗ₖ Uᵀ) * (A ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ U) =
      A ⊗ₖ (1 : Matrix n n ℝ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, hU]
  rw [ht, hm]

theorem no_signalling_left (ψ : n → n → ℝ) (B U : Matrix n n ℝ) (hU : Uᵀ * U = 1) :
    ((U ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ flat ψ) ⬝ᵥ
      (((1 : Matrix n n ℝ) ⊗ₖ B) *ᵥ ((U ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ flat ψ)) = corr ψ 1 B := by
  rw [quad_conj, corr_eq_kron]
  have ht : (U ⊗ₖ (1 : Matrix n n ℝ))ᵀ = Uᵀ ⊗ₖ (1 : Matrix n n ℝ) := by
    have := (Matrix.kroneckerMap_transpose (· * ·) U (1 : Matrix n n ℝ)).symm
    simpa [Matrix.kronecker] using this
  have hm : (Uᵀ ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ B) * (U ⊗ₖ (1 : Matrix n n ℝ)) =
      (1 : Matrix n n ℝ) ⊗ₖ B := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, hU]
  rw [ht, hm]

/-- The fair marginals of the tower's pair state: each hand alone gives `⟨A(a)⟩ = 0`, so each
outcome `±1` has probability `1/2`, whatever the angle. -/
theorem ebit_marginals (r r' : Rebit n) (a : ℝ) :
    corr (ebit r.vec r'.vec) (r.obs a) 1 = 0 ∧ corr (ebit r.vec r'.vec) 1 (r'.obs a) = 0 := by
  have b : ∀ u v : n → ℝ, bil u 1 v = u ⬝ᵥ v := by
    intro u v; simp [bil]
  obtain ⟨a00, a01, a10, a11⟩ := bil_obs r a
  obtain ⟨b00, b01, b10, b11⟩ := bil_obs r' a
  constructor
  · rw [corr_ebit]
    simp only [Rebit.vec, Matrix.cons_val_zero, Matrix.cons_val_one, b, r'.he0, r'.dot_01,
      r'.dot_10, r'.dot_e1, a00, a01, a10, a11]
    ring
  · rw [corr_ebit]
    simp only [Rebit.vec, Matrix.cons_val_zero, Matrix.cons_val_one, b, r.he0, r.dot_01,
      r.dot_10, r.dot_e1, b00, b01, b10, b11]
    ring

/-- **No signalling on the tower's pair** (CRY-098). (1) For every real state of two copies of the
eight links, every observable on one copy and every orthogonal operation on the other, the
expectation does not change (`no_signalling_right`, `no_signalling_left`); (2) in particular for the
tower's tick `V*` (any `c_a² + s_a² = 1`) done on the second copy; (3) for the pair state each
hand's analyser outcome is fair (`ebit_marginals`), whatever the other hand's angle. -/
theorem tower_no_signalling :
    (∀ (ψ : W8 → W8 → ℝ) (A U : Matrix W8 W8 ℝ), Uᵀ * U = 1 →
      (((1 : Matrix W8 W8 ℝ) ⊗ₖ U) *ᵥ flat ψ) ⬝ᵥ
        ((A ⊗ₖ (1 : Matrix W8 W8 ℝ)) *ᵥ (((1 : Matrix W8 W8 ℝ) ⊗ₖ U) *ᵥ flat ψ)) = corr ψ A 1) ∧
    (∀ (ψ : W8 → W8 → ℝ) (B U : Matrix W8 W8 ℝ), Uᵀ * U = 1 →
      ((U ⊗ₖ (1 : Matrix W8 W8 ℝ)) *ᵥ flat ψ) ⬝ᵥ
        (((1 : Matrix W8 W8 ℝ) ⊗ₖ B) *ᵥ ((U ⊗ₖ (1 : Matrix W8 W8 ℝ)) *ᵥ flat ψ)) = corr ψ 1 B) ∧
    (∀ (cx sx cy sy cz sz : ℝ), cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      ∀ (ψ : W8 → W8 → ℝ) (A : Matrix W8 W8 ℝ),
      (((1 : Matrix W8 W8 ℝ) ⊗ₖ Vs cx sx cy sy cz sz) *ᵥ flat ψ) ⬝ᵥ
        ((A ⊗ₖ (1 : Matrix W8 W8 ℝ)) *ᵥ
          (((1 : Matrix W8 W8 ℝ) ⊗ₖ Vs cx sx cy sy cz sz) *ᵥ flat ψ)) = corr ψ A 1) ∧
    (∀ a : ℝ, corr (ebit rebitL.vec rebitR.vec) (rebitL.obs a) 1 = 0 ∧
      corr (ebit rebitL.vec rebitR.vec) 1 (rebitR.obs a) = 0) :=
  ⟨fun ψ A U hU => no_signalling_right ψ A U hU, fun ψ B U hU => no_signalling_left ψ B U hU,
    fun cx sx cy sy cz sz hx hy hz ψ A =>
      no_signalling_right ψ A _ (Vs_orthogonal hx hy hz).2,
    fun a => ebit_marginals rebitL rebitR a⟩

end NoSignalling

/-! ### 5. Sorkin's three-slit test on the tower's tick (CRY-161) -/

section Sorkin

/-- Born's probability at a link `x` of a state `φ` after the linear map `M`: `|(M φ)_x|²`. -/
def bornAt (M : Matrix W8 W8 ℝ) (x : W8) (φ : W8 → ℝ) : ℝ := ((M *ᵥ φ) x) ^ 2

/-- Sorkin's third-order interference `I_3 = P_123 - P_12 - P_13 - P_23 + P_1 + P_2 + P_3`
(three slits open, each two open, each one open). -/
def sorkinI3 (P : (W8 → ℝ) → ℝ) (φ1 φ2 φ3 : W8 → ℝ) : ℝ :=
  P (φ1 + φ2 + φ3) - P (φ1 + φ2) - P (φ1 + φ3) - P (φ2 + φ3) + P φ1 + P φ2 + P φ3

/-- **Sorkin's three-slit test on the tower's tick** (CRY-161). For ANY linear evolution `M` of the
links, in particular `M = (V*)^t` after `t` ticks, any detector link `x`, and any three slit
states `φ1, φ2, φ3` (the state with only slit `i` open is `φ_i`, with several open the sum):
(1) `I_3 = 0` for Born's rule `P = |amplitude|²`; (2) `I_2 = P_12 - P_1 - P_2 = 2 a_1 a_2`
(interference between two slits is present, `a_i` the amplitude at `x` of `M φ_i`); (3) with the
quartic rule `P = |amplitude|⁴`, `I_3 = 12 a_1 a_2 a_3 (a_1 + a_2 + a_3)`; (4) for the tick this
is not zero: for every `t` there are `φ1 = φ2 = φ3` with the quartic `I_3 = 36`, and Born's is `0`.
Assumed: Born's rule as the probability at a link (CRY-096, put in, not derived); amplitudes of
slits add (linearity of the tick, proven); no normalisation or slit geometry is claimed. -/
theorem tower_sorkin :
    (∀ (M : Matrix W8 W8 ℝ) (x : W8) (φ1 φ2 φ3 : W8 → ℝ),
      sorkinI3 (bornAt M x) φ1 φ2 φ3 = 0) ∧
    (∀ (M : Matrix W8 W8 ℝ) (x : W8) (φ1 φ2 : W8 → ℝ),
      bornAt M x (φ1 + φ2) - bornAt M x φ1 - bornAt M x φ2 = 2 * (M *ᵥ φ1) x * (M *ᵥ φ2) x) ∧
    (∀ (M : Matrix W8 W8 ℝ) (x : W8) (φ1 φ2 φ3 : W8 → ℝ),
      sorkinI3 (fun φ => ((M *ᵥ φ) x) ^ 4) φ1 φ2 φ3 =
        12 * (M *ᵥ φ1) x * (M *ᵥ φ2) x * (M *ᵥ φ3) x * ((M *ᵥ φ1) x + (M *ᵥ φ2) x + (M *ᵥ φ3) x)) ∧
    (∀ (cx sx cy sy cz sz : ℝ), cx ^ 2 + sx ^ 2 = 1 → cy ^ 2 + sy ^ 2 = 1 → cz ^ 2 + sz ^ 2 = 1 →
      ∀ (t : ℕ) (x : W8), ∃ φ : W8 → ℝ,
        sorkinI3 (fun φ' => (((Vs cx sx cy sy cz sz ^ t) *ᵥ φ') x) ^ 4) φ φ φ = 36 ∧
        sorkinI3 (bornAt (Vs cx sx cy sy cz sz ^ t) x) φ φ φ = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M x φ1 φ2 φ3
    simp only [sorkinI3, bornAt, Matrix.mulVec_add, Pi.add_apply]
    ring
  · intro M x φ1 φ2
    simp only [bornAt, Matrix.mulVec_add, Pi.add_apply]
    ring
  · intro M x φ1 φ2 φ3
    simp only [sorkinI3, Matrix.mulVec_add, Pi.add_apply]
    ring
  · intro cx sx cy sy cz sz hx hy hz t x
    have ho := Vs_orthogonal hx hy hz
    set V := Vs cx sx cy sy cz sz with hV
    have hpow : ∀ k : ℕ, V ^ k * (Vᵀ) ^ k = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc V ^ (k + 1) * (Vᵀ) ^ (k + 1) = V * (V ^ k * (Vᵀ) ^ k) * Vᵀ := by
              rw [pow_succ' V k, pow_succ (Vᵀ) k]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [ih, Matrix.mul_one, ho.1]
    refine ⟨(Vᵀ ^ t) *ᵥ Pi.single x 1, ?_, ?_⟩
    · have h1 : (V ^ t) *ᵥ ((Vᵀ ^ t) *ᵥ (Pi.single x (1 : ℝ) : W8 → ℝ)) = Pi.single x 1 := by
        rw [Matrix.mulVec_mulVec, hpow, Matrix.one_mulVec]
      simp only [sorkinI3, Matrix.mulVec_add, Pi.add_apply, h1]
      simp
      norm_num
    · simp only [sorkinI3, bornAt, Matrix.mulVec_add, Pi.add_apply]
      ring

end Sorkin

/-! ### 6. Proper time as the unique degree-one boost invariant (CRY-078) -/

section ProperTime

open Physics.SpaceTime.FourNullLinks

/-- The interval of `x = Σ a_i n_i` on the tower's four null links (E12), by bilinearity from the
integer pairings `pair (n i) (n j)`. -/
def Qlink (a : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j * ((pair (n i) (n j) : ℤ) : ℝ)

theorem Qlink_plane (l f : ℝ) : Qlink ![l, f, 0, 0] = -2 * l * f := by
  have h := links_gram
  simp [Qlink, Fin.sum_univ_four, h]
  ring

/-- **Proper time is the unique degree-one boost invariant** (CRY-078), for the two null links of
the tower. A point `l n_1 + f n_2` (`l, f > 0`) of the plane spanned by two of E12's null links has
interval `-2 l f`; the boost `(l, f) ↦ (λ l, f/λ)` (`λ > 0`: the rescaling `n_1 → λ n_1`,
`n_2 → n_2/λ`) keeps the interval; `c √(l f) = c √(-Q/2)` is boost-invariant and homogeneous of
degree one; and EVERY clock `τ(l, f)` that is boost-invariant and homogeneous of degree one is
`τ(1,1) √(l f)`. Also in the E10 web: for a web vector with no `E8` part the tower's own form is
`nrm v = -2 · level v · frame v`, the same `-2 l f`.
Assumed: a clock is a function of the two coefficients; boost-invariance and degree-one
homogeneity are the requirements put on it (they are the content of the law, not derived). -/
theorem tower_proper_time :
    (∀ l f : ℝ, Qlink ![l, f, 0, 0] = -2 * l * f) ∧
    (∀ lam l f : ℝ, 0 < lam → Qlink ![lam * l, f / lam, 0, 0] = Qlink ![l, f, 0, 0]) ∧
    (∀ v : Fin 10 → ℤ, Physics.Billiard.Ten.xpart v = 0 →
      Physics.Billiard.Ten.nrm v = -2 * Physics.Billiard.Ten.level v * Physics.Billiard.Ten.frame v) ∧
    (∀ c lam s l f : ℝ, 0 < lam → 0 < s → 0 < l → 0 < f →
      c * Real.sqrt (-Qlink ![lam * l, f / lam, 0, 0] / 2) = c * Real.sqrt (-Qlink ![l, f, 0, 0] / 2) ∧
      c * Real.sqrt (-Qlink ![s * l, s * f, 0, 0] / 2) = s * (c * Real.sqrt (-Qlink ![l, f, 0, 0] / 2))) ∧
    (∀ τ : ℝ → ℝ → ℝ,
      (∀ lam l f : ℝ, 0 < lam → 0 < l → 0 < f → τ (lam * l) (f / lam) = τ l f) →
      (∀ s l f : ℝ, 0 < s → 0 < l → 0 < f → τ (s * l) (s * f) = s * τ l f) →
      ∀ l f : ℝ, 0 < l → 0 < f →
        τ l f = τ 1 1 * Real.sqrt (-Qlink ![l, f, 0, 0] / 2)) := by
  have hq : ∀ l f : ℝ, -Qlink ![l, f, 0, 0] / 2 = l * f := by
    intro l f; rw [Qlink_plane]; ring
  refine ⟨Qlink_plane, ?_, ?_, ?_, ?_⟩
  · intro lam l f hlam
    rw [Qlink_plane, Qlink_plane]
    field_simp
  · intro v hv
    rw [Physics.Billiard.Ten.form_eq v, hv]
    have : Physics.Billiard.Ten.q8 (0 : Fin 8 → ℤ) = 0 := by
      simp [Physics.Billiard.Ten.q8, Matrix.mulVec, dotProduct]
    rw [this]; ring
  · intro c lam s l f hlam hs hl hf
    refine ⟨?_, ?_⟩
    · rw [hq, hq]
      congr 2
      field_simp
    · rw [hq, hq]
      have : s * l * (s * f) = s ^ 2 * (l * f) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
      ring
  · intro τ hb hh l f hl hf
    rw [hq]
    set m := Real.sqrt (l * f) with hm
    have hm0 : 0 < m := Real.sqrt_pos.mpr (mul_pos hl hf)
    have hm2 : m * m = l * f := Real.mul_self_sqrt (mul_pos hl hf).le
    have h1 := hb (m / l) l f (div_pos hm0 hl) hl hf
    have e1 : m / l * l = m := by field_simp
    have e2 : f / (m / l) = m := by
      field_simp; nlinarith [hm2]
    rw [e1, e2] at h1
    have h2 := hh m 1 1 hm0 one_pos one_pos
    rw [mul_one] at h2
    rw [← h1, h2]; ring

end ProperTime

/-! ### 7. `Z_2` gauge: loop signs are the complete invariant (CRY-068) -/

section Z2

open Reached.Z2GaugeLoops Physics.SpaceTime.FourNullLinks

/-- The four null links of E12 as a graph: two links are joined when their pairing is `-1`
(`links_gram`: every two different links), the complete graph on four vertices. -/
def linkAdj (i j : Fin 4) : Prop := pair (n i) (n j) = -1

instance : DecidableRel linkAdj := fun i j => by unfold linkAdj; infer_instance

theorem linkAdj_iff (i j : Fin 4) : linkAdj i j ↔ i ≠ j := by
  unfold linkAdj
  rw [links_gram]
  by_cases h : i = j <;> simp [h]

theorem linkAdj_symm : ∀ i j : Fin 4, linkAdj i j → linkAdj j i := by
  intro i j h
  rw [linkAdj_iff] at h ⊢
  exact h.symm

theorem linkAdj_irr : ∀ i : Fin 4, ¬ linkAdj i i := by
  intro i h; rw [linkAdj_iff] at h; exact h rfl

theorem linkAdj_conn : ∀ i j : Fin 4, Nonempty (GWalk linkAdj i j) := by
  intro i j
  by_cases h : i = j
  · subst h; exact ⟨GWalk.nil i⟩
  · exact ⟨GWalk.cons ((linkAdj_iff i j).2 h) (GWalk.nil j)⟩

theorem linkAdj_edges : numUEdges (Fin 4) linkAdj = 6 := by
  unfold numUEdges
  have : (Finset.univ.filter fun p : Fin 4 × Fin 4 => linkAdj p.1 p.2).card = 12 := by
    have e : (Finset.univ.filter fun p : Fin 4 × Fin 4 => linkAdj p.1 p.2) =
        (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≠ p.2) := by
      ext p; simp [linkAdj_iff]
    rw [e]; decide
  rw [this]

theorem e8Adj_symm : ∀ i j : Fin 8, e8TreeAdj i j → e8TreeAdj j i := by
  intro i j h
  have hT : (Physics.Billiard.Ten.E8lit)ᵀ = Physics.Billiard.Ten.E8lit := by decide +kernel
  have hs : ∀ i j : Fin 8, Physics.Billiard.Ten.E8lit i j = Physics.Billiard.Ten.E8lit j i := by
    intro i j
    have := congrFun (congrFun hT j) i
    simpa using this
  unfold e8TreeAdj at h ⊢
  rw [hs j i]; exact h

/-- **`Z_2` gauge theory on the tower's graphs** (CRY-068). On any connected finite symmetric
irreflexive graph, two `Z_2` link configurations differ by a vertex gauge coboundary iff all
closed-walk holonomies (loop signs) agree, and the number of classes is `2^(E + 1 - V)`
(`CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12`, the generic part, in `Targets`).
Here that statement is instantiated on two graphs of the tower itself:
* the four null links of E12 with the pairing `-1` as adjacency (`K_4`): `V = 4`, `E = 6`,
  `2^3 = 8` classes, loop signs complete;
* the E8 diagram `Roof` (the tree on eight storeys, `Roof.pair = -1`): one class, every
  configuration is pure gauge.
Not shown: the same on the lattices `FCC12`, `BCC12` stays in the `Targets` theorem (the net the
tower is computed on, not a tower object). The reading of `Z_2` link configurations as anything of
the tower's (a gauge field) is not made. -/
theorem tower_z2_gauge :
    (∀ A B : z2ConfigSub (Fin 4) linkAdj,
      ((∃ g : Fin 4 → ZMod 2, A - B = z2GaugeCoboundary (Fin 4) linkAdj linkAdj_symm g) ↔
        ∀ (x : Fin 4) (c : GWalk linkAdj x x),
          walkHolonomy A.1 c = walkHolonomy B.1 c ∧ walkSign A.1 c = walkSign B.1 c)) ∧
    Nat.card (z2ConfigSub (Fin 4) linkAdj ⧸
      (z2GaugeCoboundary (Fin 4) linkAdj linkAdj_symm).range) = 2 ^ 3 ∧
    (∀ i j : Fin 8, e8TreeAdj i j ↔ Physics.E8.Roof.pair (Physics.E8.Roof.node i)
      (Physics.E8.Roof.node j) = -1) ∧
    Nat.card (z2ConfigSub (Fin 8) e8TreeAdj ⧸
      (z2GaugeCoboundary (Fin 8) e8TreeAdj e8Adj_symm).range) = 1 := by
  have gen := (CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12).1
    (V := Fin 4) linkAdj linkAdj_symm linkAdj_irr linkAdj_conn
  obtain ⟨h1, h2⟩ := gen
  have e8 := (CleanCrystal_Z2Gauge_LoopSigns_On_E8Tree_FCC12_And_BCC12).2.1
  refine ⟨h1, ?_, e8.1, e8.2.2.1⟩
  rw [h2, linkAdj_edges]
  simp

end Z2

end

end Reached.CheapRebases
