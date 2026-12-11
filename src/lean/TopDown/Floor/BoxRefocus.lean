import Mathlib

/-!
# Why the model's box refocuses every third round (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-227
**Shows:**
- `HS` (quarter turn first, then Hadamard) has order three up to a phase. With entries exact: the unnormalised `M = [[1, i], [1, -i]]` has `M^3 = (2 + 2i) 1` over the Gaussian integers, and `M`, `M^2` are not multiples of `1`.
- For ANY square matrix `A` over two values (all sizes, no ring needed): `U_0 = 0`, `U_1 = 1`, `U_(k+1) = (A + 1) U_k + U_(k-1)` gives `U_3 = A^2` and `U_6 = (A + 1) A^4`, the tick-6 block.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.BoxRefocus

open Matrix Polynomial

/-! ## 1. Quarter turn then Hadamard has order three up to a phase -/

/-- Quarter turn then Hadamard, unnormalised (the factor `1/sqrt 2` left off): `[[1,1],[1,-1]]·diag(1,i)`. -/
def hs : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![1, ⟨0, 1⟩; 1, ⟨0, -1⟩]

/-- **The cube is a multiple of the identity**: `M^3 = (2 + 2i) 1`, exact over the Gaussian integers. -/
theorem hs_cube : hs ^ 3 = (⟨2, 2⟩ : GaussianInt) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  decide +kernel

/-- `M` is not a multiple of the identity. -/
theorem hs_one_not_scalar : hs 0 1 ≠ 0 := by decide

/-- `M^2` is not a multiple of the identity (its off-diagonal differs from `0` while the diagonal
entries `1 + i` and `i - 1` differ). -/
theorem hs_sq_not_scalar : (hs ^ 2) 0 0 ≠ (hs ^ 2) 1 1 := by
  simp [hs, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  decide

/-- The normalised quarter turn then Hadamard over the complex numbers. -/
noncomputable def HS : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, Complex.I; 1, -Complex.I]

/-- **`(H S)^3` is the phase `(1 + i)/sqrt 2` times the identity**, exactly. -/
theorem HS_cube : HS ^ 3 =
    (((1 : ℂ) + Complex.I) * (Real.sqrt 2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow]; simp
  have hne : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    intro h
    rw [h] at h2; norm_num at h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HS, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq, h2] <;> ring_nf

/-! ## 2. The step's closed form for any links -/

section general

variable {R : Type*} [Ring R]

/-- `U_0 = 0`, `U_1 = 1`, `U_(k+1) = (A + 1) U_k + U_(k-1)`. -/
noncomputable def U (A : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | (k + 2) => (A + 1) * U A (k + 1) + U A k

end general

/-- The recurrence as a polynomial in one letter over two values. -/
noncomputable def Up : ℕ → (ZMod 2)[X]
  | 0 => 0
  | 1 => 1
  | (k + 2) => (X + 1) * Up (k + 1) + Up k

private lemma two_eq : (2 : (ZMod 2)[X]) = 0 := by
  exact CharTwo.two_eq_zero

/-- **The recurrence's third term** over two values. -/
theorem Up_three : Up 3 = X ^ 2 := by
  simp only [Up]
  linear_combination (X + 1 : (ZMod 2)[X]) * two_eq

/-- **The recurrence's sixth term** over two values: `(X + 1) X^4`. -/
theorem Up_six : Up 6 = (X + 1) * X ^ 4 := by
  simp only [Up]
  linear_combination (2 * X ^ 4 + 7 * X ^ 3 + 11 * X ^ 2 + 10 * X + 4 : (ZMod 2)[X]) * two_eq

/-- `U A k` is the polynomial evaluated at `A`. -/
theorem U_eq_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∀ k, U A k = aeval A (Up k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [U, Up]
    | 1, _ => simp [U, Up]
    | (k + 2), ih =>
      simp only [U, Up, map_add, map_mul, aeval_X, map_one]
      rw [ih (k + 1) (by omega), ih k (by omega)]

/-- **For any links `A` over two values, at all sizes: `U_3 = A^2`.** -/
theorem U_three {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) : U A 3 = A ^ 2 := by
  rw [U_eq_aeval, Up_three]; simp

/-- **For any links `A` over two values, at all sizes: `U_6 = (A + 1) A^4`.** -/
theorem U_six {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) : U A 6 = (A + 1) * A ^ 4 := by
  rw [U_eq_aeval, Up_six]; simp

/-- **No links: the layer refocuses at tick 3** (`A = 0` gives `U_3 = 0`), the order three of `H S`. -/
theorem no_links_three {n : ℕ} : U (0 : Matrix (Fin n) (Fin n) (ZMod 2)) 3 = 0 := by
  rw [U_three]; simp

/-! ## 3. Rings of `n` slots: which sizes refocus at tick 6 -/

/-- The link matrix of the ring of `n` slots over two values: one where two slots are neighbours
round the ring (for `n = 2` a single link; no self-links). -/
def ringM (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j =>
    if ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) ∧ i ≠ j then 1 else 0

/-- The tick-6 block `(A + 1) A^4` of the ring of `n` slots. -/
def block6 (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) := (ringM n + 1) * ringM n ^ 4

theorem block6_three : block6 3 = 0 := by decide +kernel
theorem block6_four : block6 4 = 0 := by decide +kernel
theorem block6_eight : block6 8 = 0 := by decide +kernel

theorem block6_ne_two : block6 2 ≠ 0 := by decide +kernel
theorem block6_ne_five : block6 5 ≠ 0 := by decide +kernel
theorem block6_ne_six : block6 6 ≠ 0 := by decide +kernel
theorem block6_ne_seven : block6 7 ≠ 0 := by decide +kernel
theorem block6_ne_nine : block6 9 ≠ 0 := by decide +kernel
theorem block6_ne_ten : block6 10 ≠ 0 := by decide +kernel
theorem block6_ne_eleven : block6 11 ≠ 0 := by decide +kernel
theorem block6_ne_twelve : block6 12 ≠ 0 := by decide +kernel
theorem block6_ne_thirteen : block6 13 ≠ 0 := by decide +kernel
theorem block6_ne_fourteen : block6 14 ≠ 0 := by decide +kernel
theorem block6_ne_fifteen : block6 15 ≠ 0 := by decide +kernel
theorem block6_ne_sixteen : block6 16 ≠ 0 := by decide +kernel

/-- **Among rings of 2 to 16 slots, the tick-6 block vanishes exactly at 3, 4 and 8.**
(Finite check; not a proof for all sizes.) -/
theorem block6_zero_iff : ∀ n : ℕ, 2 ≤ n → n ≤ 16 → (block6 n = 0 ↔ n = 3 ∨ n = 4 ∨ n = 8) := by
  intro n h2 h16
  interval_cases n
  · simp [block6_ne_two]
  · simp [block6_three]
  · simp [block6_four]
  · simp [block6_ne_five]
  · simp [block6_ne_six]
  · simp [block6_ne_seven]
  · simp [block6_eight]
  · simp [block6_ne_nine]
  · simp [block6_ne_ten]
  · simp [block6_ne_eleven]
  · simp [block6_ne_twelve]
  · simp [block6_ne_thirteen]
  · simp [block6_ne_fourteen]
  · simp [block6_ne_fifteen]
  · simp [block6_ne_sixteen]

/-- The tick-6 block is `U_6` of the ring's links (so the finite check is about `U_6`). -/
theorem U_six_ring (n : ℕ) : U (ringM n) 6 = block6 n := U_six _

/-- **Why 4 and 8**: there `A^4 = 0` (so the block vanishes whatever `A + 1` is). -/
theorem ring_pow_four_zero_four : ringM 4 ^ 4 = 0 := by decide +kernel
theorem ring_pow_four_zero_eight : ringM 8 ^ 4 = 0 := by decide +kernel
/-- **Why 3**: there `A^2 = A`. -/
theorem ring_sq_three : ringM 3 ^ 2 = ringM 3 := by decide +kernel
/-- At 16 `A^4 ≠ 0`: eight is the largest ring (to 16) with `A^4 = 0`. -/
theorem ring_pow_four_ne_sixteen : ringM 16 ^ 4 ≠ 0 := by decide +kernel

/-! ## 4. First refocus tick, and rounds of two ticks -/

/-- Ring of 3: `U_k` is not zero at ticks 1 to 5 and is zero at tick 6. -/
theorem first_three : (∀ k : Fin 6, 1 ≤ k.val → k.val < 6 → U (ringM 3) k.val ≠ 0) ∧
    U (ringM 3) 6 = 0 := by decide +kernel
/-- Ring of 8: first at tick 6. -/
theorem first_eight : (∀ k : Fin 6, 1 ≤ k.val → k.val < 6 → U (ringM 8) k.val ≠ 0) ∧
    U (ringM 8) 6 = 0 := by decide +kernel
/-- Ring of 4: already at tick 3 (`A^2 = 0`), so also at 6. -/
theorem first_four : (∀ k : Fin 3, 1 ≤ k.val → k.val < 3 → U (ringM 4) k.val ≠ 0) ∧
    U (ringM 4) 3 = 0 ∧ U (ringM 4) 6 = 0 := by decide +kernel
/-- Ring of 16: not at 6; first at tick 12. -/
theorem first_sixteen : (∀ k : Fin 12, 1 ≤ k.val → k.val < 12 → U (ringM 16) k.val ≠ 0) ∧
    U (ringM 16) 12 = 0 := by decide +kernel

/-- **Two ticks a round: tick 6 is round 3**, and rounds 1 and 2 (ticks 2 and 4) are not refocus
for the rings of 3 and 8. -/
theorem three_rounds : 6 = 2 * 3 := rfl

/-- **The record's wording `U_k (A + 1) = 0` is not the same test as `U_k = 0`**: at tick 6 the
product vanishes for the rings of 2 and 6 as well, where `U_6 ≠ 0`. The ring list 3, 4, 8 is
that of `U_6 = 0`. -/
theorem extra_factor_two : U (ringM 2) 6 * (ringM 2 + 1) = 0 ∧ U (ringM 2) 6 ≠ 0 := by
  decide +kernel
theorem extra_factor_six : U (ringM 6) 6 * (ringM 6 + 1) = 0 ∧ U (ringM 6) 6 ≠ 0 := by
  decide +kernel

end TopDown.Floor.BoxRefocus
