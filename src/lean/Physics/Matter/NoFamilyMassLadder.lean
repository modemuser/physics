import Mathlib
import Physics.Particles.Census
import Physics.Particles.ThreeAndTheFourth

/-!
# No family mass ladder from chain distances or skew `(10, 6)` couplings

**Records:** CRY-911
**Shows:**
- **Exact copy uniformity under `E₈` single-root steps (`copy_card_16`, `copy_neighbor_split_uniform`):** Every matter root `e` in each of the four copies `lab 0, lab 1, lab 2, lab 3` (`16` roots each) has `56` neighbors `e' ∈ rl` (`pairD e e' = 1`), partitioning identically across all four copies into: `10` in its own.
- **Off-diagonal structure of `(10, 6)` couplings (`no_diagonal_ten_coupling`, `ten_couples_unique_off_diag_pair`):**
- For every copy `c : Fin 4` and every root `h` with `trip h ∈ tens`, `e + e' + h ≠ 0` for all `e, e'` in copy `c` (`-(lab c + lab c) ∉ tens`, no diagonal mass coupling).
- Every triple `t ∈ tens` is `-(lab j + lab k)` for a unique unordered pair `j < k : Fin 4`.
- **Algebraic spectral no-go for skew-symmetric mass matrices (`skew3_gram_charpoly`, `skew3_no_three_distinct_masses`, `skew4_gram_charpoly`, `skew4_at_most_two_distinct_masses`):**
**Does not show:**
- The `E₈` 240-root list `rl`, Cartan pairing `pairD`, the four matter copy triples `lab 0..3`, and the `(10, 6)` ten-root triples `tens` (`Census`, `Families`, `ThreeAndTheFourth`).
- Real Coxeter turn amplitude sequences `T_9..T_12` or `M² = ∑ nᵢ αᵢ αᵢᵀ` per-copy means (`CRY-581`).
- Yukawa meeting-angle formula `cos ω = cos(m σ) cos φ` in `U = exp(-i m X_B) U₀` (`CRY-644`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.NoFamilyMassLadder

open Physics.E8.Storeys Matrix Polynomial
open Physics.Particles.Families (Trip trip Copy lab eight cnt)
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.Census (tens ones)

/-! ## §1 Kinematic & `(10, 6)` coupling uniformity over `E₈` roots (`decide +kernel`) -/

/-- The 16 matter roots of copy `c : Fin 4` (`trip v = lab c`). -/
def matterOfCopy (c : Fin 4) : List V :=
  rl.filter fun v => decide (trip v = lab c)

/-- All `e' ∈ rl` at single-step `E₈` pairing `pairD e e' = 1`. -/
def nbrs1 (e : V) : List V :=
  rl.filter fun e' => decide (pairD e e' = 1)

theorem copy_card_16 : ∀ c : Fin 4, (matterOfCopy c).length = 16 := by
  decide +kernel

/-- **Kinematic uniformity (`HL-44.1`, `CRY-581`):** Every matter root in all 4 copies
`lab 0..3` has the exact same `56`-root `pairD = 1` neighbor split: `10` own copy, `1` each of
the 3 other copies, `0` own mirror, `5` each of the 3 other mirrors, `10` in `(0,0,0)` (`D₅`),
`3` in `ones` (`A₃`), and `15` in `tens` (`(10, 6)`). -/
theorem copy_neighbor_split_uniform :
    ∀ c : Fin 4, ∀ e ∈ matterOfCopy c,
      let ns := nbrs1 e
      ns.length = 56 ∧
      (ns.filter fun w => decide (trip w = lab c)).length = 10 ∧
      (∀ d : Fin 4, d ≠ c → (ns.filter fun w => decide (trip w = lab d)).length = 1) ∧
      (ns.filter fun w => decide (trip w = -lab c)).length = 0 ∧
      (∀ d : Fin 4, d ≠ c → (ns.filter fun w => decide (trip w = -lab d)).length = 5) ∧
      (ns.filter fun w => decide (trip w = (0, 0, 0))).length = 10 ∧
      (ns.filter fun w => decide (trip w ∈ ones)).length = 3 ∧
      (ns.filter fun w => decide (trip w ∈ tens)).length = 15 := by
  decide +kernel

private lemma trip_add (u v : V) : trip (u + v) = trip u + trip v := rfl

private lemma trip_neg (u : V) : trip (-u) = -trip u := rfl

private lemma no_double_lab_in_tens : ∀ c : Fin 4, -(lab c + lab c) ∉ tens := by
  decide

/-- **No diagonal `(10, 6)` coupling (`HL-44.1`, `CRY-581`, `CRY-644`):**
For every copy `c : Fin 4` and every root `h` with `trip h ∈ tens`, `e + e' + h ≠ 0` whenever
`e, e'` both lie in copy `c`. -/
theorem no_diagonal_ten_coupling (c : Fin 4) {e e' h : V}
    (he : trip e = lab c) (he' : trip e' = lab c) (hh : trip h ∈ tens) :
    e + e' + h ≠ 0 := by
  intro hzero
  have hh_eq : h = -(e + e') := eq_neg_of_add_eq_zero_right hzero
  have htrip : trip h = -(lab c + lab c) := by
    rw [hh_eq, trip_neg, trip_add, he, he']
  rw [htrip] at hh
  exact no_double_lab_in_tens c hh

/-- **Every `(10, 6)` triple joins a unique off-diagonal pair of copies (`HL-44.1`):**
Every `t ∈ tens` equals `-(lab j + lab k)` for a unique pair `j < k : Fin 4`. -/
theorem ten_couples_unique_off_diag_pair :
    ∀ t ∈ tens,
      (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ -(lab p.1 + lab p.2) = t).card = 1 := by
  decide +kernel

/-! ## §2 Skew-symmetric `3×3` & `4×4` Gram characteristic polynomials (`Aᵀ A`) -/

private lemma skew3_entries (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : Bᵀ = -B) :
    ∃ x y z : ℝ, B = !![0, x, y; -x, 0, z; -y, -z, 0] := by
  have hij : ∀ i j : Fin 3, B j i = -B i j := fun i j => by
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hB
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ i : Fin 3, B i i = 0 := fun i => by linarith [hij i i]
  refine ⟨B 0 1, B 0 2, B 1 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hdiag 0, hdiag 1, hdiag 2, hij 0 1, hij 0 2, hij 1 2]

/-- **Exact `3 × 3` skew-symmetric spectrum (`HL-44.1`):**
For EVERY `3 × 3` real skew-symmetric matrix `B`, `charpoly (Bᵀ * B) = X * (X - C s)²` where
`s = B₀₁² + B₀₂² + B₁₂²`: one zero eigenvalue and one doubly-degenerate eigenvalue. -/
theorem skew3_gram_charpoly (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : Bᵀ = -B) :
    (Bᵀ * B).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2)) ^ 2 := by
  obtain ⟨x, y, z, rfl⟩ := skew3_entries B hB
  let G3 : Matrix (Fin 3) (Fin 3) ℝ :=
    !![x ^ 2 + y ^ 2, y * z, -(x * z);
       y * z, x ^ 2 + z ^ 2, x * y;
       -(x * z), x * y, y ^ 2 + z ^ 2]
  have hG3 :
      (!![0, x, y; -x, 0, z; -y, -z, 0]ᵀ * !![0, x, y; -x, 0, z; -y, -z, 0]) = G3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;> try ring
  have hC3 : G3.charmatrix =
      !![Polynomial.X - Polynomial.C (x ^ 2 + y ^ 2), -Polynomial.C (y * z), -Polynomial.C (-(x * z));
         -Polynomial.C (y * z), Polynomial.X - Polynomial.C (x ^ 2 + z ^ 2), -Polynomial.C (x * y);
         -Polynomial.C (-(x * z)), -Polynomial.C (x * y), Polynomial.X - Polynomial.C (y ^ 2 + z ^ 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G3, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  have hb01 : (!![0, x, y; -x, 0, z; -y, -z, 0] : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = x := rfl
  have hb02 : (!![0, x, y; -x, 0, z; -y, -z, 0] : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = y := rfl
  have hb12 : (!![0, x, y; -x, 0, z; -y, -z, 0] : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = z := rfl
  rw [hb01, hb02, hb12, hG3, Matrix.charpoly, hC3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, map_add, map_mul, map_neg, map_pow]
  ring

/-- **No three distinct eigenvalues for `3 × 3` skew couplings (`HL-44.1`):**
Any three real roots `μ₁, μ₂, μ₃` of `(Bᵀ * B).charpoly` satisfy `μ₁ = μ₂ ∨ μ₁ = μ₃ ∨ μ₂ = μ₃`
(in fact every root is either `0` or `B₀₁² + B₀₂² + B₁₂²`). -/
theorem skew3_no_three_distinct_masses (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : Bᵀ = -B)
    {μ₁ μ₂ μ₃ : ℝ}
    (h₁ : (Bᵀ * B).charpoly.eval μ₁ = 0)
    (h₂ : (Bᵀ * B).charpoly.eval μ₂ = 0)
    (h₃ : (Bᵀ * B).charpoly.eval μ₃ = 0) :
    μ₁ = μ₂ ∨ μ₁ = μ₃ ∨ μ₂ = μ₃ := by
  let s : ℝ := B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2
  have hs := skew3_gram_charpoly B hB
  rw [hs] at h₁ h₂ h₃
  have hmem : ∀ μ : ℝ,
      (Polynomial.X * (Polynomial.X - Polynomial.C s) ^ 2).eval μ = 0 → μ = 0 ∨ μ = s := by
    intro μ hμ
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hμ
    exact hμ
  rcases hmem μ₁ h₁ with rfl | rfl <;>
    rcases hmem μ₂ h₂ with rfl | rfl <;>
    rcases hmem μ₃ h₃ with rfl | rfl <;> tauto

private lemma skew4_entries (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    ∃ a b c d e f : ℝ, A = !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] := by
  have hij : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hA
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ i : Fin 4, A i i = 0 := fun i => by linarith [hij i i]
  refine ⟨A 0 1, A 0 2, A 0 3, A 1 2, A 1 3, A 2 3, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hij 0 1, hij 0 2, hij 0 3, hij 1 2, hij 1 3, hij 2 3]

/-- **Exact `4 × 4` skew-symmetric spectrum (`HL-44.1`):**
For EVERY `4 × 4` real skew-symmetric matrix `A`, `charpoly (Aᵀ * A) = (X² - C s * X + C (pf²))²`
with `s = A₀₁² + A₀₂² + A₀₃² + A₁₂² + A₁₃² + A₂₃²` and `pf = A₀₁ A₂₃ - A₀₂ A₁₃ + A₀₃ A₁₂`:
every eigenvalue of `Aᵀ * A` occurs with even multiplicity, so singular values pair up `(m₁, m₁, m₂, m₂)`. -/
theorem skew4_gram_charpoly (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    (Aᵀ * A).charpoly =
      (Polynomial.X ^ 2 -
        Polynomial.C (A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2 + A 1 2 ^ 2 + A 1 3 ^ 2 + A 2 3 ^ 2) *
          Polynomial.X +
        Polynomial.C ((A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2)) ^ 2 := by
  obtain ⟨a, b, c, d, e, f, rfl⟩ := skew4_entries A hA
  let G4 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![a ^ 2 + b ^ 2 + c ^ 2, b * d + c * e, -(a * d) + c * f, -(a * e) - b * f;
       b * d + c * e, a ^ 2 + d ^ 2 + e ^ 2, a * b + e * f, a * c - d * f;
       -(a * d) + c * f, a * b + e * f, b ^ 2 + d ^ 2 + f ^ 2, b * c + d * e;
       -(a * e) - b * f, a * c - d * f, b * c + d * e, c ^ 2 + e ^ 2 + f ^ 2]
  have hG4 :
      (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]ᵀ *
        !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]) = G4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;> try ring
  have hC4 : G4.charmatrix =
      !![Polynomial.X - Polynomial.C (a ^ 2 + b ^ 2 + c ^ 2), -Polynomial.C (b * d + c * e),
           -Polynomial.C (-(a * d) + c * f), -Polynomial.C (-(a * e) - b * f);
         -Polynomial.C (b * d + c * e), Polynomial.X - Polynomial.C (a ^ 2 + d ^ 2 + e ^ 2),
           -Polynomial.C (a * b + e * f), -Polynomial.C (a * c - d * f);
         -Polynomial.C (-(a * d) + c * f), -Polynomial.C (a * b + e * f),
           Polynomial.X - Polynomial.C (b ^ 2 + d ^ 2 + f ^ 2), -Polynomial.C (b * c + d * e);
         -Polynomial.C (-(a * e) - b * f), -Polynomial.C (a * c - d * f),
           -Polynomial.C (b * c + d * e), Polynomial.X - Polynomial.C (c ^ 2 + e ^ 2 + f ^ 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G4, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  have hs : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  have h0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by ext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by ext i; fin_cases i <;> rfl
  have h3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by ext i; fin_cases i <;> rfl
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have ha01 : (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 1 = a := rfl
  have ha02 : (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 2 = b := rfl
  have ha03 : (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 3 = c := rfl
  have ha12 : (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) ℝ) 1 2 = d := rfl
  have ha13 : (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) ℝ) 1 3 = e := rfl
  have ha23 : (!![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) ℝ) 2 3 = f := rfl
  rw [ha01, ha02, ha03, ha12, ha13, ha23, hG4, Matrix.charpoly, hC4, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs, h0, h1, h2, h3,
    hv0, hv1, hv2, hv3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    map_add, map_sub, map_mul, map_neg, map_pow]
  ring

/-- **At most two distinct singular values for `4 × 4` skew couplings (`HL-44.1`):**
Any three real roots `μ₁, μ₂, μ₃` of `(Aᵀ * A).charpoly` satisfy `μ₁ = μ₂ ∨ μ₁ = μ₃ ∨ μ₂ = μ₃`. -/
theorem skew4_at_most_two_distinct_masses (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A)
    {μ₁ μ₂ μ₃ : ℝ}
    (h₁ : (Aᵀ * A).charpoly.eval μ₁ = 0)
    (h₂ : (Aᵀ * A).charpoly.eval μ₂ = 0)
    (h₃ : (Aᵀ * A).charpoly.eval μ₃ = 0) :
    μ₁ = μ₂ ∨ μ₁ = μ₃ ∨ μ₂ = μ₃ := by
  let s : ℝ := A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2 + A 1 2 ^ 2 + A 1 3 ^ 2 + A 2 3 ^ 2
  let pf : ℝ := A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2
  have hs := skew4_gram_charpoly A hA
  rw [hs] at h₁ h₂ h₃
  have hq : ∀ μ : ℝ,
      ((Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C (pf ^ 2)) ^ 2).eval μ = 0 →
      μ ^ 2 - s * μ + pf ^ 2 = 0 := by
    intro μ hμ
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sq_eq_zero_iff] at hμ
    exact hμ
  have q₁ := hq μ₁ h₁
  have q₂ := hq μ₂ h₂
  have q₃ := hq μ₃ h₃
  by_contra hne
  push Not at hne
  obtain ⟨h12, h13, h23⟩ := hne
  have hd12 : (μ₁ - μ₂) * (μ₁ + μ₂ - s) = 0 := by linear_combination q₁ - q₂
  have hd13 : (μ₁ - μ₃) * (μ₁ + μ₃ - s) = 0 := by linear_combination q₁ - q₃
  have hs12 : μ₁ + μ₂ - s = 0 := (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
  have hs13 : μ₁ + μ₃ - s = 0 := (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13)
  exact h23 (by linarith)

#print axioms copy_card_16
#print axioms copy_neighbor_split_uniform
#print axioms no_diagonal_ten_coupling
#print axioms ten_couples_unique_off_diag_pair
#print axioms skew3_gram_charpoly
#print axioms skew3_no_three_distinct_masses
#print axioms skew4_gram_charpoly
#print axioms skew4_at_most_two_distinct_masses

end Physics.Matter.NoFamilyMassLadder
