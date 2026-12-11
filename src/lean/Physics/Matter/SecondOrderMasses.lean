import Physics.E8.Basic
import Mathlib

/-!
# Second-order masses from the tick's Floquet expansion

**Records:** CRY-1183
**Shows:**
- `H1_kernel_on_L10`: `H1_5 * V_0 = 0`, all `e^c` rows `0..4` of `V_0` are zero, `L_non` rows `10..14` are `2 • 1`, `inv10_2 * sub10 = 2 • 1`, and over `ℚ` every `v ∈ ker(H1_5)` satisfies `∃! c, v = V0Q *ᵥ c`.
- `O2_deg_and_pentagram_laplacian`: `V0ᵀ * V0 = G0`, `5 • (V0ᵀ * commSum * V0) = G0 * K_circ`, `K_circᵀ = -K_circ`, `-(K_circ * K_circ) = 5 • L_pent`, `L_pent^3 - 5 • L_pent^2 + 5 • L_pent = 0`, `Tr(L_pent) = 10`, `Tr(L_pent * L_pent) = 30`, `50000 • X_Q^3 - 500 • X_Q^2 + X_Q = 0`, and `((m : ℝ) * r = 10 → (m : ℝ) * r^2.
- `golden_ratio_from_quartic`: for `0 < l₁ < l₂` solving `50000 l^4 - 500 l^2 + 1 = 0`, `(l₂ / l₁)^2 - (l₂ / l₁) - 1 = 0` and `l₂ / l₁ = (1 + Real.sqrt 5) / 2`.
**Does not show:**
- Lepton `{3, 4}` Yukawa matrix `H_0` (`e^c` `5` + `L` `10`) and place shift `P_15` from `B3`.
- Full `400×400` (`lept_25`) and `720×720` (`up_45`) floating-point diagonalisations (computed in `B3`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.SecondOrderMasses

open Matrix

set_option maxHeartbeats 4000000

abbrev Mat15 := Matrix (Fin 15) (Fin 15) ℤ
abbrev Mat10 := Matrix (Fin 10) (Fin 10) ℤ
abbrev Mat5  := Matrix (Fin 5) (Fin 5) ℤ
abbrev Mat15x5 := Matrix (Fin 15) (Fin 5) ℤ
abbrev Mat15Q := Matrix (Fin 15) (Fin 15) ℚ
abbrev Mat10Q := Matrix (Fin 10) (Fin 10) ℚ
abbrev Mat15x5Q := Matrix (Fin 15) (Fin 5) ℚ
abbrev Mat5Q := Matrix (Fin 5) (Fin 5) ℚ

def H0 : Mat15 := Matrix.of fun i j =>
  if (i.1 = 0 ∧ j.1 = 6) ∨ (i.1 = 6 ∧ j.1 = 0) then 1
  else if (i.1 = 2 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 2) then 1
  else if (i.1 = 1 ∧ j.1 = 10) ∨ (i.1 = 10 ∧ j.1 = 1) then -1
  else 0

def P15 : Mat15 := Matrix.of fun i j =>
  if i.1 / 5 = j.1 / 5 ∧ i.1 % 5 = (j.1 % 5 + 1) % 5 then 1 else 0

private def stepH (t : ℕ) : Mat15 :=
  (P15ᵀ ^ t) * H0 * (P15 ^ t)

def H1_5 : Mat15 :=
  stepH 0 + stepH 1 + stepH 2 + stepH 3 + stepH 4

def commSum : Mat15 :=
  ∑ t1 : Fin 5, ∑ t2 : Fin 5,
    if t2.1 < t1.1 then stepH t1.1 * stepH t2.1 - stepH t2.1 * stepH t1.1 else 0

def V0 : Mat15x5 :=
  ![![ 0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0],
    ![ 0,  0,  0,  0,  0],
    ![-1,  1,  1,  1, -1],
    ![-1, -1,  1,  1,  1],
    ![ 1, -1, -1,  1,  1],
    ![ 1,  1, -1, -1,  1],
    ![ 1,  1,  1, -1, -1],
    ![ 2,  0,  0,  0,  0],
    ![ 0,  2,  0,  0,  0],
    ![ 0,  0,  2,  0,  0],
    ![ 0,  0,  0,  2,  0],
    ![ 0,  0,  0,  0,  2]]

def G0 : Mat5 :=
  ![![ 9,  1, -3, -3,  1],
    ![ 1,  9,  1, -3, -3],
    ![-3,  1,  9,  1, -3],
    ![-3, -3,  1,  9,  1],
    ![ 1, -3, -3,  1,  9]]

def inv10_2 : Mat10 :=
  ![![ 0,  0,  0,  0,  0, -1,  1,  1,  1, -1],
    ![ 0,  0,  0,  0,  0, -1, -1,  1,  1,  1],
    ![ 0,  0,  0,  0,  0,  1, -1, -1,  1,  1],
    ![ 0,  0,  0,  0,  0,  1,  1, -1, -1,  1],
    ![ 0,  0,  0,  0,  0,  1,  1,  1, -1, -1],
    ![-1, -1,  1,  1,  1,  0,  0,  0,  0,  0],
    ![ 1, -1, -1,  1,  1,  0,  0,  0,  0,  0],
    ![ 1,  1, -1, -1,  1,  0,  0,  0,  0,  0],
    ![ 1,  1,  1, -1, -1,  0,  0,  0,  0,  0],
    ![-1,  1,  1,  1, -1,  0,  0,  0,  0,  0]]

def sub10 : Mat10 := Matrix.of fun i j => H1_5 (Fin.castAdd 5 i) (Fin.castAdd 5 j)

def K_circ : Mat5 :=
  ![![ 0,  1,  2, -2, -1],
    ![-1,  0,  1,  2, -2],
    ![-2, -1,  0,  1,  2],
    ![ 2, -2, -1,  0,  1],
    ![ 1,  2, -2, -1,  0]]

def L_pent : Mat5 :=
  ![![ 2,  0, -1, -1,  0],
    ![ 0,  2,  0, -1, -1],
    ![-1,  0,  2,  0, -1],
    ![-1, -1,  0,  2,  0],
    ![ 0, -1, -1,  0,  2]]

def V0Q : Mat15x5Q := V0.map (Int.castRingHom ℚ)
def H1_5Q : Mat15Q := H1_5.map (Int.castRingHom ℚ)
def sub10Q : Mat10Q := sub10.map (Int.castRingHom ℚ)
def inv10_2Q : Mat10Q := inv10_2.map (Int.castRingHom ℚ)
def L_pentQ : Mat5Q := L_pent.map (Int.castRingHom ℚ)
def X_Q : Mat5Q := (1 / 500 : ℚ) • L_pentQ

private lemma mat_map_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ) :
    (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]

private lemma mat_map_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    (A + B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) + B.map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_add]

private lemma mat_map_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) :
    (A - B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) - B.map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sub]

private lemma mat_map_smul_int {m n : ℕ} (c : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    (c • A).map (Int.castRingHom ℚ) = (c : ℚ) • A.map (Int.castRingHom ℚ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]

theorem H1_kernel_on_L10 :
    H1_5 * V0 = 0 ∧
    (∀ i : Fin 5, ∀ j : Fin 5, V0 (Fin.castAdd 10 i) j = 0) ∧
    (∀ i j : Fin 5, V0 (Fin.natAdd 10 i) j = if i = j then 2 else 0) ∧
    inv10_2 * sub10 = (2 : ℤ) • 1 ∧
    (∀ v : Fin 15 → ℚ, H1_5Q *ᵥ v = 0 →
      ∃! c : Fin 5 → ℚ, v = V0Q *ᵥ c) := by
  have hHV : H1_5 * V0 = 0 := by decide +kernel
  have hEc : ∀ i : Fin 5, ∀ j : Fin 5, V0 (Fin.castAdd 10 i) j = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hLn : ∀ i j : Fin 5, V0 (Fin.natAdd 10 i) j = if i = j then 2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hsub : inv10_2 * sub10 = (2 : ℤ) • 1 := by decide +kernel
  have hHVQ : H1_5Q * V0Q = 0 := by
    rw [H1_5Q, V0Q, ← mat_map_mul, hHV]
    ext i j; simp [Matrix.map_apply]
  have hsubQ : inv10_2Q * sub10Q = (2 : ℚ) • (1 : Mat10Q) := by
    rw [inv10_2Q, sub10Q, ← mat_map_mul, hsub, mat_map_smul_int]
    ext i j; by_cases h : i = j <;> simp [Matrix.smul_apply, Int.coe_castRingHom, h]
  refine ⟨hHV, hEc, hLn, hsub, ?_⟩
  intro v hv
  let c : Fin 5 → ℚ := fun j => v (Fin.natAdd 10 j) / 2
  have htail : ∀ c' : Fin 5 → ℚ, ∀ i : Fin 5, (V0Q *ᵥ c') (Fin.natAdd 10 i) = 2 * c' i := by
    intro c' i
    simp only [Matrix.mulVec, dotProduct, V0Q, Matrix.map_apply, Int.coe_castRingHom]
    have hl : ∀ j : Fin 5, (V0 (Fin.natAdd 10 i) j : ℚ) * c' j = if j = i then 2 * c' i else 0 := by
      intro j
      rw [hLn i j]
      by_cases h : i = j
      · subst h; simp
      · have hji : j ≠ i := Ne.symm h
        simp [h, hji]
    simp only [hl, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let u : Fin 15 → ℚ := v - V0Q *ᵥ c
  have hu_tail : ∀ k : Fin 5, u (Fin.natAdd 10 k) = 0 := by
    intro k; dsimp [u, c]; rw [htail c k]; ring
  have hu_ker : H1_5Q *ᵥ u = 0 := by
    dsimp [u]
    have hVc : H1_5Q *ᵥ (V0Q *ᵥ c) = 0 := by
      rw [Matrix.mulVec_mulVec, hHVQ, Matrix.zero_mulVec]
    rw [Matrix.mulVec_sub, hv, hVc, sub_self]
  let uTop : Fin 10 → ℚ := fun i => u (Fin.castAdd 5 i)
  have hsub_u : sub10Q *ᵥ uTop = 0 := by
    ext i
    have hi := congrFun hu_ker (Fin.castAdd 5 i)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [Fin.sum_univ_add (a := 10) (b := 5)] at hi
    have hrem : ∑ k : Fin 5, H1_5Q (Fin.castAdd 5 i) (Fin.natAdd 10 k) * u (Fin.natAdd 10 k) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [hu_tail k, mul_zero]
    rw [hrem, add_zero] at hi
    simp only [Matrix.mulVec, dotProduct, sub10Q, sub10, Matrix.map_apply, uTop, Pi.zero_apply]
    simpa [H1_5Q, Matrix.map_apply] using hi
  have huTop_zero : uTop = 0 := by
    have h2 : ((2 : ℚ) • (1 : Mat10Q)) *ᵥ uTop = 0 := by
      rw [← hsubQ, ← Matrix.mulVec_mulVec, hsub_u, Matrix.mulVec_zero]
    ext i
    have h2i := congrFun h2 i
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2i
    exact (mul_eq_zero.mp h2i).resolve_left (by norm_num)
  have hu_zero : u = 0 := by
    ext ⟨k, hk⟩
    by_cases hlt : k < 10
    · have hk' : (⟨k, hk⟩ : Fin 15) = Fin.castAdd 5 ⟨k, hlt⟩ := Fin.ext rfl
      rw [hk']; exact congrFun huTop_zero ⟨k, hlt⟩
    · have hlt' : k - 10 < 5 := by omega
      have hk' : (⟨k, hk⟩ : Fin 15) = Fin.natAdd 10 ⟨k - 10, hlt'⟩ := Fin.ext (by dsimp; omega)
      rw [hk']; exact hu_tail ⟨k - 10, hlt'⟩
  refine ⟨c, ?_, ?_⟩
  · ext i; have hi := congrFun hu_zero i; dsimp [u] at hi; linarith
  · intro c' hc'
    ext j
    have hj := congrFun hc' (Fin.natAdd 10 j)
    rw [htail c' j] at hj
    dsimp [c]; linarith

theorem O2_deg_and_pentagram_laplacian :
    V0ᵀ * V0 = G0 ∧
    (5 : ℤ) • (V0ᵀ * commSum * V0) = G0 * K_circ ∧
    K_circᵀ = -K_circ ∧
    -(K_circ * K_circ) = (5 : ℤ) • L_pent ∧
    L_pent ^ 3 - (5 : ℤ) • (L_pent ^ 2) + (5 : ℤ) • L_pent = 0 ∧
    Matrix.trace L_pent = 10 ∧
    Matrix.trace (L_pent * L_pent) = 30 ∧
    (50000 : ℚ) • (X_Q ^ 3) - (500 : ℚ) • (X_Q ^ 2) + X_Q = 0 ∧
    (∀ (m : ℕ) (r : ℝ), r ≠ 0 → (m : ℝ) * r = 10 → (m : ℝ) * r ^ 2 = 30 → r ^ 2 - 5 * r + 5 ≠ 0) := by
  have hG : V0ᵀ * V0 = G0 := by decide +kernel
  have hK : (5 : ℤ) • (V0ᵀ * commSum * V0) = G0 * K_circ := by decide +kernel
  have hKs : K_circᵀ = -K_circ := by decide +kernel
  have hL : -(K_circ * K_circ) = (5 : ℤ) • L_pent := by decide +kernel
  have hmin' : L_pent * L_pent * L_pent - (5 : ℤ) • (L_pent * L_pent) + (5 : ℤ) • L_pent = 0 := by
    decide +kernel
  have hmin : L_pent ^ 3 - (5 : ℤ) • (L_pent ^ 2) + (5 : ℤ) • L_pent = 0 := by
    have h2 : L_pent ^ 2 = L_pent * L_pent := pow_two L_pent
    have h3 : L_pent ^ 3 = L_pent * L_pent * L_pent := by rw [pow_succ, h2]
    rw [h3, h2]; exact hmin'
  have htr1 : Matrix.trace L_pent = 10 := by decide +kernel
  have htr2 : Matrix.trace (L_pent * L_pent) = 30 := by decide +kernel
  refine ⟨hG, hK, hKs, hL, hmin, htr1, htr2, ?_, ?_⟩
  · have hminQ : L_pentQ * L_pentQ * L_pentQ - (5 : ℚ) • (L_pentQ * L_pentQ) + (5 : ℚ) • L_pentQ = 0 := by
      have hpow2 : L_pentQ * L_pentQ = (L_pent * L_pent).map (Int.castRingHom ℚ) := by
        rw [L_pentQ, ← mat_map_mul]
      have hpow3 : L_pentQ * L_pentQ * L_pentQ = (L_pent * L_pent * L_pent).map (Int.castRingHom ℚ) := by
        rw [hpow2, L_pentQ, ← mat_map_mul]
      have h5a : (5 : ℚ) • (L_pentQ * L_pentQ) = ((5 : ℤ) • (L_pent * L_pent)).map (Int.castRingHom ℚ) := by
        rw [hpow2, mat_map_smul_int]; norm_num
      have h5b : (5 : ℚ) • L_pentQ = ((5 : ℤ) • L_pent).map (Int.castRingHom ℚ) := by
        rw [L_pentQ, mat_map_smul_int]; norm_num
      rw [hpow3, h5a, h5b, ← mat_map_sub, ← mat_map_add, hmin']
      ext i j; simp [Matrix.map_apply]
    have hx2 : X_Q * X_Q = (1 / 250000 : ℚ) • (L_pentQ * L_pentQ) := by
      rw [X_Q, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    have hx3 : X_Q * X_Q * X_Q = (1 / 125000000 : ℚ) • (L_pentQ * L_pentQ * L_pentQ) := by
      rw [hx2, X_Q, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    have hp2 : X_Q ^ 2 = X_Q * X_Q := pow_two X_Q
    have hp3 : X_Q ^ 3 = X_Q * X_Q * X_Q := by rw [pow_succ, hp2]
    rw [hp3, hp2, hx3, hx2, X_Q, smul_smul, smul_smul]
    norm_num
    calc (1 / 2500 : ℚ) • (L_pentQ * L_pentQ * L_pentQ) - (1 / 500 : ℚ) • (L_pentQ * L_pentQ) + (1 / 500 : ℚ) • L_pentQ
        = (1 / 2500 : ℚ) • (L_pentQ * L_pentQ * L_pentQ - (5 : ℚ) • (L_pentQ * L_pentQ) + (5 : ℚ) • L_pentQ) := by
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = 0 := by rw [hminQ, smul_zero]
  · intro m r _ h1 h2 hr
    have hmul : (m : ℝ) * r * r = 30 := by simpa [pow_two, mul_assoc] using h2
    rw [h1] at hmul
    have hr3 : r = 3 := by linarith
    rw [hr3] at hr
    norm_num at hr

theorem golden_ratio_from_quartic (l1 l2 : ℝ) (hl1 : 0 < l1) (hlt : l1 < l2)
    (hq1 : 50000 * l1 ^ 4 - 500 * l1 ^ 2 + 1 = 0)
    (hq2 : 50000 * l2 ^ 4 - 500 * l2 ^ 2 + 1 = 0) :
    (l2 / l1) ^ 2 - (l2 / l1) - 1 = 0 ∧ l2 / l1 = (1 + Real.sqrt 5) / 2 := by
  have hl2 : 0 < l2 := lt_trans hl1 hlt
  have hdiff : 0 < l2 ^ 2 - l1 ^ 2 := by nlinarith
  have hsub : (l2 ^ 2 - l1 ^ 2) * (50000 * (l2 ^ 2 + l1 ^ 2) - 500) = 0 := by
    calc (l2 ^ 2 - l1 ^ 2) * (50000 * (l2 ^ 2 + l1 ^ 2) - 500)
        = (50000 * l2 ^ 4 - 500 * l2 ^ 2 + 1) - (50000 * l1 ^ 4 - 500 * l1 ^ 2 + 1) := by ring
      _ = 0 := by rw [hq1, hq2, sub_self]
  have hsum : l2 ^ 2 + l1 ^ 2 = 1 / 100 := by
    rcases mul_eq_zero.mp hsub with h0 | h0
    · linarith
    · linarith
  have hprod : l1 ^ 2 * l2 ^ 2 = 1 / 50000 := by
    have h1 : 50000 * l1 ^ 2 * (1 / 100 - l1 ^ 2) = 1 := by
      have : 50000 * l1 ^ 2 * (1 / 100 - l1 ^ 2) - 1 = -(50000 * l1 ^ 4 - 500 * l1 ^ 2 + 1) := by ring
      linarith
    have hl2_eq : l2 ^ 2 = 1 / 100 - l1 ^ 2 := by linarith
    rw [hl2_eq]; linarith
  set r : ℝ := l2 / l1
  have hr1 : 1 < r := (one_lt_div hl1).mpr hlt
  have hr_eq : r ^ 4 - 3 * r ^ 2 + 1 = 0 := by
    have h0 : l1 ^ 4 ≠ 0 := pow_ne_zero 4 hl1.ne'
    have hnum : l2 ^ 4 - 3 * l1 ^ 2 * l2 ^ 2 + l1 ^ 4 = 0 := by
      have hid : l2 ^ 4 - 3 * l1 ^ 2 * l2 ^ 2 + l1 ^ 4 = (l2 ^ 2 + l1 ^ 2) ^ 2 - 5 * (l1 ^ 2 * l2 ^ 2) := by ring
      rw [hid, hsum, hprod]; norm_num
    rw [show r = l2 / l1 from rfl, div_pow, div_pow]
    field_simp
    linarith
  have hfac : (r ^ 2 - r - 1) * (r ^ 2 + r - 1) = 0 := by
    have : (r ^ 2 - r - 1) * (r ^ 2 + r - 1) = r ^ 4 - 3 * r ^ 2 + 1 := by ring
    rw [this, hr_eq]
  have hgold : r ^ 2 - r - 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · nlinarith
  refine ⟨hgold, ?_⟩
  have hsq : (2 * r - 1) ^ 2 = 5 := by linarith
  have hpos : 0 ≤ 2 * r - 1 := by linarith
  have hsqrt : 2 * r - 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq hpos, hsq]
  linarith

#print axioms H1_kernel_on_L10
#print axioms O2_deg_and_pentagram_laplacian
#print axioms golden_ratio_from_quartic

end Physics.Matter.SecondOrderMasses
