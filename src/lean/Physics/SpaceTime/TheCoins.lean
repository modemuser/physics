import Mathlib
import Physics.E8.Basic

/-!
# The four-link and eight-link coins

**Records:** CRY-1062
**Shows:**
- `C4_int_sq`, `C4_int_iso`, `C4_sq`, `C4_iso`, `C4_det`, `C4_eq_neg_sN4`, `N4 norm`: for four links (`G4 = 1 - J_4`), `2 C4` satisfies `(2 C4)^2 = 4 • 1` and preserves `G4` over `ℤ`; over `ℚ`, `C4^2 = 1`, `C4ᵀ * G4 * C4 = G4`, `det C4 = -1`, `⟨N4, N4⟩ = -12`, and `C4 *ᵥ e_k = (1/2) • N4 - e_k = -s_{N4}(e_k)`.
- `S8_int_sq`, `S8_int_iso`, `S8_sq`, `S8_iso`, `S8_det`, `S8_eq_neg_sN8`, `N8 norm`, `G8_sig_7_1`: for eight links (`G8 = 1 - J_8`), `4 S8` satisfies `(4 S8)^2 = 16 • 1` and preserves `G8` over `ℤ`; over `ℚ`, `S8^2 = 1`, `S8ᵀ * G8 * S8 = G8`, `det S8 = -1`, `⟨N8, N8⟩ = -56`, `S8 *ᵥ e_k = (1/4) • N8 - e_k =.
- `S8_intertwines_C4`: with the symmetric embedding `E : Matrix (Fin 8) (Fin 4) ℚ` sending `u ↦ (u, u)`, `S8 * E = E * C4` (and `S8` acts as `-1` on the antisymmetric `(u, -u)` sector, `S8_antisym`).
**Does not show:**
- The link Gram matrix `1 - J` on `4` and `8` links (`<n_i, n_i> = 0`, `<n_i, n_j> = -1` for `i ≠ j`).
- Embedding of `G4` and `G8` inside `E12` and `E16` (see `FourTicksOnTheRoots` and `E8k_UnimodularBasis`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheCoins

set_option maxHeartbeats 1000000

open Matrix

/-- Four-link Gram `G4_int = 1 - J_4` over `ℤ`. -/
def G4_int : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i = j then 0 else -1
/-- Denominator-cleared coin `2 C4 = J_4 - 2 I_4` over `ℤ`. -/
def C4_int : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i = j then -1 else 1

def G4 : Matrix (Fin 4) (Fin 4) ℚ := G4_int.map (Int.castRingHom ℚ)
def C4 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => if i = j then (-1 / 2 : ℚ) else (1 / 2 : ℚ)
def N4 : Fin 4 → ℚ := fun _ => 1
def pair4 (u v : Fin 4 → ℚ) : ℚ := u ⬝ᵥ (G4 *ᵥ v)

/-- Reflection `s_{N4} v = v - (2 ⟨v, N4⟩ / ⟨N4, N4⟩) N4`. -/
def sN4 (v : Fin 4 → ℚ) : Fin 4 → ℚ := v - (2 * pair4 v N4 / pair4 N4 N4) • N4

theorem C4_int_sq : C4_int * C4_int = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide +kernel

theorem C4_int_iso : C4_intᵀ * G4_int * C4_int = (4 : ℤ) • G4_int := by
  decide +kernel

theorem C4_sq : C4 * C4 = 1 := by decide +kernel

theorem C4_iso : C4ᵀ * G4 * C4 = G4 := by decide +kernel

theorem N4_norm : pair4 N4 N4 = -12 := by decide +kernel

theorem C4_eq_neg_sN4 (k : Fin 4) :
    let ek : Fin 4 → ℚ := fun i => if i = k then 1 else 0
    C4 *ᵥ ek = (1 / 2 : ℚ) • N4 - ek ∧ C4 *ᵥ ek = -sN4 ek := by
  fin_cases k <;> refine ⟨by decide +kernel, by decide +kernel⟩

private def B4_chg : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, -1, -1, -1;
     1,  1,  0,  0;
     1,  0,  1,  0;
     1,  0,  0,  1]

private def B4_inv : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1/4,  1/4,  1/4,  1/4;
    -1/4,  3/4, -1/4, -1/4;
    -1/4, -1/4,  3/4, -1/4;
    -1/4, -1/4, -1/4,  3/4]

private def D4_diag : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal ![1, -1, -1, -1]

theorem C4_det : C4.det = -1 := by
  have hb : B4_chg * B4_inv = 1 := by decide +kernel
  have hc : B4_inv * C4 * B4_chg = D4_diag := by decide +kernel
  have hd : B4_chg.det * B4_inv.det = 1 := by
    rw [← Matrix.det_mul, hb, Matrix.det_one]
  have h1 : B4_inv.det * C4.det * B4_chg.det = D4_diag.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hc]
  have hdd : D4_diag.det = -1 := by
    rw [D4_diag, Matrix.det_diagonal]; norm_num [Fin.prod_univ_four]
  nlinarith

/-- Eight-link Gram `G8_int = 1 - J_8` over `ℤ`. -/
def G8_int : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i = j then 0 else -1
/-- Denominator-cleared coin `4 S8 = J_8 - 4 I_8` over `ℤ`. -/
def S8_int : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => if i = j then -3 else 1

def G8 : Matrix (Fin 8) (Fin 8) ℚ := G8_int.map (Int.castRingHom ℚ)
def S8 : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j => if i = j then (-3 / 4 : ℚ) else (1 / 4 : ℚ)
def N8 : Fin 8 → ℚ := fun _ => 1
def pair8 (u v : Fin 8 → ℚ) : ℚ := u ⬝ᵥ (G8 *ᵥ v)

/-- Reflection `s_{N8} v = v - (2 ⟨v, N8⟩ / ⟨N8, N8⟩) N8`. -/
def sN8 (v : Fin 8 → ℚ) : Fin 8 → ℚ := v - (2 * pair8 v N8 / pair8 N8 N8) • N8

theorem S8_int_sq : S8_int * S8_int = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

theorem S8_int_iso : S8_intᵀ * G8_int * S8_int = (16 : ℤ) • G8_int := by
  decide +kernel

theorem S8_sq : S8 * S8 = 1 := by decide +kernel

theorem S8_iso : S8ᵀ * G8 * S8 = G8 := by decide +kernel

theorem N8_norm : pair8 N8 N8 = -56 := by decide +kernel

theorem S8_eq_neg_sN8 (k : Fin 8) :
    let ek : Fin 8 → ℚ := fun i => if i = k then 1 else 0
    S8 *ᵥ ek = (1 / 4 : ℚ) • N8 - ek ∧ S8 *ᵥ ek = -sN8 ek := by
  fin_cases k <;> refine ⟨by decide +kernel, by decide +kernel⟩

private def B8_chg : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j =>
    if j.1 = 0 then 1
    else if i.1 = 0 then -1
    else if i = j then 1 else 0

private def B8_inv : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.of fun i j =>
    if i.1 = 0 then (1 / 8 : ℚ)
    else if i = j then (7 / 8 : ℚ)
    else (-1 / 8 : ℚ)

private def D8_diag : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.diagonal ![1, -1, -1, -1, -1, -1, -1, -1]

theorem S8_det : S8.det = -1 := by
  have hb : B8_chg * B8_inv = 1 := by decide +kernel
  have hc : B8_inv * S8 * B8_chg = D8_diag := by decide +kernel
  have hd : B8_chg.det * B8_inv.det = 1 := by
    rw [← Matrix.det_mul, hb, Matrix.det_one]
  have h1 : B8_inv.det * S8.det * B8_chg.det = D8_diag.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hc]
  have hdd : D8_diag.det = -1 := by
    rw [D8_diag, Matrix.det_diagonal]; norm_num [Fin.prod_univ_eight]
  nlinarith

theorem G8_sig_7_1 :
    (∀ x : Fin 8 → ℚ, pair8 x x = (∑ i : Fin 8, x i ^ 2) - (∑ i : Fin 8, x i) ^ 2) ∧
    (∀ x : Fin 8 → ℚ, (∑ i : Fin 8, x i) = 0 → x ≠ 0 → 0 < pair8 x x) ∧
    pair8 N8 N8 < 0 := by
  have hquad : ∀ x : Fin 8 → ℚ, pair8 x x = (∑ i : Fin 8, x i ^ 2) - (∑ i : Fin 8, x i) ^ 2 := by
    intro x
    unfold pair8 G8 G8_int
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Fin.sum_univ_eight]
    norm_num [Fin.ext_iff]
    ring
  refine ⟨hquad, ?_, by rw [N8_norm]; norm_num⟩
  intro x hsum hx
  rw [hquad x, hsum]
  simp only [sq, mul_zero, sub_zero]
  have hne : ∃ i : Fin 8, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  have hle : x i₀ * x i₀ ≤ ∑ i : Fin 8, x i * x i :=
    Finset.single_le_sum (fun i _ => mul_self_nonneg (x i)) (Finset.mem_univ i₀)
  have hpos : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
  linarith

/-- Symmetric embedding `E : Matrix (Fin 8) (Fin 4) ℚ` sending `u ↦ (u, u)`. -/
def symEmbed : Matrix (Fin 8) (Fin 4) ℚ :=
  Matrix.of fun i j => if i.1 % 4 = j.1 then 1 else 0

/-- Antisymmetric embedding `A : Matrix (Fin 8) (Fin 4) ℚ` sending `u ↦ (u, -u)`. -/
def antiEmbed : Matrix (Fin 8) (Fin 4) ℚ :=
  Matrix.of fun i j => if i.1 % 4 = j.1 then (if i.1 < 4 then 1 else -1) else 0

theorem S8_intertwines_C4 : S8 * symEmbed = symEmbed * C4 := by
  decide +kernel

theorem S8_antisym : S8 * antiEmbed = -antiEmbed := by
  decide +kernel

#print axioms C4_int_sq
#print axioms C4_int_iso
#print axioms C4_sq
#print axioms C4_iso
#print axioms N4_norm
#print axioms C4_eq_neg_sN4
#print axioms C4_det
#print axioms S8_int_sq
#print axioms S8_int_iso
#print axioms S8_sq
#print axioms S8_iso
#print axioms N8_norm
#print axioms S8_eq_neg_sN8
#print axioms S8_det
#print axioms G8_sig_7_1
#print axioms S8_intertwines_C4
#print axioms S8_antisym

end Physics.SpaceTime.TheCoins
