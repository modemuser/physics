import Mathlib
import Physics.Particles.ThreeAndFamilies

/-!
# The up-type tensor is antisymmetric

**Records:** CRY-1182, CRY-1219
**Shows:**
- `eps_bimult_exchange_and_cocycle`: for all `a, a', b, b', c : Vec8`, `eps (a + a') b = eps a b * eps a' b`, `eps a (b + b') = eps a b * eps a b'`, `eps a b * eps b a = (if pair a b % 2 = 0 then 1 else -1)`, and `eps a b * eps (a + b) c = eps a (b + c) * eps b c`.
- `up_roots_in_rl`: all `10` roots `Qp 0..4, Up 0..4` lie in `rl`, and for `p ≠ q`, `Qp p + Up q` has squared length `2` (a negative Higgs-type root) iff `(p, q)` is a pair.
- `up_tensor_cycle_product_and_antisymmetry`: on all `10` triples `p < q < r`, `M p q * M q r * M r p = -(M p r * M r q * M q p)` with `M p q ∈ {-1, 1}` for `p ≠ q`, and with `rephaseU = ![1, 1, 1, 1, -1]`, `M' p q = -M' q p` for all `p, q : Fin 5`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`.
- Explicit Frenkel–Kac parity matrix `E_fk` (as in `run 1871`), and the `5 + 5` colour-block roots `Qp, Up` at places `0..4` from `lib_batch9.py` (all `10` checked in `rl`).
- A statement about the Lie bracket's signs. What it means for a mass matrix depends on which fields are distinct (`B2 TheExchangeSignDecided`): in Setting (a) (one Weyl multiplet in `248`), Grassmann exchange on the SAME root pair relates `(Q_p, u^c_q)` to `(u^c_q, Q_p)` (`T + T^T = 0`, rank `0`); antisymmetry across.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.TheUpTypeTensorIsAntisymmetric

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)

set_option maxHeartbeats 8000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

def E_fk : Mat8 :=
  ![![1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1]]

def fkDot (a b : Vec8) : ℤ := a ⬝ᵥ (E_fk *ᵥ b)
def eps (a b : Vec8) : ℤ := if fkDot a b % 2 = 0 then 1 else -1

private lemma sign_add_mod2 (x y : ℤ) :
    (if (x + y) % 2 = 0 then (1 : ℤ) else -1) =
    (if x % 2 = 0 then 1 else -1) * (if y % 2 = 0 then 1 else -1) := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := Int.emod_two_eq_zero_or_one x
  have hy : y % 2 = 0 ∨ y % 2 = 1 := Int.emod_two_eq_zero_or_one y
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [Int.add_emod, hx, hy]

private lemma fkDot_add_left (a a' b : Vec8) : fkDot (a + a') b = fkDot a b + fkDot a' b := by
  dsimp [fkDot]; simp [add_dotProduct]

private lemma fkDot_add_right (a b b' : Vec8) : fkDot a (b + b') = fkDot a b + fkDot a b' := by
  dsimp [fkDot]; simp [Matrix.mulVec_add, dotProduct_add]

private lemma fkDot_symm_mod2 (a b : Vec8) : (fkDot a b + fkDot b a) % 2 = pair a b % 2 := by
  have hdiff : ∀ i j : Fin 8, (E_fk i j + E_fk j i - E8 i j) % 2 = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hsum : fkDot a b + fkDot b a - pair a b =
      ∑ i : Fin 8, ∑ j : Fin 8, a i * (E_fk i j + E_fk j i - E8 i j) * b j := by
    dsimp [fkDot, pair, dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_eight]
    ring
  have hzero : (fkDot a b + fkDot b a - pair a b) % 2 = 0 := by
    rw [hsum, Finset.sum_int_mod]
    have hrow : ∀ i : Fin 8, (∑ j : Fin 8, a i * (E_fk i j + E_fk j i - E8 i j) * b j) % 2 = 0 := by
      intro i
      rw [Finset.sum_int_mod]
      have hterm : ∀ j : Fin 8, (a i * (E_fk i j + E_fk j i - E8 i j) * b j) % 2 = 0 := fun j => by
        obtain ⟨k, hk⟩ := Int.dvd_iff_emod_eq_zero.mpr (hdiff i j)
        rw [hk]
        have : a i * (2 * k) * b j = 2 * (a i * k * b j) := by ring
        rw [this]
        omega
      simp [hterm]
    simp [hrow]
  omega

theorem eps_bimult_exchange_and_cocycle :
    (∀ a a' b : Vec8, eps (a + a') b = eps a b * eps a' b) ∧
    (∀ a b b' : Vec8, eps a (b + b') = eps a b * eps a b') ∧
    (∀ a b : Vec8, eps a b * eps b a = (if pair a b % 2 = 0 then 1 else -1)) ∧
    (∀ a b c : Vec8, eps a b * eps (a + b) c = eps a (b + c) * eps b c) := by
  have hl : ∀ a a' b : Vec8, eps (a + a') b = eps a b * eps a' b := fun a a' b => by
    dsimp [eps]; rw [fkDot_add_left, sign_add_mod2]
  have hr : ∀ a b b' : Vec8, eps a (b + b') = eps a b * eps a b' := fun a b b' => by
    dsimp [eps]; rw [fkDot_add_right, sign_add_mod2]
  have hex : ∀ a b : Vec8, eps a b * eps b a = (if pair a b % 2 = 0 then 1 else -1) := fun a b => by
    dsimp [eps]
    rw [← sign_add_mod2 (fkDot a b) (fkDot b a), ← Int.emod_emod (fkDot a b + fkDot b a) 2]
    have h := fkDot_symm_mod2 a b
    have h1 : (fkDot a b + fkDot b a) % 2 % 2 = (fkDot a b + fkDot b a) % 2 := by
      have hm := Int.emod_two_eq_zero_or_one (fkDot a b + fkDot b a)
      rcases hm with hm | hm <;> simp [hm]
    rw [Int.emod_emod] at *
    rw [h]
  refine ⟨hl, hr, hex, fun a b c => ?_⟩
  rw [hl a b c, hr a b c]
  ring

def Qp : Fin 5 → Vec8
  | 0 => ![0, 1, 0, 1, 1, 1, 1, 1]
  | 1 => ![1, 1, 1, 2, 2, 2, 1, 1]
  | 2 => ![1, 2, 2, 3, 3, 2, 1, 1]
  | 3 => ![0, 0, -1, -1, -1, -1, -1, 0]
  | 4 => ![0, 0, 0, 0, 0, 0, 0, 1]

def Up : Fin 5 → Vec8
  | 0 => ![0, 1, 1, 2, 1, 1, 1, 0]
  | 1 => ![1, 1, 2, 3, 2, 2, 1, 0]
  | 2 => ![1, 2, 3, 4, 3, 2, 1, 0]
  | 3 => ![0, 0, 0, 0, -1, -1, -1, -1]
  | 4 => ![0, 0, 1, 1, 0, 0, 0, 0]

theorem up_roots_in_rl :
    (∀ p : Fin 5, Qp p ∈ rl ∧ Up p ∈ rl) ∧
    (∀ p q : Fin 5, p ≠ q → pair (Qp p) (Up q) = -1 ∧ (-(Qp p + Up q)) ∈ rl) := by
  refine ⟨fun p => ?_, fun p q hpq => ?_⟩
  · fin_cases p <;> exact ⟨by decide +kernel, by decide +kernel⟩
  · fin_cases p <;> fin_cases q <;> first
      | exact absurd rfl hpq
      | (refine ⟨by decide +kernel, by decide +kernel⟩)

def M_up (p q : Fin 5) : ℤ := if p = q then 0 else eps (Qp p) (Up q)
def rephaseU : Fin 5 → ℤ := ![1, 1, 1, 1, -1]
def M_up_antisymm (p q : Fin 5) : ℤ := M_up p q * rephaseU q

theorem up_tensor_cycle_product_and_antisymmetry :
    (∀ p q r : Fin 5, p < q → q < r →
      (M_up p q * M_up q r * M_up r p) = -(M_up p r * M_up r q * M_up q p) ∧
      (M_up p q = 1 ∨ M_up p q = -1)) ∧
    (∀ p q : Fin 5, M_up_antisymm p q = -M_up_antisymm q p) := by
  refine ⟨fun p q r hpq hqr => ?_, fun p q => ?_⟩
  · fin_cases p <;> fin_cases q <;> fin_cases r <;> first
      | omega
      | exact ⟨by decide +kernel, by decide +kernel⟩
  · fin_cases p <;> fin_cases q <;> decide +kernel

#print axioms eps_bimult_exchange_and_cocycle
#print axioms up_roots_in_rl
#print axioms up_tensor_cycle_product_and_antisymmetry

end Physics.Matter.TheUpTypeTensorIsAntisymmetric
