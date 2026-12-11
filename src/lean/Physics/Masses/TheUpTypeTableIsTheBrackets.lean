import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Stack.TheStoreysWeylGroups
import Physics.Masses.TheUpTypeIsAntisymmetric
import Physics.Masses.TheZeroOfTheUpType

/-!
# M1b: The up-type table is the E8 Lie brackets (`TheUpTypeTableIsTheBrackets`, DEEP)

**Records:** CRY-1848
**Shows:**
- Cocycle & sign laws (`eps_neg_left`, `eps_neg_right`, `eps_sq`, `sgm_root_eq_neg_one`): for all `a, b : Vec8`, `eps (-a) b = eps a b`, `eps a (-b) = eps a b`, `eps a b ^ 2 = 1`, and for every `r` with `pair r r = 2`, `sgm r = -1`.
- Structure-constant antisymmetry & cyclic law (`brN_antisymm`, `eps_cyclic_sum_zero`):
- `pair a b = -1 → brN b a = -brN a b`;
- if `a + b + c = 0` with norm-2 roots, `eps a b = eps b c = eps c a`.
- **Jacobi identity** on root triples (`jacobi_root_triples` and `jacobi_cartan_triple`):
**Does not show:**
- How the Higgs field amplitudes `a, b, c` arise dynamically;
- Down-type (`QD, DC`) and lepton (`EC, LM`) bracket tables (`M3`, `run 1968`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheUpTypeTableIsTheBrackets

open Matrix
open Physics.E8.Storeys (E8)
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Masses.TheUpTypeIsAntisymmetric (upTable upThree upZeroVec)
open Physics.Masses.TheZeroOfTheUpType
  (upM upNullVec upM_det upM_mulVec_null diag_mul_upM_diag_det det_upM_add_smul_symm)

/-- Frenkel–Kac parity matrix (verbatim from `Batch15.TheUpTypeTensorIsAntisymmetric`). -/
def E_fk : Matrix (Fin 8) (Fin 8) ℤ :=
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
    intro i j; fin_cases i <;> fin_cases j <;> decide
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
    (∀ a b : Vec8, eps a b * eps b a = if pair a b % 2 = 0 then 1 else -1) ∧
    (∀ a b c : Vec8, eps a b * eps (a + b) c = eps a (b + c) * eps b c) := by
  refine ⟨fun a a' b => ?_, fun a b b' => ?_, fun a b => ?_, fun a b c => ?_⟩
  · dsimp [eps]; rw [fkDot_add_left, sign_add_mod2]
  · dsimp [eps]; rw [fkDot_add_right, sign_add_mod2]
  · dsimp [eps]; rw [← sign_add_mod2, fkDot_symm_mod2]
  · dsimp [eps]; rw [← sign_add_mod2, ← sign_add_mod2, fkDot_add_left, fkDot_add_right, add_assoc]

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
    (∀ p q : Fin 5, p ≠ q → pair (Qp p) (Up q) = -1 ∧ -(Qp p + Up q) ∈ rl) := by
  refine ⟨fun p => ?_, fun p q hpq => ?_⟩
  · fin_cases p <;> exact ⟨by decide +kernel, by decide +kernel⟩
  · fin_cases p <;> fin_cases q <;> first
      | exact absurd rfl hpq
      | exact ⟨by decide +kernel, by decide +kernel⟩

def M_up (p q : Fin 5) : ℤ := if p = q then 0 else eps (Qp p) (Up q)
def rephaseU : Fin 5 → ℤ := ![1, 1, 1, 1, -1]
def M_up_antisymm (p q : Fin 5) : ℤ := M_up p q * rephaseU q

private lemma eps_zero_left (b : Vec8) : eps 0 b = 1 := by
  have h : fkDot 0 b = 0 := by simp [fkDot]
  simp [eps, h]

private lemma eps_zero_right (a : Vec8) : eps a 0 = 1 := by
  have h : fkDot a 0 = 0 := by simp [fkDot]
  simp [eps, h]

lemma eps_sq (a b : Vec8) : eps a b * eps a b = 1 := by
  dsimp [eps]
  split_ifs <;> decide

lemma eps_val (a b : Vec8) : eps a b = 1 ∨ eps a b = -1 := by
  dsimp [eps]; split_ifs <;> simp

lemma eps_neg_left (a b : Vec8) : eps (-a) b = eps a b := by
  have h : eps (-a + a) b = eps (-a) b * eps a b := eps_bimult_exchange_and_cocycle.1 (-a) a b
  rw [neg_add_cancel, eps_zero_left] at h
  have hmul : eps (-a) b * (eps a b * eps a b) = 1 * eps a b := by
    calc eps (-a) b * (eps a b * eps a b)
        = (eps (-a) b * eps a b) * eps a b := by ring
      _ = 1 * eps a b := by rw [← h]
  rw [eps_sq, mul_one, one_mul] at hmul
  exact hmul

lemma eps_neg_right (a b : Vec8) : eps a (-b) = eps a b := by
  have h : eps a (-b + b) = eps a (-b) * eps a b := eps_bimult_exchange_and_cocycle.2.1 a (-b) b
  rw [neg_add_cancel, eps_zero_right] at h
  have hmul : eps a (-b) * (eps a b * eps a b) = 1 * eps a b := by
    calc eps a (-b) * (eps a b * eps a b)
        = (eps a (-b) * eps a b) * eps a b := by ring
      _ = 1 * eps a b := by rw [← h]
  rw [eps_sq, mul_one, one_mul] at hmul
  exact hmul

/-- The project sign function `sgm(r) := eps(r, -r)`. -/
def sgm (r : Vec8) : ℤ := eps r (-r)

lemma sgm_eq_self (r : Vec8) : sgm r = eps r r := by
  unfold sgm; exact eps_neg_right r r

private def diffM : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![ 0,  0, -3,  0,  0,  0,  0,  0],
    ![ 0,  0,  0, -3,  0,  0,  0,  0],
    ![-1,  0,  0, -3,  0,  0,  0,  0],
    ![ 0, -1, -1,  0, -3,  0,  0,  0],
    ![ 0,  0,  0, -1,  0, -3,  0,  0],
    ![ 0,  0,  0,  0, -1,  0, -3,  0],
    ![ 0,  0,  0,  0,  0, -1,  0, -3],
    ![ 0,  0,  0,  0,  0,  0, -1,  0]]

private lemma pair_sub_two_fkDot (r : Vec8) :
    pair r r - 2 * fkDot r r =
      -4 * (r 0 * r 2 + r 1 * r 3 + r 2 * r 3 + r 3 * r 4 +
            r 4 * r 5 + r 5 * r 6 + r 6 * r 7) := by
  have hM : ∀ i j : Fin 8, E8 i j - 2 * E_fk i j = diffM i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hsum : pair r r - 2 * fkDot r r =
      ∑ i : Fin 8, ∑ j : Fin 8, r i * diffM i j * r j := by
    dsimp [pair, fkDot, dotProduct, Matrix.mulVec]
    have h1 : (∑ i : Fin 8, r i * ∑ j : Fin 8, E8 i j * r j) =
        ∑ i : Fin 8, ∑ j : Fin 8, r i * (E8 i j * r j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have h2 : 2 * (∑ i : Fin 8, r i * ∑ j : Fin 8, E_fk i j * r j) =
        ∑ i : Fin 8, ∑ j : Fin 8, r i * ((2 * E_fk i j) * r j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij := hM i j
    linear_combination r i * r j * hij
  rw [hsum]
  simp only [Fin.sum_univ_eight, diffM, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- For every E8 norm-`2` vector `r` (not just the `240` enumerated roots), `sgm r = -1`. -/
theorem sgm_root_eq_neg_one (r : Vec8) (hr : pair r r = 2) : sgm r = -1 := by
  rw [sgm_eq_self]
  have hd := pair_sub_two_fkDot r
  rw [hr] at hd
  set k : ℤ := r 0 * r 2 + r 1 * r 3 + r 2 * r 3 + r 3 * r 4 +
               r 4 * r 5 + r 5 * r 6 + r 6 * r 7
  have hmod : fkDot r r % 2 = 1 := by omega
  dsimp [eps]
  simp [hmod]

private lemma pair_symm (a b : Vec8) : pair a b = pair b a := by
  have hE : ∀ i j : Fin 8, E8 i j = E8 j i := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  dsimp [pair, dotProduct, Matrix.mulVec]
  simp only [Fin.sum_univ_eight, hE]
  ring

private lemma pair_add_left (a b c : Vec8) : pair (a + b) c = pair a c + pair b c := by
  dsimp [pair]; simp [add_dotProduct]

private lemma pair_add_right (a b c : Vec8) : pair a (b + c) = pair a b + pair a c := by
  dsimp [pair]; simp [Matrix.mulVec_add, dotProduct_add]

private lemma pair_add_self (a b : Vec8) :
    pair (a + b) (a + b) = pair a a + 2 * pair a b + pair b b := by
  rw [pair_add_left, pair_add_right, pair_add_right, pair_symm b a]; ring

/-- Root-bracket structure constant `brN a b`: `eps a b` when `pair a b = -1` (`a + b` is a root),
and `0` otherwise. -/
def brN (a b : Vec8) : ℤ := if pair a b = -1 then eps a b else 0

lemma brN_eq_eps {a b : Vec8} (h : pair a b = -1) : brN a b = eps a b := by
  simp [brN, h]

lemma brN_eq_zero {a b : Vec8} (h : pair a b ≠ -1) : brN a b = 0 := by
  simp [brN, h]

/-- Antisymmetry of the E8 root bracket: `brN b a = -brN a b` for all `a, b : Vec8`. -/
theorem brN_antisymm (a b : Vec8) : brN b a = -brN a b := by
  by_cases h : pair a b = -1
  · have hba : pair b a = -1 := by rw [pair_symm]; exact h
    rw [brN_eq_eps hba, brN_eq_eps h]
    have hex := eps_bimult_exchange_and_cocycle.2.2.1 a b
    have hmod : pair a b % 2 ≠ 0 := by rw [h]; decide
    simp only [hmod, ↓reduceIte] at hex
    rcases eps_val a b with ha | ha <;> rcases eps_val b a with hb | hb <;>
      simp [ha, hb] at hex ⊢
  · have hba : pair b a ≠ -1 := by rw [pair_symm]; exact h
    rw [brN_eq_zero hba, brN_eq_zero h, neg_zero]

/-- On any root triple `a + b + c = 0` (`pair = 2`), the three cyclic Chevalley signs coincide. -/
theorem eps_cyclic_sum_zero {a b c : Vec8}
    (ha : pair a a = 2) (hb : pair b b = 2) (hc : pair c c = 2)
    (hsum : a + b + c = 0) :
    eps a b = eps b c ∧ eps b c = eps c a := by
  have hc_eq : c = -(a + b) := by
    have := eq_neg_of_add_eq_zero_right hsum
    exact this
  have hneg : ∀ x : Vec8, pair (-x) (-x) = pair x x := by
    intro x
    dsimp [pair]
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hab_p : pair a b = -1 := by
    have hp : pair c c = pair (a + b) (a + b) := by rw [hc_eq, hneg]
    rw [hc, pair_add_self, ha, hb] at hp
    omega
  have step : ∀ x y z : Vec8, pair y y = 2 → pair x y = -1 → x + y + z = 0 → eps y z = eps x y := by
    intro x y z hy hxy hxyz
    have hz : z = -(x + y) := eq_neg_of_add_eq_zero_right hxyz
    rw [hz, eps_neg_right, eps_bimult_exchange_and_cocycle.2.1]
    have hyy : eps y y = -1 := by rw [← sgm_eq_self]; exact sgm_root_eq_neg_one y hy
    have hex : eps x y * eps y x = -1 := by
      have := eps_bimult_exchange_and_cocycle.2.2.1 x y
      have hm : pair x y % 2 ≠ 0 := by rw [hxy]; decide
      simpa [hm] using this
    have hyx : eps y x = -eps x y := by
      rcases eps_val x y with h1 | h1 <;> rcases eps_val y x with h2 | h2 <;>
        simp [h1, h2] at hex ⊢
    rw [hyx, hyy]; ring
  have hbc_sum : b + c + a = 0 := by
    calc b + c + a = a + b + c := by abel
      _ = 0 := hsum
  have hca_sum : c + a + b = 0 := by
    calc c + a + b = a + b + c := by abel
      _ = 0 := hsum
  have hbc_p : pair b c = -1 := by
    have ha_eq : a = -(b + c) := eq_neg_of_add_eq_zero_right hbc_sum
    have hp : pair a a = pair (b + c) (b + c) := by rw [ha_eq, hneg]
    rw [ha, pair_add_self, hb, hc] at hp; omega
  have h1 : eps b c = eps a b := step a b c hb hab_p hsum
  have h2 : eps c a = eps b c := step b c a hc hbc_p hbc_sum
  exact ⟨h1.symm, h2.symm⟩

private lemma jacobi_case_ab_zero (a b c : Vec8)
    (hab : pair a b = 0) (hbc : pair b c = -1) (hca : pair c a = -1) :
    brN a (b + c) * brN b c + brN b (c + a) * brN c a + brN c (a + b) * brN a b = 0 := by
  have h1 : pair a (b + c) = -1 := by rw [pair_add_right, hab, pair_symm a c, hca]; omega
  have h2 : pair b (c + a) = -1 := by rw [pair_add_right, hbc, pair_symm b a, hab]; omega
  have h3 : pair c (a + b) ≠ -1 := by
    rw [pair_add_right, hca, pair_symm c b, hbc]; omega
  rw [brN_eq_eps h1, brN_eq_eps hbc, brN_eq_eps h2, brN_eq_eps hca, brN_eq_zero h3, zero_mul,
      add_zero]
  have hcoc1 : eps a b * eps (a + b) c = eps a (b + c) * eps b c :=
    eps_bimult_exchange_and_cocycle.2.2.2 a b c
  have hcoc2 : eps b a * eps (b + a) c = eps b (a + c) * eps a c :=
    eps_bimult_exchange_and_cocycle.2.2.2 b a c
  have hba_eq : eps b a = eps a b := by
    have hex := eps_bimult_exchange_and_cocycle.2.2.1 a b
    have hm : pair a b % 2 = 0 := by rw [hab]; decide
    simp only [hm, ↓reduceIte] at hex
    rcases eps_val a b with h1 | h1 <;> rcases eps_val b a with h2 | h2 <;>
      simp [h1, h2] at hex ⊢
  have hca_eq : eps c a = -eps a c := by
    have hex := eps_bimult_exchange_and_cocycle.2.2.1 c a
    have hm : pair c a % 2 ≠ 0 := by rw [hca]; decide
    simp only [hm, ↓reduceIte] at hex
    rcases eps_val c a with h1 | h1 <;> rcases eps_val a c with h2 | h2 <;>
      simp [h1, h2] at hex ⊢
  rw [show c + a = a + c from add_comm c a, hca_eq]
  have hprod : eps b (a + c) * eps a c = eps a (b + c) * eps b c := by
    rw [← hcoc2, show b + a = a + b from add_comm b a, hba_eq, hcoc1]
  linarith

/-- **Jacobi identity** on any four E8 roots `a, b, c, a + b + c` (zero enumeration). -/
theorem jacobi_root_triples {a b c : Vec8}
    (ha : pair a a = 2) (hb : pair b b = 2) (hc : pair c c = 2)
    (hd : pair (a + b + c) (a + b + c) = 2)
    (hab : pair a b = -1 ∨ pair a b = 0 ∨ pair a b = 1)
    (hbc : pair b c = -1 ∨ pair b c = 0 ∨ pair b c = 1)
    (hca : pair c a = -1 ∨ pair c a = 0 ∨ pair c a = 1) :
    brN a (b + c) * brN b c + brN b (c + a) * brN c a + brN c (a + b) * brN a b = 0 := by
  have hsum_pair : pair a b + pair b c + pair c a = -2 := by
    have h1 := pair_add_self (a + b) c
    have h2 := pair_add_self a b
    have h3 := pair_add_left a b c
    rw [hd, h2, ha, hb, hc, h3, pair_symm a c] at h1
    omega
  rcases hab with h0 | h0 | h0 <;> rcases hbc with h1 | h1 | h1 <;> rcases hca with h2 | h2 | h2 <;>
    try omega
  · exact jacobi_case_ab_zero c a b h2 h0 h1 |>.symm.trans (by ring) |> Eq.symm
  · have := jacobi_case_ab_zero b c a h1 h2 h0
    linarith
  · exact jacobi_case_ab_zero a b c h0 h1 h2

/-- Cartan-part Jacobi vanishing on any root triple `a + b + c = 0`. -/
theorem jacobi_cartan_triple {a b c : Vec8}
    (ha : pair a a = 2) (hb : pair b b = 2) (hc : pair c c = 2)
    (hsum : a + b + c = 0) :
    (brN b c * sgm a) • a + (brN c a * sgm b) • b + (brN a b * sgm c) • c = 0 := by
  have hneg : ∀ x : Vec8, pair (-x) (-x) = pair x x := by
    intro x
    dsimp [pair]
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hab : pair a b = -1 := by
    have hp : pair c c = pair (a + b) (a + b) := by
      rw [eq_neg_of_add_eq_zero_right hsum, hneg]
    rw [hc, pair_add_self, ha, hb] at hp; omega
  have hbca : b + c + a = 0 := by rw [← hsum]; abel
  have hcab : c + a + b = 0 := by rw [← hsum]; abel
  have hbc : pair b c = -1 := by
    have hp : pair a a = pair (b + c) (b + c) := by
      rw [eq_neg_of_add_eq_zero_right hbca, hneg]
    rw [ha, pair_add_self, hb, hc] at hp; omega
  have hca : pair c a = -1 := by
    have hp : pair b b = pair (c + a) (c + a) := by
      rw [eq_neg_of_add_eq_zero_right hcab, hneg]
    rw [hb, pair_add_self, hc, ha] at hp; omega
  obtain ⟨h1, h2⟩ := eps_cyclic_sum_zero ha hb hc hsum
  rw [brN_eq_eps hbc, brN_eq_eps hca, brN_eq_eps hab,
      sgm_root_eq_neg_one a ha, sgm_root_eq_neg_one b hb, sgm_root_eq_neg_one c hc,
      ← h2, ← h1]
  have hf : (eps a b * -1) • a + (eps a b * -1) • b + (eps a b * -1) • c =
      (eps a b * -1) • (a + b + c) := by
    simp only [smul_add]
  rw [hf, hsum, smul_zero]

/-- The unordered-pair index `Fin 5 → Fin 5 → Fin 10` matching `Batch29.upTable`. -/
def joinPairIdx (p q : Fin 5) : Fin 10 :=
  if p = 0 then
    if q = 1 then 0 else if q = 2 then 1 else if q = 3 then 2 else 3
  else if p = 1 then
    if q = 0 then 0 else if q = 2 then 4 else if q = 3 then 5 else 6
  else if p = 2 then
    if q = 0 then 1 else if q = 1 then 4 else if q = 3 then 7 else 8
  else if p = 3 then
    if q = 0 then 2 else if q = 1 then 5 else if q = 2 then 7 else 9
  else
    if q = 0 then 3 else if q = 1 then 6 else if q = 2 then 8 else 9

/-- The `10` ordered upper pairs `(p, q)` (`p < q`) indexing the antisymmetric up-type five-bar. -/
def joinPair (k : Fin 10) : Fin 5 × Fin 5 :=
  match k with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

/-- The `10` Higgs-type joining roots `-(Qp p + Up q)` for `p < q`. -/
def joinRoots (k : Fin 10) : Vec8 :=
  -(Qp (joinPair k).1 + Up (joinPair k).2)

/-- Every joining root `joinRoots k` lies in `ThreeAndFamilies.rl`, and `Qp p + Up q` pairs to `-1` for `p ≠ q`. -/
theorem joinRoots_in_rl :
    (∀ k : Fin 10, joinRoots k ∈ rl) ∧
    (∀ p q : Fin 5, p ≠ q → pair (Qp p) (Up q) = -1 ∧ -(Qp p + Up q) ∈ rl) := by
  refine ⟨fun k => ?_, fun p q hpq => up_roots_in_rl.2 p q hpq⟩
  fin_cases k <;> exact (up_roots_in_rl.2 _ _ (by decide)).2

private lemma joinPair_idx_upper (k : Fin 10) :
    joinPairIdx (joinPair k).1 (joinPair k).2 = k ∧
    joinPairIdx (joinPair k).2 (joinPair k).1 = k ∧
    (joinPair k).1 < (joinPair k).2 := by
  fin_cases k <;> decide

/-- Raw Lie-bracket Yukawa entry between `Q_p` and `u^c_q` with `rephaseU p` on `Q`
(`eps(Qp p, Up q) * sgm(-(Qp p + Up q))` when `p ≠ q`, multiplied by `rephaseU p * phi(-(Qp p + Up q))`). -/
def bracketUp5Raw (phi : Vec8 → ℚ) (p q : Fin 5) : ℚ :=
  if p = q then 0
  else ((brN (Qp p) (Up q) * sgm (-(Qp p + Up q))) : ℚ) *
         (rephaseU p : ℚ) * phi (-(Qp p + Up q))

/-- Sign-stripped pure bracket table (`phi ≡ 1`) with `Q`-rephasing matches `Batch29.upTable (fun _ => 1)`
identically on all `25` entries. -/
theorem bracketUp5_unit_eq_upTable (p q : Fin 5) :
    bracketUp5Raw (fun _ => 1) p q = upTable (fun _ => 1) p q := by
  by_cases hpq : p = q
  · subst hpq; fin_cases p <;> rfl
  · have hpair : pair (Qp p) (Up q) = -1 := (up_roots_in_rl.2 p q hpq).1
    have hnorm : pair (-(Qp p + Up q)) (-(Qp p + Up q)) = 2 := by
      fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | decide +kernel
    simp only [bracketUp5Raw, hpq, ↓reduceIte, brN_eq_eps hpair, sgm_root_eq_neg_one _ hnorm]
    fin_cases p <;> fin_cases q <;> first
      | exact absurd rfl hpq
      | (dsimp [upTable, eps, fkDot, Qp, Up, E_fk, rephaseU, dotProduct, Matrix.mulVec]; decide +kernel)

private lemma upTable_factor (h : Fin 10 → ℚ) (p q : Fin 5) :
    upTable h p q = upTable (fun _ => 1) p q * h (joinPairIdx p q) := by
  fin_cases p <;> fin_cases q <;> simp [upTable, joinPairIdx]

private lemma phi_neg_Qp_Up (phi : Vec8 → ℚ)
    (hsym : ∀ p q : Fin 5, p < q → phi (-(Qp q + Up p)) = phi (-(Qp p + Up q)))
    (p q : Fin 5) (hpq : p ≠ q) :
    phi (-(Qp p + Up q)) = phi (joinRoots (joinPairIdx p q)) := by
  fin_cases p <;> fin_cases q <;> first
    | exact absurd rfl hpq
    | rfl
    | exact hsym _ _ (by decide)

/-- With symmetric pair amplitudes (`phi (-(Qp q + Up p)) = phi (-(Qp p + Up q))`), the
raw E8 Lie-bracket Yukawa table `bracketUp5Raw phi` equals `Batch29.upTable (fun k => phi (joinRoots k))`
on all `25` pairs `(p, q)`. -/
theorem bracketUp5Raw_eq_upTable (phi : Vec8 → ℚ)
    (hsym : ∀ p q : Fin 5, p < q → phi (-(Qp q + Up p)) = phi (-(Qp p + Up q)))
    (p q : Fin 5) :
    bracketUp5Raw phi p q = upTable (fun k => phi (joinRoots k)) p q := by
  by_cases hpq : p = q
  · subst hpq; fin_cases p <;> rfl
  · have hunit := bracketUp5_unit_eq_upTable p q
    have hcoeff :
        bracketUp5Raw phi p q =
          bracketUp5Raw (fun _ => 1) p q * phi (-(Qp p + Up q)) := by
      simp [bracketUp5Raw, hpq]
    rw [hcoeff, hunit, phi_neg_Qp_Up phi hsym p q hpq]
    exact (upTable_factor (fun k => phi (joinRoots k)) p q).symm

/-- Restricting the E8 Lie-bracket Yukawa table to the three families `{0, 1, 2}`
(representing `{1, 2, 3}` off `{4, X}`) reproduces `M1.upM` (`TheZeroOfTheUpType.upM`). -/
theorem bracketUp3_eq_upM (phi : Vec8 → ℚ)
    (hsym : ∀ p q : Fin 5, p < q → phi (-(Qp q + Up p)) = phi (-(Qp p + Up q)))
    (i j : Fin 3) :
    bracketUp5Raw phi i.castSucc.castSucc j.castSucc.castSucc =
      upM (phi (joinRoots 4)) (phi (joinRoots 1)) (phi (joinRoots 0)) i j := by
  rw [bracketUp5Raw_eq_upTable phi hsym]
  fin_cases i <;> fin_cases j <;> rfl

/-- Zero determinant for the three-generation E8 Lie-bracket Yukawa block (`M1`). -/
theorem bracketUp3_det_zero (phi : Vec8 → ℚ)
    (hsym : ∀ p q : Fin 5, p < q → phi (-(Qp q + Up p)) = phi (-(Qp p + Up q))) :
    (Matrix.of fun i j : Fin 3 =>
      bracketUp5Raw phi i.castSucc.castSucc j.castSucc.castSucc).det = 0 := by
  have hmat :
      (Matrix.of fun i j : Fin 3 =>
        bracketUp5Raw phi i.castSucc.castSucc j.castSucc.castSucc) =
      upM (phi (joinRoots 4)) (phi (joinRoots 1)) (phi (joinRoots 0)) := by
    ext i j; exact bracketUp3_eq_upM phi hsym i j
  rw [hmat]
  exact upM_det _ _ _

/-- Diagonal rescaling preserves zero determinant on the three-generation E8 Lie-bracket Yukawa block. -/
theorem bracketUp3_diag_det_zero (phi : Vec8 → ℚ)
    (hsym : ∀ p q : Fin 5, p < q → phi (-(Qp q + Up p)) = phi (-(Qp p + Up q)))
    (dL dR : Fin 3 → ℚ) :
    (Matrix.diagonal dL *
      Matrix.of (fun i j : Fin 3 => bracketUp5Raw phi i.castSucc.castSucc j.castSucc.castSucc) *
      Matrix.diagonal dR).det = 0 := by
  have hmat :
      Matrix.of (fun i j : Fin 3 =>
        bracketUp5Raw phi i.castSucc.castSucc j.castSucc.castSucc) =
      upM (phi (joinRoots 4)) (phi (joinRoots 1)) (phi (joinRoots 0)) := by
    ext i j; exact bracketUp3_eq_upM phi hsym i j
  rw [hmat]
  exact diag_mul_upM_diag_det _ _ _ dL dR

/-- Symmetric perturbation determinant formula on the three-generation E8 Lie-bracket Yukawa block. -/
theorem bracketUp3_symm_perturbation (phi : Vec8 → ℚ)
    (hsym : ∀ p q : Fin 5, p < q → phi (-(Qp q + Up p)) = phi (-(Qp p + Up q)))
    (S : Matrix (Fin 3) (Fin 3) ℚ) (hS : Sᵀ = S) (t : ℚ) :
    (Matrix.of (fun i j : Fin 3 => bracketUp5Raw phi i.castSucc.castSucc j.castSucc.castSucc) +
      t • S).det =
    t * (upNullVec (phi (joinRoots 4)) (phi (joinRoots 1)) (phi (joinRoots 0)) ⬝ᵥ
         (S *ᵥ upNullVec (phi (joinRoots 4)) (phi (joinRoots 1)) (phi (joinRoots 0)))) +
      t ^ 3 * S.det := by
  have hmat :
      Matrix.of (fun i j : Fin 3 =>
        bracketUp5Raw phi i.castSucc.castSucc j.castSucc.castSucc) =
      upM (phi (joinRoots 4)) (phi (joinRoots 1)) (phi (joinRoots 0)) := by
    ext i j; exact bracketUp3_eq_upM phi hsym i j
  rw [hmat]
  exact det_upM_add_smul_symm _ _ _ t S hS

/-- Explicit witness on the project's E8 roots:
`(Qp 0, Up 1, joinRoots 0) ∈ rl^3` sum to zero, satisfy the Cartan Jacobi identity,
and produce a nonzero `5`-entry (`(0, 1)`) while keeping `det = 0`. -/
theorem witness_bracket_up_table :
    Qp 0 ∈ rl ∧ Up 1 ∈ rl ∧ joinRoots 0 ∈ rl ∧
    Qp 0 + Up 1 + joinRoots 0 = 0 ∧
    (brN (Up 1) (joinRoots 0) * sgm (Qp 0)) • Qp 0 +
      (brN (joinRoots 0) (Qp 0) * sgm (Up 1)) • Up 1 +
      (brN (Qp 0) (Up 1) * sgm (joinRoots 0)) • joinRoots 0 = 0 ∧
    bracketUp5Raw (fun _ => 5) 0 1 = 5 ∧
    (Matrix.of fun i j : Fin 3 =>
      bracketUp5Raw (fun _ => 5) i.castSucc.castSucc j.castSucc.castSucc).det = 0 := by
  have hq : Qp 0 ∈ rl := (up_roots_in_rl.1 0).1
  have hu : Up 1 ∈ rl := (up_roots_in_rl.1 1).2
  have hj : joinRoots 0 ∈ rl := joinRoots_in_rl.1 0
  have hsum : Qp 0 + Up 1 + joinRoots 0 = 0 := by
    dsimp [joinRoots, joinPair]; abel
  have hpq : pair (Qp 0) (Qp 0) = 2 := by decide +kernel
  have hpu : pair (Up 1) (Up 1) = 2 := by decide +kernel
  have hpj : pair (joinRoots 0) (joinRoots 0) = 2 := by
    dsimp [joinRoots, joinPair]; decide +kernel
  have hjac := jacobi_cartan_triple hpq hpu hpj hsum
  have hval : bracketUp5Raw (fun _ => 5) 0 1 = 5 := by
    have h01 : bracketUp5Raw (fun _ => 1) 0 1 = 1 := by
      rw [bracketUp5_unit_eq_upTable]; rfl
    simp only [bracketUp5Raw] at h01 ⊢
    norm_num at h01 ⊢
    nlinarith
  have hdet := bracketUp3_det_zero (fun _ => 5) (fun _ _ _ => rfl)
  exact ⟨hq, hu, hj, hsum, hjac, hval, hdet⟩

#print axioms sgm_root_eq_neg_one
#print axioms brN_antisymm
#print axioms eps_cyclic_sum_zero
#print axioms jacobi_root_triples
#print axioms jacobi_cartan_triple
#print axioms joinRoots_in_rl
#print axioms bracketUp5_unit_eq_upTable
#print axioms bracketUp5Raw_eq_upTable
#print axioms bracketUp3_eq_upM
#print axioms bracketUp3_det_zero
#print axioms bracketUp3_diag_det_zero
#print axioms bracketUp3_symm_perturbation
#print axioms witness_bracket_up_table

end Physics.Masses.TheUpTypeTableIsTheBrackets