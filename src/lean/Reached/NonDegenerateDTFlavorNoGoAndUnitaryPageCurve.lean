import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.StandardModelBase
import Physics.Particles.ThreeGenerations
import Physics.Particles.WeinbergAngle
import Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
import Reached.QuaternionicE1GravityAndHorizonWalk
import Reached.E10Symmetric126YukawaAndPetersonSupertrace

/-!
# Non-Degenerate `Z_6 x Z_7` Doublet-Triplet Winner `W = (1, 1, 0, 6, 3)`, Universal Abelian Seesaw No-Go, `C_{SO(10)}(G_{SM}) = T^2` & `E_{10}` `l = 1` Flux No-Gos, and Unitary Free-Fermion Peschel Page Curve (`W6-1`, `W6-2`, `W6-3`)

**Records:** CRY-157, CRY-179, CRY-460, CRY-470
**Shows:**
- **§1 Non-Degenerate `Z_6 x Z_7` Doublet-Triplet Winner `W = (1, 1, 0, 6, 3)` + `A_2` Flavon `phi = (0, -1, -1)` & Universal Abelian `n_R = 2 n_f` Seesaw No-Go (`W6-1`, `CRY-157`, `CRY-460`):**
- Exact integral dual coweight `wZ7Dual = ![48, 72, 96, 144, 119, 93, 67, 35]` generating `W = (1, 1, 0, 6, 3) mod 7` (`E8lit *ᵥ wZ7Dual = ![0, 0, 0, 1, 1, 0, 6, 3]`), plus `E_9` closing-node extension `W9_Z7` with `w_8 = 0` obeying `W9_Z7 . delta9 = 35 === 0 (mod 7)` and `kacS6 .
- Exact zero-mode doublet-triplet splitting: `(0, 0) = smGauge8` (`0` leptoquarks, `0` non-SM `slab5`, `0` `A_3` roots), summed `q_1 = 1` sector counts `= 48` (chiral `copy1..3` count), summed `q_1 = 3` sector counts `= 32` (vectorlike `copy4 ++ (-copy4)` count), and `(4, 0)` holds `5` roots: `1 H_u + 1 H_d` (`4` Higgs.
- Exact all-orders `dim-4` and massive-KK `dim-5` proton stability under `phiA2 = (0,0,0,0,0,0,-1,-1)`: `P_F(phiA2) = +1` (universal `dim-4` RPV non-vanishing alongside `Fintype.card = 84`) and `q_1(phiA2) = 0` keeps all `18` `(0, 0)` KK Dirac pairs exclusively `T_{m2} Tbar_{p2} / T_{p2} Tbar_{m2}` with `0` `T_{m2} <->.
- Strictly pairwise distinct diagonal generation-pair charges `q_2(1,1), q_2(2,2), q_2(3,3) mod 7`, yielding `L_u = 1, L_d = 4` alignment (`s_9 = 2, w_9 = 5`), 3-scale FN powers `(2, 1, 0)` (`fnMatZ7 = !![2, 3, 1; 3, 1, 3; 1, 3, 0]`), and `L_M = 1` Majorana texture `mrMatZ7`.
**Does not show:**
- Dynamical vacuum selection of the `Z_6 x Z_7` Wilson line or `<phiA2>` VEV scale, dynamical backreaction `v(x, t)` from `<T_{mu nu}>`, full `O(1)` 3-angle PMNS mixing (which requires going beyond a single abelian flavon by §1's no-go), and comparisons with measured physical constants are NOT shown here.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/DarkEnergyHiggsGenerationsAndQuantumDarwinism, Reached/E10Symmetric126YukawaAndPetersonSupertrace, Reached/NonDegenerateDTFlavorNoGoAndUnitaryPageCurve,.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Reached/CasiniBekensteinSecondLawAndHolography, Reached/NonDegenerateDTFlavorNoGoAndUnitaryPageCurve] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Particles/KKProtonStabilitySpin8PeriodicityAndBianchi, Reached/NonDegenerateDTFlavorNoGoAndUnitaryPageCurve, Reached/Why3Plus1HuygensProtonBaryogenesisAndDarkMatter,.
**Rests on:** none (mathematics only)
-/

namespace Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve

open Matrix BigOperators Filter Topology Set
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair
open Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.Core
open Physics.Particles.StandardModelBase
open Physics.Particles.ThreeGenerations
open Physics.Particles.WeinbergAngle
open Physics.Particles.Z5Z6OrbifoldAndNelsonBarrCP
open Reached.QuaternionicE1GravityAndHorizonWalk
open Reached.E10Symmetric126YukawaAndPetersonSupertrace

/-! ## §0 Shared Helpers, Fast `Bool` Certificates, Triangular Determinants, and Moment-to-Entropy Lemma -/

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

private lemma fin10_cases (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
    i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  fin_cases i <;> simp

private lemma fin10_sum_eq {R : Type*} [AddCommMonoid R] (g : Fin 10 → R) :
    ∑ i : Fin 10, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

private lemma fin10_prod_eq {R : Type*} [CommMonoid R] (g : Fin 10 → R) :
    ∏ i : Fin 10, g i = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 * g 9 := by
  simp only [Fin.prod_univ_castSucc, Fin.prod_univ_zero, one_mul]
  rfl

private def allBounded16 (L : List (Fin 8 → ℤ)) : Bool :=
  L.all fun r => (List.finRange 8).all fun i => decide (-16 ≤ r i ∧ r i < 16)

private lemma allBounded16_spec {L : List (Fin 8 → ℤ)} (h : allBounded16 L = true) :
    ∀ r ∈ L, ∀ i : Fin 8, -16 ≤ r i ∧ r i < 16 := by
  intro r hr i
  have h1 := (List.all_eq_true.mp h) r hr
  exact of_decide_eq_true ((List.all_eq_true.mp h1) i (List.mem_finRange i))

private lemma perm_by_keys {A B : List (Fin 8 → ℤ)}
    (hndA : A.Nodup)
    (hbA : allBounded16 A = true)
    (hbB : allBounded16 B = true)
    (hndBk : (B.map rootKey32).Nodup)
    (hAB : (A.map rootKey32).all (fun k => decide (k ∈ B.map rootKey32)) = true)
    (hBA : (B.map rootKey32).all (fun k => decide (k ∈ A.map rootKey32)) = true) :
    List.Perm A B := by
  have hAnd := allBounded16_spec hbA
  have hBnd := allBounded16_spec hbB
  have hndB : B.Nodup := List.Nodup.of_map rootKey32 hndBk
  refine (List.perm_ext_iff_of_nodup hndA hndB).2 fun r => ⟨fun hr => ?_, fun hr => ?_⟩
  · have hk : rootKey32 r ∈ B.map rootKey32 :=
      of_decide_eq_true ((List.all_eq_true.mp hAB) _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rcases List.mem_map.1 hk with ⟨b, hb, hkb⟩
    rwa [← rootKey32_inj (hBnd b hb) (hAnd r hr) hkb]
  · have hk : rootKey32 r ∈ A.map rootKey32 :=
      of_decide_eq_true ((List.all_eq_true.mp hBA) _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rcases List.mem_map.1 hk with ⟨a, ha, hka⟩
    rwa [← rootKey32_inj (hAnd a ha) (hBnd r hr) hka]

private def upperUnitriBool {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      if j < i then M i j == 0 else if i == j then M i j == 1 else true

private def lowerUnitriBool {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j =>
      if i < j then M i j == 0 else if i == j then M i j == 1 else true

private lemma det_eq_one_of_upperUnitri {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (h : upperUnitriBool U = true) : U.det = 1 := by
  have hall : ∀ i j : Fin n,
      (if j < i then U i j == 0 else if i == j then U i j == 1 else true) = true := by
    intro i j
    exact (List.all_eq_true.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))) j (List.mem_finRange j)
  have htri : U.IsUpperTriangular := by
    intro i j hij
    have hij0 : j < i := hij
    have hij' := hall i j
    simp [hij0] at hij'
    exact hij'
  have hdiag : ∀ i : Fin n, U i i = 1 := by
    intro i
    have hii := hall i i
    simp at hii
    exact hii
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

private lemma det_eq_one_of_lowerUnitri {n : ℕ} {L : Matrix (Fin n) (Fin n) ℤ}
    (h : lowerUnitriBool L = true) : L.det = 1 := by
  have hall : ∀ i j : Fin n,
      (if i < j then L i j == 0 else if i == j then L i j == 1 else true) = true := by
    intro i j
    exact (List.all_eq_true.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))) j (List.mem_finRange j)
  have htri : L.IsLowerTriangular := by
    intro i j hij
    have hij0 : i < j := hij
    have hij' := hall i j
    simp [hij0] at hij'
    exact hij'
  have hdiag : ∀ i : Fin n, L i i = 1 := by
    intro i
    have hii := hall i i
    simp at hii
    exact hii
  rw [Matrix.det_of_isLowerTriangular L htri]
  simp [hdiag]

private lemma det_eq_one_of_ULU_cast {n : ℕ} {M U L : Matrix (Fin n) (Fin n) ℤ}
    (hULU : matEqBool M (U * L * U) = true)
    (hU : upperUnitriBool U = true) (hL : lowerUnitriBool L = true) :
    (M.map (Int.cast : ℤ → ℂ)).det = 1 := by
  have hM : M = U * L * U := mat_eq_of_bool hULU
  have hdetZ : M.det = 1 := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, det_eq_one_of_upperUnitri hU,
      det_eq_one_of_lowerUnitri hL]
    norm_num
  change ((Int.castRingHom ℂ).mapMatrix M).det = 1
  rw [← RingHom.map_det, hdetZ, map_one]

private lemma sum_eq_of_pow_sums_eq {α β : Type} [Fintype α] [Fintype β]
    (a : α → ℝ) (b : β → ℝ)
    (hmom : ∀ k : ℕ, 1 ≤ k → ∑ i : α, a i ^ k = ∑ j : β, b j ^ k)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : α, f (a i) = ∑ j : β, f (b j) := by
  classical
  let S : Finset ℝ := (Finset.univ.image a ∪ Finset.univ.image b).erase 0
  let lagTerm : ℝ → Polynomial ℝ := fun s =>
    Polynomial.C (f s * s⁻¹) *
      ∏ t ∈ S.erase s, ((Polynomial.X - Polynomial.C t) * Polynomial.C (s - t)⁻¹)
  let Q : Polynomial ℝ := ∑ s ∈ S, lagTerm s
  let P : Polynomial ℝ := Polynomial.X * Q
  have hP0 : P.eval 0 = 0 := by simp [P]
  have hPc0 : P.coeff 0 = 0 := Polynomial.coeff_X_mul_zero Q
  have hPS : ∀ x ∈ S, P.eval x = f x := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hL : ∀ s ∈ S, (lagTerm s).eval x = if s = x then f x * x⁻¹ else 0 := by
      intro s hs
      dsimp only [lagTerm]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      by_cases hsx : s = x
      · subst hsx
        have hprod : (∏ t ∈ S.erase s,
            Polynomial.eval s ((Polynomial.X - Polynomial.C t) * Polynomial.C (s - t)⁻¹)) = 1 := by
          refine Finset.prod_eq_one fun t ht => ?_
          have hne : t ≠ s := (Finset.mem_erase.mp ht).1
          have hsub : s - t ≠ 0 := sub_ne_zero.mpr hne.symm
          simp [Polynomial.eval_sub, Polynomial.eval_mul, mul_inv_cancel₀ hsub]
        rw [hprod, mul_one]; simp
      · have hx_er : x ∈ S.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsx, hx⟩
        have hprod : (∏ t ∈ S.erase s,
            Polynomial.eval x ((Polynomial.X - Polynomial.C t) * Polynomial.C (s - t)⁻¹)) = 0 := by
          refine Finset.prod_eq_zero hx_er ?_
          simp [Polynomial.eval_sub, Polynomial.eval_mul]
        rw [hprod, mul_zero]; simp [hsx]
    have hQ : Q.eval x = f x * x⁻¹ := by
      dsimp only [Q]
      rw [Polynomial.eval_finsetSum]
      rw [Finset.sum_congr rfl hL, Finset.sum_ite_eq']
      simp [hx]
    dsimp only [P]
    rw [Polynomial.eval_mul, Polynomial.eval_X, hQ]
    calc x * (f x * x⁻¹) = f x * (x * x⁻¹) := by ring
      _ = f x := by rw [mul_inv_cancel₀ hx0, mul_one]
  have hPa : ∀ i : α, P.eval (a i) = f (a i) := by
    intro i
    by_cases hai : a i = 0
    · rw [hai, hP0, hf0]
    · exact hPS (a i) (Finset.mem_erase.mpr ⟨hai, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
  have hPb : ∀ j : β, P.eval (b j) = f (b j) := by
    intro j
    by_cases hbj : b j = 0
    · rw [hbj, hP0, hf0]
    · exact hPS (b j) (Finset.mem_erase.mpr ⟨hbj, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
  have hsum_eval : ∀ {γ : Type} [Fintype γ] (u : γ → ℝ),
      ∑ k : γ, P.eval (u k) =
        ∑ d ∈ Finset.range P.natDegree, P.coeff (d + 1) * ∑ k : γ, u k ^ (d + 1) := by
    intro γ _ u
    simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ' _ P.natDegree,
      pow_zero, mul_one, hPc0, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
  have hL_sum : ∑ i : α, f (a i) = ∑ i : α, P.eval (a i) :=
    Finset.sum_congr rfl fun i _ => (hPa i).symm
  have hR_sum : ∑ j : β, f (b j) = ∑ j : β, P.eval (b j) :=
    Finset.sum_congr rfl fun j _ => (hPb j).symm
  have ha := hsum_eval a
  have hb := hsum_eval b
  rw [hL_sum, hR_sum, ha, hb]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hmom (d + 1) (by omega)]


/-! ## §1 Non-Degenerate `Z_6 x Z_7` Doublet-Triplet Winner `W = (1, 1, 0, 6, 3)` + `A_2` Flavon & Universal Abelian Seesaw No-Go (`W6-1`, `CRY-157`, `CRY-460`) -/

/-- Second `Z_7` Wilson-line grading `W(r) = (r 3 + r 4 + 6 * r 6 + 3 * r 7) % 7` (`W = (1, 1, 0, 6, 3)`). -/
def wZ7Grade (r : Fin 8 → ℤ) : ℤ := (r 3 + r 4 + 6 * r 6 + 3 * r 7) % 7

/-- Integral dual coweight generating `W = (1, 1, 0, 6, 3)`: `E8lit *ᵥ wZ7Dual = ![0, 0, 0, 1, 1, 0, 6, 3]`. -/
def wZ7Dual : Fin 8 → ℤ := ![48, 72, 96, 144, 119, 93, 67, 35]

/-- `E_9` `Z_7` Wilson line extending `W = (1, 1, 0, 6, 3)` with `w_8 = 0`. -/
def W9_Z7 : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 0, 6, 3, 0]

/-- Sector `(k1, k2)` of `e8Roots` under the `Z_6 x Z_7` orbifold `(z6Grade, wZ7Grade)`. -/
def z6x7Sector (k1 k2 : ℤ) : List (Fin 8 → ℤ) :=
  e8Roots.filter fun r => decide (z6Grade r = k1 ∧ wZ7Grade r = k2)

/-- `E_8` `A_2^{(7,8)}` SM-singlet flavon `phi = (0, -1, -1)` (`q_1 = 0`, `P_F = +1`, `q_2 = 5 mod 7`). -/
def phiA2 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, -1, -1]

/-- Color-triplet `T_{m2}` (`r 5 = -2`, `Y = -1/3`, `9` roots) inside `coltripNeg18`. -/
def T_m2 : List (Fin 8 → ℤ) := coltripNeg18.filter fun r => decide (EdgeAxes.sixY r = -2)

/-- Color-anti-triplet `Tbar_{m2}` (`r 5 = -2`, `Y = +1/3`, `9` roots) inside `coltripNeg18`. -/
def Tbar_m2 : List (Fin 8 → ℤ) := coltripNeg18.filter fun r => decide (EdgeAxes.sixY r = 2)

/-- Color-triplet `T_{p2}` (`r 5 = +2`, `Y = -1/3`, `9` roots) inside `coltripPos18`. -/
def T_p2 : List (Fin 8 → ℤ) := coltripPos18.filter fun r => decide (EdgeAxes.sixY r = -2)

/-- Color-anti-triplet `Tbar_{p2}` (`r 5 = +2`, `Y = +1/3`, `9` roots) inside `coltripPos18`. -/
def Tbar_p2 : List (Fin 8 → ℤ) := coltripPos18.filter fun r => decide (EdgeAxes.sixY r = 2)

/-- All `18` `Q` quark-doublet roots inside `copyList3`. -/
def Q_18 : List (Fin 8 → ℤ) :=
  copyList3.filter fun r => isSpecies 4 r || isSpecies 6 r

/-- All `6` `L` lepton-doublet roots inside `copyList3`. -/
def L_6 : List (Fin 8 → ℤ) :=
  copyList3.filter fun r => isSpecies 0 r || isSpecies 2 r

/-- All `9` `u^c`, `9` `d^c`, and `3` `e^c` roots inside `copyList3`. -/
def uC_9 : List (Fin 8 → ℤ) := copyList3.filter fun r => isSpecies 5 r
def dC_9 : List (Fin 8 → ℤ) := copyList3.filter fun r => isSpecies 7 r
def eC_3 : List (Fin 8 → ℤ) := copyList3.filter fun r => isSpecies 3 r

def copyAt3 (i : Fin 3) : List (Fin 8 → ℤ) :=
  match i with
  | 0 => EdgeAxes.copy1
  | 1 => EdgeAxes.copy2
  | 2 => EdgeAxes.copy3

/-- Family `Z_7` charges `W_fam(1, 2, 3) = (0, 6, 2) mod 7` on `(copy1, copy2, copy3)`. -/
def wFamZ7 : Fin 3 → ZMod 7 := ![0, 6, 2]

/-- Minimal vectorlike `+-phiA2` (`q_2 = +-5 mod 7`) step distance on `ZMod 7`. -/
def fnStepsZ7 (x : ZMod 7) : ℕ :=
  match x.val with
  | 0 => 0
  | 5 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | _ => 3

/-- Generation permutation ordering `(copy3, copy2, copy1)` (`0 -> copy3, 1 -> copy2, 2 -> copy1`). -/
def revGen3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

/-- `3 x 3` Froggatt-Nielsen exponent matrix `fnMatZ7` for `W = (1, 1, 0, 6, 3)` with `copy1` heavy,
`(126bar, 10)` aligned at `(L_u = 1, L_d = 4)`, `phi = +-phiA2`, ordered `(copy3, copy2, copy1)`. -/
def fnMatZ7 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j => fnStepsZ7 (wFamZ7 (revGen3 i) + wFamZ7 (revGen3 j) - 2 * wFamZ7 0)

/-- `3 x 3` `L_M = 1` Majorana seesaw exponent matrix `mrMatZ7` (`w_9 = 5 mod 7`). -/
def mrMatZ7 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j => fnStepsZ7 (wFamZ7 (revGen3 i) + wFamZ7 (revGen3 j) + (5 : ZMod 7))

private lemma wZ7Dual_mulVec : E8lit *ᵥ wZ7Dual = ![0, 0, 0, 1, 1, 0, 6, 3] := by
  decide +kernel

private lemma e9_Z7_delta_chk :
    W9_Z7 ⬝ᵥ Ten.delta9 = 35 ∧
    (W9_Z7 ⬝ᵥ Ten.delta9) % 7 = 0 ∧
    kacS6 ⬝ᵥ Ten.delta9 = 6 ∧
    (kacS6 ⬝ᵥ Ten.delta9) % 6 = 0 := by
  decide +kernel

private lemma z6x7_00_perm : List.Perm (z6x7Sector 0 0) smGauge8 :=
  perm_by_keys (e8Roots_nodup.filter _)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma z6x7_not_00_bools :
    d5Leptoquark12.all (fun r => decide (z6Grade r ≠ 0 ∨ wZ7Grade r ≠ 0)) = true ∧
    d5Slab5_20.all (fun r => decide (z6Grade r ≠ 0 ∨ wZ7Grade r ≠ 0)) = true ∧
    a3Roots12.all (fun r => decide (z6Grade r ≠ 0 ∨ wZ7Grade r ≠ 0)) = true := by
  decide +kernel

private lemma z6x7_not_mem_00 {L : List (Fin 8 → ℤ)}
    (h : L.all (fun r => decide (z6Grade r ≠ 0 ∨ wZ7Grade r ≠ 0)) = true) :
    ∀ r ∈ L, r ∉ z6x7Sector 0 0 := by
  intro r hr hm
  have hg := of_decide_eq_true (List.mem_filter.1 hm).2
  have hc := of_decide_eq_true ((List.all_eq_true.1 h) r hr)
  rcases hc with h1 | h2 <;> [exact h1 hg.1; exact h2 hg.2]

private lemma z6x7_sectors_chk :
    (z6x7Sector 0 0).length = 8 ∧
    ((List.finRange 7).map fun k2 => (z6x7Sector 1 (k2.val : ℤ)).length).sum = 48 ∧
    ((List.finRange 7).map fun k2 => (z6x7Sector 3 (k2.val : ℤ)).length).sum = 32 ∧
    (z6x7Sector 4 0).length = 5 ∧
    ((z6x7Sector 4 0).filter fun r => decide (r ∈ higgs24_TG)).length = 4 ∧
    ((z6x7Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)).length = 2 ∧
    ((z6x7Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = -3)).length = 2 ∧
    ((z6x7Sector 4 0).filter fun r => decide (r ∈ coltrip36)).length = 0 ∧
    ((z6x7Sector 4 0).filter fun r => decide (-r ∈ EdgeAxes.copy4)).length = 0 ∧
    θ ∈ z6x7Sector 4 0 := by
  decide +kernel

private lemma phiA2_props_chk :
    phiA2 ∈ a2_78_Roots6 ∧
    phiA2 ∈ e8Roots ∧
    z6Grade phiA2 = 0 ∧
    phiA2 5 = 0 ∧
    wZ7Grade phiA2 = 5 ∧
    EdgeAxes.c1 phiA2 = 0 ∧
    EdgeAxes.c2 phiA2 = 0 ∧
    EdgeAxes.twoT3 phiA2 = 0 ∧
    EdgeAxes.sixY phiA2 = 0 := by
  decide +kernel

def T_m2Keys : List ℤ := T_m2.map rootKey32
def Tbar_m2Keys : List ℤ := Tbar_m2.map rootKey32
def T_p2Keys : List ℤ := T_p2.map rootKey32
def Tbar_p2Keys : List ℤ := Tbar_p2.map rootKey32
def coltrip36Keys : List ℤ := coltrip36.map rootKey32

def countCouplings (A B : List (Fin 8 → ℤ)) (K : List ℤ) : ℕ :=
  (A.map fun a => (B.filter fun b => K.contains (rootKey32 (-a - b))).length).sum

private lemma triplet_bounds_chk :
    allBounded16 T_m2 = true ∧ allBounded16 Tbar_m2 = true ∧
    allBounded16 T_p2 = true ∧ allBounded16 Tbar_p2 = true ∧
    allBounded16 coltrip36 = true ∧
    T_m2.length = 9 ∧ Tbar_m2.length = 9 ∧ T_p2.length = 9 ∧ Tbar_p2.length = 9 ∧
    Q_18.length = 18 ∧ L_6.length = 6 ∧ uC_9.length = 9 ∧ dC_9.length = 9 ∧ eC_3.length = 3 := by
  decide +kernel

private lemma triplet_couplings_chk :
    countCouplings Q_18 Q_18 coltrip36Keys = 72 ∧
    countCouplings Q_18 Q_18 T_m2Keys = 72 ∧
    countCouplings Q_18 Q_18 T_p2Keys = 0 ∧
    countCouplings eC_3 uC_9 coltrip36Keys = 18 ∧
    countCouplings eC_3 uC_9 T_m2Keys = 18 ∧
    countCouplings eC_3 uC_9 T_p2Keys = 0 ∧
    countCouplings Q_18 L_6 coltrip36Keys = 36 ∧
    countCouplings Q_18 L_6 Tbar_m2Keys = 36 ∧
    countCouplings Q_18 L_6 Tbar_p2Keys = 0 ∧
    countCouplings uC_9 dC_9 coltrip36Keys = 36 ∧
    countCouplings uC_9 dC_9 Tbar_m2Keys = 36 ∧
    countCouplings uC_9 dC_9 Tbar_p2Keys = 0 := by
  decide +kernel

def kkPairs00 (A B : List (Fin 8 → ℤ)) : List ((Fin 8 → ℤ) × (Fin 8 → ℤ)) :=
  A.flatMap fun t =>
    B.filterMap fun tb =>
      if z6Grade (t + tb) = 0 ∧ wZ7Grade (t + tb) = 0 ∧
         EdgeAxes.c1 (t + tb) = 0 ∧ EdgeAxes.c2 (t + tb) = 0 then
        some (t, tb)
      else none

private lemma kk_dirac_pairs_chk :
    (kkPairs00 (T_m2 ++ T_p2) (Tbar_m2 ++ Tbar_p2)).length = 18 ∧
    (kkPairs00 T_m2 Tbar_p2).length = 9 ∧
    (kkPairs00 T_p2 Tbar_m2).length = 9 ∧
    (kkPairs00 T_m2 Tbar_m2).length = 0 ∧
    (kkPairs00 T_p2 Tbar_p2).length = 0 ∧
    ((kkPairs00 (T_m2 ++ T_p2) (Tbar_m2 ++ Tbar_p2)).all fun p => decide (p.2 = -p.1)) = true ∧
    (T_m2.all fun r => decide (r 5 = -2)) = true ∧
    (Tbar_m2.all fun r => decide (r 5 = -2)) = true ∧
    (T_p2.all fun r => decide (r 5 = 2)) = true ∧
    (Tbar_p2.all fun r => decide (r 5 = 2)) = true := by
  decide +kernel

private lemma copyList3_r5_eq_one : (copyList3.all fun r => decide (r 5 = 1)) = true := by
  decide +kernel

private lemma z6x7_40_hu_r5_eq_neg2 :
    ((z6x7Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)).all
      (fun r => decide (r 5 = -2)) = true := by
  decide +kernel

/-- **Theorem 1 (`Z6xZ7_nondegenerate_dt_winner_and_kk_proton_stability`, `W6-1`, `CRY-157`, `CRY-460`, `shape, not a result`):**
Proves on the exact `E_8` and `E_9` lattices:
1. `wZ7Dual` generates `W = (1, 1, 0, 6, 3) mod 7`, and `W9_Z7 . delta9 = 35 === 0 (mod 7)` while
   `kacS6 . delta9 = 6 === 0 (mod 6)`, so all `E_9` KK shifts preserve `Z_6 x Z_7` charges.
2. Exact zero-mode DT-splitting: `(0, 0) = smGauge8` (`0` leptoquarks, `0` non-SM `slab5`, `0` `A_3`
   roots), summed `q_1 = 1` sector counts `= 48` (matching `copy1..3`), summed `q_1 = 3` sector
   counts `= 32` (matching `copy4 ++ (-copy4)`), and `(4, 0)` holds `5` roots: `1 H_u + 1 H_d`
   (`4` Higgs roots), `0` `coltrip36`, `0` `-copy4`, and `theta ∈ (4, 0)`.
3. `phiA2` is an `A_2^{(7,8)}` SM-singlet with `q_1 = 0`, `P_F = +1` (`r 5 = 0`), `wZ7Grade = 5`.
4. Exact KK missing-partner protection and all-orders `<phiA2>, <phiA2^*>` stability:
   `Q Q` (`72`) and `e^c u^c` (`18`) couple exclusively to `T_{m2}`, `Q L` (`36`) and `u^c d^c` (`36`)
   couple exclusively to `Tbar_{m2}`, `18 / 18` `(0, 0)` KK Dirac pairs are `T_{m2} Tbar_{p2}` (`9`)
   or `T_{p2} Tbar_{m2}` (`9`) (`Tbar = -T`), `0` are `T_{m2} Tbar_{m2}`, and for ALL orders `p : ℤ`
   of `phiA2`:
   - `T_{m2} <-> Tbar_{m2}` mixing keeps `q_1 ≠ 0` (`z6Grade = 2 ≠ 0`),
   - universal `Q Q Q L` and `u^c u^c d^c e^c` `dim-5` combinations keep `q_1 = 4 ≠ 0` (alongside `Fintype.card = 162`),
   - universal cubic and bilinear `L H_u` `dim-4` RPV combinations keep `P_F = -1` (`r 5 % 2 = 1`, alongside `Fintype.card = 84`). -/
theorem Z6xZ7_nondegenerate_dt_winner_and_kk_proton_stability :
    ((∀ r : Fin 8 → ℤ, pair8 wZ7Dual r % 7 = wZ7Grade r) ∧
      W9_Z7 ⬝ᵥ Ten.delta9 = 35 ∧ (W9_Z7 ⬝ᵥ Ten.delta9) % 7 = 0 ∧
      kacS6 ⬝ᵥ Ten.delta9 = 6 ∧ (kacS6 ⬝ᵥ Ten.delta9) % 6 = 0 ∧
      (∀ (v : Fin 9 → ℤ) (n : ℤ),
        ((v + n • Ten.delta9) ⬝ᵥ kacS6) % 6 = (v ⬝ᵥ kacS6) % 6 ∧
        ((v + n • Ten.delta9) ⬝ᵥ W9_Z7) % 7 = (v ⬝ᵥ W9_Z7) % 7)) ∧
    ((z6x7Sector 0 0).length = 8 ∧ List.Perm (z6x7Sector 0 0) smGauge8 ∧
      (∀ r ∈ d5Leptoquark12, r ∉ z6x7Sector 0 0) ∧
      (∀ r ∈ d5Slab5_20, r ∉ z6x7Sector 0 0) ∧
      (∀ r ∈ a3Roots12, r ∉ z6x7Sector 0 0) ∧
      ((List.finRange 7).map fun k2 => (z6x7Sector 1 (k2.val : ℤ)).length).sum = 48 ∧
      ((List.finRange 7).map fun k2 => (z6x7Sector 3 (k2.val : ℤ)).length).sum = 32 ∧
      (z6x7Sector 4 0).length = 5 ∧
      ((z6x7Sector 4 0).filter fun r => decide (r ∈ higgs24_TG)).length = 4 ∧
      ((z6x7Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)).length = 2 ∧
      ((z6x7Sector 4 0).filter fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = -3)).length = 2 ∧
      ((z6x7Sector 4 0).filter fun r => decide (r ∈ coltrip36)).length = 0 ∧
      ((z6x7Sector 4 0).filter fun r => decide (-r ∈ EdgeAxes.copy4)).length = 0 ∧
      θ ∈ z6x7Sector 4 0) ∧
    (phiA2 ∈ a2_78_Roots6 ∧ phiA2 ∈ e8Roots ∧ z6Grade phiA2 = 0 ∧ phiA2 5 = 0 ∧
      wZ7Grade phiA2 = 5 ∧ EdgeAxes.c1 phiA2 = 0 ∧ EdgeAxes.c2 phiA2 = 0 ∧
      EdgeAxes.twoT3 phiA2 = 0 ∧ EdgeAxes.sixY phiA2 = 0) ∧
    (T_m2.length = 9 ∧ Tbar_m2.length = 9 ∧ T_p2.length = 9 ∧ Tbar_p2.length = 9 ∧
      countCouplings Q_18 Q_18 T_m2Keys = 72 ∧ countCouplings Q_18 Q_18 T_p2Keys = 0 ∧
      countCouplings eC_3 uC_9 T_m2Keys = 18 ∧ countCouplings eC_3 uC_9 T_p2Keys = 0 ∧
      countCouplings Q_18 L_6 Tbar_m2Keys = 36 ∧ countCouplings Q_18 L_6 Tbar_p2Keys = 0 ∧
      countCouplings uC_9 dC_9 Tbar_m2Keys = 36 ∧ countCouplings uC_9 dC_9 Tbar_p2Keys = 0 ∧
      (kkPairs00 (T_m2 ++ T_p2) (Tbar_m2 ++ Tbar_p2)).length = 18 ∧
      (kkPairs00 T_m2 Tbar_p2).length = 9 ∧
      (kkPairs00 T_p2 Tbar_m2).length = 9 ∧
      (kkPairs00 T_m2 Tbar_m2).length = 0 ∧
      (kkPairs00 T_p2 Tbar_p2).length = 0 ∧
      (∀ p ∈ kkPairs00 (T_m2 ++ T_p2) (Tbar_m2 ++ Tbar_p2), p.2 = -p.1) ∧
      (∀ t ∈ T_m2, ∀ tb ∈ Tbar_m2, ∀ p : ℤ, z6Grade (t + tb + p • phiA2) = 2 ∧ z6Grade (t + tb + p • phiA2) ≠ 0) ∧
      (Fintype.card (Fin 2 × Fin 3 × Fin 3 × Fin 3 × Fin 3) = 162 ∧
        ∀ r1 ∈ copyList3, ∀ r2 ∈ copyList3, ∀ r3 ∈ copyList3, ∀ r4 ∈ copyList3, ∀ p : ℤ,
          z6Grade (r1 + r2 + r3 + r4 + p • phiA2) = 4 ∧ z6Grade (r1 + r2 + r3 + r4 + p • phiA2) ≠ 0) ∧
      (Fintype.card ((Fin 3 × Fin 3 × Fin 3 × Fin 3) ⊕ Fin 3) = 84 ∧
        (∀ r1 ∈ copyList3, ∀ r2 ∈ copyList3, ∀ r3 ∈ copyList3, ∀ p : ℤ,
          (r1 + r2 + r3 + p • phiA2) 5 % 2 = 1) ∧
        (∀ r1 ∈ copyList3, ∀ h ∈ (z6x7Sector 4 0).filter (fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)),
          ∀ p : ℤ, (r1 + h + p • phiA2) 5 % 2 = 1))) := by
  have hpair : ∀ r : Fin 8 → ℤ, pair8 wZ7Dual r % 7 = wZ7Grade r := by
    intro r
    unfold pair8 wZ7Grade
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, E8lit_symm, wZ7Dual_mulVec]
    simp [dotProduct, Fin.sum_univ_eight]
  rcases e9_Z7_delta_chk with ⟨hw9, hw9m, hs6, hs6m⟩
  have hkk_shift : ∀ (v : Fin 9 → ℤ) (n : ℤ),
      ((v + n • Ten.delta9) ⬝ᵥ kacS6) % 6 = (v ⬝ᵥ kacS6) % 6 ∧
      ((v + n • Ten.delta9) ⬝ᵥ W9_Z7) % 7 = (v ⬝ᵥ W9_Z7) % 7 := by
    intro v n
    have hdot1 : (v + n • Ten.delta9) ⬝ᵥ kacS6 = v ⬝ᵥ kacS6 + n * (kacS6 ⬝ᵥ Ten.delta9) := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm Ten.delta9 kacS6]
    have hdot2 : (v + n • Ten.delta9) ⬝ᵥ W9_Z7 = v ⬝ᵥ W9_Z7 + n * (W9_Z7 ⬝ᵥ Ten.delta9) := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm Ten.delta9 W9_Z7]
    rw [hdot1, hs6, hdot2, hw9]
    constructor <;> omega
  rcases z6x7_not_00_bools with ⟨hlq_b, hsl_b, ha3_b⟩
  rcases z6x7_sectors_chk with ⟨h00l, hk1s, hk3s, h40l, h40h, h40hu, h40hd, h40ct, h40nc4, h40th⟩
  rcases phiA2_props_chk with ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩
  rcases triplet_bounds_chk with ⟨_, _, _, _, _, hTm, hTbm, hTp, hTbp, _⟩
  rcases triplet_couplings_chk with ⟨_, hQQm, hQQp, _, hecm, hecp, _, hQLm, hQLp, _, hucm, hucp⟩
  rcases kk_dirac_pairs_chk with ⟨hk18, hkmp, hkpm, hkmm, hkpp, hkinv, hTm5, hTbm5, _, _⟩
  have hr5_copy : ∀ r ∈ copyList3, r 5 = 1 := fun r hr =>
    of_decide_eq_true ((List.all_eq_true.mp copyList3_r5_eq_one) r hr)
  have hr5_hu : ∀ r ∈ (z6x7Sector 4 0).filter (fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)),
      r 5 = -2 := fun r hr =>
    of_decide_eq_true ((List.all_eq_true.mp z6x7_40_hu_r5_eq_neg2) r hr)
  have hinv_mem : ∀ p ∈ kkPairs00 (T_m2 ++ T_p2) (Tbar_m2 ++ Tbar_p2), p.2 = -p.1 := fun p hp =>
    of_decide_eq_true ((List.all_eq_true.mp hkinv) p hp)
  have hTm_mix : ∀ t ∈ T_m2, ∀ tb ∈ Tbar_m2, ∀ p : ℤ,
      z6Grade (t + tb + p • phiA2) = 2 ∧ z6Grade (t + tb + p • phiA2) ≠ 0 := by
    intro t ht tb htb p
    have ht5 : t 5 = -2 := of_decide_eq_true ((List.all_eq_true.mp hTm5) t ht)
    have htb5 : tb 5 = -2 := of_decide_eq_true ((List.all_eq_true.mp hTbm5) tb htb)
    have hz : z6Grade (t + tb + p • phiA2) = 2 := by
      simp only [z6Grade, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht5, htb5, hp4]
      omega
    exact ⟨hz, by omega⟩
  have hdim5 : Fintype.card (Fin 2 × Fin 3 × Fin 3 × Fin 3 × Fin 3) = 162 ∧
      ∀ r1 ∈ copyList3, ∀ r2 ∈ copyList3, ∀ r3 ∈ copyList3, ∀ r4 ∈ copyList3, ∀ p : ℤ,
        z6Grade (r1 + r2 + r3 + r4 + p • phiA2) = 4 ∧
        z6Grade (r1 + r2 + r3 + r4 + p • phiA2) ≠ 0 := by
    refine ⟨by simp, fun r1 h1 r2 h2 r3 h3 r4 h4 p => ?_⟩
    have hz : z6Grade (r1 + r2 + r3 + r4 + p • phiA2) = 4 := by
      simp only [z6Grade, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hr5_copy r1 h1, hr5_copy r2 h2, hr5_copy r3 h3, hr5_copy r4 h4, hp4]
      omega
    exact ⟨hz, by omega⟩
  have hdim4 : Fintype.card ((Fin 3 × Fin 3 × Fin 3 × Fin 3) ⊕ Fin 3) = 84 ∧
      (∀ r1 ∈ copyList3, ∀ r2 ∈ copyList3, ∀ r3 ∈ copyList3, ∀ p : ℤ,
        (r1 + r2 + r3 + p • phiA2) 5 % 2 = 1) ∧
      (∀ r1 ∈ copyList3, ∀ h ∈ (z6x7Sector 4 0).filter (fun r => decide (r ∈ higgs24_TG ∧ EdgeAxes.sixY r = 3)),
        ∀ p : ℤ, (r1 + h + p • phiA2) 5 % 2 = 1) := by
    refine ⟨by simp, fun r1 h1 r2 h2 r3 h3 p => ?_, fun r1 h1 h hh p => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hr5_copy r1 h1, hr5_copy r2 h2, hr5_copy r3 h3, hp4]
      omega
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hr5_copy r1 h1, hr5_hu h hh, hp4]
      omega
  refine ⟨⟨hpair, hw9, hw9m, hs6, hs6m, hkk_shift⟩,
    ⟨h00l, z6x7_00_perm, z6x7_not_mem_00 hlq_b, z6x7_not_mem_00 hsl_b, z6x7_not_mem_00 ha3_b,
      hk1s, hk3s, h40l, h40h, h40hu, h40hd, h40ct, h40nc4, h40th⟩,
    ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩,
    ⟨hTm, hTbm, hTp, hTbp, hQQm, hQQp, hecm, hecp, hQLm, hQLp, hucm, hucp,
      hk18, hkmp, hkpm, hkmm, hkpp, hinv_mem, hTm_mix, hdim5, hdim4⟩⟩

def diagQuarkUpSum (i : Fin 3) : Fin 8 → ℤ :=
  match i with
  | 0 => ![1, 2, 2, 3, 2, 2, 0, 0]
  | 1 => ![1, 2, 2, 3, 2, 2, 2, 0]
  | 2 => ![1, 2, 2, 3, 2, 2, 2, 2]

def diagQuarkDownSum (i : Fin 3) : Fin 8 → ℤ :=
  match i with
  | 0 => ![1, 1, 2, 3, 3, 2, 0, 0]
  | 1 => ![1, 1, 2, 3, 3, 2, 2, 0]
  | 2 => ![1, 1, 2, 3, 3, 2, 2, 2]

private lemma z7_concrete_quark_charges_chk :
    (∀ i : Fin 3,
      (∃ q ∈ (copyAt3 i).filter (isSpecies 8), ∃ uc ∈ (copyAt3 i).filter (fun r => isSpecies 5 r && EdgeAxes.c1 r == -1 && EdgeAxes.c2 r == 0),
        q + uc = diagQuarkUpSum i) ∧
      (∃ d ∈ (copyAt3 i).filter (isSpecies 11), ∃ dc ∈ (copyAt3 i).filter (fun r => isSpecies 7 r && EdgeAxes.c1 r == -1 && EdgeAxes.c2 r == 0),
        d + dc = diagQuarkDownSum i)) ∧
    wZ7Grade (diagQuarkUpSum 0) = 5 ∧ wZ7Grade (diagQuarkUpSum 1) = 3 ∧ wZ7Grade (diagQuarkUpSum 2) = 2 ∧
    wZ7Grade (diagQuarkDownSum 0) = 6 ∧ wZ7Grade (diagQuarkDownSum 1) = 4 ∧ wZ7Grade (diagQuarkDownSum 2) = 3 ∧
    (∀ i : Fin 3, wZ7Grade (nuCOf i) = (wFamZ7 i).val) ∧
    ((4 + 2 * 1) % 6 = 0 ∧ (4 + 2 * 4) % 6 = 0 ∧
     (2 + 5 * 1) % 7 = 0 ∧ (1 + 5 * 4) % 7 = 0) := by
  decide +kernel

private lemma fnMatZ7_mrMatZ7_chk :
    fnMatZ7 = !![2, 3, 1; 3, 1, 3; 1, 3, 0] ∧
    mrMatZ7 = !![1, 3, 0; 3, 2, 2; 0, 2, 1] := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide +kernel)

/-- **Theorem 2 (`Z6xZ7_A2_flavon_3scale_FN_and_L1L4_alignment`, `W6-1`, `CRY-157`, `shape, not a result`):**
Proves on `W = (1, 1, 0, 6, 3) mod 7`:
1. All three diagonal generation-pair charges `q_2(1,1), q_2(2,2), q_2(3,3) mod 7` are strictly
   pairwise distinct on both actual `E_8` up-type `(5, 3, 2)` and down-type `(6, 4, 3)` bilinears.
2. With `E_{10}` `L_u = 1, L_d = 4` aligned (`s_9 = 2, w_9 = 5`), both `H_u^{(126)}(1, 1)` and
   `H_d^{(126)}(1, 1)` land in `(0, 0)`.
3. Under the single `A_2^{(7,8)}` flavon `+-phiA2`, the `(copy3, copy2, copy1)` Froggatt-Nielsen
   exponent matrix is `!![2, 3, 1; 3, 1, 3; 1, 3, 0]` with strictly hierarchical diagonal
   `(2, 1, 0)` (`Y_f ~ (eps^2, eps, 1)`), while `L_M = 1` gives `mrMatZ7 = !![1, 3, 0; 3, 2, 2; 0, 2, 1]`. -/
theorem Z6xZ7_A2_flavon_3scale_FN_and_L1L4_alignment :
    (wZ7Grade (diagQuarkUpSum 0) = 5 ∧ wZ7Grade (diagQuarkUpSum 1) = 3 ∧ wZ7Grade (diagQuarkUpSum 2) = 2 ∧
     wZ7Grade (diagQuarkUpSum 0) ≠ wZ7Grade (diagQuarkUpSum 1) ∧
     wZ7Grade (diagQuarkUpSum 1) ≠ wZ7Grade (diagQuarkUpSum 2) ∧
     wZ7Grade (diagQuarkUpSum 0) ≠ wZ7Grade (diagQuarkUpSum 2)) ∧
    (wZ7Grade (diagQuarkDownSum 0) = 6 ∧ wZ7Grade (diagQuarkDownSum 1) = 4 ∧ wZ7Grade (diagQuarkDownSum 2) = 3 ∧
     wZ7Grade (diagQuarkDownSum 0) ≠ wZ7Grade (diagQuarkDownSum 1) ∧
     wZ7Grade (diagQuarkDownSum 1) ≠ wZ7Grade (diagQuarkDownSum 2) ∧
     wZ7Grade (diagQuarkDownSum 0) ≠ wZ7Grade (diagQuarkDownSum 2)) ∧
    (∀ i : Fin 3,
      (∃ q ∈ (copyAt3 i).filter (isSpecies 8),
        ∃ uc ∈ (copyAt3 i).filter (fun r => isSpecies 5 r && EdgeAxes.c1 r == -1 && EdgeAxes.c2 r == 0),
        q + uc = diagQuarkUpSum i) ∧
      (∃ d ∈ (copyAt3 i).filter (isSpecies 11),
        ∃ dc ∈ (copyAt3 i).filter (fun r => isSpecies 7 r && EdgeAxes.c1 r == -1 && EdgeAxes.c2 r == 0),
        d + dc = diagQuarkDownSum i) ∧
      wZ7Grade (nuCOf i) = (wFamZ7 i).val) ∧
    ((4 + 2 * 1) % 6 = 0 ∧ (4 + 2 * 4) % 6 = 0 ∧
     (2 + 5 * 1) % 7 = 0 ∧ (1 + 5 * 4) % 7 = 0) ∧
    (fnMatZ7 = !![2, 3, 1; 3, 1, 3; 1, 3, 0] ∧
     (fnMatZ7 0 0, fnMatZ7 1 1, fnMatZ7 2 2) = (2, 1, 0) ∧
     mrMatZ7 = !![1, 3, 0; 3, 2, 2; 0, 2, 1]) := by
  rcases z7_concrete_quark_charges_chk with ⟨hsp, hu0, hu1, hu2, hd0, hd1, hd2, hwf, hal⟩
  rcases fnMatZ7_mrMatZ7_chk with ⟨hfn, hmr⟩
  refine ⟨⟨hu0, hu1, hu2, by omega, by omega, by omega⟩,
    ⟨hd0, hd1, hd2, by omega, by omega, by omega⟩,
    fun i => ⟨(hsp i).1, (hsp i).2, hwf i⟩, hal, ⟨hfn, ?_, hmr⟩⟩
  rw [hfn]
  simp

private lemma intCast_mul_eq_zero_iff_addOrderOf_dvd {M : ℕ} [NeZero M]
    (q : ZMod M) (k : ℤ) :
    (k : ZMod M) * q = 0 ↔ (addOrderOf q : ℤ) ∣ k := by
  have hsmul : (k : ZMod M) * q = k • q := by rw [zsmul_eq_mul]
  rw [hsmul]
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    rw [natCast_zsmul, Int.ofNat_dvd, addOrderOf_dvd_iff_nsmul_eq_zero]
  · have hpos : 0 ≤ -k := by omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m : ℤ) := ⟨(-k).toNat, by omega⟩
    have hk_eq : k = -(m : ℤ) := by omega
    rw [hk_eq, neg_zsmul, neg_eq_zero, natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      Int.dvd_neg, Int.ofNat_dvd]

/-- **Theorem 3 (`abelian_seesaw_quad_nogo`, `W6-1`, `CRY-157`, `shape, not a result`):**
Universal Abelian Seesaw Quadratic No-Go: for ANY modulus `M >= 2`, ANY family charge vector
`w : Fin 3 -> ZMod M`, ANY Higgs/Majorana shifts `h_f, h_M : ZMod M`, and ANY flavon charge
`q : ZMod M` (`q != 0`), any Dirac/Majorana FN congruence exponents `n_f, n_R : Fin 3 -> Z`
satisfying `(n_f i : ZMod M) * q = -(2 * w i + h_f)` and `(n_R i : ZMod M) * q = -(2 * w i + h_M)`
MUST satisfy `(n_R i - n_R j) === (n_f i - n_f j) [ZMOD addOrderOf q]`.
Consequently, whenever any two generations have distinct `n_f` modulo `addOrderOf q`
(in particular when `n_f 0, n_f 1, n_f 2` are pairwise distinct mod `addOrderOf q`), NO constants
`c_f, c_R : Z` can ever yield quadratic scaling `n_R i - c_R = 2 * (n_f i - c_f)`! -/
theorem abelian_seesaw_quad_nogo (M : ℕ) (hM : 2 ≤ M)
    (w : Fin 3 → ZMod M) (h_f h_M q : ZMod M) (hq : q ≠ 0)
    (n_f n_R : Fin 3 → ℤ)
    (hf : ∀ i : Fin 3, (n_f i : ZMod M) * q = -(2 * w i + h_f))
    (hR : ∀ i : Fin 3, (n_R i : ZMod M) * q = -(2 * w i + h_M)) :
    (∀ i j : Fin 3,
      ((n_R i - n_R j : ℤ) : ZMod M) * q = ((n_f i - n_f j : ℤ) : ZMod M) * q) ∧
    (1 < addOrderOf q) ∧
    (∀ i j : Fin 3, n_R i - n_R j ≡ n_f i - n_f j [ZMOD (addOrderOf q : ℤ)]) ∧
    ((∃ i j : Fin 3, ¬ (n_f i ≡ n_f j [ZMOD (addOrderOf q : ℤ)])) →
      ¬ ∃ c_f c_R : ℤ, ∀ i : Fin 3, n_R i - c_R = 2 * (n_f i - c_f)) := by
  have : NeZero M := ⟨by omega⟩
  have hord_pos : 0 < addOrderOf q := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite q)
  have hord_ne1 : addOrderOf q ≠ 1 := by
    intro h1
    exact hq (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hord_gt1 : 1 < addOrderOf q := by omega
  have hmul : ∀ i j : Fin 3,
      ((n_R i - n_R j : ℤ) : ZMod M) * q = ((n_f i - n_f j : ℤ) : ZMod M) * q := by
    intro i j
    push_cast
    rw [sub_mul, sub_mul, hR i, hR j, hf i, hf j]
    ring
  have hmod : ∀ i j : Fin 3, n_R i - n_R j ≡ n_f i - n_f j [ZMOD (addOrderOf q : ℤ)] := by
    intro i j
    have hzero : ((n_R i - n_R j - (n_f i - n_f j) : ℤ) : ZMod M) * q = 0 := by
      rw [Int.cast_sub, sub_mul, hmul i j, sub_self]
    have hdvd : (addOrderOf q : ℤ) ∣ (n_R i - n_R j) - (n_f i - n_f j) :=
      (intCast_mul_eq_zero_iff_addOrderOf_dvd q _).mp hzero
    exact (Int.modEq_iff_dvd.mpr hdvd).symm
  refine ⟨hmul, hord_gt1, hmod, ?_⟩
  rintro ⟨i, j, hdistinct⟩ ⟨c_f, c_R, hquad⟩
  have hsub_quad : n_R i - n_R j = 2 * (n_f i - n_f j) := by
    have hi := hquad i
    have hj := hquad j
    omega
  have hcong := hmod i j
  rw [hsub_quad] at hcong
  have hdvd : (addOrderOf q : ℤ) ∣ (n_f i - n_f j) := by
    have hd := Int.modEq_iff_dvd.mp hcong
    have heq : n_f i - n_f j - 2 * (n_f i - n_f j) = -(n_f i - n_f j) := by ring
    rw [heq, dvd_neg] at hd
    exact hd
  exact hdistinct (Int.modEq_iff_dvd.mpr hdvd).symm

def pmSteps7 (target q : ℕ) : ℕ :=
  match target % 7 with
  | 0 => 0
  | t =>
    if (1 * q) % 7 == t || (6 * q) % 7 == t then 1
    else if (2 * q) % 7 == t || (5 * q) % 7 == t then 2
    else 3

private def z7PMQuadraticNoGoBool : Bool :=
  let wfam : Fin 3 → ℕ := ![0, 6, 2]
  (List.finRange 7).all fun hf =>
    (List.finRange 7).all fun hM =>
      (List.finRange 6).all fun q0 =>
        let q := q0.val + 1
        let nf := fun i : Fin 3 => pmSteps7 ((7 - (2 * wfam i + hf.val) % 7) % 7) q
        let nR := fun i : Fin 3 => pmSteps7 ((7 - (2 * wfam i + hM.val) % 7) % 7) q
        let distinct := (nf 0 != nf 1) && (nf 1 != nf 2) && (nf 0 != nf 2)
        if distinct then
          !(( (nR 1 : ℤ) - nR 0 == 2 * ((nf 1 : ℤ) - nf 0) ) &&
            ( (nR 2 : ℤ) - nR 0 == 2 * ((nf 2 : ℤ) - nf 0) ))
        else true

private lemma z7PMQuadraticNoGoBool_true : z7PMQuadraticNoGoBool = true := by
  decide +kernel

/-- Exhaustive finite census verification for `W = (1, 1, 0, 6, 3) mod 7` (`shape, not a result`):
even allowing vectorlike `+-phi` sign flips, across ALL `h_f, h_M in Z_7` and ALL `q != 0 mod 7`,
zero solutions satisfy `n_R i - c_R = 2 * (n_f i - c_f)` with pairwise distinct `(n_f 0, n_f 1, n_f 2)`. -/
theorem Z6xZ7_vectorlike_seesaw_quad_nogo :
    ∀ (hf hM : Fin 7) (q0 : Fin 6),
      let wfam : Fin 3 → ℕ := ![0, 6, 2]
      let q := q0.val + 1
      let nf := fun i : Fin 3 => pmSteps7 ((7 - (2 * wfam i + hf.val) % 7) % 7) q
      let nR := fun i : Fin 3 => pmSteps7 ((7 - (2 * wfam i + hM.val) % 7) % 7) q
      nf 0 ≠ nf 1 → nf 1 ≠ nf 2 → nf 0 ≠ nf 2 →
      ¬ ∃ c_f c_R : ℤ, ∀ i : Fin 3, (nR i : ℤ) - c_R = 2 * ((nf i : ℤ) - c_f) := by
  intro hf hM q0 wfam q nf nR h01 h12 h02 ⟨c_f, c_R, hquad⟩
  have hb := z7PMQuadraticNoGoBool_true
  unfold z7PMQuadraticNoGoBool at hb
  have h1 := (List.all_eq_true.mp hb) hf (List.mem_finRange hf)
  have h2 := (List.all_eq_true.mp h1) hM (List.mem_finRange hM)
  have h3 := (List.all_eq_true.mp h2) q0 (List.mem_finRange q0)
  have hdist : ((nf 0 != nf 1) && (nf 1 != nf 2) && (nf 0 != nf 2)) = true := by
    simp [Bool.and_eq_true, bne_iff_ne, h01, h12, h02]
  dsimp only [wfam, q, nf, nR] at hdist h3
  rw [hdist] at h3
  simp only [↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h3
  have q1 : (nR 1 : ℤ) - nR 0 = 2 * ((nf 1 : ℤ) - nf 0) := by
    have a0 := hquad 0; have a1 := hquad 1; omega
  have q2 : (nR 2 : ℤ) - nR 0 = 2 * ((nf 2 : ℤ) - nf 0) := by
    have a0 := hquad 0; have a2 := hquad 2; omega
  rcases h3 with h3a | h3b
  · exact h3a q1
  · exact h3b q2


/-! ## §2 Two Exact No-Go Theorems Blocking Torus/Flux `D_5 -> G_{SM}` Breaking (`W6-2`, `CRY-353`, `CRY-460`) -/

/-- `SO(10)` invariant symmetric bilinear form `B10Z` in the complexified `3 + 3 + 2 + 2` basis
(`0 <-> 3, 1 <-> 4, 2 <-> 5, 6 <-> 8, 7 <-> 9`). -/
def B10Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
       (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
       (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨
       (i = 6 ∧ j = 8) ∨ (i = 8 ∧ j = 6) ∨
       (i = 7 ∧ j = 9) ∨ (i = 9 ∧ j = 7) then 1 else 0

/-- `B10_C` over `ℂ`. -/
def B10_C : Matrix (Fin 10) (Fin 10) ℂ := giC B10Z 0

/-- Integer `6 * Y` diagonal entries on `10 = (3,1)_{-1/3} + (3bar,1)_{+1/3} + (1,2)_{+1/2} + (1,2)_{-1/2}`. -/
def sixY10_diagZ : Fin 10 → ℤ := ![-2, -2, -2, 2, 2, 2, 3, 3, -3, -3]

/-- Exact hypercharge generator `Y10_C` on `C^{10}` (`diag(-1/3 x 3, +1/3 x 3, +1/2 x 2, -1/2 x 2)`). -/
noncomputable def Y10_C : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal ![-1 / 3, -1 / 3, -1 / 3, 1 / 3, 1 / 3, 1 / 3, 1 / 2, 1 / 2, -1 / 2, -1 / 2]

/-- Cleared integer hypercharge `sixY10_C = 6 • Y10_C`. -/
def sixY10_C : Matrix (Fin 10) (Fin 10) ℂ := giC (Matrix.diagonal sixY10_diagZ) 0

/-- Cleared integer `3 * (B - L)` diagonal matrix (`diag(-1 x 3, +1 x 3, 0 x 4)`). -/
def threeBL10_C : Matrix (Fin 10) (Fin 10) ℂ :=
  giC (Matrix.diagonal ![-1, -1, -1, 1, 1, 1, 0, 0, 0, 0]) 0

private def embed33barZ (Ar Ai : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ :=
  (Matrix.of fun i j =>
      if h : i.val < 3 ∧ j.val < 3 then Ar ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      else if h' : (3 ≤ i.val ∧ i.val < 6) ∧ (3 ≤ j.val ∧ j.val < 6) then
        -(Ar ⟨j.val - 3, by omega⟩ ⟨i.val - 3, by omega⟩)
      else 0,
   Matrix.of fun i j =>
      if h : i.val < 3 ∧ j.val < 3 then Ai ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
      else if h' : (3 ≤ i.val ∧ i.val < 6) ∧ (3 ≤ j.val ∧ j.val < 6) then
        -(Ai ⟨j.val - 3, by omega⟩ ⟨i.val - 3, by omega⟩)
      else 0)

private def embed22barZ (Ar Ai : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 10) (Fin 10) ℤ × Matrix (Fin 10) (Fin 10) ℤ :=
  (Matrix.of fun i j =>
      if h : (6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8) then
        Ar ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
      else if h' : (8 ≤ i.val ∧ i.val < 10) ∧ (8 ≤ j.val ∧ j.val < 10) then
        -(Ar ⟨j.val - 8, by omega⟩ ⟨i.val - 8, by omega⟩)
      else 0,
   Matrix.of fun i j =>
      if h : (6 ≤ i.val ∧ i.val < 8) ∧ (6 ≤ j.val ∧ j.val < 8) then
        Ai ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
      else if h' : (8 ≤ i.val ∧ i.val < 10) ∧ (8 ≤ j.val ∧ j.val < 10) then
        -(Ai ⟨j.val - 8, by omega⟩ ⟨i.val - 8, by omega⟩)
      else 0)

private def su3GellMannZ : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ × Matrix (Fin 3) (Fin 3) ℤ
  | 0 => (!![0, 1, 0; 1, 0, 0; 0, 0, 0], 0)
  | 1 => (0, !![0, -1, 0; 1, 0, 0; 0, 0, 0])
  | 2 => (!![1, 0, 0; 0, -1, 0; 0, 0, 0], 0)
  | 3 => (!![0, 0, 1; 0, 0, 0; 1, 0, 0], 0)
  | 4 => (0, !![0, 0, -1; 0, 0, 0; 1, 0, 0])
  | 5 => (!![0, 0, 0; 0, 0, 1; 0, 1, 0], 0)
  | 6 => (0, !![0, 0, 0; 0, 0, -1; 0, 1, 0])
  | 7 => (!![1, 0, 0; 0, 1, 0; 0, 0, -2], 0)

private def su2PauliZ : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ
  | 0 => (!![0, 1; 1, 0], 0)
  | 1 => (0, !![0, -1; 1, 0])
  | 2 => (!![1, 0; 0, -1], 0)

/-- All `8` Hermitian `su(3)_c` Gell-Mann generators on `C^{10}` (`3 + 3bar`). -/
def genSU3_10 (a : Fin 8) : Matrix (Fin 10) (Fin 10) ℂ :=
  let p := embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2
  giC p.1 p.2

/-- All `3` Hermitian `su(2)_L` Pauli generators on `C^{10}` (`2 + 2bar`). -/
def genSU2_10 (b : Fin 3) : Matrix (Fin 10) (Fin 10) ℂ :=
  let p := embed22barZ (su2PauliZ b).1 (su2PauliZ b).2
  giC p.1 p.2

/-- Compact unitary `U(1)_Y` element `gY_10` inside `SO(10)` with Gaussian-rational parameter
`zeta = (3 + 4 I)/5`, having 4 pairwise distinct block eigenvalues `zeta^{-2}, zeta^2, zeta^3, zeta^{-3}`. -/
noncomputable def gY_10 : Matrix (Fin 10) (Fin 10) ℂ :=
  let zeta : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5
  let d : Fin 10 → ℂ := ![zeta⁻¹ ^ 2, zeta⁻¹ ^ 2, zeta⁻¹ ^ 2,
    zeta ^ 2, zeta ^ 2, zeta ^ 2, zeta ^ 3, zeta ^ 3, zeta⁻¹ ^ 3, zeta⁻¹ ^ 3]
  Matrix.diagonal d

private def gC1Z_im : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![1, -1, 0, -1, 1, 0, 0, 0, 0, 0]
private def gC1Z_re : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![0, 0, 1, 0, 0, 1, 1, 1, 1, 1]

private def gW1Z_im : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![0, 0, 0, 0, 0, 0, 1, -1, -1, 1]
private def gW1Z_re : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0]

private def gC2Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4) then -1
    else if (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 3) then 1
    else if i = j ∧ (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3 ∧ i ≠ 4) then 1
    else 0

private def gC3Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if (i = 1 ∧ j = 2) ∨ (i = 4 ∧ j = 5) then -1
    else if (i = 2 ∧ j = 1) ∨ (i = 5 ∧ j = 4) then 1
    else if i = j ∧ (i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5) then 1
    else 0

private def gW2Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if (i = 6 ∧ j = 7) ∨ (i = 8 ∧ j = 9) then -1
    else if (i = 7 ∧ j = 6) ∨ (i = 9 ∧ j = 8) then 1
    else if i = j ∧ i.val < 6 then 1
    else 0

/-- Explicit compact unitary `SU(3)_c x SU(2)_L` elements inside `SO(10)`. -/
def gC1_10 : Matrix (Fin 10) (Fin 10) ℂ := giC gC1Z_re gC1Z_im
def gC2_10 : Matrix (Fin 10) (Fin 10) ℂ := giC gC2Z 0
def gC3_10 : Matrix (Fin 10) (Fin 10) ℂ := giC gC3Z 0
def gW1_10 : Matrix (Fin 10) (Fin 10) ℂ := giC gW1Z_re gW1Z_im
def gW2_10 : Matrix (Fin 10) (Fin 10) ℂ := giC gW2Z 0

private def uR10Z_re : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![1, 1, 1, 1, 1, 1, 0, 0, 0, 0]
private def uR10Z_im : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![0, 0, 0, 0, 0, 0, 1, 1, -1, -1]

private def vR10Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if (i = 6 ∧ j = 9) ∨ (i = 8 ∧ j = 7) then -1
    else if (i = 7 ∧ j = 8) ∨ (i = 9 ∧ j = 6) then 1
    else if i = j ∧ i.val < 6 then 1
    else 0

/-- Non-abelian `SU(2)_R` `'t Hooft` flux pair `(U_R10, V_R10)` inside `O(10)` (`V_R10 ∈ SO(10)`):
preserves `SU(3)_c x SU(2)_L x U(1)_{B-L}`, obeys the group commutator relation
`U_R10 * V_R10 = diag(+I_6, -I_4) * (V_R10 * U_R10)` (not central), and breaks `U(1)_Y`
(`V_R10 * Y10_C != Y10_C * V_R10`). -/
def U_R10 : Matrix (Fin 10) (Fin 10) ℂ := giC uR10Z_re uR10Z_im
def V_R10 : Matrix (Fin 10) (Fin 10) ℂ := giC vR10Z 0

/-- Canonical 4-scalar centralizer diagonal matrix `diag(c_1, c_1, c_1, c_2, c_2, c_2, c_3, c_3, c_4, c_4)`. -/
def centralizerDiag4 (c1 c2 c3 c4 : ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal ![c1, c1, c1, c2, c2, c2, c3, c3, c4, c4]

private def blockId10 : Fin 10 → Fin 4 := ![0, 0, 0, 1, 1, 1, 2, 2, 3, 3]
private def l3Diag10Z : Fin 10 → ℤ := ![1, -1, 0, -1, 1, 0, 0, 0, 0, 0]
private def s3Diag10Z : Fin 10 → ℤ := ![0, 0, 0, 0, 0, 0, 1, -1, -1, 1]
private def gC1DiagIdZ : Fin 10 → ℤ := ![1, 2, 3, 2, 1, 3, 3, 3, 3, 3]
private def gW1DiagIdZ : Fin 10 → ℤ := ![3, 3, 3, 3, 3, 3, 1, 2, 2, 1]

private lemma yDiag_and_cartan_sep_bool :
    ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
      (blockId10 i == blockId10 j) || (sixY10_diagZ i != sixY10_diagZ j)) = true ∧
    ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
      (i == j) || (blockId10 i != blockId10 j) ||
      (l3Diag10Z i != l3Diag10Z j) || (s3Diag10Z i != s3Diag10Z j)) = true ∧
    ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
      (i == j) || (blockId10 i != blockId10 j) ||
      (gC1DiagIdZ i != gC1DiagIdZ j) || (gW1DiagIdZ i != gW1DiagIdZ j)) = true := by
  decide +kernel

private lemma generators_blockDiag_bool :
    (List.finRange 8).all (fun a =>
      let p := embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2
      (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
        (blockId10 i == blockId10 j) || (p.1 i j == 0 && p.2 i j == 0)) = true ∧
    (List.finRange 3).all (fun b =>
      let p := embed22barZ (su2PauliZ b).1 (su2PauliZ b).2
      (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
        (blockId10 i == blockId10 j) || (p.1 i j == 0 && p.2 i j == 0)) = true ∧
    [ (gC1Z_re, gC1Z_im), (gC2Z, 0), (gC3Z, 0), (gW1Z_re, gW1Z_im), (gW2Z, 0) ].all (fun p =>
      (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
        (blockId10 i == blockId10 j) || (p.1 i j == 0 && p.2 i j == 0)) = true := by
  decide +kernel

private lemma diag_block_comm (f : Fin 4 → ℂ) {Ar Ai : Matrix (Fin 10) (Fin 10) ℤ}
    (hblk : ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
      (blockId10 i == blockId10 j) || (Ar i j == 0 && Ai i j == 0)) = true) :
    Matrix.diagonal (fun i => f (blockId10 i)) * giC Ar Ai =
      giC Ar Ai * Matrix.diagonal (fun i => f (blockId10 i)) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : blockId10 i = blockId10 j
  · rw [h, mul_comm]
  · have h0 := (List.all_eq_true.mp ((List.all_eq_true.mp hblk) i (List.mem_finRange i)))
      j (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with heq | ⟨hAr, hAi⟩
    · exact absurd heq h
    · have hZ : giC Ar Ai i j = 0 := by simp [giC, hAr, hAi]
      rw [hZ, mul_zero, zero_mul]

private lemma centralizerDiag4_eq_block (c1 c2 c3 c4 : ℂ) :
    centralizerDiag4 c1 c2 c3 c4 =
      Matrix.diagonal (fun i => (![c1, c2, c3, c4] : Fin 4 → ℂ) (blockId10 i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp [centralizerDiag4, blockId10]
  · simp [centralizerDiag4, hij]

private lemma algebra_gen_props_bool :
    (List.finRange 8).all (fun a =>
      let p := embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2
      matEqBool p.1ᵀ p.1 && matEqBool (-p.2ᵀ) p.2 &&
      matEqBool (p.1ᵀ * B10Z + B10Z * p.1) 0 &&
      matEqBool (p.2ᵀ * B10Z + B10Z * p.2) 0) = true ∧
    (List.finRange 3).all (fun b =>
      let p := embed22barZ (su2PauliZ b).1 (su2PauliZ b).2
      matEqBool p.1ᵀ p.1 && matEqBool (-p.2ᵀ) p.2 &&
      matEqBool (p.1ᵀ * B10Z + B10Z * p.1) 0 &&
      matEqBool (p.2ᵀ * B10Z + B10Z * p.2) 0) = true ∧
    matEqBool ((Matrix.diagonal sixY10_diagZ)ᵀ * B10Z + B10Z * Matrix.diagonal sixY10_diagZ) 0 = true ∧
    (∑ i : Fin 10, sixY10_diagZ i) = 0 ∧
    (List.finRange 8).all (fun a =>
      let p := embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2
      ((List.finRange 10).map fun i => p.1 i i).sum == 0 &&
      ((List.finRange 10).map fun i => p.2 i i).sum == 0) = true ∧
    (List.finRange 3).all (fun b =>
      let p := embed22barZ (su2PauliZ b).1 (su2PauliZ b).2
      ((List.finRange 10).map fun i => p.1 i i).sum == 0 &&
      ((List.finRange 10).map fun i => p.2 i i).sum == 0) = true := by
  decide +kernel

private def mkU10 (pairs : List (Fin 10 × Fin 10)) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if (i, j) ∈ pairs then -1 else if i = j then 1 else 0

private def mkL10 (pairs : List (Fin 10 × Fin 10)) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if (i, j) ∈ pairs then 1 else if i = j then 1 else 0

private lemma compact_group_unitary_B10_bool :
    matEqBool (gC1Z_reᵀ * gC1Z_re + gC1Z_imᵀ * gC1Z_im) 1 = true ∧
    matEqBool (-gC1Z_reᵀ * gC1Z_im + gC1Z_imᵀ * gC1Z_re) 0 = true ∧
    matEqBool (gC1Z_reᵀ * B10Z * gC1Z_re - gC1Z_imᵀ * B10Z * gC1Z_im) B10Z = true ∧
    matEqBool (gC1Z_reᵀ * B10Z * gC1Z_im + gC1Z_imᵀ * B10Z * gC1Z_re) 0 = true ∧
    matEqBool (gW1Z_reᵀ * gW1Z_re + gW1Z_imᵀ * gW1Z_im) 1 = true ∧
    matEqBool (-gW1Z_reᵀ * gW1Z_im + gW1Z_imᵀ * gW1Z_re) 0 = true ∧
    matEqBool (gW1Z_reᵀ * B10Z * gW1Z_re - gW1Z_imᵀ * B10Z * gW1Z_im) B10Z = true ∧
    matEqBool (gW1Z_reᵀ * B10Z * gW1Z_im + gW1Z_imᵀ * B10Z * gW1Z_re) 0 = true ∧
    matEqBool (gC2Zᵀ * gC2Z) 1 = true ∧ matEqBool (gC2Z * gC2Zᵀ) 1 = true ∧
    matEqBool (gC2Zᵀ * B10Z * gC2Z) B10Z = true ∧
    matEqBool (gC3Zᵀ * gC3Z) 1 = true ∧ matEqBool (gC3Z * gC3Zᵀ) 1 = true ∧
    matEqBool (gC3Zᵀ * B10Z * gC3Z) B10Z = true ∧
    matEqBool (gW2Zᵀ * gW2Z) 1 = true ∧ matEqBool (gW2Z * gW2Zᵀ) 1 = true ∧
    matEqBool (gW2Zᵀ * B10Z * gW2Z) B10Z = true ∧
    matEqBool gC2Z (mkU10 [(0,1),(3,4)] * mkL10 [(1,0),(4,3)] * mkU10 [(0,1),(3,4)]) = true ∧
    upperUnitriBool (mkU10 [(0,1),(3,4)]) = true ∧ lowerUnitriBool (mkL10 [(1,0),(4,3)]) = true ∧
    matEqBool gC3Z (mkU10 [(1,2),(4,5)] * mkL10 [(2,1),(5,4)] * mkU10 [(1,2),(4,5)]) = true ∧
    upperUnitriBool (mkU10 [(1,2),(4,5)]) = true ∧ lowerUnitriBool (mkL10 [(2,1),(5,4)]) = true ∧
    matEqBool gW2Z (mkU10 [(6,7),(8,9)] * mkL10 [(7,6),(9,8)] * mkU10 [(6,7),(8,9)]) = true ∧
    upperUnitriBool (mkU10 [(6,7),(8,9)]) = true ∧ lowerUnitriBool (mkL10 [(7,6),(9,8)]) = true := by
  decide +kernel

private def mkU10S (pairs : List (Fin 10 × Fin 10 × ℤ)) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    match pairs.find? (fun p => p.1 == i && p.2.1 == j) with
    | some p => p.2.2
    | none => if i = j then 1 else 0

private def su2RPropsBool : Bool :=
  let uV := mkU10S [(6, 9, -1), (7, 8, 1)]
  let lV := mkU10S [(9, 6, 1), (8, 7, -1)]
  matEqBool (uR10Z_reᵀ * uR10Z_re + uR10Z_imᵀ * uR10Z_im) 1 &&
  matEqBool (-uR10Z_reᵀ * uR10Z_im + uR10Z_imᵀ * uR10Z_re) 0 &&
  matEqBool (uR10Z_reᵀ * B10Z * uR10Z_re - uR10Z_imᵀ * B10Z * uR10Z_im) B10Z &&
  matEqBool (uR10Z_reᵀ * B10Z * uR10Z_im + uR10Z_imᵀ * B10Z * uR10Z_re) 0 &&
  matEqBool (vR10Zᵀ * vR10Z) 1 &&
  matEqBool (vR10Z * vR10Zᵀ) 1 &&
  matEqBool (vR10Zᵀ * B10Z * vR10Z) B10Z &&
  matEqBool vR10Z (uV * lV * uV) &&
  upperUnitriBool uV &&
  lowerUnitriBool lV &&
  matEqBool (uR10Z_re * vR10Z) (vR10Z * uR10Z_re)

private lemma su2RPropsBool_chk : su2RPropsBool = true := by decide +kernel

private def bl10Z : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![-1, -1, -1, 1, 1, 1, 0, 0, 0, 0]
private def y10Z : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal sixY10_diagZ
private def diagComm10Z : Matrix (Fin 10) (Fin 10) ℤ := Matrix.diagonal ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1]

private def su2R_R_su3_bool : Bool :=
  (List.finRange 8).all fun a =>
    let p := embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2
    matEqBool (uR10Z_re * p.1 - p.1 * uR10Z_re) 0 &&
    matEqBool (uR10Z_im * p.1 - p.1 * uR10Z_im) 0 &&
    matEqBool (uR10Z_re * p.2 - p.2 * uR10Z_re) 0 &&
    matEqBool (uR10Z_im * p.2 - p.2 * uR10Z_im) 0 &&
    matEqBool (vR10Z * p.1 - p.1 * vR10Z) 0 &&
    matEqBool (vR10Z * p.2 - p.2 * vR10Z) 0

private def su2R_R_su2_bool : Bool :=
  (List.finRange 3).all fun b =>
    let p := embed22barZ (su2PauliZ b).1 (su2PauliZ b).2
    matEqBool (uR10Z_re * p.1 - p.1 * uR10Z_re) 0 &&
    matEqBool (uR10Z_im * p.1 - p.1 * uR10Z_im) 0 &&
    matEqBool (uR10Z_re * p.2 - p.2 * uR10Z_re) 0 &&
    matEqBool (uR10Z_im * p.2 - p.2 * uR10Z_im) 0 &&
    matEqBool (vR10Z * p.1 - p.1 * vR10Z) 0 &&
    matEqBool (vR10Z * p.2 - p.2 * vR10Z) 0

private def su2RCommGSMBool : Bool :=
  su2R_R_su3_bool &&
  su2R_R_su2_bool &&
  matEqBool (uR10Z_re * bl10Z) (bl10Z * uR10Z_re) &&
  matEqBool (uR10Z_im * bl10Z) (bl10Z * uR10Z_im) &&
  matEqBool (vR10Z * bl10Z) (bl10Z * vR10Z) &&
  matEqBool (uR10Z_re * vR10Z) (diagComm10Z * (vR10Z * uR10Z_re)) &&
  matEqBool (uR10Z_im * vR10Z) (diagComm10Z * (vR10Z * uR10Z_im)) &&
  ((vR10Z * y10Z) 6 9 != (y10Z * vR10Z) 6 9) &&
  ((vR10Z * uR10Z_im) 6 9 != 0)

private lemma su2RCommGSMBool_chk : su2RCommGSMBool = true := by decide +kernel

private lemma giC_herm_of_bool {Ar Ai : Matrix (Fin 10) (Fin 10) ℤ}
    (h1 : matEqBool Arᵀ Ar = true) (h2 : matEqBool (-Aiᵀ) Ai = true) :
    (giC Ar Ai)ᴴ = giC Ar Ai := by
  rw [giC_dag, mat_eq_of_bool h1, mat_eq_of_bool h2]

private lemma giC_unitary_of_bool {Ar Ai : Matrix (Fin 10) (Fin 10) ℤ}
    (h1 : matEqBool (Arᵀ * Ar + Aiᵀ * Ai) 1 = true)
    (h2 : matEqBool (-Aiᵀ * Ar + Arᵀ * Ai) 0 = true)
    (h3 : matEqBool (Ar * Arᵀ + Ai * Aiᵀ) 1 = true)
    (h4 : matEqBool (Ai * Arᵀ - Ar * Aiᵀ) 0 = true) :
    (giC Ar Ai)ᴴ * giC Ar Ai = 1 ∧ giC Ar Ai * (giC Ar Ai)ᴴ = 1 := by
  rw [giC_dag, giC_mul, giC_mul]
  have ha1 : Arᵀ * Ar - -Aiᵀ * Ai = 1 := by
    simpa [sub_neg_eq_add] using mat_eq_of_bool h1
  have ha2 : Arᵀ * Ai + -Aiᵀ * Ar = 0 := by
    have := mat_eq_of_bool h2
    simpa [add_comm] using this
  have hb1 : Ar * Arᵀ - Ai * -Aiᵀ = 1 := by
    simpa [sub_neg_eq_add] using mat_eq_of_bool h3
  have hb2 : Ar * -Aiᵀ + Ai * Arᵀ = 0 := by
    have := mat_eq_of_bool h4
    simpa [sub_eq_add_neg, add_comm] using this
  rw [ha1, ha2, hb1, hb2, giC_one]
  exact ⟨rfl, rfl⟩

private lemma giC_unitary_real_of_bool {A : Matrix (Fin 10) (Fin 10) ℤ}
    (hL : matEqBool (Aᵀ * A) 1 = true) (hR : matEqBool (A * Aᵀ) 1 = true) :
    (giC A 0)ᴴ * giC A 0 = 1 ∧ giC A 0 * (giC A 0)ᴴ = 1 := by
  rw [giC_dag, Matrix.transpose_zero, neg_zero, giC_mul, giC_mul]
  simp [mat_eq_of_bool hL, mat_eq_of_bool hR, giC_one]

private lemma giC_B10_of_bool {Ar Ai : Matrix (Fin 10) (Fin 10) ℤ}
    (h1 : matEqBool (Arᵀ * B10Z * Ar - Aiᵀ * B10Z * Ai) B10Z = true)
    (h2 : matEqBool (Arᵀ * B10Z * Ai + Aiᵀ * B10Z * Ar) 0 = true) :
    (giC Ar Ai)ᵀ * B10_C * giC Ar Ai = B10_C := by
  unfold B10_C
  rw [giC_trans, giC_mul, giC_mul]
  have hre : (Arᵀ * B10Z - Aiᵀ * 0) * Ar - (Arᵀ * 0 + Aiᵀ * B10Z) * Ai = B10Z := by
    simpa [Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add] using mat_eq_of_bool h1
  have him : (Arᵀ * B10Z - Aiᵀ * 0) * Ai + (Arᵀ * 0 + Aiᵀ * B10Z) * Ar = 0 := by
    simpa [Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add] using mat_eq_of_bool h2
  rw [hre, him]

private lemma giC_B10_real_of_bool {A : Matrix (Fin 10) (Fin 10) ℤ}
    (h1 : matEqBool (Aᵀ * B10Z * A) B10Z = true) :
    (giC A 0)ᵀ * B10_C * giC A 0 = B10_C := by
  unfold B10_C
  rw [giC_trans, giC_mul, giC_mul]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero]
  rw [mat_eq_of_bool h1]

private lemma giC_diag_zero (d : Fin 10 → ℤ) :
    giC (Matrix.diagonal d) 0 = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [giC]
  · simp [giC, hij]

private lemma giC_diag_diag (dr di : Fin 10 → ℤ) :
    giC (Matrix.diagonal dr) (Matrix.diagonal di) =
      Matrix.diagonal (fun i => (dr i : ℂ) + (di i : ℂ) * Complex.I) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [giC]; ring
  · simp [giC, hij]

private lemma sixY10_eq_six_smul_Y10 :
    Matrix.diagonal (fun i => (sixY10_diagZ i : ℂ)) = (6 : ℂ) • Y10_C := by
  ext i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> (simp [sixY10_diagZ, Y10_C]; try norm_num)
  · simp [Y10_C, hij]

private lemma gen_diag_bool :
    matEqBool (embed33barZ (su3GellMannZ 2).1 (su3GellMannZ 2).2).1 (Matrix.diagonal l3Diag10Z) = true ∧
    matEqBool (embed33barZ (su3GellMannZ 2).1 (su3GellMannZ 2).2).2 0 = true ∧
    matEqBool (embed22barZ (su2PauliZ 2).1 (su2PauliZ 2).2).1 (Matrix.diagonal s3Diag10Z) = true ∧
    matEqBool (embed22barZ (su2PauliZ 2).1 (su2PauliZ 2).2).2 0 = true := by
  decide +kernel

private lemma gC1_10_eq_diag :
    gC1_10 = Matrix.diagonal ![Complex.I, -Complex.I, 1, -Complex.I, Complex.I, 1, 1, 1, 1, 1] := by
  unfold gC1_10 gC1Z_re gC1Z_im
  rw [giC_diag_diag]
  congr 1; ext i; fin_cases i <;> simp

private lemma gW1_10_eq_diag :
    gW1_10 = Matrix.diagonal ![1, 1, 1, 1, 1, 1, Complex.I, -Complex.I, -Complex.I, Complex.I] := by
  unfold gW1_10 gW1Z_re gW1Z_im
  rw [giC_diag_diag]
  congr 1; ext i; fin_cases i <;> simp

private lemma U_R10_eq_diag :
    U_R10 = Matrix.diagonal ![1, 1, 1, 1, 1, 1, Complex.I, Complex.I, -Complex.I, -Complex.I] := by
  unfold U_R10 uR10Z_re uR10Z_im
  rw [giC_diag_diag]
  congr 1; ext i; fin_cases i <;> simp

private def B10Z_nz_bool : Bool :=
  (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    (B10Z i j == 0) ||
    ((B10Z i j == 1) &&
     ((blockId10 i == 0 && blockId10 j == 1) || (blockId10 i == 1 && blockId10 j == 0) ||
      (blockId10 i == 2 && blockId10 j == 3) || (blockId10 i == 3 && blockId10 j == 2)))

private lemma B10Z_nz_bool_chk : B10Z_nz_bool = true := by decide +kernel

private lemma B10Z_nz_info (i j : Fin 10) (hB : B10Z i j ≠ 0) :
    B10Z i j = 1 ∧
    ((blockId10 i = 0 ∧ blockId10 j = 1) ∨ (blockId10 i = 1 ∧ blockId10 j = 0) ∨
     (blockId10 i = 2 ∧ blockId10 j = 3) ∨ (blockId10 i = 3 ∧ blockId10 j = 2)) := by
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp B10Z_nz_bool_chk) i (List.mem_finRange i)))
    j (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h0 | ⟨h1, hblk⟩
  · exact absurd h0 hB
  · exact ⟨h1, by tauto⟩

private def c3Code : Fin 3 → ℂ := ![Complex.I, -Complex.I, 1]
private def c1Code10 : Fin 10 → Fin 3 := ![0, 1, 2, 1, 0, 2, 2, 2, 2, 2]
private def w1Code10 : Fin 10 → Fin 3 := ![2, 2, 2, 2, 2, 2, 0, 1, 1, 0]

private def cwCodeSepBool : Bool :=
  ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    (gC1DiagIdZ i == gC1DiagIdZ j) || (c1Code10 i != c1Code10 j)) &&
  ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    (gW1DiagIdZ i == gW1DiagIdZ j) || (w1Code10 i != w1Code10 j))

private lemma cwCodeSepBool_chk : cwCodeSepBool = true := by decide +kernel

private lemma c3Code_inj {a b : Fin 3} (hab : a ≠ b) : c3Code a ≠ c3Code b := by
  intro heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  fin_cases a <;> fin_cases b <;>
    first | exact hab rfl | (simp [c3Code] at hre him; try linarith)

private lemma diagonal_comm_entry {n : ℕ} (d : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : M * Matrix.diagonal d = Matrix.diagonal d * M) (i j : Fin n) :
    (d j - d i) * M i j = 0 := by
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  linear_combination hij

private lemma schur_centralizer_from_algebra (M : Matrix (Fin 10) (Fin 10) ℂ)
    (hY : M * Y10_C = Y10_C * M)
    (hSU3 : ∀ a : Fin 8, M * genSU3_10 a = genSU3_10 a * M)
    (hSU2 : ∀ b : Fin 3, M * genSU2_10 b = genSU2_10 b * M) :
    ∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4 := by
  have hY6 : M * Matrix.diagonal (fun i => (sixY10_diagZ i : ℂ)) =
      Matrix.diagonal (fun i => (sixY10_diagZ i : ℂ)) * M := by
    rw [sixY10_eq_six_smul_Y10, Matrix.mul_smul, Matrix.smul_mul, hY]
  have hL3 : M * Matrix.diagonal (fun i => (l3Diag10Z i : ℂ)) =
      Matrix.diagonal (fun i => (l3Diag10Z i : ℂ)) * M := by
    have hgen := hSU3 2
    have heq : genSU3_10 2 = Matrix.diagonal (fun i => (l3Diag10Z i : ℂ)) := by
      rw [genSU3_10, mat_eq_of_bool gen_diag_bool.1, mat_eq_of_bool gen_diag_bool.2.1, giC_diag_zero]
    rwa [← heq]
  have hS3 : M * Matrix.diagonal (fun i => (s3Diag10Z i : ℂ)) =
      Matrix.diagonal (fun i => (s3Diag10Z i : ℂ)) * M := by
    have hgen := hSU2 2
    have heq : genSU2_10 2 = Matrix.diagonal (fun i => (s3Diag10Z i : ℂ)) := by
      rw [genSU2_10, mat_eq_of_bool gen_diag_bool.2.2.1, mat_eq_of_bool gen_diag_bool.2.2.2, giC_diag_zero]
    rwa [← heq]
  rcases yDiag_and_cartan_sep_bool with ⟨hb_sep, hl_sep, _⟩
  have hoff : ∀ i j : Fin 10, i ≠ j → M i j = 0 := by
    intro i j hij
    by_cases hblk : blockId10 i = blockId10 j
    · have hsep := (List.all_eq_true.mp ((List.all_eq_true.mp hl_sep) i (List.mem_finRange i)))
        j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hsep
      rcases hsep with ((h_ij | h_blk) | hL) | hS
      · exact absurd h_ij hij
      · exact absurd hblk h_blk
      · have he := diagonal_comm_entry (fun k => (l3Diag10Z k : ℂ)) M hL3 i j
        have hne : ((l3Diag10Z j : ℂ) - (l3Diag10Z i : ℂ)) ≠ 0 := by
          rw [← Int.cast_sub, Int.cast_ne_zero]
          omega
        exact (mul_eq_zero.mp he).resolve_left hne
      · have he := diagonal_comm_entry (fun k => (s3Diag10Z k : ℂ)) M hS3 i j
        have hne : ((s3Diag10Z j : ℂ) - (s3Diag10Z i : ℂ)) ≠ 0 := by
          rw [← Int.cast_sub, Int.cast_ne_zero]
          omega
        exact (mul_eq_zero.mp he).resolve_left hne
    · have hsep := (List.all_eq_true.mp ((List.all_eq_true.mp hb_sep) i (List.mem_finRange i)))
        j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hsep
      rcases hsep with h_blk | hYsep
      · exact absurd h_blk hblk
      · have he := diagonal_comm_entry (fun k => (sixY10_diagZ k : ℂ)) M hY6 i j
        have hne : ((sixY10_diagZ j : ℂ) - (sixY10_diagZ i : ℂ)) ≠ 0 := by
          rw [← Int.cast_sub, Int.cast_ne_zero]
          omega
        exact (mul_eq_zero.mp he).resolve_left hne
  have hMdiag : M = Matrix.diagonal (fun i => M i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hoff i j hij, hij]
  have hM01 : M 0 0 = M 1 1 := by
    have h01 := congrFun (congrFun (hSU3 0) 0) 1
    rw [hMdiag] at h01
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    have hv : genSU3_10 0 0 1 = 1 := by simp [genSU3_10, embed33barZ, su3GellMannZ, giC]
    rw [hv, mul_one, one_mul] at h01
    exact h01
  have hM02 : M 0 0 = M 2 2 := by
    have h02 := congrFun (congrFun (hSU3 3) 0) 2
    rw [hMdiag] at h02
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h02
    have hv : genSU3_10 3 0 2 = 1 := by simp [genSU3_10, embed33barZ, su3GellMannZ, giC]
    rw [hv, mul_one, one_mul] at h02
    exact h02
  have hM34 : M 3 3 = M 4 4 := by
    have h34 := congrFun (congrFun (hSU3 0) 3) 4
    rw [hMdiag] at h34
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h34
    have hv : genSU3_10 0 3 4 = -1 := by simp [genSU3_10, embed33barZ, su3GellMannZ, giC]
    rw [hv] at h34
    linear_combination -h34
  have hM35 : M 3 3 = M 5 5 := by
    have h35 := congrFun (congrFun (hSU3 3) 3) 5
    rw [hMdiag] at h35
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h35
    have hv : genSU3_10 3 3 5 = -1 := by simp [genSU3_10, embed33barZ, su3GellMannZ, giC]
    rw [hv] at h35
    linear_combination -h35
  have hM67 : M 6 6 = M 7 7 := by
    have h67 := congrFun (congrFun (hSU2 0) 6) 7
    rw [hMdiag] at h67
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h67
    have hv : genSU2_10 0 6 7 = 1 := by simp [genSU2_10, embed22barZ, su2PauliZ, giC]
    rw [hv, mul_one, one_mul] at h67
    exact h67
  have hM89 : M 8 8 = M 9 9 := by
    have h89 := congrFun (congrFun (hSU2 0) 8) 9
    rw [hMdiag] at h89
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h89
    have hv : genSU2_10 0 8 9 = -1 := by simp [genSU2_10, embed22barZ, su2PauliZ, giC]
    rw [hv] at h89
    linear_combination -h89
  refine ⟨M 0 0, M 3 3, M 6 6, M 8 8, ?_⟩
  rw [hMdiag]
  ext i j
  by_cases hij : i = j
  · subst hij
    unfold centralizerDiag4
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    fin_cases i
    · rfl
    · exact hM01.symm
    · exact hM02.symm
    · rfl
    · exact hM34.symm
    · exact hM35.symm
    · rfl
    · exact hM67.symm
    · rfl
    · exact hM89.symm
  · simp [centralizerDiag4, hij]

private lemma gY_block_distinct :
    let zeta : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5
    let d : Fin 10 → ℂ := ![zeta⁻¹ ^ 2, zeta⁻¹ ^ 2, zeta⁻¹ ^ 2,
      zeta ^ 2, zeta ^ 2, zeta ^ 2, zeta ^ 3, zeta ^ 3, zeta⁻¹ ^ 3, zeta⁻¹ ^ 3]
    ∀ i j : Fin 10, blockId10 i ≠ blockId10 j → d i ≠ d j := by
  intro zeta d i j hblk
  have hinv : zeta⁻¹ = ((3 : ℂ) - 4 * Complex.I) / 5 := by
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.ext_iff]
    constructor <;> simp [zeta] <;> norm_num
  have hm2 : zeta⁻¹ ^ 2 = (-7 - 24 * Complex.I) / 25 := by
    rw [hinv, sq, Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hp2 : zeta ^ 2 = (-7 + 24 * Complex.I) / 25 := by
    dsimp only [zeta]
    rw [sq, Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hp3 : zeta ^ 3 = (-117 + 44 * Complex.I) / 125 := by
    dsimp only [zeta]
    rw [pow_succ, sq, Complex.ext_iff]
    constructor <;> simp <;> norm_num
  have hm3 : zeta⁻¹ ^ 3 = (-117 - 44 * Complex.I) / 125 := by
    rw [hinv, pow_succ, sq, Complex.ext_iff]
    constructor <;> simp <;> norm_num
  let bVal : Fin 4 → ℂ := ![(-7 - 24 * Complex.I) / 25, (-7 + 24 * Complex.I) / 25,
    (-117 + 44 * Complex.I) / 125, (-117 - 44 * Complex.I) / 125]
  have hbvals : ∀ k : Fin 10, d k = bVal (blockId10 k) := by
    intro k
    fin_cases k <;> simp [d, bVal, blockId10, hm2, hp2, hp3, hm3]
  have hb_inj : ∀ a b : Fin 4, a ≠ b → bVal a ≠ bVal b := by
    intro a b hab heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    fin_cases a <;> fin_cases b <;>
      first | exact hab rfl | (simp [bVal] at hre him; try linarith)
  rw [hbvals i, hbvals j]
  exact hb_inj (blockId10 i) (blockId10 j) hblk

private lemma schur_centralizer_from_group (M : Matrix (Fin 10) (Fin 10) ℂ)
    (hgY : M * gY_10 = gY_10 * M)
    (hgC1 : M * gC1_10 = gC1_10 * M)
    (hgC2 : M * gC2_10 = gC2_10 * M)
    (hgC3 : M * gC3_10 = gC3_10 * M)
    (hgW1 : M * gW1_10 = gW1_10 * M)
    (hgW2 : M * gW2_10 = gW2_10 * M) :
    ∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4 := by
  let dY : Fin 10 → ℂ := ![(((3 : ℂ) + 4 * Complex.I) / 5)⁻¹ ^ 2, (((3 : ℂ) + 4 * Complex.I) / 5)⁻¹ ^ 2,
    (((3 : ℂ) + 4 * Complex.I) / 5)⁻¹ ^ 2, (((3 : ℂ) + 4 * Complex.I) / 5) ^ 2,
    (((3 : ℂ) + 4 * Complex.I) / 5) ^ 2, (((3 : ℂ) + 4 * Complex.I) / 5) ^ 2,
    (((3 : ℂ) + 4 * Complex.I) / 5) ^ 3, (((3 : ℂ) + 4 * Complex.I) / 5) ^ 3,
    (((3 : ℂ) + 4 * Complex.I) / 5)⁻¹ ^ 3, (((3 : ℂ) + 4 * Complex.I) / 5)⁻¹ ^ 3]
  let dC1 : Fin 10 → ℂ := ![Complex.I, -Complex.I, 1, -Complex.I, Complex.I, 1, 1, 1, 1, 1]
  let dW1 : Fin 10 → ℂ := ![1, 1, 1, 1, 1, 1, Complex.I, -Complex.I, -Complex.I, Complex.I]
  rw [gC1_10_eq_diag] at hgC1
  rw [gW1_10_eq_diag] at hgW1
  rcases yDiag_and_cartan_sep_bool with ⟨_, _, hg_sep⟩
  have hc_eq : ∀ k : Fin 10, dC1 k = c3Code (c1Code10 k) := by
    intro k; fin_cases k <;> simp [dC1, c3Code, c1Code10]
  have hw_eq : ∀ k : Fin 10, dW1 k = c3Code (w1Code10 k) := by
    intro k; fin_cases k <;> simp [dW1, c3Code, w1Code10]
  have hcw := (Bool.and_eq_true _ _).mp cwCodeSepBool_chk
  have hC1_sep : ∀ i j : Fin 10, gC1DiagIdZ i ≠ gC1DiagIdZ j → dC1 i ≠ dC1 j := by
    intro i j hij
    rw [hc_eq i, hc_eq j]
    have hsep := (List.all_eq_true.mp ((List.all_eq_true.mp hcw.1) i (List.mem_finRange i)))
      j (List.mem_finRange j)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hsep
    exact c3Code_inj (hsep.resolve_left hij)
  have hW1_sep : ∀ i j : Fin 10, gW1DiagIdZ i ≠ gW1DiagIdZ j → dW1 i ≠ dW1 j := by
    intro i j hij
    rw [hw_eq i, hw_eq j]
    have hsep := (List.all_eq_true.mp ((List.all_eq_true.mp hcw.2) i (List.mem_finRange i)))
      j (List.mem_finRange j)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hsep
    exact c3Code_inj (hsep.resolve_left hij)
  have hoff : ∀ i j : Fin 10, i ≠ j → M i j = 0 := by
    intro i j hij
    by_cases hblk : blockId10 i = blockId10 j
    · have hsep := (List.all_eq_true.mp ((List.all_eq_true.mp hg_sep) i (List.mem_finRange i)))
        j (List.mem_finRange j)
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hsep
      rcases hsep with ((h_ij | h_blk) | hC) | hW
      · exact absurd h_ij hij
      · exact absurd hblk h_blk
      · have he := diagonal_comm_entry dC1 M hgC1 i j
        exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hC1_sep i j hC).symm)
      · have he := diagonal_comm_entry dW1 M hgW1 i j
        exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hW1_sep i j hW).symm)
    · have he := diagonal_comm_entry dY M hgY i j
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (gY_block_distinct i j hblk).symm)
  have hMdiag : M = Matrix.diagonal (fun i => M i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hoff i j hij, hij]
  have hM01 : M 0 0 = M 1 1 := by
    have h01 := congrFun (congrFun hgC2 0) 1
    rw [hMdiag] at h01
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    have hv : gC2_10 0 1 = -1 := by simp [gC2_10, giC, gC2Z]
    rw [hv] at h01
    linear_combination -h01
  have hM12 : M 1 1 = M 2 2 := by
    have h12 := congrFun (congrFun hgC3 1) 2
    rw [hMdiag] at h12
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h12
    have hv : gC3_10 1 2 = -1 := by simp [gC3_10, giC, gC3Z]
    rw [hv] at h12
    linear_combination -h12
  have hM34 : M 3 3 = M 4 4 := by
    have h34 := congrFun (congrFun hgC2 3) 4
    rw [hMdiag] at h34
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h34
    have hv : gC2_10 3 4 = -1 := by simp [gC2_10, giC, gC2Z]
    rw [hv] at h34
    linear_combination -h34
  have hM45 : M 4 4 = M 5 5 := by
    have h45 := congrFun (congrFun hgC3 4) 5
    rw [hMdiag] at h45
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h45
    have hv : gC3_10 4 5 = -1 := by simp [gC3_10, giC, gC3Z]
    rw [hv] at h45
    linear_combination -h45
  have hM67 : M 6 6 = M 7 7 := by
    have h67 := congrFun (congrFun hgW2 6) 7
    rw [hMdiag] at h67
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h67
    have hv : gW2_10 6 7 = -1 := by simp [gW2_10, giC, gW2Z]
    rw [hv] at h67
    linear_combination -h67
  have hM89 : M 8 8 = M 9 9 := by
    have h89 := congrFun (congrFun hgW2 8) 9
    rw [hMdiag] at h89
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h89
    have hv : gW2_10 8 9 = -1 := by simp [gW2_10, giC, gW2Z]
    rw [hv] at h89
    linear_combination -h89
  refine ⟨M 0 0, M 3 3, M 6 6, M 8 8, ?_⟩
  rw [hMdiag]
  ext i j
  by_cases hij : i = j
  · subst hij
    unfold centralizerDiag4
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    fin_cases i
    · rfl
    · exact hM01.symm
    · exact (hM01.trans hM12).symm
    · rfl
    · exact hM34.symm
    · exact (hM34.trans hM45).symm
    · rfl
    · exact hM67.symm
    · rfl
    · exact hM89.symm
  · simp [centralizerDiag4, hij]

private lemma gY_diag_unitary_det (z : ℂ) (hz : z ≠ 0) (hs : star z = z⁻¹) :
    let d : Fin 10 → ℂ := ![z⁻¹ ^ 2, z⁻¹ ^ 2, z⁻¹ ^ 2, z ^ 2, z ^ 2, z ^ 2, z ^ 3, z ^ 3, z⁻¹ ^ 3, z⁻¹ ^ 3]
    (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 ∧ (Matrix.diagonal d).det = 1 := by
  intro d
  have hiz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  have hs' : (starRingEnd ℂ) z = z⁻¹ := hs
  refine ⟨?_, ?_⟩
  · rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    fin_cases i <;>
      (simp [d, hs']; first | exact mul_inv_cancel₀ (pow_ne_zero _ hz) | exact inv_mul_cancel₀ (pow_ne_zero _ hz))
  · rw [Matrix.det_diagonal]
    calc ∏ i : Fin 10, d i = d 0 * d 1 * d 2 * d 3 * d 4 * d 5 * d 6 * d 7 * d 8 * d 9 := fin10_prod_eq d
      _ = (z⁻¹ * z) ^ 12 := by
        simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      _ = 1 := by rw [hiz, one_pow]

private lemma gY_diag_B10 (z : ℂ) (hz : z ≠ 0) :
    let d : Fin 10 → ℂ := ![z⁻¹ ^ 2, z⁻¹ ^ 2, z⁻¹ ^ 2, z ^ 2, z ^ 2, z ^ 2, z ^ 3, z ^ 3, z⁻¹ ^ 3, z⁻¹ ^ 3]
    (Matrix.diagonal d)ᵀ * B10_C * Matrix.diagonal d = B10_C := by
  intro d
  rw [Matrix.diagonal_transpose]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hB : B10Z i j = 0
  · have h0 : B10_C i j = 0 := by simp [B10_C, giC, hB]
    rw [h0, mul_zero, zero_mul]
  · obtain ⟨hBz, hblk⟩ := B10Z_nz_info i j hB
    have hB1 : B10_C i j = 1 := by simp [B10_C, giC, hBz]
    rw [hB1, mul_one]
    let bPow : Fin 4 → ℂ := ![z⁻¹ ^ 2, z ^ 2, z ^ 3, z⁻¹ ^ 3]
    have hd : ∀ k : Fin 10, d k = bPow (blockId10 k) := by
      intro k; fin_cases k <;> rfl
    have hiz : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    have hzi : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    rw [hd i, hd j]
    rcases hblk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      calc bPow 0 * bPow 1 = (z⁻¹ * z) ^ 2 := by dsimp [bPow]; ring
        _ = 1 := by rw [hiz, one_pow]
    · rw [h1, h2]
      calc bPow 1 * bPow 0 = (z * z⁻¹) ^ 2 := by dsimp [bPow]; ring
        _ = 1 := by rw [hzi, one_pow]
    · rw [h1, h2]
      calc bPow 2 * bPow 3 = (z * z⁻¹) ^ 3 := by dsimp [bPow]; ring
        _ = 1 := by rw [hzi, one_pow]
    · rw [h1, h2]
      calc bPow 3 * bPow 2 = (z⁻¹ * z) ^ 3 := by dsimp [bPow]; ring
        _ = 1 := by rw [hiz, one_pow]

private lemma so10_alg_props :
    Y10_Cᴴ = Y10_C ∧ Y10_C.trace = 0 ∧ Y10_Cᵀ * B10_C + B10_C * Y10_C = 0 ∧
    (∀ a : Fin 8, (genSU3_10 a)ᴴ = genSU3_10 a ∧ (genSU3_10 a).trace = 0 ∧
      (genSU3_10 a)ᵀ * B10_C + B10_C * genSU3_10 a = 0) ∧
    (∀ b : Fin 3, (genSU2_10 b)ᴴ = genSU2_10 b ∧ (genSU2_10 b).trace = 0 ∧
      (genSU2_10 b)ᵀ * B10_C + B10_C * genSU2_10 b = 0) := by
  rcases algebra_gen_props_bool with ⟨hsu3_b, hsu2_b, hy_b10, hy_tr, hsu3_tr, hsu2_tr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Y10_C
    rw [Matrix.diagonal_conjTranspose]
    congr 1; ext i; fin_cases i <;> simp
  · simp only [Y10_C, Matrix.trace_diagonal, fin10_sum_eq]; norm_num
  · have h6 : ((Matrix.diagonal sixY10_diagZ)ᵀ * B10Z + B10Z * Matrix.diagonal sixY10_diagZ) = 0 :=
      mat_eq_of_bool hy_b10
    have h6C : (giC (Matrix.diagonal sixY10_diagZ) 0)ᵀ * B10_C +
        B10_C * giC (Matrix.diagonal sixY10_diagZ) 0 = 0 := by
      unfold B10_C
      rw [giC_trans, giC_mul, giC_mul, giC_add]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero]
      rw [h6, giC_zero]
    have hY_eq : giC (Matrix.diagonal sixY10_diagZ) 0 = (6 : ℂ) • Y10_C := by
      rw [giC_diag_zero, sixY10_eq_six_smul_Y10]
    rw [hY_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at h6C
    exact smul_eq_zero_iff_right (by norm_num : (6 : ℂ) ≠ 0) |>.mp h6C
  · intro a
    have ha := (List.all_eq_true.mp hsu3_b) a (List.mem_finRange a)
    simp only [Bool.and_eq_true] at ha
    rcases ha with ⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩
    have htr := (List.all_eq_true.mp hsu3_tr) a (List.mem_finRange a)
    simp only [Bool.and_eq_true, beq_iff_eq] at htr
    refine ⟨giC_herm_of_bool ha1 ha2, ?_, ?_⟩
    · simp only [genSU3_10, giC, Matrix.trace, Matrix.diag_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ht1 : (∑ i : Fin 10, (((embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).1 i i : ℤ) : ℂ)) = 0 := by
        rw [← Int.cast_sum, Fin.sum_univ_def, htr.1]; simp
      have ht2 : (∑ i : Fin 10, (((embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).2 i i : ℤ) : ℂ)) = 0 := by
        rw [← Int.cast_sum, Fin.sum_univ_def, htr.2]; simp
      rw [ht1, ht2]; simp
    · unfold genSU3_10 B10_C
      rw [giC_trans, giC_mul, giC_mul, giC_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, zero_add]
      rw [mat_eq_of_bool ha3, mat_eq_of_bool ha4, giC_zero]
  · intro b
    have hb := (List.all_eq_true.mp hsu2_b) b (List.mem_finRange b)
    simp only [Bool.and_eq_true] at hb
    rcases hb with ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩
    have htr := (List.all_eq_true.mp hsu2_tr) b (List.mem_finRange b)
    simp only [Bool.and_eq_true, beq_iff_eq] at htr
    refine ⟨giC_herm_of_bool hb1 hb2, ?_, ?_⟩
    · simp only [genSU2_10, giC, Matrix.trace, Matrix.diag_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ht1 : (∑ i : Fin 10, (((embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).1 i i : ℤ) : ℂ)) = 0 := by
        rw [← Int.cast_sum, Fin.sum_univ_def, htr.1]; simp
      have ht2 : (∑ i : Fin 10, (((embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).2 i i : ℤ) : ℂ)) = 0 := by
        rw [← Int.cast_sum, Fin.sum_univ_def, htr.2]; simp
      rw [ht1, ht2]; simp
    · unfold genSU2_10 B10_C
      rw [giC_trans, giC_mul, giC_mul, giC_add]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, zero_add]
      rw [mat_eq_of_bool hb3, mat_eq_of_bool hb4, giC_zero]

private lemma so10_grp_props :
    (gY_10ᴴ * gY_10 = 1 ∧ gY_10ᵀ * B10_C * gY_10 = B10_C ∧ gY_10.det = 1) ∧
    (gC1_10ᴴ * gC1_10 = 1 ∧ gC1_10ᵀ * B10_C * gC1_10 = B10_C ∧ gC1_10.det = 1) ∧
    (gC2_10ᴴ * gC2_10 = 1 ∧ gC2_10ᵀ * B10_C * gC2_10 = B10_C ∧ gC2_10.det = 1) ∧
    (gC3_10ᴴ * gC3_10 = 1 ∧ gC3_10ᵀ * B10_C * gC3_10 = B10_C ∧ gC3_10.det = 1) ∧
    (gW1_10ᴴ * gW1_10 = 1 ∧ gW1_10ᵀ * B10_C * gW1_10 = B10_C ∧ gW1_10.det = 1) ∧
    (gW2_10ᴴ * gW2_10 = 1 ∧ gW2_10ᵀ * B10_C * gW2_10 = B10_C ∧ gW2_10.det = 1) := by
  rcases compact_group_unitary_B10_bool with ⟨_, _, hc1_3, hc1_4, _, _, hw1_3, hw1_4,
    hc2_1, hc2_2, hc2_3, hc3_1, hc3_2, hc3_3, hw2_1, hw2_2, hw2_3,
    hc2_ulu, hc2_u, hc2_l, hc3_ulu, hc3_u, hc3_l, hw2_ulu, hw2_u, hw2_l⟩
  have hzeta_mul_star : star (((3 : ℂ) + 4 * Complex.I) / 5) * (((3 : ℂ) + 4 * Complex.I) / 5) = 1 := by
    rw [Complex.ext_iff]
    constructor <;> simp [Complex.mul_re, Complex.mul_im] <;> norm_num
  have hzeta_ne : (((3 : ℂ) + 4 * Complex.I) / 5) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre
  have hstar_inv : star (((3 : ℂ) + 4 * Complex.I) / 5) = (((3 : ℂ) + 4 * Complex.I) / 5)⁻¹ :=
    eq_inv_of_mul_eq_one_left hzeta_mul_star
  have hgY_ud := gY_diag_unitary_det (((3 : ℂ) + 4 * Complex.I) / 5) hzeta_ne hstar_inv
  have hgY_b := gY_diag_B10 (((3 : ℂ) + 4 * Complex.I) / 5) hzeta_ne
  change gY_10ᴴ * gY_10 = 1 ∧ gY_10.det = 1 at hgY_ud
  change gY_10ᵀ * B10_C * gY_10 = B10_C at hgY_b
  have hgY_props : gY_10ᴴ * gY_10 = 1 ∧ gY_10ᵀ * B10_C * gY_10 = B10_C ∧ gY_10.det = 1 :=
    ⟨hgY_ud.1, hgY_b, hgY_ud.2⟩
  have hc1_det : gC1_10.det = 1 := by
    rw [gC1_10_eq_diag, Matrix.det_diagonal, fin10_prod_eq]
    calc Complex.I * -Complex.I * 1 * -Complex.I * Complex.I * 1 * 1 * 1 * 1 * 1
        = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hw1_det : gW1_10.det = 1 := by
    rw [gW1_10_eq_diag, Matrix.det_diagonal, fin10_prod_eq]
    calc (1 : ℂ) * 1 * 1 * 1 * 1 * 1 * Complex.I * -Complex.I * -Complex.I * Complex.I
        = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hc1_unit : gC1_10ᴴ * gC1_10 = 1 := by
    rw [gC1_10_eq_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  have hw1_unit : gW1_10ᴴ * gW1_10 = 1 := by
    rw [gW1_10_eq_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp
  refine ⟨hgY_props,
    ⟨hc1_unit, giC_B10_of_bool hc1_3 hc1_4, hc1_det⟩,
    ⟨(giC_unitary_real_of_bool hc2_1 hc2_2).1, giC_B10_real_of_bool hc2_3,
      by simpa [gC2_10, giC] using det_eq_one_of_ULU_cast hc2_ulu hc2_u hc2_l⟩,
    ⟨(giC_unitary_real_of_bool hc3_1 hc3_2).1, giC_B10_real_of_bool hc3_3,
      by simpa [gC3_10, giC] using det_eq_one_of_ULU_cast hc3_ulu hc3_u hc3_l⟩,
    ⟨hw1_unit, giC_B10_of_bool hw1_3 hw1_4, hw1_det⟩,
    ⟨(giC_unitary_real_of_bool hw2_1 hw2_2).1, giC_B10_real_of_bool hw2_3,
      by simpa [gW2_10, giC] using det_eq_one_of_ULU_cast hw2_ulu hw2_u hw2_l⟩⟩

private lemma so10_centralizer_B10_comm :
    (∀ M : Matrix (Fin 10) (Fin 10) ℂ,
      (M * Y10_C = Y10_C * M ∧ (∀ a, M * genSU3_10 a = genSU3_10 a * M) ∧
        (∀ b, M * genSU2_10 b = genSU2_10 b * M)) ↔
      (∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4)) ∧
    (∀ M : Matrix (Fin 10) (Fin 10) ℂ,
      (M * gY_10 = gY_10 * M ∧ M * gC1_10 = gC1_10 * M ∧ M * gC2_10 = gC2_10 * M ∧
       M * gC3_10 = gC3_10 * M ∧ M * gW1_10 = gW1_10 * M ∧ M * gW2_10 = gW2_10 * M) ↔
      (∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4)) ∧
    (∀ c1 c2 c3 c4 : ℂ,
      (centralizerDiag4 c1 c2 c3 c4)ᵀ * B10_C * centralizerDiag4 c1 c2 c3 c4 = B10_C ↔
      (c1 * c2 = 1 ∧ c3 * c4 = 1)) ∧
    (∀ U V : Matrix (Fin 10) (Fin 10) ℂ,
      (U * Y10_C = Y10_C * U ∧ (∀ a, U * genSU3_10 a = genSU3_10 a * U) ∧
        (∀ b, U * genSU2_10 b = genSU2_10 b * U)) →
      (V * Y10_C = Y10_C * V ∧ (∀ a, V * genSU3_10 a = genSU3_10 a * V) ∧
        (∀ b, V * genSU2_10 b = genSU2_10 b * V)) →
      U * V = V * U ∧ (∀ z : ℂ, z ≠ 1 → U * V ≠ 0 → U * V ≠ z • (V * U))) := by
  rcases generators_blockDiag_bool with ⟨hbd_su3, hbd_su2, hbd_grp⟩
  have hdiag_comm_alg : ∀ c1 c2 c3 c4 : ℂ,
      centralizerDiag4 c1 c2 c3 c4 * Y10_C = Y10_C * centralizerDiag4 c1 c2 c3 c4 ∧
      (∀ a : Fin 8, centralizerDiag4 c1 c2 c3 c4 * genSU3_10 a = genSU3_10 a * centralizerDiag4 c1 c2 c3 c4) ∧
      (∀ b : Fin 3, centralizerDiag4 c1 c2 c3 c4 * genSU2_10 b = genSU2_10 b * centralizerDiag4 c1 c2 c3 c4) := by
    intro c1 c2 c3 c4
    refine ⟨?_, fun a => ?_, fun b => ?_⟩
    · dsimp only [centralizerDiag4, Y10_C]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    · rw [centralizerDiag4_eq_block]
      exact diag_block_comm ![c1, c2, c3, c4] ((List.all_eq_true.mp hbd_su3) a (List.mem_finRange a))
    · rw [centralizerDiag4_eq_block]
      exact diag_block_comm ![c1, c2, c3, c4] ((List.all_eq_true.mp hbd_su2) b (List.mem_finRange b))
  have hdiag_comm_grp : ∀ c1 c2 c3 c4 : ℂ,
      centralizerDiag4 c1 c2 c3 c4 * gY_10 = gY_10 * centralizerDiag4 c1 c2 c3 c4 ∧
      centralizerDiag4 c1 c2 c3 c4 * gC1_10 = gC1_10 * centralizerDiag4 c1 c2 c3 c4 ∧
      centralizerDiag4 c1 c2 c3 c4 * gC2_10 = gC2_10 * centralizerDiag4 c1 c2 c3 c4 ∧
      centralizerDiag4 c1 c2 c3 c4 * gC3_10 = gC3_10 * centralizerDiag4 c1 c2 c3 c4 ∧
      centralizerDiag4 c1 c2 c3 c4 * gW1_10 = gW1_10 * centralizerDiag4 c1 c2 c3 c4 ∧
      centralizerDiag4 c1 c2 c3 c4 * gW2_10 = gW2_10 * centralizerDiag4 c1 c2 c3 c4 := by
    intro c1 c2 c3 c4
    have hgl := List.all_eq_true.mp hbd_grp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [centralizerDiag4, gY_10]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    · rw [centralizerDiag4_eq_block]; exact diag_block_comm ![c1, c2, c3, c4] (hgl (gC1Z_re, gC1Z_im) (by simp))
    · rw [centralizerDiag4_eq_block]; exact diag_block_comm ![c1, c2, c3, c4] (hgl (gC2Z, 0) (by simp))
    · rw [centralizerDiag4_eq_block]; exact diag_block_comm ![c1, c2, c3, c4] (hgl (gC3Z, 0) (by simp))
    · rw [centralizerDiag4_eq_block]; exact diag_block_comm ![c1, c2, c3, c4] (hgl (gW1Z_re, gW1Z_im) (by simp))
    · rw [centralizerDiag4_eq_block]; exact diag_block_comm ![c1, c2, c3, c4] (hgl (gW2Z, 0) (by simp))
  have hIffAlg : ∀ M : Matrix (Fin 10) (Fin 10) ℂ,
      (M * Y10_C = Y10_C * M ∧ (∀ a, M * genSU3_10 a = genSU3_10 a * M) ∧
        (∀ b, M * genSU2_10 b = genSU2_10 b * M)) ↔
      (∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4) := fun M =>
    ⟨fun ⟨h1, h2, h3⟩ => schur_centralizer_from_algebra M h1 h2 h3,
     fun ⟨c1, c2, c3, c4, hM⟩ => hM ▸ hdiag_comm_alg c1 c2 c3 c4⟩
  have hIffGrp : ∀ M : Matrix (Fin 10) (Fin 10) ℂ,
      (M * gY_10 = gY_10 * M ∧ M * gC1_10 = gC1_10 * M ∧ M * gC2_10 = gC2_10 * M ∧
       M * gC3_10 = gC3_10 * M ∧ M * gW1_10 = gW1_10 * M ∧ M * gW2_10 = gW2_10 * M) ↔
      (∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4) := fun M =>
    ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => schur_centralizer_from_group M h1 h2 h3 h4 h5 h6,
     fun ⟨c1, c2, c3, c4, hM⟩ => hM ▸ hdiag_comm_grp c1 c2 c3 c4⟩
  have hB10_red : ∀ c1 c2 c3 c4 : ℂ,
      (centralizerDiag4 c1 c2 c3 c4)ᵀ * B10_C * centralizerDiag4 c1 c2 c3 c4 = B10_C ↔
      (c1 * c2 = 1 ∧ c3 * c4 = 1) := by
    intro c1 c2 c3 c4
    constructor
    · intro hB
      have h03 := congrFun (congrFun hB 0) 3
      have h68 := congrFun (congrFun hB 6) 8
      rw [centralizerDiag4_eq_block] at h03 h68
      simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul] at h03 h68
      have hb03 : B10_C 0 3 = 1 := by simp [B10_C, giC, B10Z]
      have hb68 : B10_C 6 8 = 1 := by simp [B10_C, giC, B10Z]
      rw [hb03, mul_one] at h03
      rw [hb68, mul_one] at h68
      simpa [blockId10] using And.intro h03 h68
    · rintro ⟨h12, h34⟩
      rw [centralizerDiag4_eq_block]
      ext i j
      simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hB : B10Z i j = 0
      · have h0 : B10_C i j = 0 := by simp [B10_C, giC, hB]
        rw [h0, mul_zero, zero_mul]
      · obtain ⟨hBz, hblk⟩ := B10Z_nz_info i j hB
        have hB1 : B10_C i j = 1 := by simp [B10_C, giC, hBz]
        rw [hB1, mul_one]
        rcases hblk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact h12
        · rw [h1, h2, mul_comm]; exact h12
        · rw [h1, h2]; exact h34
        · rw [h1, h2, mul_comm]; exact h34
  have hComm : ∀ U V : Matrix (Fin 10) (Fin 10) ℂ,
      (U * Y10_C = Y10_C * U ∧ (∀ a, U * genSU3_10 a = genSU3_10 a * U) ∧
        (∀ b, U * genSU2_10 b = genSU2_10 b * U)) →
      (V * Y10_C = Y10_C * V ∧ (∀ a, V * genSU3_10 a = genSU3_10 a * V) ∧
        (∀ b, V * genSU2_10 b = genSU2_10 b * V)) →
      U * V = V * U ∧ (∀ z : ℂ, z ≠ 1 → U * V ≠ 0 → U * V ≠ z • (V * U)) := by
    intro U V hU hV
    rcases (hIffAlg U).mp hU with ⟨u1, u2, u3, u4, rfl⟩
    rcases (hIffAlg V).mp hV with ⟨v1, v2, v3, v4, rfl⟩
    have huv : centralizerDiag4 u1 u2 u3 u4 * centralizerDiag4 v1 v2 v3 v4 =
        centralizerDiag4 v1 v2 v3 v4 * centralizerDiag4 u1 u2 u3 u4 := by
      simp [centralizerDiag4, Matrix.diagonal_mul_diagonal, mul_comm]
    refine ⟨huv, fun z hz hnz heq => ?_⟩
    rw [huv] at heq hnz
    have hsub : (1 - z) • (centralizerDiag4 v1 v2 v3 v4 * centralizerDiag4 u1 u2 u3 u4) = 0 := by
      rw [sub_smul, one_smul, ← heq, sub_self]
    rcases smul_eq_zero.mp hsub with hz0 | h0
    · exact hz (sub_eq_zero.mp hz0).symm
    · exact hnz h0
  exact ⟨hIffAlg, hIffGrp, hB10_red, hComm⟩

private lemma su2R_comm_nonabelian_aux
    (hRuv_re : matEqBool (uR10Z_re * vR10Z) (diagComm10Z * (vR10Z * uR10Z_re)) = true)
    (hRuv_im : matEqBool (uR10Z_im * vR10Z) (diagComm10Z * (vR10Z * uR10Z_im)) = true)
    (hR_Y : ((vR10Z * y10Z) 6 9 != (y10Z * vR10Z) 6 9) = true)
    (hVU69_nz : ((vR10Z * uR10Z_im) 6 9 != 0) = true) :
    U_R10 * V_R10 = Matrix.diagonal ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1] * (V_R10 * U_R10) ∧
    U_R10 * V_R10 ≠ V_R10 * U_R10 ∧
    V_R10 * Y10_C ≠ Y10_C * V_R10 := by
  have hUV : U_R10 * V_R10 = Matrix.diagonal ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1] * (V_R10 * U_R10) := by
    unfold U_R10 V_R10; rw [giC_mul, giC_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, zero_add]
    have hre : uR10Z_re * vR10Z = diagComm10Z * (vR10Z * uR10Z_re) := mat_eq_of_bool hRuv_re
    have him : uR10Z_im * vR10Z = diagComm10Z * (vR10Z * uR10Z_im) := mat_eq_of_bool hRuv_im
    have hD : (Matrix.diagonal ![1, 1, 1, 1, 1, 1, (-1 : ℂ), -1, -1, -1] : Matrix (Fin 10) (Fin 10) ℂ) =
        giC diagComm10Z 0 := by
      unfold diagComm10Z
      rw [giC_diag_zero]
      congr 1; ext i; fin_cases i <;> simp
    rw [hD, giC_mul]
    simp only [Matrix.zero_mul, sub_zero, add_zero]
    exact congrArg₂ giC hre him
  refine ⟨hUV, ?_, ?_⟩
  · intro h
    have h69 := congrFun (congrFun (hUV.symm.trans h) 6) 9
    rw [Matrix.diagonal_mul] at h69
    have hm1 : (![1, 1, 1, 1, 1, 1, (-1 : ℂ), -1, -1, -1] : Fin 10 → ℂ) 6 = -1 := by simp
    rw [hm1] at h69
    have hVU0 : (V_R10 * U_R10) 6 9 = 0 := by linear_combination -h69 / 2
    have hVU_im : ((V_R10 * U_R10) 6 9).im = ((vR10Z * uR10Z_im) 6 9 : ℝ) := by
      unfold V_R10 U_R10
      rw [giC_mul]
      simp [giC]
    rw [hVU0] at hVU_im
    have h0 : (vR10Z * uR10Z_im) 6 9 = 0 := by simpa using hVU_im.symm
    exact bne_iff_ne.mp hVU69_nz h0
  · intro h
    have h6 : V_R10 * ((6 : ℂ) • Y10_C) = ((6 : ℂ) • Y10_C) * V_R10 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, h]
    rw [← sixY10_eq_six_smul_Y10, ← giC_diag_zero sixY10_diagZ] at h6
    change V_R10 * giC y10Z 0 = giC y10Z 0 * V_R10 at h6
    unfold V_R10 at h6
    rw [giC_mul, giC_mul] at h6
    have h69 := congrArg Complex.re (congrFun (congrFun h6 6) 9)
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add] at h69
    have hre : ∀ A : Matrix (Fin 10) (Fin 10) ℤ, (giC A 0 6 9).re = (A 6 9 : ℝ) := by
      intro A; simp [giC]
    rw [hre, hre] at h69
    exact bne_iff_ne.mp hR_Y (Int.cast_injective h69)

private lemma so10_su2R_flux_witness :
    (U_R10ᴴ * U_R10 = 1 ∧ U_R10ᵀ * B10_C * U_R10 = B10_C) ∧
    (V_R10ᴴ * V_R10 = 1 ∧ V_R10ᵀ * B10_C * V_R10 = B10_C ∧ V_R10.det = 1) ∧
    ((∀ a, U_R10 * genSU3_10 a = genSU3_10 a * U_R10 ∧ V_R10 * genSU3_10 a = genSU3_10 a * V_R10) ∧
     (∀ b, U_R10 * genSU2_10 b = genSU2_10 b * U_R10 ∧ V_R10 * genSU2_10 b = genSU2_10 b * V_R10) ∧
     U_R10 * threeBL10_C = threeBL10_C * U_R10 ∧
     V_R10 * threeBL10_C = threeBL10_C * V_R10) ∧
    U_R10 * V_R10 = Matrix.diagonal ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1] * (V_R10 * U_R10) ∧
    U_R10 * V_R10 ≠ V_R10 * U_R10 ∧
    V_R10 * Y10_C ≠ Y10_C * V_R10 := by
  have hp := su2RPropsBool_chk
  unfold su2RPropsBool at hp
  simp only [Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hur1, hur2⟩, hur3⟩, hur4⟩, hvr1⟩, hvr2⟩, hvr3⟩, hvr_ulu⟩, hvr_u⟩, hvr_l⟩, _⟩
  have hc := su2RCommGSMBool_chk
  unfold su2RCommGSMBool at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hRsu3, hRsu2⟩, hRbl1⟩, hRbl2⟩, hRbl3⟩, hRuv_re⟩, hRuv_im⟩, hR_Y⟩, hVU69_nz⟩
  unfold su2R_R_su3_bool at hRsu3
  unfold su2R_R_su2_bool at hRsu2
  have hu_unit : U_R10ᴴ * U_R10 = 1 := by
    unfold U_R10
    rw [giC_dag, giC_mul]
    have ha1 : uR10Z_reᵀ * uR10Z_re - -uR10Z_imᵀ * uR10Z_im = 1 := by
      simpa [sub_neg_eq_add] using mat_eq_of_bool hur1
    have ha2 : uR10Z_reᵀ * uR10Z_im + -uR10Z_imᵀ * uR10Z_re = 0 := by
      have h2 := congrArg Neg.neg (mat_eq_of_bool hur2)
      simpa [neg_add, neg_neg, Matrix.neg_mul, add_comm] using h2
    rw [ha1, ha2, giC_one]
  refine ⟨⟨hu_unit, giC_B10_of_bool hur3 hur4⟩,
    ⟨(giC_unitary_real_of_bool hvr1 hvr2).1, giC_B10_real_of_bool hvr3,
      by simpa [V_R10, giC] using det_eq_one_of_ULU_cast hvr_ulu hvr_u hvr_l⟩,
    ⟨fun a => ?_, fun b => ?_, ?_, ?_⟩, su2R_comm_nonabelian_aux hRuv_re hRuv_im hR_Y hVU69_nz⟩
  · have ha := (List.all_eq_true.mp hRsu3) a (List.mem_finRange a)
    simp only [Bool.and_eq_true] at ha
    rcases ha with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    have hm1 : uR10Z_re * (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).1 =
        (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).1 * uR10Z_re := sub_eq_zero.mp (mat_eq_of_bool h1)
    have hm2 : uR10Z_im * (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).1 =
        (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).1 * uR10Z_im := sub_eq_zero.mp (mat_eq_of_bool h2)
    have hm3 : uR10Z_re * (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).2 =
        (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).2 * uR10Z_re := sub_eq_zero.mp (mat_eq_of_bool h3)
    have hm4 : uR10Z_im * (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).2 =
        (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).2 * uR10Z_im := sub_eq_zero.mp (mat_eq_of_bool h4)
    have hm5 : vR10Z * (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).1 =
        (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).1 * vR10Z := sub_eq_zero.mp (mat_eq_of_bool h5)
    have hm6 : vR10Z * (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).2 =
        (embed33barZ (su3GellMannZ a).1 (su3GellMannZ a).2).2 * vR10Z := sub_eq_zero.mp (mat_eq_of_bool h6)
    constructor
    · unfold U_R10 genSU3_10; rw [giC_mul, giC_mul]
      exact congrArg₂ giC (by rw [hm1, hm4]) (by rw [hm2, hm3, add_comm])
    · unfold V_R10 genSU3_10; rw [giC_mul, giC_mul]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, zero_add]
      exact congrArg₂ giC hm5 hm6
  · have hb := (List.all_eq_true.mp hRsu2) b (List.mem_finRange b)
    simp only [Bool.and_eq_true] at hb
    rcases hb with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    have hm1 : uR10Z_re * (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).1 =
        (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).1 * uR10Z_re := sub_eq_zero.mp (mat_eq_of_bool h1)
    have hm2 : uR10Z_im * (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).1 =
        (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).1 * uR10Z_im := sub_eq_zero.mp (mat_eq_of_bool h2)
    have hm3 : uR10Z_re * (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).2 =
        (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).2 * uR10Z_re := sub_eq_zero.mp (mat_eq_of_bool h3)
    have hm4 : uR10Z_im * (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).2 =
        (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).2 * uR10Z_im := sub_eq_zero.mp (mat_eq_of_bool h4)
    have hm5 : vR10Z * (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).1 =
        (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).1 * vR10Z := sub_eq_zero.mp (mat_eq_of_bool h5)
    have hm6 : vR10Z * (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).2 =
        (embed22barZ (su2PauliZ b).1 (su2PauliZ b).2).2 * vR10Z := sub_eq_zero.mp (mat_eq_of_bool h6)
    constructor
    · unfold U_R10 genSU2_10; rw [giC_mul, giC_mul]
      exact congrArg₂ giC (by rw [hm1, hm4]) (by rw [hm2, hm3, add_comm])
    · unfold V_R10 genSU2_10; rw [giC_mul, giC_mul]
      simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, zero_add]
      exact congrArg₂ giC hm5 hm6
  · unfold U_R10 threeBL10_C; rw [giC_mul, giC_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, zero_add]
    exact congrArg₂ giC (mat_eq_of_bool hRbl1) (mat_eq_of_bool hRbl2)
  · unfold V_R10 threeBL10_C; rw [giC_mul, giC_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero]
    exact congrArg₂ giC (mat_eq_of_bool hRbl3) rfl

/-- **Theorem 4 (`schur_centralizer_SO10_GSM_abelian_nogo`, `W6-2`, `CRY-353`, `CRY-460`, `shape, not a result`):**
Proves the Schur Centralizer No-Go blocking non-abelian `'t Hooft` flux breaking `D_5 -> G_{SM}`:
1. Every Lie algebra generator (`Y10_C`, `genSU3_10 a`, `genSU2_10 b`) is Hermitian, traceless, and
   satisfies `Xᵀ * B10_C + B10_C * X = 0` (embedded in `so(10)`).
2. Every compact generator element (`gY_10, gC1_10, gC2_10, gC3_10, gW1_10, gW2_10`) is unitary,
   preserves `B10_C`, and has `det = 1` (embedded in `SO(10)`).
3. ANY matrix `M : Matrix (Fin 10) (Fin 10) ℂ` commuting with EITHER the `G_{SM}` Lie algebra
   generators OR the `6` compact group elements MUST equal `centralizerDiag4 c1 c2 c3 c4`;
   under `Mᵀ * B10_C * M = B10_C` this collapses to `(ℂ^*)^2` (`c1 * c2 = 1 ∧ c3 * c4 = 1`, whose
   compact unitary subgroup is `T^2`); and conversely every `centralizerDiag4 c1 c2 c3 c4` commutes
   with ALL `G_{SM}` generators.
4. For ANY two centralizer matrices `U, V`, `U * V = V * U` identically; hence NO non-commuting
   `'t Hooft` flux `U * V = z • (V * U)` (`z ≠ 1`, `U * V ≠ 0`) can EVER preserve `G_{SM}`!
5. By contrast, unitary `B10_C`-preserving `U_R10` and `V_R10` (`V_R10.det = 1`) realize an explicit
   `SU(2)_R` `'t Hooft` flux preserving `SU(3)_c × SU(2)_L × U(1)_{B-L}` while obeying the group
   commutator `U_R10 * V_R10 = diag(+I_6, -I_4) * (V_R10 * U_R10)` (non-central) and breaking `U(1)_Y`
   (`V_R10 * Y10_C ≠ Y10_C * V_R10`). -/
theorem schur_centralizer_SO10_GSM_abelian_nogo :
    (Y10_Cᴴ = Y10_C ∧ Y10_C.trace = 0 ∧ Y10_Cᵀ * B10_C + B10_C * Y10_C = 0 ∧
      (∀ a : Fin 8, (genSU3_10 a)ᴴ = genSU3_10 a ∧ (genSU3_10 a).trace = 0 ∧
        (genSU3_10 a)ᵀ * B10_C + B10_C * genSU3_10 a = 0) ∧
      (∀ b : Fin 3, (genSU2_10 b)ᴴ = genSU2_10 b ∧ (genSU2_10 b).trace = 0 ∧
        (genSU2_10 b)ᵀ * B10_C + B10_C * genSU2_10 b = 0)) ∧
    ((gY_10ᴴ * gY_10 = 1 ∧ gY_10ᵀ * B10_C * gY_10 = B10_C ∧ gY_10.det = 1) ∧
      (gC1_10ᴴ * gC1_10 = 1 ∧ gC1_10ᵀ * B10_C * gC1_10 = B10_C ∧ gC1_10.det = 1) ∧
      (gC2_10ᴴ * gC2_10 = 1 ∧ gC2_10ᵀ * B10_C * gC2_10 = B10_C ∧ gC2_10.det = 1) ∧
      (gC3_10ᴴ * gC3_10 = 1 ∧ gC3_10ᵀ * B10_C * gC3_10 = B10_C ∧ gC3_10.det = 1) ∧
      (gW1_10ᴴ * gW1_10 = 1 ∧ gW1_10ᵀ * B10_C * gW1_10 = B10_C ∧ gW1_10.det = 1) ∧
      (gW2_10ᴴ * gW2_10 = 1 ∧ gW2_10ᵀ * B10_C * gW2_10 = B10_C ∧ gW2_10.det = 1)) ∧
    (∀ M : Matrix (Fin 10) (Fin 10) ℂ,
      (M * Y10_C = Y10_C * M ∧ (∀ a, M * genSU3_10 a = genSU3_10 a * M) ∧
        (∀ b, M * genSU2_10 b = genSU2_10 b * M)) ↔
      (∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4)) ∧
    (∀ M : Matrix (Fin 10) (Fin 10) ℂ,
      (M * gY_10 = gY_10 * M ∧ M * gC1_10 = gC1_10 * M ∧ M * gC2_10 = gC2_10 * M ∧
       M * gC3_10 = gC3_10 * M ∧ M * gW1_10 = gW1_10 * M ∧ M * gW2_10 = gW2_10 * M) ↔
      (∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4)) ∧
    (∀ c1 c2 c3 c4 : ℂ,
      (centralizerDiag4 c1 c2 c3 c4)ᵀ * B10_C * centralizerDiag4 c1 c2 c3 c4 = B10_C ↔
      (c1 * c2 = 1 ∧ c3 * c4 = 1)) ∧
    (∀ U V : Matrix (Fin 10) (Fin 10) ℂ,
      (U * Y10_C = Y10_C * U ∧ (∀ a, U * genSU3_10 a = genSU3_10 a * U) ∧
        (∀ b, U * genSU2_10 b = genSU2_10 b * U)) →
      (V * Y10_C = Y10_C * V ∧ (∀ a, V * genSU3_10 a = genSU3_10 a * V) ∧
        (∀ b, V * genSU2_10 b = genSU2_10 b * V)) →
      U * V = V * U ∧
      (∀ z : ℂ, z ≠ 1 → U * V ≠ 0 → U * V ≠ z • (V * U))) ∧
    ((U_R10ᴴ * U_R10 = 1 ∧ U_R10ᵀ * B10_C * U_R10 = B10_C) ∧
      (V_R10ᴴ * V_R10 = 1 ∧ V_R10ᵀ * B10_C * V_R10 = B10_C ∧ V_R10.det = 1) ∧
      ((∀ a, U_R10 * genSU3_10 a = genSU3_10 a * U_R10 ∧ V_R10 * genSU3_10 a = genSU3_10 a * V_R10) ∧
       (∀ b, U_R10 * genSU2_10 b = genSU2_10 b * U_R10 ∧ V_R10 * genSU2_10 b = genSU2_10 b * V_R10) ∧
       U_R10 * threeBL10_C = threeBL10_C * U_R10 ∧
       V_R10 * threeBL10_C = threeBL10_C * V_R10) ∧
      U_R10 * V_R10 = Matrix.diagonal ![1, 1, 1, 1, 1, 1, -1, -1, -1, -1] * (V_R10 * U_R10) ∧
      U_R10 * V_R10 ≠ V_R10 * U_R10 ∧
      V_R10 * Y10_C ≠ Y10_C * V_R10) := by
  exact ⟨so10_alg_props, so10_grp_props, so10_centralizer_B10_comm.1, so10_centralizer_B10_comm.2.1,
    so10_centralizer_B10_comm.2.2.1, so10_centralizer_B10_comm.2.2.2, so10_su2R_flux_witness⟩

/-- Concrete `E_{10}` `A_9` `l = 1` real root `A_{789}` (`v 1 = 1`): preserves `SU(3)_c` while breaking `SU(2)_L`. -/
def v_A789 : Fin 10 → ℤ := ![1, 1, 2, 3, 3, 3, 3, 3, 2, 1]

/-- Explicit `l = 3` (`v 1 = 3`) `E_{10}` lattice vector `v_SM_l3`
preserving `smGauge8` (`8/8`) and killing all `32` non-SM `D_5` roots (`0/12` `lq12`, `0/20` `slab5`),
while failing `copy1` orthogonality. -/
def v_SM_l3 : Fin 10 → ℤ := ![2, 3, 4, 6, 6, 3, 0, 0, 0, 0]

private def steps_A789 : List (Fin 10) :=
  [7, 6, 5, 4, 3, 2, 0, 8, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]

private lemma A789_desc_chk :
    steps_A789.foldl (fun l k => reflL (cartanE 10) k l) [1, 1, 2, 3, 3, 3, 3, 3, 2, 1] =
      unitL 10 9 := by
  decide +kernel

private def e10WitnessBool : Bool :=
  (nrmE 10 v_A789 == 2) &&
  (v_A789 1 == 1) &&
  (pairE 10 v_A789 (eVec 10 0) == 0) &&
  (pairE 10 v_A789 (eVec 10 2) == 0) &&
  (pairE 10 v_A789 (eVec 10 1) == -1) &&
  (d5RootsList.all fun r => decide (pairE 10 v_SM_l3 (embed10 r) = 0) == decide (r ∈ smGauge8)) &&
  ((EdgeAxes.copy1.filter fun r => decide (pairE 10 v_SM_l3 (embed10 r) = 0)).length == 1)

private lemma e10WitnessBool_chk : e10WitnessBool = true := by
  decide +kernel

/-- **Theorem 5 (`E10_l1_threeForm_SM_integrality_nogo`, `W6-2`, `CRY-353`, `CRY-460`, `shape, not a result`):**
Directly on `cartanE 10`:
1. Any integer vector `v : Fin 10 -> Z` invariant under `SU(3)_c x SU(2)_L`
   (`pairE 10 v (eVec 10 0) = 0`, `pairE 10 v (eVec 10 1) = 0`, `pairE 10 v (eVec 10 2) = 0`)
   satisfies `v 3 = 2 * v 1`, `v 2 = 2 * v 0`, and **`3 * v 0 = 2 * v 1`** (hence `3 ∣ v 1`).
2. Therefore NO `l = 1` vector (`v 1 = 1`, including all `120` `A_9` `l = 1` real roots) can
   preserve `SU(3)_c x SU(2)_L` (`3 * v 0 = 2` has zero integer solutions!).
3. Verified concretely on `E_{10}` `l = 1` real root `v_A789` (`SU(3)_c` invariant, `SU(2)_L` broken)
   and `l = 3` (`v 1 = 3`) `v_SM_l3` (isolating exact `smGauge8` in `D_5` while breaking `U(1)_Y` inside `copy1`). -/
private lemma C10lit_mulVec_012 (v : Fin 10 → ℤ) :
    (C10lit *ᵥ v) 0 = 2 * v 0 - v 2 ∧
    (C10lit *ᵥ v) 1 = 2 * v 1 - v 3 ∧
    (C10lit *ᵥ v) 2 = -v 0 + 2 * v 2 - v 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp [C10lit, Matrix.mulVec, dotProduct, fin10_sum_eq]; ring)

theorem E10_l1_threeForm_SM_integrality_nogo :
    (∀ v : Fin 10 → ℤ,
      pairE 10 v (eVec 10 0) = 0 →
      pairE 10 v (eVec 10 1) = 0 →
      pairE 10 v (eVec 10 2) = 0 →
      v 3 = 2 * v 1 ∧ v 2 = 2 * v 0 ∧ 3 * v 0 = 2 * v 1 ∧ (3 : ℤ) ∣ v 1) ∧
    (∀ v : Fin 10 → ℤ, v 1 = 1 →
      ¬ (pairE 10 v (eVec 10 0) = 0 ∧
         pairE 10 v (eVec 10 1) = 0 ∧
         pairE 10 v (eVec 10 2) = 0)) ∧
    (IsRoot (cartanE 10) v_A789 ∧ nrmE 10 v_A789 = 2 ∧ v_A789 1 = 1 ∧
      pairE 10 v_A789 (eVec 10 0) = 0 ∧ pairE 10 v_A789 (eVec 10 2) = 0 ∧
      pairE 10 v_A789 (eVec 10 1) ≠ 0) ∧
    (v_SM_l3 1 = 3 ∧
      (∀ r ∈ d5RootsList, pairE 10 v_SM_l3 (embed10 r) = 0 ↔ r ∈ smGauge8) ∧
      (EdgeAxes.copy1.filter fun r => decide (pairE 10 v_SM_l3 (embed10 r) = 0)).length = 1) := by
  have hdiv : ∀ v : Fin 10 → ℤ,
      pairE 10 v (eVec 10 0) = 0 → pairE 10 v (eVec 10 1) = 0 → pairE 10 v (eVec 10 2) = 0 →
      v 3 = 2 * v 1 ∧ v 2 = 2 * v 0 ∧ 3 * v 0 = 2 * v 1 ∧ (3 : ℤ) ∣ v 1 := by
    intro v h0 h1 h2
    rw [pairE_eVec_right] at h0 h1 h2
    rw [← C10lit_eq_cartanE10] at h0 h1 h2
    rcases C10lit_mulVec_012 v with ⟨c0, c1, c2⟩
    rw [c0] at h0
    rw [c1] at h1
    rw [c2] at h2
    have hv3 : v 3 = 2 * v 1 := by omega
    have hv2 : v 2 = 2 * v 0 := by omega
    have h30 : 3 * v 0 = 2 * v 1 := by omega
    have hdvd : (3 : ℤ) ∣ v 1 := by
      have h3dvd2 : (3 : ℤ) ∣ 2 * v 1 := ⟨v 0, by omega⟩
      have h3v : v 1 = 2 * (2 * v 1) - 3 * v 1 := by ring
      rw [h3v]
      exact dvd_sub (dvd_mul_of_dvd_right h3dvd2 2) (dvd_mul_right 3 (v 1))
    exact ⟨hv3, hv2, h30, hdvd⟩
  have hnogo : ∀ v : Fin 10 → ℤ, v 1 = 1 →
      ¬ (pairE 10 v (eVec 10 0) = 0 ∧ pairE 10 v (eVec 10 1) = 0 ∧ pairE 10 v (eVec 10 2) = 0) := by
    intro v hv1 ⟨h0, h1, h2⟩
    have h30 := (hdiv v h0 h1 h2).2.2.1
    omega
  have hr_A789 : IsRoot (cartanE 10) v_A789 := by
    have hfold : steps_A789.foldl (fun u k => Physics.E8.Storeys.refl (cartanE 10) k u) v_A789 = Pi.single 9 1 := by
      have hto : toFun (k := 10) [1, 1, 2, 3, 3, 3, 3, 3, 2, 1] = v_A789 := by decide +kernel
      rw [← hto]
      have hfun : ∀ (steps : List (Fin 10)) (l : List ℤ),
          steps.foldl (fun u k => Physics.E8.Storeys.refl (cartanE 10) k u) (toFun (k := 10) l) =
            toFun (k := 10) (steps.foldl (fun acc k => reflL (cartanE 10) k acc) l) := by
        intro steps
        induction steps with
        | nil => intro l; rfl
        | cons k ks ih =>
          intro l
          simp only [List.foldl_cons, ← toFun_reflL (cartanE 10) k l]
          exact ih _
      rw [hfun, A789_desc_chk, toFun_unitL]
    have hroot : ∀ (steps : List (Fin 10)) (u : Fin 10 → ℤ),
        steps.foldl (fun w k => Physics.E8.Storeys.refl (cartanE 10) k w) u = Pi.single 9 1 →
        IsRoot (cartanE 10) u := by
      intro steps
      induction steps with
      | nil =>
        intro u hu
        simp only [List.foldl_nil] at hu
        rw [hu]
        exact IsRoot.simple 9
      | cons k ks ih =>
        intro u hu
        simp only [List.foldl_cons] at hu
        have hrefl := IsRoot.refl (M := cartanE 10) k (ih _ hu)
        rwa [Ten.refl_refl (cartanE 10) (cartanE_diag 10) k u] at hrefl
    exact hroot steps_A789 v_A789 hfold
  have hw := e10WitnessBool_chk
  unfold e10WitnessBool at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨hn789, hv1_789⟩, h0_789⟩, h2_789⟩, h1_789⟩, hsm_b⟩, hcp1⟩
  have hsm : ∀ r ∈ d5RootsList, pairE 10 v_SM_l3 (embed10 r) = 0 ↔ r ∈ smGauge8 := by
    intro r hr
    have hr_b := List.all_eq_true.mp hsm_b r hr
    simpa [beq_iff_eq] using hr_b
  refine ⟨hdiv, hnogo, ⟨hr_A789, hn789, hv1_789, h0_789, h2_789, by omega⟩, ⟨rfl, hsm, hcp1⟩⟩


/-! ## §3 Exact Unitary Free-Fermion Peschel Correlation-Matrix Page-Curve & Purification (`W6-3`, `CRY-179`) -/

open scoped ComplexOrder

/-- Exact Peschel Gaussian von Neumann entanglement entropy `sum_i H_2(lambda_i)` of a Hermitian
correlation matrix `A : Matrix alpha alpha C` (`hA : A.IsHermitian`). -/
noncomputable def peschelEntropy {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) : ℝ :=
  ∑ i : α, binaryEntropy (hA.eigenvalues i)

/-- Subsystem blocks of a correlation matrix `C` on bipartition `α ⊕ β`. -/
def projBlockAA {α β : Type} (C : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix α α ℂ :=
  C.submatrix Sum.inl Sum.inl

def projBlockAB {α β : Type} (C : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix α β ℂ :=
  C.submatrix Sum.inl Sum.inr

def projBlockBA {α β : Type} (C : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix β α ℂ :=
  C.submatrix Sum.inr Sum.inl

def projBlockBB {α β : Type} (C : Matrix (α ⊕ β) (α ⊕ β) ℂ) : Matrix β β ℂ :=
  C.submatrix Sum.inr Sum.inr

/-- Discrete-time unitary Cayley Painleve-Gullstrand correlation-matrix trajectory
`C_{k+1} = U_Cayley dt (H_PG (v k)) * C_k * (U_Cayley dt (H_PG (v k)))ᴴ`. -/
noncomputable def cayleyPGTrajectory {M : ℕ} (dt : ℝ) (v : ℕ → Fin M → ℝ)
    (C0 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℂ) :
    ℕ → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℂ
  | 0 => C0
  | k + 1 =>
    let U := U_Cayley dt (H_PG (v k))
    U * cayleyPGTrajectory dt v C0 k * Uᴴ

/-- Bipartite quantum mutual information `I(E : L) = S_E + S_L - S_{EL}`. -/
def mutualInformation (S_E S_L S_EL : ℝ) : ℝ := S_E + S_L - S_EL

private lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

private lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

private lemma binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  simp [binaryEntropy]
  ring

private lemma binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropy p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [binaryEntropy_zero]
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [binaryEntropy_one]
    · have h1p : 0 < 1 - p := sub_pos.mpr hp1'
      have hl1 : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
      have hl2 : Real.log (1 - p) ≤ 0 := Real.log_nonpos h1p.le (by linarith)
      unfold binaryEntropy
      nlinarith

private lemma binaryEntropy_le_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [binaryEntropy_zero]; exact hlog2
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [binaryEntropy_one]; exact hlog2
    · have h1p : 0 < 1 - p := sub_pos.mpr hp1'
      have ha : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hb : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hla : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0'.ne']
        ring
      have hlb : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1p.ne']
        ring
      have ha' : p * (-Real.log 2 - Real.log p) ≤ p * (1 / (2 * p) - 1) := by
        rw [← hla]; exact mul_le_mul_of_nonneg_left ha hp0
      have hb' : (1 - p) * (-Real.log 2 - Real.log (1 - p)) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) := by
        rw [← hlb]; exact mul_le_mul_of_nonneg_left hb h1p.le
      have hpa : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp0'.ne']
      have hpb : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp [h1p.ne']
      rw [hpa] at ha'
      rw [hpb] at hb'
      have hsum : binaryEntropy p - Real.log 2 =
          p * (-Real.log 2 - Real.log p) + (1 - p) * (-Real.log 2 - Real.log (1 - p)) := by
        unfold binaryEntropy; ring
      linarith

private lemma binaryEntropy_half_sqrt_eq {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    binaryEntropy ((1 - Real.sqrt (1 - 4 * (p * (1 - p)))) / 2) = binaryEntropy p := by
  have hsq : 1 - 4 * (p * (1 - p)) = (1 - 2 * p) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  rcases le_or_gt p (1 / 2) with h | h
  · have heq : (1 - (1 - 2 * p)) / 2 = p := by ring
    rw [abs_of_nonneg (by linarith), heq]
  · rw [abs_of_neg (by linarith)]
    have heq : (1 - -(1 - 2 * p)) / 2 = 1 - p := by ring
    rw [heq, binaryEntropy_symm]

private lemma peschelEntropy_congr {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hEq : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    peschelEntropy A hA = peschelEntropy B hB := by
  subst hEq; rfl

private lemma diagonal_pow {α : Type} [Fintype α] [DecidableEq α] (d : α → ℂ) (k : ℕ) :
    (Matrix.diagonal d) ^ k = Matrix.diagonal (fun i => d i ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    simp_rw [pow_succ]

private lemma hermitian_trace_mul_sub_pow {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (k : ℕ) :
    ((A * (1 - A)) ^ k).trace =
      ((∑ i : α, (hA.eigenvalues i * (1 - hA.eigenvalues i)) ^ k : ℝ) : ℂ) := by
  let u := hA.eigenvectorUnitary
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let φ := Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) u
  have hspec : A = φ D := hA.spectral_theorem
  have hpow : (A * (1 - A)) ^ k = φ ((D * (1 - D)) ^ k) := by
    rw [map_pow, map_mul, map_sub, map_one, hspec]
  have hD1 : D * (1 - D) = Matrix.diagonal (fun i => ((hA.eigenvalues i * (1 - hA.eigenvalues i) : ℝ) : ℂ)) := by
    have h1d : (1 : Matrix α α ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) := (Matrix.diagonal_one).symm
    dsimp only [D]
    rw [h1d, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
      push_cast
      rfl
    · simp [hij]
  rw [hpow, hD1, diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  push_cast
  rfl

private lemma hermitian_trace_pow {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ((∑ i : α, hA.eigenvalues i ^ k : ℝ) : ℂ) := by
  let u := hA.eigenvectorUnitary
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  let φ := Unitary.conjStarAlgAut ℂ (Matrix α α ℂ) u
  have hspec : A = φ D := hA.spectral_theorem
  have hpow : A ^ k = φ (D ^ k) := by rw [map_pow, hspec]
  rw [hpow]
  dsimp only [D]
  rw [diagonal_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp only [Function.comp_apply]
  push_cast
  rfl

private lemma eigenvalues_unit_interval {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hA : A.IsHermitian)
    (hA_psd : A.PosSemidef) (h1A_psd : (1 - A).PosSemidef) (i : α) :
    0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1 := by
  have h0 : 0 ≤ hA.eigenvalues i := hA.posSemidef_iff_eigenvalues_nonneg.mp hA_psd i
  have hre1 : RCLike.re (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis i)) = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 i]
    simp
  have h1 : 0 ≤ RCLike.re (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ((1 - A) *ᵥ ⇑(hA.eigenvectorBasis i))) :=
    h1A_psd.re_dotProduct_nonneg _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub, hre1, ← hA.eigenvalues_eq i] at h1
  exact ⟨h0, by linarith⟩

private lemma trace_rect_mul_pow_eq {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α β ℂ) (Y : Matrix β α ℂ) :
    ∀ m : ℕ, ((X * Y) ^ (m + 1)).trace = ((Y * X) ^ (m + 1)).trace := by
  have hpow : ∀ m : ℕ, (X * Y) ^ (m + 1) = X * ((Y * X) ^ m * Y) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
  intro m
  rw [hpow m, Matrix.trace_mul_comm X ((Y * X) ^ m * Y)]
  simp only [Matrix.mul_assoc, ← pow_succ]

private lemma unitary_conj_pow {ι : Type} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hUL : Uᴴ * U = 1) :
    ∀ m : ℕ, (U * A * Uᴴ) ^ (m + 1) = U * A ^ (m + 1) * Uᴴ
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, unitary_conj_pow U A hUL m, pow_succ]
    calc (U * A ^ (m + 1) * Uᴴ) * (U * A * Uᴴ)
        = U * A ^ (m + 1) * (Uᴴ * U) * A * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A ^ (m + 1) * A) * Uᴴ := by rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Theorem 6 (`peschel_unitary_evolution_invariants`, `W6-3`, `CRY-179`, `shape, not a result`):**
1. For ANY finite index type `iota`, ANY unitary `U` (`Uᴴ * U = 1 ∧ U * Uᴴ = 1`), and ANY pure
   Gaussian projector `C` (`Cᴴ = C ∧ C * C = C`), `C_t := U * C * Uᴴ` stays Hermitian, idempotent,
   constant-trace, obeys `C_t * (1 - C_t) = 0`, has all eigenvalues in `{0, 1}`, and satisfies
   `peschelEntropy C_t = 0` (`S_total(t) = 0` identically).
2. Directly wired to `QuaternionicE1GravityAndHorizonWalk.U_Cayley dt (H_PG v)`: across ANY
   arbitrary velocity-profile trajectory `v : N -> Fin M -> R`, `cayleyPGTrajectory dt v C0 k`
   preserves purity (`Ck * Ck = Ck`, `Ck * (1 - Ck) = 0`), trace, and `peschelEntropy = 0` for ALL `k : N`. -/
theorem peschel_unitary_evolution_invariants :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ),
      (hC : C.IsHermitian) → C * C = C →
      (C * (1 - C) = 0 ∧
       (∀ i : ι, hC.eigenvalues i = 0 ∨ hC.eigenvalues i = 1) ∧
       peschelEntropy C hC = 0)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (U C : Matrix ι ι ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 →
      (hC : C.IsHermitian) → C * C = C →
      let C_t := U * C * Uᴴ
      ∃ hCt : C_t.IsHermitian,
        C_t * C_t = C_t ∧
        C_t.trace = C.trace ∧
        C_t * (1 - C_t) = 0 ∧
        (∀ i : ι, hCt.eigenvalues i = 0 ∨ hCt.eigenvalues i = 1) ∧
        peschelEntropy C_t hCt = 0) ∧
    (∀ (M : ℕ) (dt : ℝ) (v : ℕ → Fin M → ℝ) (C0 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℂ),
      C0.IsHermitian → C0 * C0 = C0 →
      ∀ k : ℕ,
        let Ck := cayleyPGTrajectory dt v C0 k
        ∃ hCk : Ck.IsHermitian,
          Ck * Ck = Ck ∧
          Ck.trace = C0.trace ∧
          Ck * (1 - Ck) = 0 ∧
          peschelEntropy Ck hCk = 0) := by
  have hProj : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ)
      (hC : C.IsHermitian), C * C = C →
      C * (1 - C) = 0 ∧ (∀ i : ι, hC.eigenvalues i = 0 ∨ hC.eigenvalues i = 1) ∧
      peschelEntropy C hC = 0 := by
    intro ι _ _ C hC hC2
    have hmul0 : C * (1 - C) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hC2, sub_self]
    have hC_psd : C.PosSemidef := by
      have heq : C = Cᴴ * C := by rw [hC.eq, hC2]
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self C
    have h1C_idem : (1 - C) * (1 - C) = 1 - C := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hC2]
      abel
    have h1C_herm : (1 - C).IsHermitian := Matrix.IsHermitian.sub Matrix.isHermitian_one hC
    have h1C_psd : (1 - C).PosSemidef := by
      have heq : 1 - C = (1 - C)ᴴ * (1 - C) := by rw [h1C_herm.eq, h1C_idem]
      rw [heq]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 - C)
    have hsum0 : (∑ i : ι, hC.eigenvalues i * (1 - hC.eigenvalues i)) = 0 := by
      have htr := hermitian_trace_mul_sub_pow C hC 1
      rw [pow_one, hmul0, Matrix.trace_zero] at htr
      have hre := congrArg Complex.re htr
      simpa using hre.symm
    have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ hC.eigenvalues i * (1 - hC.eigenvalues i) := by
      intro i _
      have ⟨h0, h1⟩ := eigenvalues_unit_interval C hC hC_psd h1C_psd i
      exact mul_nonneg h0 (sub_nonneg.mpr h1)
    have heig : ∀ i : ι, hC.eigenvalues i = 0 ∨ hC.eigenvalues i = 1 := by
      intro i
      have hprod0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hprod0 with h0 | h1
      · left; exact h0
      · right; linarith
    have hent : peschelEntropy C hC = 0 := by
      unfold peschelEntropy
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases heig i with h0 | h1
      · rw [h0, binaryEntropy_zero]
      · rw [h1, binaryEntropy_one]
    exact ⟨hmul0, heig, hent⟩
  have hStep : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (U C : Matrix ι ι ℂ),
      Uᴴ * U = 1 → U * Uᴴ = 1 → (hC : C.IsHermitian) → C * C = C →
      let C_t := U * C * Uᴴ
      ∃ hCt : C_t.IsHermitian, C_t * C_t = C_t ∧ C_t.trace = C.trace ∧
        C_t * (1 - C_t) = 0 ∧ (∀ i : ι, hCt.eigenvalues i = 0 ∨ hCt.eigenvalues i = 1) ∧
        peschelEntropy C_t hCt = 0 := by
    intro ι _ _ U C hUL _hUR hC hC2 C_t
    have hCt_herm : C_t.IsHermitian := by
      dsimp only [C_t, Matrix.IsHermitian]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hC.eq, Matrix.mul_assoc]
    have hCt_idem : C_t * C_t = C_t := by
      dsimp only [C_t]
      calc (U * C * Uᴴ) * (U * C * Uᴴ)
          = U * C * (Uᴴ * U) * C * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (C * C) * Uᴴ := by rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * C * Uᴴ := by rw [hC2]
    have hCt_tr : C_t.trace = C.trace := by
      dsimp only [C_t]
      rw [Matrix.trace_mul_cycle, hUL, Matrix.one_mul]
    obtain ⟨hmul, heig, hent⟩ := hProj C_t hCt_herm hCt_idem
    exact ⟨hCt_herm, hCt_idem, hCt_tr, hmul, heig, hent⟩
  refine ⟨hProj, hStep, ?_⟩
  intro M dt v C0 hC0 hC02 k
  induction k with
  | zero =>
    obtain ⟨hm, _, hent⟩ := hProj C0 hC0 hC02
    exact ⟨hC0, hC02, rfl, hm, hent⟩
  | succ k ih =>
    rcases ih with ⟨hCk, hCk2, hCktr, _, _⟩
    have hPG := UnitaryCayley_PGHorizonWalk_And_SU2CoinNoGo.{0}.2.2 M dt (v k)
    obtain ⟨hCk1, hCk1_2, hCk1_tr, hCk1_mul, _, hCk1_ent⟩ :=
      hStep (U_Cayley dt (H_PG (v k))) (cayleyPGTrajectory dt v C0 k) hPG.2.2.1 hPG.2.1 hCk hCk2
    exact ⟨hCk1, hCk1_2, hCk1_tr.trans hCktr, hCk1_mul, hCk1_ent⟩

/-- **Theorem 7 (`peschel_local_unitary_entropy_invariance`, `W6-3`, `CRY-179`, `shape, not a result`):**
Any local unitary evolution `V` (`Vᴴ * V = 1`) inside a subsystem preserves the Peschel von Neumann
entropy `peschelEntropy (V * A * Vᴴ) = peschelEntropy A` identically for EVERY Hermitian `A`. -/
theorem peschel_local_unitary_entropy_invariance {α : Type} [Fintype α] [DecidableEq α]
    (V A : Matrix α α ℂ) (hVL : Vᴴ * V = 1) (hA : A.IsHermitian) :
    ∃ hB : (V * A * Vᴴ).IsHermitian,
      peschelEntropy (V * A * Vᴴ) hB = peschelEntropy A hA := by
  have hB : (V * A * Vᴴ).IsHermitian := by
    dsimp only [Matrix.IsHermitian]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]
  have hmom : ∀ k : ℕ, 1 ≤ k →
      ∑ i : α, hB.eigenvalues i ^ k = ∑ j : α, hA.eigenvalues j ^ k := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have htrB := hermitian_trace_pow (V * A * Vᴴ) hB (m + 1)
    have htrA := hermitian_trace_pow A hA (m + 1)
    have htr_eq : ((V * A * Vᴴ) ^ (m + 1)).trace = (A ^ (m + 1)).trace := by
      rw [unitary_conj_pow V A hVL m, Matrix.trace_mul_cycle, hVL, Matrix.one_mul]
    rw [htr_eq, htrA] at htrB
    exact Complex.ofReal_injective htrB.symm
  refine ⟨hB, ?_⟩
  unfold peschelEntropy
  exact sum_eq_of_pow_sums_eq hB.eigenvalues hA.eigenvalues hmom binaryEntropy binaryEntropy_zero

/-- **Theorem 8 (`page_curve_block_duality`, `W6-3`, `CRY-179`, `shape, not a result`):**
Exact finite algebraic Page-curve complementarity for ANY pure Gaussian projector `C` on `α ⊕ β`:
1. `C_AA` and `C_BB` are Hermitian, `C_BA = C_ABᴴ`, `C_AA * (1 - C_AA) = C_AB * C_ABᴴ` (`PosSemidef`),
   and `C_BB * (1 - C_BB) = C_ABᴴ * C_AB` (`PosSemidef`).
2. All-power entanglement-fluctuation moment equality:
   `((C_AA * (1 - C_AA)) ^ k).trace = ((C_BB * (1 - C_BB)) ^ k).trace` for ALL `k ≥ 1`.
3. Eigenvalues of `C_AA` and `C_BB` lie in `[0, 1]`.
4. Exact von Neumann Page-curve entropy equality `peschelEntropy C_AA = peschelEntropy C_BB`
   (`S_int = S_ext`) AND exact Page capacity bound `0 ≤ S_ext ≤ min(|α|, |β|) * Real.log 2`.
5. Transported directly to ANY bipartition equivalence `e : ι ≃ α ⊕ β`. -/
theorem page_curve_block_duality :
    (∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (C : Matrix (α ⊕ β) (α ⊕ β) ℂ),
      C.IsHermitian → C * C = C →
      let C_AA := projBlockAA C
      let C_AB := projBlockAB C
      let C_BA := projBlockBA C
      let C_BB := projBlockBB C
      ∃ (hAA : C_AA.IsHermitian) (hBB : C_BB.IsHermitian),
        C_BA = C_ABᴴ ∧
        C_AA * (1 - C_AA) = C_AB * C_ABᴴ ∧
        C_BB * (1 - C_BB) = C_ABᴴ * C_AB ∧
        (C_AA * (1 - C_AA)).PosSemidef ∧
        (C_BB * (1 - C_BB)).PosSemidef ∧
        (∀ k : ℕ, 1 ≤ k → ((C_AA * (1 - C_AA)) ^ k).trace = ((C_BB * (1 - C_BB)) ^ k).trace) ∧
        (∀ i : α, 0 ≤ hAA.eigenvalues i ∧ hAA.eigenvalues i ≤ 1) ∧
        (∀ j : β, 0 ≤ hBB.eigenvalues j ∧ hBB.eigenvalues j ≤ 1) ∧
        peschelEntropy C_AA hAA = peschelEntropy C_BB hBB ∧
        0 ≤ peschelEntropy C_BB hBB ∧
        peschelEntropy C_BB hBB ≤ (min (Fintype.card α) (Fintype.card β) : ℝ) * Real.log 2) ∧
    (∀ {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
      [Fintype β] [DecidableEq β] (e : ι ≃ α ⊕ β) (C : Matrix ι ι ℂ),
      C.IsHermitian → C * C = C →
      let C_int := C.submatrix (e.symm ∘ Sum.inl) (e.symm ∘ Sum.inl)
      let C_ext := C.submatrix (e.symm ∘ Sum.inr) (e.symm ∘ Sum.inr)
      ∃ (hI : C_int.IsHermitian) (hE : C_ext.IsHermitian),
        peschelEntropy C_int hI = peschelEntropy C_ext hE ∧
        0 ≤ peschelEntropy C_ext hE ∧
        peschelEntropy C_ext hE ≤ (min (Fintype.card α) (Fintype.card β) : ℝ) * Real.log 2) := by
  have hMain : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (C : Matrix (α ⊕ β) (α ⊕ β) ℂ),
      C.IsHermitian → C * C = C →
      let C_AA := projBlockAA C
      let C_AB := projBlockAB C
      let C_BA := projBlockBA C
      let C_BB := projBlockBB C
      ∃ (hAA : C_AA.IsHermitian) (hBB : C_BB.IsHermitian),
        C_BA = C_ABᴴ ∧
        C_AA * (1 - C_AA) = C_AB * C_ABᴴ ∧
        C_BB * (1 - C_BB) = C_ABᴴ * C_AB ∧
        (C_AA * (1 - C_AA)).PosSemidef ∧
        (C_BB * (1 - C_BB)).PosSemidef ∧
        (∀ k : ℕ, 1 ≤ k → ((C_AA * (1 - C_AA)) ^ k).trace = ((C_BB * (1 - C_BB)) ^ k).trace) ∧
        (∀ i : α, 0 ≤ hAA.eigenvalues i ∧ hAA.eigenvalues i ≤ 1) ∧
        (∀ j : β, 0 ≤ hBB.eigenvalues j ∧ hBB.eigenvalues j ≤ 1) ∧
        peschelEntropy C_AA hAA = peschelEntropy C_BB hBB ∧
        0 ≤ peschelEntropy C_BB hBB ∧
        peschelEntropy C_BB hBB ≤ (min (Fintype.card α) (Fintype.card β) : ℝ) * Real.log 2 := by
    intro α β _ _ _ _ C hC hC2 C_AA C_AB C_BA C_BB
    have hAA : C_AA.IsHermitian := by
      ext i j; simpa [C_AA, projBlockAA, Matrix.conjTranspose_apply] using
        congrFun (congrFun hC.eq (Sum.inl i)) (Sum.inl j)
    have hBB : C_BB.IsHermitian := by
      ext i j; simpa [C_BB, projBlockBB, Matrix.conjTranspose_apply] using
        congrFun (congrFun hC.eq (Sum.inr i)) (Sum.inr j)
    have hBA : C_BA = C_ABᴴ := by
      ext i j; simpa [C_BA, C_AB, projBlockBA, projBlockAB, Matrix.conjTranspose_apply] using
        congrFun (congrFun hC.eq.symm (Sum.inr i)) (Sum.inl j)
    have hAA_idem_eq : C_AA - C_AA * C_AA = C_AB * C_ABᴴ := by
      rw [← hBA]
      ext i j
      have hcc := congrFun (congrFun hC2 (Sum.inl i)) (Sum.inl j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type] at hcc
      have hmul : (C_AA * C_AA + C_AB * C_BA) i j = C_AA i j := by
        dsimp only [C_AA, C_AB, C_BA, projBlockAA, projBlockAB, projBlockBA]
        simpa [Matrix.mul_apply, Matrix.submatrix_apply] using hcc
      simp only [Matrix.sub_apply, Matrix.add_apply] at hmul ⊢
      linear_combination -hmul
    have hBB_idem_eq : C_BB - C_BB * C_BB = C_ABᴴ * C_AB := by
      rw [← hBA]
      ext i j
      have hcc := congrFun (congrFun hC2 (Sum.inr i)) (Sum.inr j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type] at hcc
      have hmul : (C_BA * C_AB + C_BB * C_BB) i j = C_BB i j := by
        dsimp only [C_BA, C_AB, C_BB, projBlockBA, projBlockAB, projBlockBB]
        simpa [Matrix.mul_apply, Matrix.submatrix_apply] using hcc
      simp only [Matrix.sub_apply, Matrix.add_apply] at hmul ⊢
      linear_combination -hmul
    have hAA_sub : C_AA * (1 - C_AA) = C_AB * C_ABᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, hAA_idem_eq]
    have hBB_sub : C_BB * (1 - C_BB) = C_ABᴴ * C_AB := by
      rw [Matrix.mul_sub, Matrix.mul_one, hBB_idem_eq]
    have hAA_sub_psd : (C_AA * (1 - C_AA)).PosSemidef := by
      rw [hAA_sub]; exact Matrix.posSemidef_self_mul_conjTranspose C_AB
    have hBB_sub_psd : (C_BB * (1 - C_BB)).PosSemidef := by
      rw [hBB_sub]; exact Matrix.posSemidef_conjTranspose_mul_self C_AB
    have hmomC : ∀ k : ℕ, 1 ≤ k →
        ((C_AA * (1 - C_AA)) ^ k).trace = ((C_BB * (1 - C_BB)) ^ k).trace := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hAA_sub, hBB_sub]
      exact trace_rect_mul_pow_eq C_AB C_ABᴴ m
    have hCAA_psd : C_AA.PosSemidef := by
      have heq : C_AA = C_AAᴴ * C_AA + C_AB * C_ABᴴ := by
        rw [hAA.eq, ← hAA_idem_eq]; abel
      rw [heq]
      exact (Matrix.posSemidef_conjTranspose_mul_self C_AA).add (Matrix.posSemidef_self_mul_conjTranspose C_AB)
    have hCBB_psd : C_BB.PosSemidef := by
      have heq : C_BB = C_BBᴴ * C_BB + C_ABᴴ * C_AB := by
        rw [hBB.eq, ← hBB_idem_eq]; abel
      rw [heq]
      exact (Matrix.posSemidef_conjTranspose_mul_self C_BB).add (Matrix.posSemidef_conjTranspose_mul_self C_AB)
    have h1AA_psd : (1 - C_AA).PosSemidef := by
      have heq : 1 - C_AA = (1 - C_AA)ᴴ * (1 - C_AA) + C_AB * C_ABᴴ := by
        have h1h : (1 - C_AA)ᴴ = 1 - C_AA := (Matrix.IsHermitian.sub Matrix.isHermitian_one hAA).eq
        rw [h1h, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← hAA_idem_eq]
        abel
      rw [heq]
      exact (Matrix.posSemidef_conjTranspose_mul_self (1 - C_AA)).add (Matrix.posSemidef_self_mul_conjTranspose C_AB)
    have h1BB_psd : (1 - C_BB).PosSemidef := by
      have heq : 1 - C_BB = (1 - C_BB)ᴴ * (1 - C_BB) + C_ABᴴ * C_AB := by
        have h1h : (1 - C_BB)ᴴ = 1 - C_BB := (Matrix.IsHermitian.sub Matrix.isHermitian_one hBB).eq
        rw [h1h, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← hBB_idem_eq]
        abel
      rw [heq]
      exact (Matrix.posSemidef_conjTranspose_mul_self (1 - C_BB)).add (Matrix.posSemidef_conjTranspose_mul_self C_AB)
    have heigAA : ∀ i : α, 0 ≤ hAA.eigenvalues i ∧ hAA.eigenvalues i ≤ 1 :=
      eigenvalues_unit_interval C_AA hAA hCAA_psd h1AA_psd
    have heigBB : ∀ j : β, 0 ≤ hBB.eigenvalues j ∧ hBB.eigenvalues j ≤ 1 :=
      eigenvalues_unit_interval C_BB hBB hCBB_psd h1BB_psd
    have hmomR : ∀ k : ℕ, 1 ≤ k →
        ∑ i : α, (hAA.eigenvalues i * (1 - hAA.eigenvalues i)) ^ k =
        ∑ j : β, (hBB.eigenvalues j * (1 - hBB.eigenvalues j)) ^ k := by
      intro k hk
      have hc := hmomC k hk
      rw [hermitian_trace_mul_sub_pow C_AA hAA k, hermitian_trace_mul_sub_pow C_BB hBB k] at hc
      exact Complex.ofReal_injective hc
    let g : ℝ → ℝ := fun x => binaryEntropy ((1 - Real.sqrt (1 - 4 * x)) / 2)
    have hg0 : g 0 = 0 := by dsimp only [g]; norm_num; exact binaryEntropy_zero
    have hS_eq : peschelEntropy C_AA hAA = peschelEntropy C_BB hBB := by
      have h1 : peschelEntropy C_AA hAA = ∑ i : α, g (hAA.eigenvalues i * (1 - hAA.eigenvalues i)) := by
        unfold peschelEntropy
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (binaryEntropy_half_sqrt_eq (heigAA i).1 (heigAA i).2).symm
      have h2 : peschelEntropy C_BB hBB = ∑ j : β, g (hBB.eigenvalues j * (1 - hBB.eigenvalues j)) := by
        unfold peschelEntropy
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (binaryEntropy_half_sqrt_eq (heigBB j).1 (heigBB j).2).symm
      rw [h1, h2]
      exact sum_eq_of_pow_sums_eq _ _ hmomR g hg0
    have hS_nn : 0 ≤ peschelEntropy C_BB hBB := by
      unfold peschelEntropy
      exact Finset.sum_nonneg fun j _ => binaryEntropy_nonneg (heigBB j).1 (heigBB j).2
    have hS_le_a : peschelEntropy C_AA hAA ≤ (Fintype.card α : ℝ) * Real.log 2 := by
      unfold peschelEntropy
      calc ∑ i : α, binaryEntropy (hAA.eigenvalues i)
          ≤ ∑ _i : α, Real.log 2 := Finset.sum_le_sum fun i _ =>
              binaryEntropy_le_log_two (heigAA i).1 (heigAA i).2
        _ = (Fintype.card α : ℝ) * Real.log 2 := by simp
    have hS_le_b : peschelEntropy C_BB hBB ≤ (Fintype.card β : ℝ) * Real.log 2 := by
      unfold peschelEntropy
      calc ∑ j : β, binaryEntropy (hBB.eigenvalues j)
          ≤ ∑ _j : β, Real.log 2 := Finset.sum_le_sum fun j _ =>
              binaryEntropy_le_log_two (heigBB j).1 (heigBB j).2
        _ = (Fintype.card β : ℝ) * Real.log 2 := by simp
    have hS_min : peschelEntropy C_BB hBB ≤ (min (Fintype.card α) (Fintype.card β) : ℝ) * Real.log 2 := by
      rcases le_total (Fintype.card α) (Fintype.card β) with hab | hba
      · have habR : (Fintype.card α : ℝ) ≤ (Fintype.card β : ℝ) := by exact_mod_cast hab
        rw [min_eq_left habR, ← hS_eq]; exact hS_le_a
      · have hbaR : (Fintype.card β : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hba
        rw [min_eq_right hbaR]; exact hS_le_b
    exact ⟨hAA, hBB, hBA, hAA_sub, hBB_sub, hAA_sub_psd, hBB_sub_psd, hmomC,
      heigAA, heigBB, hS_eq, hS_nn, hS_min⟩
  refine ⟨hMain, ?_⟩
  intro ι α β _ _ _ _ _ _ e C hC hC2 C_int C_ext
  let C' : Matrix (α ⊕ β) (α ⊕ β) ℂ := C.submatrix e.symm e.symm
  have hC' : C'.IsHermitian := by
    ext x y
    simpa [C', Matrix.conjTranspose_apply] using congrFun (congrFun hC.eq (e.symm x)) (e.symm y)
  have hC'2 : C' * C' = C' := by
    ext x y
    simp only [C', Matrix.submatrix_apply, Matrix.mul_apply]
    rw [e.symm.sum_comp (fun k => C (e.symm x) k * C k (e.symm y))]
    simpa [Matrix.mul_apply] using congrFun (congrFun hC2 (e.symm x)) (e.symm y)
  obtain ⟨hAA, hBB, _, _, _, _, _, _, _, _, hSeq, hSnn, hSmin⟩ := hMain C' hC' hC'2
  have hI_eq : projBlockAA C' = C_int := by ext i j; rfl
  have hE_eq : projBlockBB C' = C_ext := by ext i j; rfl
  have hI : C_int.IsHermitian := hI_eq ▸ hAA
  have hE : C_ext.IsHermitian := hE_eq ▸ hBB
  have hSeq' : peschelEntropy C_int hI = peschelEntropy C_ext hE := by
    rw [← peschelEntropy_congr hI_eq hAA hI, ← peschelEntropy_congr hE_eq hBB hE, hSeq]
  have hSnn' : 0 ≤ peschelEntropy C_ext hE := by
    rw [← peschelEntropy_congr hE_eq hBB hE]; exact hSnn
  have hSmin' : peschelEntropy C_ext hE ≤ (min (Fintype.card α) (Fintype.card β) : ℝ) * Real.log 2 := by
    rw [← peschelEntropy_congr hE_eq hBB hE]; exact hSmin
  exact ⟨hI, hE, hSeq', hSnn', hSmin'⟩

/-- **Theorem 9 (`complete_evaporation_purification`, `W6-3`, `CRY-179`, `shape, not a result`):**
1. When the interior region `alpha` shrinks to empty (`IsEmpty alpha`, e.g. `alpha = Fin 0`),
   every pure Gaussian state `C` on `alpha (+) beta` purifies completely on the exterior `beta`:
   `C_AB = 0`, `C_BB * C_BB = C_BB`, `(C_BB * (1 - C_BB)).trace = 0`, and `peschelEntropy C_BB = 0`.
2. Instantiated explicitly on the `Fin M x Fin 2` lattice horizon split `{x < h_edge} (+) {h_edge <= x}`:
   when `h_edge = 0` (`t >= t_evap`), the exterior region `x >= 0` recovers exact purity `S_ext = 0`. -/
theorem complete_evaporation_purification :
    (∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [IsEmpty α]
      (C : Matrix (α ⊕ β) (α ⊕ β) ℂ),
      C.IsHermitian → C * C = C →
      let C_AB := projBlockAB C
      let C_BB := projBlockBB C
      ∃ hBB : C_BB.IsHermitian,
        C_AB = 0 ∧
        C_BB * C_BB = C_BB ∧
        (C_BB * (1 - C_BB)).trace = 0 ∧
        peschelEntropy C_BB hBB = 0) ∧
    (∀ (M : ℕ) (C : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℂ),
      C.IsHermitian → C * C = C →
      let extFn : {p : Fin M × Fin 2 // 0 ≤ p.1.val} → Fin M × Fin 2 := fun p => p.1
      let C_ext := C.submatrix extFn extFn
      ∃ hExt : C_ext.IsHermitian,
        C_ext * C_ext = C_ext ∧
        peschelEntropy C_ext hExt = 0) := by
  have hEvap : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [IsEmpty α]
      (C : Matrix (α ⊕ β) (α ⊕ β) ℂ),
      C.IsHermitian → C * C = C →
      ∃ hBB : (projBlockBB C).IsHermitian,
        projBlockAB C = 0 ∧
        projBlockBB C * projBlockBB C = projBlockBB C ∧
        (projBlockBB C * (1 - projBlockBB C)).trace = 0 ∧
        peschelEntropy (projBlockBB C) hBB = 0 := by
    intro α β _ _ _ _ _ C hC hC2
    obtain ⟨hAA, hBB, _, _, hBB_sub, _, _, _, _, _, hSeq, _, _⟩ :=
      page_curve_block_duality.1 C hC hC2
    have hAB0 : projBlockAB C = 0 := by ext i j; exact isEmptyElim i
    have hBB_idem : projBlockBB C * projBlockBB C = projBlockBB C := by
      have h0 : projBlockBB C * (1 - projBlockBB C) = 0 := by
        rw [hBB_sub, hAB0]; simp
      rw [Matrix.mul_sub, Matrix.mul_one] at h0
      exact sub_eq_zero.mp h0 |>.symm
    have htr0 : (projBlockBB C * (1 - projBlockBB C)).trace = 0 := by
      rw [hBB_sub, hAB0]; simp
    have hSA0 : peschelEntropy (projBlockAA C) hAA = 0 := by
      unfold peschelEntropy
      simp
    exact ⟨hBB, hAB0, hBB_idem, htr0, hSeq.symm.trans hSA0⟩
  refine ⟨hEvap, ?_⟩
  intro M C hC hC2 extFn C_ext
  let e : Fin M × Fin 2 ≃ {p : Fin M × Fin 2 // p.1.val < 0} ⊕ {p : Fin M × Fin 2 // 0 ≤ p.1.val} :=
    { toFun := fun p => Sum.inr ⟨p, Nat.zero_le _⟩
      invFun := fun s => match s with
        | Sum.inl p => p.1
        | Sum.inr p => p.1
      left_inv := fun _ => rfl
      right_inv := fun s => match s with
        | Sum.inl p => absurd p.2 (Nat.not_lt_zero _)
        | Sum.inr _ => rfl }
  have : IsEmpty {p : Fin M × Fin 2 // p.1.val < 0} := ⟨fun p => Nat.not_lt_zero _ p.2⟩
  let C' : Matrix ({p : Fin M × Fin 2 // p.1.val < 0} ⊕ {p : Fin M × Fin 2 // 0 ≤ p.1.val})
      ({p : Fin M × Fin 2 // p.1.val < 0} ⊕ {p : Fin M × Fin 2 // 0 ≤ p.1.val}) ℂ :=
    C.submatrix e.symm e.symm
  have hC' : C'.IsHermitian := by
    ext x y; simpa [C', Matrix.conjTranspose_apply] using congrFun (congrFun hC.eq (e.symm x)) (e.symm y)
  have hC'2 : C' * C' = C' := by
    ext x y
    simp only [C', Matrix.submatrix_apply, Matrix.mul_apply]
    rw [e.symm.sum_comp (fun k => C (e.symm x) k * C k (e.symm y))]
    simpa [Matrix.mul_apply] using congrFun (congrFun hC2 (e.symm x)) (e.symm y)
  obtain ⟨hBB, _, hBB_idem, _, hS0⟩ := hEvap C' hC' hC'2
  have hEq : projBlockBB C' = C_ext := by ext i j; rfl
  have hExt : C_ext.IsHermitian := hEq ▸ hBB
  have hExt_idem : C_ext * C_ext = C_ext := hEq ▸ hBB_idem
  have hS0' : peschelEntropy C_ext hExt = 0 := by
    rw [← peschelEntropy_congr hEq hBB hExt]; exact hS0
  exact ⟨hExt, hExt_idem, hS0'⟩

/-- **Theorem 10 (`mutual_info_purification`, `W6-3`, `CRY-179`, `shape, not a result`):**
Early-late radiation mutual information `I(E : L) = S_E + S_L - S_{EL}` at purification:
1. For ANY non-negative entropies `S_E, S_L, S_{EL}` obeying subadditivity (`S_{EL} <= S_E + S_L`)
   and Araki-Lieb (`|S_E - S_L| <= S_{EL}`), `0 <= I(E : L) <= 2 * min S_E S_L`, and whenever
   `E union L` purifies (`S_{EL} = 0`), `S_E = S_L` and `I(E : L) = 2 * S_E = 2 * min S_E S_L`.
2. For ANY pure Gaussian projector `C` on `(alpha_E (+) alpha_L) (+) alpha_bh` with `IsEmpty alpha_bh`
   (`n_bh = 0` complete evaporation), `S_{EL} = 0` AND `S_E = S_L`, yielding
   `mutualInformation S_E S_L S_{EL} = 2 * S_E` directly from `page_curve_block_duality`. -/
theorem mutual_info_purification :
    (∀ S_E S_L S_EL : ℝ,
      0 ≤ S_E → 0 ≤ S_L → 0 ≤ S_EL →
      S_EL ≤ S_E + S_L → |S_E - S_L| ≤ S_EL →
      0 ≤ mutualInformation S_E S_L S_EL ∧
      mutualInformation S_E S_L S_EL ≤ 2 * min S_E S_L ∧
      (S_EL = 0 → S_E = S_L ∧ mutualInformation S_E S_L S_EL = 2 * S_E ∧
        mutualInformation S_E S_L S_EL = 2 * min S_E S_L)) ∧
    (∀ {αE αL αBH : Type} [Fintype αE] [DecidableEq αE] [Fintype αL] [DecidableEq αL]
      [Fintype αBH] [DecidableEq αBH] [IsEmpty αBH]
      (C : Matrix ((αE ⊕ αL) ⊕ αBH) ((αE ⊕ αL) ⊕ αBH) ℂ),
      C.IsHermitian → C * C = C →
      let C_EL := projBlockAA C
      let C_E := projBlockAA C_EL
      let C_L := projBlockBB C_EL
      ∃ (hEL : C_EL.IsHermitian) (hE : C_E.IsHermitian) (hL : C_L.IsHermitian),
        peschelEntropy C_EL hEL = 0 ∧
        peschelEntropy C_E hE = peschelEntropy C_L hL ∧
        mutualInformation (peschelEntropy C_E hE) (peschelEntropy C_L hL) (peschelEntropy C_EL hEL) =
          2 * peschelEntropy C_E hE) := by
  constructor
  · intro S_E S_L S_EL _ _ _ hsub hAL
    have h1 : S_E - S_L ≤ S_EL := (abs_le.mp hAL).2
    have h2 : -(S_EL) ≤ S_E - S_L := (abs_le.mp hAL).1
    have hI_nn : 0 ≤ mutualInformation S_E S_L S_EL := by
      unfold mutualInformation; linarith
    have hI_le : mutualInformation S_E S_L S_EL ≤ 2 * min S_E S_L := by
      unfold mutualInformation
      rcases le_total S_E S_L with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    refine ⟨hI_nn, hI_le, ?_⟩
    intro h0
    subst h0
    have heq : S_E = S_L := by linarith
    refine ⟨heq, ?_, ?_⟩
    · unfold mutualInformation; linarith
    · unfold mutualInformation; rw [heq, min_self]; ring
  · intro αE αL αBH _ _ _ _ _ _ _ C hC hC2 C_EL C_E C_L
    let eSwap : (αE ⊕ αL) ⊕ αBH ≃ αBH ⊕ (αE ⊕ αL) := Equiv.sumComm (αE ⊕ αL) αBH
    let C' : Matrix (αBH ⊕ (αE ⊕ αL)) (αBH ⊕ (αE ⊕ αL)) ℂ := C.submatrix eSwap.symm eSwap.symm
    have hC' : C'.IsHermitian := by
      ext x y; simpa [C', Matrix.conjTranspose_apply] using congrFun (congrFun hC.eq (eSwap.symm x)) (eSwap.symm y)
    have hC'2 : C' * C' = C' := by
      ext x y
      simp only [C', Matrix.submatrix_apply, Matrix.mul_apply]
      rw [eSwap.symm.sum_comp (fun k => C (eSwap.symm x) k * C k (eSwap.symm y))]
      simpa [Matrix.mul_apply] using congrFun (congrFun hC2 (eSwap.symm x)) (eSwap.symm y)
    obtain ⟨hEL', _, hEL_idem', _, hSEL0'⟩ := complete_evaporation_purification.1 C' hC' hC'2
    have hEq : projBlockBB C' = C_EL := by ext i j; rfl
    have hEL : C_EL.IsHermitian := hEq ▸ hEL'
    have hEL_idem : C_EL * C_EL = C_EL := hEq ▸ hEL_idem'
    have hSEL0 : peschelEntropy C_EL hEL = 0 := by
      rw [← peschelEntropy_congr hEq hEL' hEL]; exact hSEL0'
    obtain ⟨hE, hL, _, _, _, _, _, _, _, _, hSE_SL, _, _⟩ :=
      page_curve_block_duality.1 C_EL hEL hEL_idem
    refine ⟨hEL, hE, hL, hSEL0, hSE_SL, ?_⟩
    unfold mutualInformation
    rw [hSEL0, hSE_SL]
    ring


/-! ## §4 Master Bundled Headline Theorem & Axiom Verification -/

/-- **Headline Theorem (`NonDegenerateDTFlavor_D5NoGos_And_UnitaryPageCurve`, `W6-1`, `W6-2`, `W6-3`, `shape, not a result`):**
Bundles all four pillars of Knot Wave 6:
1. Non-degenerate `Z_6 x Z_7` DT-splitting winner `W = (1, 1, 0, 6, 3)` (`W_9 . delta9 = 0 mod 7`,
   `0 / 162` massive-KK `dim-5` and `0 / 84` `dim-4` RPV to all orders in `phiA2`, `3`-scale
   Yukawa FN powers `(2, 1, 0)` with `L_u = 1, L_d = 4` alignment) AND the universal Abelian
   `n_R = 2 n_f` seesaw quadratic no-go (`abelian_seesaw_quad_nogo` + exhaustive `Z_7` `+-phi` census).
2. Schur centralizer no-go (`C_{SO(10)}(G_{SM}) = T^2` abelian -> zero non-abelian `'t Hooft` flux;
   `SU(2)_R` flux destroys `U(1)_Y`) AND `E_{10}` `l = 1` `3`-form `3 v_0 = 2` integrality obstruction.
3. Exact unitary free-fermion Peschel correlation-matrix invariants (wired to `U_Cayley dt (H_PG v)`),
   local unitary invariance, exact complementary block duality (`S_ext = S_int <= min(|int|, |ext|) * log 2`
   and all-power moment equality), complete-evaporation purification (`S_ext = 0` at `n_int = 0`),
   and early-late mutual information purification `I(E : L) = 2 * S_E`. -/
theorem NonDegenerateDTFlavor_D5NoGos_And_UnitaryPageCurve :
    (W9_Z7 ⬝ᵥ Ten.delta9 = 35 ∧ (W9_Z7 ⬝ᵥ Ten.delta9) % 7 = 0 ∧
     List.Perm (z6x7Sector 0 0) smGauge8 ∧
     (z6x7Sector 4 0).length = 5 ∧
     (kkPairs00 (T_m2 ++ T_p2) (Tbar_m2 ++ Tbar_p2)).length = 18 ∧
     (kkPairs00 T_m2 Tbar_m2).length = 0 ∧
     (∀ t ∈ T_m2, ∀ tb ∈ Tbar_m2, ∀ p : ℤ, z6Grade (t + tb + p • phiA2) ≠ 0) ∧
     (fnMatZ7 = !![2, 3, 1; 3, 1, 3; 1, 3, 0] ∧ (fnMatZ7 0 0, fnMatZ7 1 1, fnMatZ7 2 2) = (2, 1, 0))) ∧
    (∀ (M : ℕ) (_ : 2 ≤ M) (w : Fin 3 → ZMod M) (h_f h_M q : ZMod M) (_ : q ≠ 0)
      (n_f n_R : Fin 3 → ℤ),
      (∀ i, (n_f i : ZMod M) * q = -(2 * w i + h_f)) →
      (∀ i, (n_R i : ZMod M) * q = -(2 * w i + h_M)) →
      (∀ i j, n_R i - n_R j ≡ n_f i - n_f j [ZMOD (addOrderOf q : ℤ)]) ∧
      ((∃ i j, ¬ (n_f i ≡ n_f j [ZMOD (addOrderOf q : ℤ)])) →
        ¬ ∃ c_f c_R : ℤ, ∀ i, n_R i - c_R = 2 * (n_f i - c_f))) ∧
    ((∀ M : Matrix (Fin 10) (Fin 10) ℂ,
      (M * Y10_C = Y10_C * M ∧ (∀ a, M * genSU3_10 a = genSU3_10 a * M) ∧
        (∀ b, M * genSU2_10 b = genSU2_10 b * M)) ↔
      (∃ c1 c2 c3 c4 : ℂ, M = centralizerDiag4 c1 c2 c3 c4)) ∧
     (∀ U V : Matrix (Fin 10) (Fin 10) ℂ,
      (U * Y10_C = Y10_C * U ∧ (∀ a, U * genSU3_10 a = genSU3_10 a * U) ∧
        (∀ b, U * genSU2_10 b = genSU2_10 b * U)) →
      (V * Y10_C = Y10_C * V ∧ (∀ a, V * genSU3_10 a = genSU3_10 a * V) ∧
        (∀ b, V * genSU2_10 b = genSU2_10 b * V)) →
      U * V = V * U ∧ (∀ z : ℂ, z ≠ 1 → U * V ≠ 0 → U * V ≠ z • (V * U))) ∧
     (∀ v : Fin 10 → ℤ, v 1 = 1 →
      ¬ (pairE 10 v (eVec 10 0) = 0 ∧ pairE 10 v (eVec 10 1) = 0 ∧ pairE 10 v (eVec 10 2) = 0))) ∧
    ((∀ (M : ℕ) (dt : ℝ) (v : ℕ → Fin M → ℝ) (C0 : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℂ),
      C0.IsHermitian → C0 * C0 = C0 →
      ∀ k : ℕ, ∃ hCk : (cayleyPGTrajectory dt v C0 k).IsHermitian,
        cayleyPGTrajectory dt v C0 k * cayleyPGTrajectory dt v C0 k = cayleyPGTrajectory dt v C0 k ∧
        (cayleyPGTrajectory dt v C0 k).trace = C0.trace ∧
        peschelEntropy (cayleyPGTrajectory dt v C0 k) hCk = 0) ∧
     (∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (C : Matrix (α ⊕ β) (α ⊕ β) ℂ),
      C.IsHermitian → C * C = C →
      ∃ (hAA : (projBlockAA C).IsHermitian) (hBB : (projBlockBB C).IsHermitian),
        (∀ k : ℕ, 1 ≤ k → ((projBlockAA C * (1 - projBlockAA C)) ^ k).trace =
          ((projBlockBB C * (1 - projBlockBB C)) ^ k).trace) ∧
        peschelEntropy (projBlockAA C) hAA = peschelEntropy (projBlockBB C) hBB ∧
        peschelEntropy (projBlockBB C) hBB ≤ (min (Fintype.card α) (Fintype.card β) : ℝ) * Real.log 2) ∧
     (∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [IsEmpty α]
      (C : Matrix (α ⊕ β) (α ⊕ β) ℂ),
      C.IsHermitian → C * C = C →
      ∃ hBB : (projBlockBB C).IsHermitian,
        projBlockBB C * projBlockBB C = projBlockBB C ∧ peschelEntropy (projBlockBB C) hBB = 0) ∧
     (∀ S_E S_L S_EL : ℝ, 0 ≤ S_E → 0 ≤ S_L → 0 ≤ S_EL → S_EL ≤ S_E + S_L → |S_E - S_L| ≤ S_EL →
      S_EL = 0 → S_E = S_L ∧ mutualInformation S_E S_L S_EL = 2 * S_E)) := by
  rcases Z6xZ7_nondegenerate_dt_winner_and_kk_proton_stability with
    ⟨⟨_, hW9, hW9m, _⟩, ⟨_, h00p, _, _, _, _, _, h40l, _⟩, _,
     ⟨_, _, _, _, _, _, _, _, _, _, _, _, hkk18, _, _, hkk0, _, _, hTmm, _⟩⟩
  rcases Z6xZ7_A2_flavon_3scale_FN_and_L1L4_alignment with ⟨_, _, _, _, ⟨hfn, hdiag, _⟩⟩
  have hS := schur_centralizer_SO10_GSM_abelian_nogo
  have hE10 := E10_l1_threeForm_SM_integrality_nogo
  have hP := peschel_unitary_evolution_invariants
  have hD := page_curve_block_duality
  have hEv := complete_evaporation_purification
  have hMI := mutual_info_purification
  refine ⟨⟨hW9, hW9m, h00p, h40l, hkk18, hkk0, fun t ht tb htb p => (hTmm t ht tb htb p).2,
      ⟨hfn, hdiag⟩⟩,
    ?_,
    ⟨hS.2.2.1, hS.2.2.2.2.2.1, hE10.2.1⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro M hM w h_f h_M q hq n_f n_R hf hR
    have hnogo := abelian_seesaw_quad_nogo M hM w h_f h_M q hq n_f n_R hf hR
    exact ⟨hnogo.2.2.1, hnogo.2.2.2⟩
  · intro M dt v C0 hC0 hC02 k
    obtain ⟨hCk, h1k, h2k, _, h4k⟩ := hP.2.2 M dt v C0 hC0 hC02 k
    exact ⟨hCk, h1k, h2k, h4k⟩
  · intro α β _ _ _ _ C hC hC2
    obtain ⟨hAA, hBB, _, _, _, _, _, hmom, _, _, hSeq, _, hSmin⟩ := hD.1 C hC hC2
    exact ⟨hAA, hBB, hmom, hSeq, hSmin⟩
  · intro α β _ _ _ _ _ C hC hC2
    obtain ⟨hBB, _, hBB2, _, hS0⟩ := hEv.1 C hC hC2
    exact ⟨hBB, hBB2, hS0⟩
  · intro S_E S_L S_EL hSE hSL hSEL hsub hAL h0
    have hm := (hMI.1 S_E S_L S_EL hSE hSL hSEL hsub hAL).2.2 h0
    exact ⟨hm.1, hm.2.1⟩

#print axioms NonDegenerateDTFlavor_D5NoGos_And_UnitaryPageCurve

end Reached.NonDegenerateDTFlavorNoGoAndUnitaryPageCurve
