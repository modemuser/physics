import Mathlib
import Physics.SpaceTime.SpaceTimeNullLinks
import Physics.Tick.CountsOfARoot
import Physics.SpaceTime.ComplementOfE8
import Physics.SpaceTime.NullLinks
import Physics.SpaceTime.TheHop
import Physics.SpaceTime.FourMeetOnFourLinks

/-!
# A model at Every Pixel (`ATower At Every Pixel`)

**Records:** CRY-1656
**Shows:**
- Proves the main results (dotV8_toV8, ofV8_toV8, embedE8_add_embedM_recover, recover_embedE8_add_embedM, pairE12_symm, nrmE12_orth_decomp, S2_mul_T, inv4_mul_S2T) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ATowerAtEveryPixel

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE nrmE)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink linkGramD)
open Physics.Tick.CountsOfARoot (Vec8 Mat8 V8 toV8 ofV8 dotV8)
open Physics.SpaceTime.TheHop (embedE8 embedM embedE8_pair nLink_orth_embedE8)

private lemma dotV8_toV8 (a b : Vec8) : dotV8 (toV8 a) (toV8 b) = a ⬝ᵥ b := by
  simp only [dotV8, toV8, dotProduct, Fin.sum_univ_eight]

private lemma ofV8_toV8 (v : Vec8) : ofV8 (toV8 v) = v := by
  ext i
  fin_cases i <;> rfl

/-! ### Part 1: Orthogonal unimodular split `E_{12} = E_8 ⊕ M` -/

/-- Inverse of `embedE8 a + embedM x`: link coordinates `x : Fin 4 → ℤ`. -/
def recoverX (v : Fin 12 → ℤ) : Fin 4 → ℤ
  | 0 => v 8 - v 9
  | 1 => v 9 - v 10
  | 2 => v 10 - v 11
  | 3 => v 11

/-- Inverse of `embedE8 a + embedM x`: `E_8` coordinate vector `a : Vec8`. -/
def recoverA (v : Fin 12 → ℤ) : Vec8 :=
  fun i => v ⟨i.1, by omega⟩ - v ⟨8, by decide⟩ * θ i

lemma embedE8_add_embedM_recover (v : Fin 12 → ℤ) :
    embedE8 (recoverA v) + embedM (recoverX v) = v := by
  ext i
  fin_cases i <;>
  · simp only [Pi.add_apply, embedE8, embedM, recoverA, recoverX, Fin.sum_univ_four]
    simp only [nLink, θ]
    norm_num
    try ring

lemma recover_embedE8_add_embedM (a : Vec8) (x : Fin 4 → ℤ) :
    recoverA (embedE8 a + embedM x) = a ∧ recoverX (embedE8 a + embedM x) = x := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;>
    · simp only [recoverA, Pi.add_apply, embedE8, embedM, Fin.sum_univ_four, nLink, θ]
      norm_num; ring
  · ext j
    fin_cases j <;>
    · simp only [recoverX, Pi.add_apply, embedE8, embedM, Fin.sum_univ_four, nLink, θ]
      norm_num

private lemma pairE12_symm (u v : Fin 12 → ℤ) : pairE 12 u v = pairE 12 v u := by
  have ht : (cartanE 12)ᵀ = cartanE 12 := by decide
  unfold pairE
  calc u ⬝ᵥ (cartanE 12 *ᵥ v) = (u ᵥ* cartanE 12) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
    _ = (u ᵥ* (cartanE 12)ᵀ) ⬝ᵥ v := by rw [ht]
    _ = (cartanE 12 *ᵥ u) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (cartanE 12 *ᵥ u) := by rw [dotProduct_comm]

/-- Orthogonal norm decomposition `nrmE 12 (embedE8 a + embedM x) = pair a a + x ⬝ᵥ (linkGramD 3 *ᵥ x)`. -/
lemma nrmE12_orth_decomp (a : Vec8) (x : Fin 4 → ℤ) :
    nrmE 12 (embedE8 a + embedM x) = pair a a + x ⬝ᵥ (linkGramD 3 *ᵥ x) := by
  have hm : embedM x = ∑ j : Fin 4, x j • nLink 3 j := by
    ext i; simp only [embedM, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have horth1 : pairE 12 (embedE8 a) (embedM x) = 0 := by
    rw [pairE12_symm, hm]
    unfold pairE
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => by
      have ho := nLink_orth_embedE8 j a
      unfold pairE at ho
      rw [ho, mul_zero]
  have horth2 : pairE 12 (embedM x) (embedE8 a) = 0 := by
    rw [pairE12_symm, horth1]
  have hpM : pairE 12 (embedM x) (embedM x) = x ⬝ᵥ (linkGramD 3 *ᵥ x) := by
    calc pairE 12 (embedM x) (embedM x)
        = (∑ j : Fin 4, x j • nLink 3 j) ⬝ᵥ (cartanE 12 *ᵥ ∑ k : Fin 4, x k • nLink 3 k) := by
          rw [hm]; rfl
      _ = ∑ j : Fin 4, ∑ k : Fin 4, x j * (x k * pairE 12 (nLink 3 j) (nLink 3 k)) := by
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
            smul_dotProduct, dotProduct_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change x j * (x k * pairE 12 (nLink 3 k) (nLink 3 j)) =
            x j * (x k * pairE 12 (nLink 3 j) (nLink 3 k))
          rw [pairE12_symm]
      _ = x ⬝ᵥ (linkGramD 3 *ᵥ x) := by
          unfold Physics.SpaceTime.SpaceTimeNullLinks.linkGramD
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
            change x j * (x k * pairE (9 + 3) (nLink 3 j) (nLink 3 k)) =
              x j * (pairE (9 + 3) (nLink 3 j) (nLink 3 k) * x k)
            ring
  unfold nrmE
  have hadd : pairE 12 (embedE8 a + embedM x) (embedE8 a + embedM x) =
      pairE 12 (embedE8 a) (embedE8 a) + pairE 12 (embedE8 a) (embedM x) +
      pairE 12 (embedM x) (embedE8 a) + pairE 12 (embedM x) (embedM x) := by
    unfold pairE
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]; ring
  rw [hadd, embedE8_pair, horth1, horth2, hpM, add_zero, add_zero]

/-! ### Part 2: `D_8^+` unimodular embedding `S2` and shells `1, 240, 2160` -/

/-- Rescaled coordinate change `E_8 → D_8^+`: `S2 * S2ᵀ = 4 • E8`. -/
def S2 : Mat8 :=
  !![ 1, -1, -1, -1, -1, -1, -1,  1;
      2,  2,  0,  0,  0,  0,  0,  0;
     -2,  2,  0,  0,  0,  0,  0,  0;
      0, -2,  2,  0,  0,  0,  0,  0;
      0,  0, -2,  2,  0,  0,  0,  0;
      0,  0,  0, -2,  2,  0,  0,  0;
      0,  0,  0,  0, -2,  2,  0,  0;
      0,  0,  0,  0,  0, -2,  2,  0]

/-- `4 • (S2ᵀ)⁻¹` as an exact integer matrix. -/
def inv4S2T : Mat8 :=
  !![ 0, 0, 0, 0, 0, 0, 0,  4;
      1, 1, 1, 1, 1, 1, 1,  5;
     -1, 1, 1, 1, 1, 1, 1,  7;
      0, 0, 2, 2, 2, 2, 2, 10;
      0, 0, 0, 2, 2, 2, 2,  8;
      0, 0, 0, 0, 2, 2, 2,  6;
      0, 0, 0, 0, 0, 2, 2,  4;
      0, 0, 0, 0, 0, 0, 2,  2]

private lemma S2_mul_T : S2 * S2ᵀ = 4 • E8 := by decide
private lemma inv4_mul_S2T : inv4S2T * S2ᵀ = 4 • (1 : Mat8) := by decide
private lemma S2T_mul_inv4 : S2ᵀ * inv4S2T = 4 • (1 : Mat8) := by decide

/-- Map `a : Vec8` (`E_8`) into doubled `D_8^+` coordinates (`y = S2ᵀ *ᵥ a`). -/
def toD8Half (a : Vec8) : Vec8 := S2ᵀ *ᵥ a

/-- Inverse map `fromD8Half y = (inv4S2T *ᵥ y) / 4`. -/
def fromD8Half (y : Vec8) : Vec8 := fun i => (inv4S2T *ᵥ y) i / 4

/-- `y : Vec8` lies in the doubled `D_8^+` lattice iff all entries have the same parity
    and their sum is divisible by `4`. -/
def isD8H (y : Vec8) : Prop :=
  (∀ i : Fin 8, (y i - y 0) % 2 = 0) ∧ (∑ i : Fin 8, y i) % 4 = 0

lemma dot_toD8Half (a : Vec8) :
    toD8Half a ⬝ᵥ toD8Half a = 4 * pair a a := by
  unfold toD8Half pair
  calc (S2ᵀ *ᵥ a) ⬝ᵥ (S2ᵀ *ᵥ a)
      = (a ᵥ* S2) ⬝ᵥ (S2ᵀ *ᵥ a) := by
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
    _ = a ⬝ᵥ (S2 *ᵥ (S2ᵀ *ᵥ a)) := by rw [← Matrix.dotProduct_mulVec]
    _ = a ⬝ᵥ ((S2 * S2ᵀ) *ᵥ a) := by rw [Matrix.mulVec_mulVec]
    _ = a ⬝ᵥ ((4 • E8) *ᵥ a) := by rw [S2_mul_T]
    _ = 4 * (a ⬝ᵥ (E8 *ᵥ a)) := by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rfl

private lemma toD8Half_eq (a : Vec8) :
    toD8Half a = ![a 0 + 2 * a 1 - 2 * a 2,
      -a 0 + 2 * a 1 + 2 * a 2 - 2 * a 3,
      -a 0 + 2 * a 3 - 2 * a 4,
      -a 0 + 2 * a 4 - 2 * a 5,
      -a 0 + 2 * a 5 - 2 * a 6,
      -a 0 + 2 * a 6 - 2 * a 7,
      -a 0 + 2 * a 7,
      a 0] := by
  have hS2 : ∀ i j : Fin 8, S2 i j =
      (!![ 1, -1, -1, -1, -1, -1, -1,  1;
           2,  2,  0,  0,  0,  0,  0,  0;
          -2,  2,  0,  0,  0,  0,  0,  0;
           0, -2,  2,  0,  0,  0,  0,  0;
           0,  0, -2,  2,  0,  0,  0,  0;
           0,  0,  0, -2,  2,  0,  0,  0;
           0,  0,  0,  0, -2,  2,  0,  0;
           0,  0,  0,  0,  0, -2,  2,  0] : Matrix (Fin 8) (Fin 8) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  ext i
  fin_cases i <;>
  · simp only [toD8Half, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_eight, hS2]
    try simp
    try ring

lemma isD8H_toD8Half (a : Vec8) : isD8H (toD8Half a) := by
  rw [toD8Half_eq]
  constructor
  · intro i; fin_cases i <;> simp <;> omega
  · rw [Fin.sum_univ_eight]
    simp
    omega

lemma inv4_dvd4 (y : Vec8) (hy : isD8H y) (i : Fin 8) :
    4 ∣ (inv4S2T *ᵥ y) i := by
  have hinv : ∀ j k : Fin 8, inv4S2T j k =
      (!![ 0, 0, 0, 0, 0, 0, 0,  4;
           1, 1, 1, 1, 1, 1, 1,  5;
          -1, 1, 1, 1, 1, 1, 1,  7;
           0, 0, 2, 2, 2, 2, 2, 10;
           0, 0, 0, 2, 2, 2, 2,  8;
           0, 0, 0, 0, 2, 2, 2,  6;
           0, 0, 0, 0, 0, 2, 2,  4;
           0, 0, 0, 0, 0, 0, 2,  2] : Matrix (Fin 8) (Fin 8) ℤ) j k := by
    intro j k; fin_cases j <;> fin_cases k <;> decide
  have hp1 : (y 1 - y 0) % 2 = 0 := hy.1 1
  have hp2 : (y 2 - y 0) % 2 = 0 := hy.1 2
  have hp3 : (y 3 - y 0) % 2 = 0 := hy.1 3
  have hp4 : (y 4 - y 0) % 2 = 0 := hy.1 4
  have hp5 : (y 5 - y 0) % 2 = 0 := hy.1 5
  have hp6 : (y 6 - y 0) % 2 = 0 := hy.1 6
  have hp7 : (y 7 - y 0) % 2 = 0 := hy.1 7
  have hs := hy.2
  rw [Fin.sum_univ_eight] at hs
  rw [Int.dvd_iff_emod_eq_zero]
  fin_cases i <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hinv]
    simp
    try omega

lemma fromD8Half_toD8Half (a : Vec8) : fromD8Half (toD8Half a) = a := by
  ext i
  unfold fromD8Half toD8Half
  have h4 : inv4S2T *ᵥ (S2ᵀ *ᵥ a) = (4 : ℤ) • a := by
    rw [Matrix.mulVec_mulVec, inv4_mul_S2T]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
  rw [h4]
  simp only [Pi.smul_apply, smul_eq_mul]
  omega

lemma toD8Half_fromD8Half (y : Vec8) (hy : isD8H y) : toD8Half (fromD8Half y) = y := by
  have h4f : (4 : ℤ) • fromD8Half y = inv4S2T *ᵥ y := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, fromD8Half]
    have hd := inv4_dvd4 y hy i
    omega
  have h4t : (4 : ℤ) • toD8Half (fromD8Half y) = (4 : ℤ) • y := by
    calc (4 : ℤ) • toD8Half (fromD8Half y)
        = S2ᵀ *ᵥ ((4 : ℤ) • fromD8Half y) := by rw [toD8Half, Matrix.mulVec_smul]
      _ = S2ᵀ *ᵥ (inv4S2T *ᵥ y) := by rw [h4f]
      _ = (S2ᵀ * inv4S2T) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = (4 : ℤ) • y := by
        rw [S2T_mul_inv4]
        ext j
        fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring
  ext i
  have hi := congrFun h4t i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  omega

/-- Shell `q = 2` (`pair a a = 0`): `{a : Vec8 // pair a a = 0} ≃ Unit` (`card = 1`). -/
def shellZeroEquiv : {a : Vec8 // pair a a = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0, by simp [pair]⟩
  left_inv x := by
    ext i
    have hdot : toD8Half x.1 ⬝ᵥ toD8Half x.1 = 0 := by
      rw [dot_toD8Half, x.2, mul_zero]
    have hsum : ∑ j : Fin 8, toD8Half x.1 j * toD8Half x.1 j = 0 := hdot
    have hzero : ∀ j : Fin 8, toD8Half x.1 j = 0 := by
      intro j
      have hle : toD8Half x.1 j * toD8Half x.1 j ≤
          ∑ k : Fin 8, toD8Half x.1 k * toD8Half x.1 k :=
        Finset.single_le_sum (fun k _ => mul_self_nonneg (toD8Half x.1 k)) (Finset.mem_univ j)
      rw [hsum] at hle
      nlinarith [mul_self_nonneg (toD8Half x.1 j)]
    have hy0 : toD8Half x.1 = 0 := funext hzero
    symm
    calc x.1 i = fromD8Half (toD8Half x.1) i := by rw [fromD8Half_toD8Half]
      _ = fromD8Half 0 i := by rw [hy0]
      _ = 0 := by simp [fromD8Half]
  right_inv _ := rfl

noncomputable instance : Fintype {a : Vec8 // pair a a = 0} :=
  Fintype.ofEquiv _ shellZeroEquiv.symm

lemma shell_zero_card : Fintype.card {a : Vec8 // pair a a = 0} = 1 := by
  simpa using Fintype.card_congr shellZeroEquiv

/-! ### Shell `q = 0` (`pair a a = 2`): `a ∈ rl ↔ pair a a = 2` and count `240` -/

private def mulE8V8 (u : V8) : V8 :=
  ⟨2 * u.x0 - u.x2, 2 * u.x1 - u.x3, -u.x0 + 2 * u.x2 - u.x3,
   -u.x1 - u.x2 + 2 * u.x3 - u.x4, -u.x3 + 2 * u.x4 - u.x5,
   -u.x4 + 2 * u.x5 - u.x6, -u.x5 + 2 * u.x6 - u.x7, -u.x6 + 2 * u.x7⟩

private lemma mulE8V8_eq (a : Vec8) : mulE8V8 (toV8 a) = toV8 (E8 *ᵥ a) := by
  have hE8 : ∀ i j : Fin 8, E8 i j =
      (!![ 2,  0, -1,  0,  0,  0,  0,  0;
           0,  2,  0, -1,  0,  0,  0,  0;
          -1,  0,  2, -1,  0,  0,  0,  0;
           0, -1, -1,  2, -1,  0,  0,  0;
           0,  0,  0, -1,  2, -1,  0,  0;
           0,  0,  0,  0, -1,  2, -1,  0;
           0,  0,  0,  0,  0, -1,  2, -1;
           0,  0,  0,  0,  0,  0, -1,  2] : Matrix (Fin 8) (Fin 8) ℤ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  unfold mulE8V8 toV8
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE8, V8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp; try ring)

private def rlV8_p1 : List V8 := rl.map toV8

private lemma rl_all_pair_two_v8 :
    rlV8_p1.all (fun u => dotV8 u (mulE8V8 u) == 2) = true := by
  decide +kernel

lemma rl_pair_two : ∀ a ∈ rl, pair a a = 2 := by
  intro a ha
  have h := decide_eq_true_eq.mp (List.all_eq_true.mp rl_all_pair_two_v8 (toV8 a)
    (List.mem_map.mpr ⟨a, ha, rfl⟩))
  rw [mulE8V8_eq, dotV8_toV8] at h
  exact h

private def even2Pairs : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun i =>
    (List.finRange 8).filterMap fun j => if i.1 < j.1 then some (i, j) else none

private def mkEven2V8 (i j : Fin 8) (si sj : ℤ) : V8 :=
  toV8 fun k => if k = i then si else if k = j then sj else 0

private def even2D8 : List V8 :=
  even2Pairs.flatMap fun p =>
    [mkEven2V8 p.1 p.2 2 2, mkEven2V8 p.1 p.2 2 (-2),
     mkEven2V8 p.1 p.2 (-2) 2, mkEven2V8 p.1 p.2 (-2) (-2)]

private def signBools8 : List (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ([false, true] : List Bool).flatMap fun b0 =>
  ([false, true] : List Bool).flatMap fun b1 =>
  ([false, true] : List Bool).flatMap fun b2 =>
  ([false, true] : List Bool).flatMap fun b3 =>
  ([false, true] : List Bool).flatMap fun b4 =>
  ([false, true] : List Bool).flatMap fun b5 =>
  ([false, true] : List Bool).flatMap fun b6 =>
  ([false, true] : List Bool).map fun b7 => (b0, b1, b2, b3, b4, b5, b6, b7)

private def mkOdd2V8 (s : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) : V8 :=
  let sgn (b : Bool) : ℤ := if b then 1 else -1
  ⟨sgn s.1, sgn s.2.1, sgn s.2.2.1, sgn s.2.2.2.1,
   sgn s.2.2.2.2.1, sgn s.2.2.2.2.2.1, sgn s.2.2.2.2.2.2.1, sgn s.2.2.2.2.2.2.2⟩

private def odd2D8 : List V8 :=
  (signBools8.map mkOdd2V8).filter fun u =>
    (u.x0 + u.x1 + u.x2 + u.x3 + u.x4 + u.x5 + u.x6 + u.x7) % 4 == 0

private def toD8V8 (a : Vec8) : V8 := toV8 (toD8Half a)

private def toD8V8_fast (u : V8) : V8 :=
  ⟨u.x0 + 2 * u.x1 - 2 * u.x2,
   -u.x0 + 2 * u.x1 + 2 * u.x2 - 2 * u.x3,
   -u.x0 + 2 * u.x3 - 2 * u.x4,
   -u.x0 + 2 * u.x4 - 2 * u.x5,
   -u.x0 + 2 * u.x5 - 2 * u.x6,
   -u.x0 + 2 * u.x6 - 2 * u.x7,
   -u.x0 + 2 * u.x7,
   u.x0⟩

private lemma toD8V8_fast_eq (a : Vec8) : toD8V8_fast (toV8 a) = toD8V8 a := by
  simp [toD8V8, toD8Half_eq, toV8, toD8V8_fast, V8.mk.injEq]

private def rlD8V8 : List V8 := rlV8_p1.map toD8V8_fast

private lemma rlD8V8_eq : rlD8V8 = rl.map toD8V8 := by
  unfold rlD8V8 rlV8_p1
  rw [List.map_map]
  congr 1
  funext a
  exact toD8V8_fast_eq a

private lemma all2D8_s0 : (((even2D8 ++ odd2D8).drop 0).take 30).all (fun u => decide (u ∈ rlD8V8)) = true := by decide +kernel
private lemma all2D8_s1 : (((even2D8 ++ odd2D8).drop 30).take 30).all (fun u => decide (u ∈ rlD8V8)) = true := by decide +kernel
private lemma all2D8_s2 : (((even2D8 ++ odd2D8).drop 60).take 30).all (fun u => decide (u ∈ rlD8V8)) = true := by decide +kernel
private lemma all2D8_s3 : (((even2D8 ++ odd2D8).drop 90).take 30).all (fun u => decide (u ∈ rlD8V8)) = true := by decide +kernel
private lemma all2D8_s4 : (((even2D8 ++ odd2D8).drop 120).take 30).all (fun u => decide (u ∈ rlD8V8)) = true := by decide +kernel
private lemma all2D8_s5 : (((even2D8 ++ odd2D8).drop 150).take 30).all (fun u => decide (u ∈ rlD8V8)) = true := by decide +kernel
private lemma all2D8_s6 : (((even2D8 ++ odd2D8).drop 180).take 30).all (fun u => decide (u ∈ rlD8V8)) = true := by decide +kernel
private lemma all2D8_s7 : (((even2D8 ++ odd2D8).drop 210).take 30).all (fun u => decide (u ∈ rlD8V8)) = true := by decide +kernel

private lemma all2D8_in_rlD8V8_list :
    (even2D8 ++ odd2D8).all (fun u => decide (u ∈ rlD8V8)) = true := by
  have hlen : (even2D8 ++ odd2D8).length = 240 := by decide +kernel
  rw [List.all_eq_true]
  intro u hu
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hu
  have checkSlice : ∀ k (hs : (((even2D8 ++ odd2D8).drop (30 * k)).take 30).all (fun x => decide (x ∈ rlD8V8)) = true),
      idx < 30 * (k + 1) → 30 * k ≤ idx → decide (u ∈ rlD8V8) = true := by
    intro k hs hup hlo
    have hj : idx - 30 * k < (((even2D8 ++ odd2D8).drop (30 * k)).take 30).length := by
      simp only [List.length_take, List.length_drop, hlen]; omega
    have hmem : u ∈ ((even2D8 ++ odd2D8).drop (30 * k)).take 30 := by
      rw [← hget]
      have helem : (((even2D8 ++ odd2D8).drop (30 * k)).take 30)[idx - 30 * k]'hj = (even2D8 ++ odd2D8)[idx]'hlt := by
        simp [List.getElem_take, List.getElem_drop]; congr 1; omega
      rw [← helem]
      exact List.getElem_mem hj
    exact List.all_eq_true.mp hs u hmem
  by_cases h0 : idx < 30
  · exact checkSlice 0 all2D8_s0 h0 (by omega)
  · by_cases h1 : idx < 60
    · exact checkSlice 1 all2D8_s1 h1 (by omega)
    · by_cases h2 : idx < 90
      · exact checkSlice 2 all2D8_s2 h2 (by omega)
      · by_cases h3 : idx < 120
        · exact checkSlice 3 all2D8_s3 h3 (by omega)
        · by_cases h4 : idx < 150
          · exact checkSlice 4 all2D8_s4 h4 (by omega)
          · by_cases h5 : idx < 180
            · exact checkSlice 5 all2D8_s5 h5 (by omega)
            · by_cases h6 : idx < 210
              · exact checkSlice 6 all2D8_s6 h6 (by omega)
              · exact checkSlice 7 all2D8_s7 (by omega) (by omega)

private lemma all2D8_in_rlD8V8 :
    ∀ u ∈ even2D8 ++ odd2D8, u ∈ rl.map toD8V8 := by
  intro u hu
  rw [← rlD8V8_eq]
  exact decide_eq_true_eq.mp (List.all_eq_true.mp all2D8_in_rlD8V8_list u hu)

/-- Every vector `y` in doubled `D_8^+` with `y ⬝ᵥ y = 8` lies in `even2D8 ++ odd2D8`. -/
private lemma d8h_norm8_mem (y : Vec8) (hy : isD8H y) (hdot : y ⬝ᵥ y = 8) :
    toV8 y ∈ even2D8 ++ odd2D8 := by
  have hsum : ∑ i : Fin 8, y i * y i = 8 := hdot
  have hle8 : ∀ i : Fin 8, y i * y i ≤ 8 := fun i =>
    hsum ▸ Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  have hbd : ∀ i : Fin 8, -2 ≤ y i ∧ y i ≤ 2 := fun i => by
    have hi := hle8 i
    constructor <;> nlinarith
  rw [List.mem_append]
  by_cases heven : y 0 % 2 = 0
  · left
    have hall_even : ∀ i : Fin 8, y i = -2 ∨ y i = 0 ∨ y i = 2 := by
      intro i; have hp := hy.1 i; have hb := hbd i; omega
    have hdiv : ∀ i : Fin 8, (y i / 2) * (y i / 2) = if y i = 0 then (0 : ℤ) else 1 := by
      intro i; rcases hall_even i with h | h | h <;> simp [h]
    have hcard : (Finset.univ.filter (fun i : Fin 8 => y i ≠ 0)).card = 2 := by
      have h4 : ∑ i : Fin 8, (y i / 2) * (y i / 2) = 2 := by
        have h4' : 4 * (∑ i : Fin 8, (y i / 2) * (y i / 2)) = ∑ i : Fin 8, y i * y i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hall_even i with h | h | h <;> simp [h]
        omega
      have hsc : (∑ i : Fin 8, if y i = 0 then (0 : ℤ) else 1) =
          (Finset.univ.filter (fun i : Fin 8 => y i ≠ 0)).card := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp_all
      have h4'' : (∑ i : Fin 8, if y i = 0 then (0 : ℤ) else 1) = 2 := by
        calc (∑ i : Fin 8, if y i = 0 then (0 : ℤ) else 1)
            = ∑ i : Fin 8, (y i / 2) * (y i / 2) := Finset.sum_congr rfl fun i _ => (hdiv i).symm
          _ = 2 := h4
      omega
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have ha_ne : y a ≠ 0 := by
        have hm : a ∈ ({a, b} : Finset (Fin 8)) := by simp
        rw [← hset] at hm; exact (Finset.mem_filter.mp hm).2
      have hb_ne : y b ≠ 0 := by
        have hm : b ∈ ({a, b} : Finset (Fin 8)) := by simp
        rw [← hset] at hm; exact (Finset.mem_filter.mp hm).2
      have hc_eq : ∀ k : Fin 8, k ≠ a → k ≠ b → y k = 0 := by
        intro k hka hkb; by_contra hkne
        have hmem : k ∈ ({a, b} : Finset (Fin 8)) := by
          rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne⟩
        simp [hka, hkb] at hmem
      have hy_eq : toV8 y = mkEven2V8 a b (y a) (y b) := by
        have hfun : y = fun k => if k = a then y a else if k = b then y b else 0 := by
          ext k
          by_cases hka : k = a
          · subst hka; simp
          · by_cases hkb : k = b
            · subst hkb; simp [hka]
            · simp [hka, hkb, hc_eq k hka hkb]
        rw [congrArg toV8 hfun]
        rfl
      have hpab : (a, b) ∈ even2Pairs := by
        unfold even2Pairs
        rw [List.mem_flatMap]
        refine ⟨a, List.mem_finRange a, List.mem_filterMap.mpr ⟨b, List.mem_finRange b, ?_⟩⟩
        simp [hlt]
      have hya : y a = 2 ∨ y a = -2 := by rcases hall_even a with h | h | h <;> simp_all
      have hyb : y b = 2 ∨ y b = -2 := by rcases hall_even b with h | h | h <;> simp_all
      unfold even2D8
      rw [List.mem_flatMap]
      refine ⟨(a, b), hpab, ?_⟩
      rw [hy_eq]
      rcases hya with h1 | h1 <;> rcases hyb with h2 | h2 <;> simp [h1, h2]
    · have hb_ne : y b ≠ 0 := by
        have hm : b ∈ ({a, b} : Finset (Fin 8)) := by simp
        rw [← hset] at hm; exact (Finset.mem_filter.mp hm).2
      have ha_ne : y a ≠ 0 := by
        have hm : a ∈ ({a, b} : Finset (Fin 8)) := by simp
        rw [← hset] at hm; exact (Finset.mem_filter.mp hm).2
      have hc_eq : ∀ k : Fin 8, k ≠ b → k ≠ a → y k = 0 := by
        intro k hkb hka; by_contra hkne
        have hmem : k ∈ ({a, b} : Finset (Fin 8)) := by
          rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkne⟩
        simp [hka, hkb] at hmem
      have hy_eq : toV8 y = mkEven2V8 b a (y b) (y a) := by
        have hfun : y = fun k => if k = b then y b else if k = a then y a else 0 := by
          ext k
          by_cases hkb : k = b
          · subst hkb; simp
          · by_cases hka : k = a
            · subst hka; simp [hkb]
            · simp [hkb, hka, hc_eq k hkb hka]
        rw [congrArg toV8 hfun]
        rfl
      have hpba : (b, a) ∈ even2Pairs := by
        unfold even2Pairs
        rw [List.mem_flatMap]
        refine ⟨b, List.mem_finRange b, List.mem_filterMap.mpr ⟨a, List.mem_finRange a, ?_⟩⟩
        simp [hlt]
      have hyb : y b = 2 ∨ y b = -2 := by rcases hall_even b with h | h | h <;> simp_all
      have hya : y a = 2 ∨ y a = -2 := by rcases hall_even a with h | h | h <;> simp_all
      unfold even2D8
      rw [List.mem_flatMap]
      refine ⟨(b, a), hpba, ?_⟩
      rw [hy_eq]
      rcases hyb with h1 | h1 <;> rcases hya with h2 | h2 <;> simp [h1, h2]
  · right
    have hall_odd : ∀ i : Fin 8, y i % 2 ≠ 0 := fun i => by
      have hp := hy.1 i; omega
    have hall_one : ∀ i : Fin 8, y i = 1 ∨ y i = -1 := by
      intro i
      have ho := hall_odd i
      have hb := hbd i
      omega
    have hsq1 : ∀ i : Fin 8, y i * y i = 1 := fun i => by
      rcases hall_one i with h | h <;> simp [h]
    -- Already done by hsum, each y i is ±1! Build Bool tuple directly:
    let b0 := decide (y 0 = 1)
    let b1 := decide (y 1 = 1)
    let b2 := decide (y 2 = 1)
    let b3 := decide (y 3 = 1)
    let b4 := decide (y 4 = 1)
    let b5 := decide (y 5 = 1)
    let b6 := decide (y 6 = 1)
    let b7 := decide (y 7 = 1)
    have hs_mem : (b0, b1, b2, b3, b4, b5, b6, b7) ∈ signBools8 := by
      unfold signBools8
      simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      refine ⟨b0, by cases b0 <;> simp, b1, by cases b1 <;> simp, b2, by cases b2 <;> simp,
        b3, by cases b3 <;> simp, b4, by cases b4 <;> simp, b5, by cases b5 <;> simp,
        b6, by cases b6 <;> simp, b7, by cases b7 <;> simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hmk : mkOdd2V8 (b0, b1, b2, b3, b4, b5, b6, b7) = toV8 y := by
      simp only [mkOdd2V8, toV8, V8.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hall_one 0 with h | h <;> simp [b0, h]
      · rcases hall_one 1 with h | h <;> simp [b1, h]
      · rcases hall_one 2 with h | h <;> simp [b2, h]
      · rcases hall_one 3 with h | h <;> simp [b3, h]
      · rcases hall_one 4 with h | h <;> simp [b4, h]
      · rcases hall_one 5 with h | h <;> simp [b5, h]
      · rcases hall_one 6 with h | h <;> simp [b6, h]
      · rcases hall_one 7 with h | h <;> simp [b7, h]
    unfold odd2D8
    rw [List.mem_filter, List.mem_map]
    refine ⟨⟨_, hs_mem, hmk⟩, ?_⟩
    have hs := hy.2
    rw [Fin.sum_univ_eight] at hs
    simp [toV8, hs]

theorem rl_iff_pair_two (a : Vec8) : a ∈ rl ↔ pair a a = 2 := by
  constructor
  · exact rl_pair_two a
  · intro hp
    have hy := isD8H_toD8Half a
    have hdot : toD8Half a ⬝ᵥ toD8Half a = 8 := by rw [dot_toD8Half, hp]; norm_num
    have hmem := all2D8_in_rlD8V8 _ (d8h_norm8_mem (toD8Half a) hy hdot)
    rw [List.mem_map] at hmem
    obtain ⟨r, hr, hreq⟩ := hmem
    have ha_eq : r = a := by
      have hof := congrArg ofV8 hreq
      simp only [toD8V8, ofV8_toV8] at hof
      have hfr := congrArg fromD8Half hof
      simpa only [fromD8Half_toD8Half] using hfr
    rwa [← ha_eq]

private lemma rl_nodup_p1 : rl.Nodup := by
  have h : rlV8_p1.Nodup := by decide +kernel
  exact List.Nodup.of_map toV8 h

lemma rl_length_p1 : rl.length = 240 := by decide +kernel

/-- Shell `q = 0` (`pair a a = 2`): `{a : Vec8 // pair a a = 2} ≃ rl.toFinset` (`card = 240`). -/
def shellTwoEquiv : {a : Vec8 // pair a a = 2} ≃ rl.toFinset where
  toFun x := ⟨x.1, List.mem_toFinset.mpr ((rl_iff_pair_two x.1).mpr x.2)⟩
  invFun x := ⟨x.1, (rl_iff_pair_two x.1).mp (List.mem_toFinset.mp x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : Fintype {a : Vec8 // pair a a = 2} :=
  Fintype.ofEquiv _ shellTwoEquiv.symm

lemma shell_two_card : Fintype.card {a : Vec8 // pair a a = 2} = 240 := by
  rw [Fintype.card_congr shellTwoEquiv, Fintype.card_coe, List.toFinset_card_of_nodup rl_nodup_p1, rl_length_p1]

/-! ### Shell `q = -2` (`pair a a = 4`): exact count `2160 = 16 + 1120 + 1024` -/

private abbrev S4_1 : Type := Fin 8 × Bool
private abbrev S4_2 : Type := Σ s : {s : Finset (Fin 8) // s.card = 4}, (s.1 → Bool)
private abbrev S4_3 : Type := Fin 8 × (Fin 7 → Bool)

private lemma s4_1_card : Fintype.card S4_1 = 16 := by simp
private lemma s4_3_card : Fintype.card S4_3 = 1024 := by simp
private lemma s4_2_card : Fintype.card S4_2 = 1120 := by
  have hsub : Fintype.card {s : Finset (Fin 8) // s.card = 4} = 70 := by
    have heq : {s : Finset (Fin 8) // s.card = 4} ≃
        {s : Finset (Fin 8) // s ∈ (Finset.univ.powersetCard 4 : Finset (Finset (Fin 8)))} :=
      Equiv.subtypeEquivRight fun s => by simp [Finset.mem_powersetCard]
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  rw [Fintype.card_sigma]
  have hfiber : ∀ s : {s : Finset (Fin 8) // s.card = 4}, Fintype.card (s.1 → Bool) = 16 := by
    intro s
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, s.2]
    norm_num
  simp_rw [hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ, hsub]

private def decodeS4_1 (p : S4_1) : Vec8 :=
  fun k => if k = p.1 then (if p.2 then 4 else -4) else 0

private def decodeS4_2 (p : S4_2) : Vec8 :=
  fun k => if hk : k ∈ p.1.1 then (if p.2 ⟨k, hk⟩ then 2 else -2) else 0

private def decodeS4_3 (p : S4_3) : Vec8 :=
  let rest : Fin 7 → ℤ := fun j => if p.2 j then 1 else -1
  let s7 : ℤ := ∑ j : Fin 7, rest j
  let val0 : ℤ := if (s7 + 3) % 4 = 0 then 3 else -3
  Fin.insertNth p.1 val0 rest

private lemma decodeS4_1_spec (p : S4_1) :
    isD8H (decodeS4_1 p) ∧ decodeS4_1 p ⬝ᵥ decodeS4_1 p = 16 := by
  rcases p with ⟨i, b⟩
  refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
  · dsimp [decodeS4_1]
    split_ifs <;> omega
  · simp [decodeS4_1]; split_ifs <;> omega
  · simp only [dotProduct, decodeS4_1]
    have hsq : ∀ k : Fin 8, (if k = i then (if b then (4 : ℤ) else -4) else 0) *
        (if k = i then (if b then 4 else -4) else 0) = if k = i then 16 else 0 := by
      intro k; by_cases hk : k = i
      · subst hk; cases b <;> norm_num
      · simp [hk]
    simp_rw [hsq]
    simp

private lemma decodeS4_2_spec (p : S4_2) :
    isD8H (decodeS4_2 p) ∧ decodeS4_2 p ⬝ᵥ decodeS4_2 p = 16 := by
  rcases p with ⟨⟨s, hs⟩, f⟩
  have heven : ∀ k : Fin 8, decodeS4_2 ⟨⟨s, hs⟩, f⟩ k % 2 = 0 := by
    intro k; dsimp [decodeS4_2]; split_ifs <;> simp
  have hsum : (∑ k : Fin 8, decodeS4_2 ⟨⟨s, hs⟩, f⟩ k) % 4 = 0 := by
    have hsplit : ∑ k : Fin 8, decodeS4_2 ⟨⟨s, hs⟩, f⟩ k =
        ∑ x : {k : Fin 8 // k ∈ s}, if f x then (2 : ℤ) else -2 := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin 8 => k ∈ s)]
      have h0 : (∑ x : {k : Fin 8 // ¬(k ∈ s)}, decodeS4_2 ⟨⟨s, hs⟩, f⟩ x.1) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [decodeS4_2, x.2]
      rw [h0, add_zero]
      refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun x _ => by
        simp [decodeS4_2, x.2]
    have hrew : ∑ x : {k : Fin 8 // k ∈ s}, (if f x then (2 : ℤ) else -2) =
        4 * (∑ x : {k : Fin 8 // k ∈ s}, if f x then (1 : ℤ) else 0) - 2 * (Fintype.card {k : Fin 8 // k ∈ s} : ℤ) := by
      have hterm : ∀ x : {k : Fin 8 // k ∈ s},
          (if f x then (2 : ℤ) else -2) = 4 * (if f x then (1 : ℤ) else 0) - 2 := by
        intro x; cases f x <;> simp
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hcard : Fintype.card {k : Fin 8 // k ∈ s} = 4 := by
      rw [Fintype.card_coe]; exact hs
    rw [hsplit, hrew, hcard]
    omega
  refine ⟨⟨fun k => by have := heven k; have := heven 0; omega, hsum⟩, ?_⟩
  simp only [dotProduct, decodeS4_2]
  have hsq : ∀ k : Fin 8,
      (if hk : k ∈ s then (if f ⟨k, hk⟩ then (2 : ℤ) else -2) else 0) *
      (if hk : k ∈ s then (if f ⟨k, hk⟩ then (2 : ℤ) else -2) else 0) =
      if k ∈ s then (4 : ℤ) else 0 := by
    intro k
    by_cases hk : k ∈ s
    · simp only [dif_pos hk, if_pos hk]
      cases f ⟨k, hk⟩ <;> norm_num
    · simp [hk]
  simp_rw [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hs]
  norm_num

private lemma fin_eq_or_succAbove {n : ℕ} (i k : Fin (n + 1)) :
    k = i ∨ ∃ j : Fin n, i.succAbove j = k := by
  by_cases h : k = i
  · exact Or.inl h
  · exact Or.inr (Fin.exists_succAbove_eq h)

private lemma decodeS4_3_spec (p : S4_3) :
    isD8H (decodeS4_3 p) ∧ decodeS4_3 p ⬝ᵥ decodeS4_3 p = 16 := by
  rcases p with ⟨i0, sg⟩
  let rest : Fin 7 → ℤ := fun j => if sg j then 1 else -1
  let s7 : ℤ := ∑ j : Fin 7, rest j
  let val0 : ℤ := if (s7 + 3) % 4 = 0 then 3 else -3
  have hs7_odd : s7 % 2 = 1 := by
    have hterm : ∀ j : Fin 7, rest j = 2 * (if sg j then (1 : ℤ) else 0) - 1 := fun j => by
      dsimp [rest]; cases sg j <;> simp
    have hsum : s7 = 2 * (∑ j : Fin 7, if sg j then (1 : ℤ) else 0) - 7 := by
      dsimp [s7]; simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]; ring
    rw [hsum]; omega
  have hsum4 : (val0 + s7) % 4 = 0 := by
    dsimp [val0]; split_ifs <;> omega
  have hall_odd : ∀ k : Fin 8, decodeS4_3 (i0, sg) k % 2 = 1 ∨ decodeS4_3 (i0, sg) k % 2 = -1 := by
    intro k
    dsimp [decodeS4_3]
    rcases fin_eq_or_succAbove i0 k with rfl | ⟨j, rfl⟩
    · rw [Fin.insertNth_apply_same]; split_ifs <;> omega
    · rw [Fin.insertNth_apply_succAbove]; split_ifs <;> omega
  refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
  · have h0 := hall_odd 0; have hk := hall_odd k; omega
  · have hs : ∑ k : Fin 8, decodeS4_3 (i0, sg) k = val0 + s7 := by
      dsimp [decodeS4_3, s7]
      rw [Fin.sum_univ_succAbove _ i0, Fin.insertNth_apply_same]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change (@Fin.insertNth 7 (fun _ => ℤ) i0 val0 rest) (i0.succAbove j) = rest j
      rw [Fin.insertNth_apply_succAbove]
    rw [hs]; exact hsum4
  · unfold dotProduct
    let sqVec : Vec8 := @Fin.insertNth 7 (fun _ => ℤ) i0 9 (fun _ => 1)
    have hsq : ∀ k : Fin 8, decodeS4_3 (i0, sg) k * decodeS4_3 (i0, sg) k = sqVec k := by
      intro k
      dsimp [decodeS4_3, sqVec]
      rcases fin_eq_or_succAbove i0 k with rfl | ⟨j, rfl⟩
      · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        split_ifs <;> norm_num
      · rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        split_ifs <;> norm_num
    simp_rw [hsq]
    change ∑ k : Fin 8, sqVec k = 16
    dsimp [sqVec]
    rw [Fin.sum_univ_succAbove _ i0, Fin.insertNth_apply_same]
    have hs1 : ∑ j : Fin 7, (@Fin.insertNth 7 (fun _ => ℤ) i0 9 (fun _ => 1)) (i0.succAbove j) = 7 := by
      have h1 : ∀ j : Fin 7, (@Fin.insertNth 7 (fun _ => ℤ) i0 9 (fun _ => 1)) (i0.succAbove j) = 1 :=
        fun j => by simp [Fin.insertNth_apply_succAbove]
      simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    rw [hs1]; norm_num

private def decodeD8Four : S4_1 ⊕ S4_2 ⊕ S4_3 → {y : Vec8 // isD8H y ∧ y ⬝ᵥ y = 16}
  | Sum.inl p => ⟨decodeS4_1 p, decodeS4_1_spec p⟩
  | Sum.inr (Sum.inl p) => ⟨decodeS4_2 p, decodeS4_2_spec p⟩
  | Sum.inr (Sum.inr p) => ⟨decodeS4_3 p, decodeS4_3_spec p⟩

private lemma d8h_norm16_cases (y : Vec8) (hy : isD8H y) (hdot : y ⬝ᵥ y = 16) :
    (y 0 % 2 = 0 ∧ (∃ i : Fin 8, (y i = 4 ∨ y i = -4) ∧ ∀ k ≠ i, y k = 0)) ∨
    (y 0 % 2 = 0 ∧ (∀ i : Fin 8, y i = -2 ∨ y i = 0 ∨ y i = 2) ∧
      (Finset.univ.filter (fun i : Fin 8 => y i ≠ 0)).card = 4) ∨
    (y 0 % 2 ≠ 0 ∧ ∃! i0 : Fin 8, y i0 = 3 ∨ y i0 = -3) := by
  have hsum : ∑ i : Fin 8, y i * y i = 16 := hdot
  have hle16 : ∀ i : Fin 8, y i * y i ≤ 16 := fun i =>
    hsum ▸ Finset.single_le_sum (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  have hbd : ∀ i : Fin 8, -4 ≤ y i ∧ y i ≤ 4 := fun i => by
    have hi := hle16 i; constructor <;> nlinarith
  by_cases hev : y 0 % 2 = 0
  · have hall_ev : ∀ i : Fin 8, y i = -4 ∨ y i = -2 ∨ y i = 0 ∨ y i = 2 ∨ y i = 4 := fun i => by
      have hp := hy.1 i; have hb := hbd i; omega
    by_cases hex4 : ∃ i : Fin 8, y i = 4 ∨ y i = -4
    · left; refine ⟨hev, ?_⟩
      obtain ⟨i, hi⟩ := hex4
      refine ⟨i, hi, fun k hki => ?_⟩
      have hpair : y i * y i + y k * y k ≤ 16 := by
        have hs := Finset.add_le_sum (s := Finset.univ) (f := fun j : Fin 8 => y j * y j)
          (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i) (Finset.mem_univ k) (Ne.symm hki)
        omega
      have hi16 : y i * y i = 16 := by rcases hi with h | h <;> simp [h]
      nlinarith [mul_self_nonneg (y k)]
    · right; left
      have hex4' : ∀ i : Fin 8, y i ≠ 4 ∧ y i ≠ -4 := fun i =>
        ⟨fun h => hex4 ⟨i, Or.inl h⟩, fun h => hex4 ⟨i, Or.inr h⟩⟩
      have hall2 : ∀ i : Fin 8, y i = -2 ∨ y i = 0 ∨ y i = 2 := fun i => by
        have hm := hall_ev i; have hne := hex4' i; omega
      refine ⟨hev, hall2, ?_⟩
      have h4 : ∑ i : Fin 8, (if y i = 0 then (0 : ℤ) else 4) = 16 := by
        calc ∑ i : Fin 8, (if y i = 0 then (0 : ℤ) else 4)
            = ∑ i : Fin 8, y i * y i := Finset.sum_congr rfl fun i _ => by
                rcases hall2 i with h | h | h <;> simp [h]
          _ = 16 := hsum
      have hcard : (∑ i : Fin 8, (if y i = 0 then (0 : ℤ) else 4)) =
          4 * ((Finset.univ.filter (fun i : Fin 8 => y i ≠ 0)).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by by_cases hi : y i = 0 <;> simp [hi]
      omega
  · right; right
    have hall_odd : ∀ i : Fin 8, y i % 2 ≠ 0 := fun i => by have hp := hy.1 i; omega
    have hsq_ge1 : ∀ i : Fin 8, 1 ≤ y i * y i := fun i => by
      have ho := hall_odd i
      have hne0 : y i ≠ 0 := fun h => by simp [h] at ho
      rcases lt_or_gt_of_ne hne0 with h | h <;> nlinarith
    have hle10 : ∀ i : Fin 8, y i * y i ≤ 9 := fun i => by
      have h7 : 7 ≤ ∑ j ∈ Finset.univ.erase i, y j * y j := by
        calc (7 : ℤ) = ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          _ ≤ ∑ j ∈ Finset.univ.erase i, y j * y j := Finset.sum_le_sum fun j _ => hsq_ge1 j
      have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin 8 => y j * y j) (Finset.mem_univ i)
      omega
    have hall13 : ∀ i : Fin 8, y i * y i = 1 ∨ y i * y i = 9 := fun i => by
      have ho := hall_odd i; have hbd1 := hle10 i
      have hb3 : -3 ≤ y i ∧ y i ≤ 3 := ⟨by nlinarith, by nlinarith⟩
      rcases (show y i = -3 ∨ y i = -1 ∨ y i = 1 ∨ y i = 3 by omega) with h | h | h | h <;>
        simp [h]
    have hsq_if : ∀ i : Fin 8, y i * y i = 1 + if y i * y i = 9 then 8 else 0 := fun i => by
      rcases hall13 i with h | h <;> simp [h]
    have hcard9 : (Finset.univ.filter (fun i : Fin 8 => y i * y i = 9)).card = 1 := by
      have hsum9 : ∑ i : Fin 8, (1 + if y i * y i = 9 then (8 : ℤ) else 0) = 16 := by
        rw [← hsum]; exact Finset.sum_congr rfl fun i _ => (hsq_if i).symm
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum9
      have hcf : ∑ i : Fin 8, (if y i * y i = 9 then (8 : ℤ) else 0) =
          8 * ((Finset.univ.filter (fun i : Fin 8 => y i * y i = 9)).card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by by_cases hi : y i = 0 <;> simp [hi]
      omega
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard9
    refine ⟨hev, i0, ?_, fun k hk => ?_⟩
    · have hm0 : i0 ∈ ({i0} : Finset (Fin 8)) := by simp
      rw [← hi0, Finset.mem_filter] at hm0
      have hm : y i0 * y i0 = 9 := hm0.2
      have ho := hall_odd i0
      have hbd1 := hle10 i0
      have hb3 : -3 ≤ y i0 ∧ y i0 ≤ 3 := ⟨by nlinarith, by nlinarith⟩
      rcases (show y i0 = -3 ∨ y i0 = -1 ∨ y i0 = 1 ∨ y i0 = 3 by omega) with h | h | h | h
      · exact Or.inr h
      · simp [h] at hm
      · simp [h] at hm
      · exact Or.inl h
    · have hkm : k ∈ ({i0} : Finset (Fin 8)) := by
        rw [← hi0, Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        rcases hk with h | h <;> simp [h]
      exact Finset.mem_singleton.mp hkm

private lemma decodeD8Four_bijective : Function.Bijective decodeD8Four := by
  constructor
  · intro x1 x2 h
    have hfun : (decodeD8Four x1).1 = (decodeD8Four x2).1 := congrArg Subtype.val h
    rcases x1 with p1 | p1 | p1 <;> rcases x2 with p2 | p2 | p2
    · exact congrArg Sum.inl (by
        rcases p1 with ⟨i1, b1⟩; rcases p2 with ⟨i2, b2⟩
        have hi1 := congrFun hfun i1
        dsimp [decodeD8Four, decodeS4_1] at hi1
        simp only [↓reduceIte] at hi1
        by_cases hij : i1 = i2
        · subst hij; simp only [↓reduceIte] at hi1
          refine Prod.ext rfl ?_
          cases b1 <;> cases b2 <;> simp at hi1 ⊢
        · simp [hij] at hi1; cases b1 <;> simp at hi1)
    · exfalso
      rcases p1 with ⟨i1, b1⟩; rcases p2 with ⟨⟨s2, _⟩, f2⟩
      have hi1 := congrFun hfun i1
      dsimp [decodeD8Four, decodeS4_1, decodeS4_2] at hi1
      simp only [↓reduceIte] at hi1
      by_cases hmem : i1 ∈ s2
      · simp only [hmem, ↓reduceDIte] at hi1
        cases b1 <;> split_ifs at hi1 <;> omega
      · simp only [hmem, ↓reduceDIte] at hi1
        cases b1 <;> simp at hi1
    · exfalso
      rcases p1 with ⟨i1, b1⟩; rcases p2 with ⟨i2, sg2⟩
      have h1_ev : decodeS4_1 (i1, b1) 0 % 2 = 0 := by
        dsimp [decodeS4_1]; split_ifs <;> decide
      have h3_odd : decodeS4_3 (i2, sg2) 0 % 2 ≠ 0 := by
        dsimp [decodeS4_3]
        rcases fin_eq_or_succAbove i2 0 with hi | ⟨j, hj⟩
        · rw [hi, Fin.insertNth_apply_same]; split_ifs <;> omega
        · rw [← hj, Fin.insertNth_apply_succAbove]; split_ifs <;> omega
      change decodeS4_1 (i1, b1) = decodeS4_3 (i2, sg2) at hfun
      rw [hfun] at h1_ev; exact h3_odd h1_ev
    · exfalso
      rcases p1 with ⟨⟨s1, _⟩, f1⟩; rcases p2 with ⟨i2, b2⟩
      have hi2 := congrFun hfun i2
      dsimp [decodeD8Four, decodeS4_1, decodeS4_2] at hi2
      simp only [↓reduceIte] at hi2
      by_cases hmem : i2 ∈ s1
      · simp only [hmem, ↓reduceDIte] at hi2
        cases b2 <;> split_ifs at hi2 <;> omega
      · simp only [hmem, ↓reduceDIte] at hi2
        cases b2 <;> simp at hi2
    · exact congrArg (fun p => Sum.inr (Sum.inl p)) (by
        rcases p1 with ⟨⟨s1, hs1⟩, f1⟩; rcases p2 with ⟨⟨s2, hs2⟩, f2⟩
        change decodeS4_2 ⟨⟨s1, hs1⟩, f1⟩ = decodeS4_2 ⟨⟨s2, hs2⟩, f2⟩ at hfun
        have hs_eq : s1 = s2 := by
          ext k
          have hk := congrFun hfun k
          dsimp [decodeS4_2] at hk
          by_cases h1 : k ∈ s1 <;> by_cases h2 : k ∈ s2
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceDIte] at hk; split_ifs at hk <;> omega
          · simp only [h1, h2, ↓reduceDIte] at hk; split_ifs at hk <;> omega
          · simp [h1, h2]
        subst hs_eq
        refine Sigma.ext rfl (heq_of_eq (funext fun ⟨k, hk⟩ => ?_))
        have hkf := congrFun hfun k
        dsimp [decodeS4_2] at hkf
        simp only [hk, ↓reduceDIte] at hkf
        cases h1 : f1 ⟨k, hk⟩ <;> cases h2 : f2 ⟨k, hk⟩ <;> simp_all)
    · exfalso
      rcases p1 with ⟨⟨s1, hs1⟩, f1⟩; rcases p2 with ⟨i2, sg2⟩
      have h1_ev : decodeS4_2 ⟨⟨s1, hs1⟩, f1⟩ 0 % 2 = 0 := by
        dsimp [decodeS4_2]
        by_cases hmem : 0 ∈ s1
        · simp only [hmem, ↓reduceDIte]; split_ifs <;> omega
        · simp only [hmem, ↓reduceDIte]; omega
      have h3_odd : decodeS4_3 (i2, sg2) 0 % 2 ≠ 0 := by
        dsimp [decodeS4_3]
        rcases fin_eq_or_succAbove i2 0 with hi | ⟨j, hj⟩
        · rw [hi, Fin.insertNth_apply_same]; split_ifs <;> omega
        · rw [← hj, Fin.insertNth_apply_succAbove]; split_ifs <;> omega
      change decodeS4_2 ⟨⟨s1, hs1⟩, f1⟩ = decodeS4_3 (i2, sg2) at hfun
      rw [hfun] at h1_ev; exact h3_odd h1_ev
    · exfalso
      rcases p1 with ⟨i1, sg1⟩; rcases p2 with ⟨i2, b2⟩
      have h2_ev : decodeS4_1 (i2, b2) 0 % 2 = 0 := by
        dsimp [decodeS4_1]; split_ifs <;> omega
      have h3_odd : decodeS4_3 (i1, sg1) 0 % 2 ≠ 0 := by
        dsimp [decodeS4_3]
        rcases fin_eq_or_succAbove i1 0 with hi | ⟨j, hj⟩
        · rw [hi, Fin.insertNth_apply_same]; split_ifs <;> omega
        · rw [← hj, Fin.insertNth_apply_succAbove]; split_ifs <;> omega
      change decodeS4_3 (i1, sg1) = decodeS4_1 (i2, b2) at hfun
      rw [← hfun] at h2_ev; exact h3_odd h2_ev
    · exfalso
      rcases p1 with ⟨i1, sg1⟩; rcases p2 with ⟨⟨s2, hs2⟩, f2⟩
      have h2_ev : decodeS4_2 ⟨⟨s2, hs2⟩, f2⟩ 0 % 2 = 0 := by
        dsimp [decodeS4_2]
        by_cases hmem : 0 ∈ s2
        · simp only [hmem, ↓reduceDIte]; split_ifs <;> omega
        · simp only [hmem, ↓reduceDIte]; omega
      have h3_odd : decodeS4_3 (i1, sg1) 0 % 2 ≠ 0 := by
        dsimp [decodeS4_3]
        rcases fin_eq_or_succAbove i1 0 with hi | ⟨j, hj⟩
        · rw [hi, Fin.insertNth_apply_same]; split_ifs <;> omega
        · rw [← hj, Fin.insertNth_apply_succAbove]; split_ifs <;> omega
      change decodeS4_3 (i1, sg1) = decodeS4_2 ⟨⟨s2, hs2⟩, f2⟩ at hfun
      rw [← hfun] at h2_ev; exact h3_odd h2_ev
    · exact congrArg (fun p => Sum.inr (Sum.inr p)) (by
        rcases p1 with ⟨i1, sg1⟩; rcases p2 with ⟨i2, sg2⟩
        change decodeS4_3 (i1, sg1) = decodeS4_3 (i2, sg2) at hfun
        have hi_eq : i1 = i2 := by
          by_contra hne
          obtain ⟨j, hj⟩ := (fin_eq_or_succAbove i2 i1).resolve_left hne
          have hk := congrFun hfun i1
          dsimp [decodeS4_3] at hk
          rw [Fin.insertNth_apply_same, ← hj, Fin.insertNth_apply_succAbove] at hk
          split_ifs at hk <;> cases sg2 j <;> simp at hk
        subst hi_eq
        refine Prod.ext rfl (funext fun j => ?_)
        have hk := congrFun hfun (i1.succAbove j)
        dsimp [decodeS4_3] at hk
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hk
        cases h1 : sg1 j <;> cases h2 : sg2 j <;> simp_all)
  · intro ⟨y, hy, hdot⟩
    rcases d8h_norm16_cases y hy hdot with ⟨_, i, hi, hrest⟩ | ⟨_, hall2, hcard⟩ | ⟨hodd, i0, hi0, huniq⟩
    · refine ⟨Sum.inl (i, decide (y i = 4)), Subtype.ext ?_⟩
      ext k; dsimp [decodeD8Four, decodeS4_1]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]
        rcases hi with h | h <;> simp [h]
      · simp [hki, hrest k hki]
    · refine ⟨Sum.inr (Sum.inl ⟨⟨Finset.univ.filter (fun k : Fin 8 => y k ≠ 0), hcard⟩,
          fun ⟨k, _⟩ => decide (y k = 2)⟩), Subtype.ext ?_⟩
      ext k; dsimp [decodeD8Four, decodeS4_2]
      by_cases hmem : k ∈ Finset.univ.filter (fun k : Fin 8 => y k ≠ 0)
      · simp only [hmem, ↓reduceDIte]
        have hne : y k ≠ 0 := (Finset.mem_filter.mp hmem).2
        rcases hall2 k with h | h | h
        · simp [h]
        · exact False.elim (hne h)
        · simp [h]
      · simp only [hmem, ↓reduceDIte]
        have hk0 : y k = 0 := by
          by_contra hne
          exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        exact hk0.symm
    · let sg : Fin 7 → Bool := fun j => decide (y (i0.succAbove j) = 1)
      refine ⟨Sum.inr (Sum.inr (i0, sg)), Subtype.ext ?_⟩
      have hsucc : ∀ j : Fin 7, y (i0.succAbove j) = 1 ∨ y (i0.succAbove j) = -1 := fun j => by
        have hne : i0.succAbove j ≠ i0 := Fin.succAbove_ne i0 j
        have hne3 : ¬(y (i0.succAbove j) = 3 ∨ y (i0.succAbove j) = -3) :=
          fun h => hne (huniq _ h)
        have ho : y (i0.succAbove j) % 2 ≠ 0 := by have hp := hy.1 (i0.succAbove j); omega
        have hsum : ∑ i : Fin 8, y i * y i = 16 := hdot
        have hle : y (i0.succAbove j) * y (i0.succAbove j) ≤ 16 :=
          hsum ▸ Finset.single_le_sum (fun m _ => mul_self_nonneg (y m)) (Finset.mem_univ _)
        have hb : -4 ≤ y (i0.succAbove j) ∧ y (i0.succAbove j) ≤ 4 := ⟨by nlinarith, by nlinarith⟩
        omega
      ext k
      rcases fin_eq_or_succAbove i0 k with rfl | ⟨j, rfl⟩
      · dsimp [decodeD8Four, decodeS4_3]
        rw [Fin.insertNth_apply_same]
        have hs7 : (∑ j : Fin 7, if sg j then (1 : ℤ) else -1) = ∑ j : Fin 7, y (k.succAbove j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases hsucc j with h | h <;> simp [sg, h]
        have hy_sum : (∑ i : Fin 8, y i) = y k + ∑ j : Fin 7, y (k.succAbove j) :=
          Fin.sum_univ_succAbove y k
        have hmod : (y k + ∑ j : Fin 7, if sg j then (1 : ℤ) else -1) % 4 = 0 := by
          have := hy.2; omega
        rcases hi0 with h | h <;> split_ifs <;> omega
      · dsimp [decodeD8Four, decodeS4_3]
        rw [Fin.insertNth_apply_succAbove]
        rcases hsucc j with h | h <;> simp [sg, h]

private noncomputable def shellFourEquiv :
    {a : Vec8 // pair a a = 4} ≃ (S4_1 ⊕ S4_2 ⊕ S4_3) :=
  let e1 : {a : Vec8 // pair a a = 4} ≃ {y : Vec8 // isD8H y ∧ y ⬝ᵥ y = 16} :=
    { toFun := fun a => ⟨toD8Half a.1, isD8H_toD8Half a.1, by rw [dot_toD8Half, a.2]; norm_num⟩
      invFun := fun y => ⟨fromD8Half y.1, by
        have hdot := dot_toD8Half (fromD8Half y.1)
        rw [toD8Half_fromD8Half y.1 y.2.1, y.2.2] at hdot
        omega⟩
      left_inv := fun a => Subtype.ext (fromD8Half_toD8Half a.1)
      right_inv := fun y => Subtype.ext (toD8Half_fromD8Half y.1 y.2.1) }
  e1.trans (Equiv.ofBijective decodeD8Four decodeD8Four_bijective).symm

noncomputable instance : Fintype {a : Vec8 // pair a a = 4} :=
  Fintype.ofEquiv _ shellFourEquiv.symm

lemma shell_four_card : Fintype.card {a : Vec8 // pair a a = 4} = 2160 := by
  rw [Fintype.card_congr shellFourEquiv]
  simp only [Fintype.card_sum, s4_1_card, s4_2_card, s4_3_card]

/-- **Main theorem (`P1`, `CRY-1572`):**
    1. Orthogonal lattice splitting `nrmE 12 (embedE8 a + embedM x) = pair a a + x ⬝ᵥ (linkGramD 3 *ᵥ x)`
       with bijective recovery `(a, x) ↔ embedE8 a + embedM x`.
    2. First three `E_8` root shells (`q = 2, 0, -2` above a pixel, corresponding to `pair a a = 0, 2, 4`)
       have exact cardinalities `1`, `240`, and `2160`. -/
theorem a_tower_at_every_pixel :
    (∀ a : Vec8, ∀ x : Fin 4 → ℤ,
      nrmE 12 (embedE8 a + embedM x) = pair a a + x ⬝ᵥ (linkGramD 3 *ᵥ x) ∧
      recoverA (embedE8 a + embedM x) = a ∧
      recoverX (embedE8 a + embedM x) = x) ∧
    (∀ a : Vec8, a ∈ rl ↔ pair a a = 2) ∧
    Fintype.card {a : Vec8 // pair a a = 0} = 1 ∧
    Fintype.card {a : Vec8 // pair a a = 2} = 240 ∧
    Fintype.card {a : Vec8 // pair a a = 4} = 2160 :=
  ⟨fun a x => ⟨nrmE12_orth_decomp a x,
    (recover_embedE8_add_embedM a x).1, (recover_embedE8_add_embedM a x).2⟩,
   rl_iff_pair_two,
   shell_zero_card,
   shell_two_card,
   shell_four_card⟩

end Physics.SpaceTime.ATowerAtEveryPixel
