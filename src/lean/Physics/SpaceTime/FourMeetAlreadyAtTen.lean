import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.SpaceTime.NullLinks
import Physics.SpaceTime.TheHop
import Physics.SpaceTime.AllMeet
import Physics.SpaceTime.FourMeetOnFourLinks

/-!
# P5b: Four Meet Already at Ten (`FourMeetAlreadyAtTen`)

**Records:** CRY-1661
**Shows:**
- Proves the main results (cartanE10_eq, pairE10_eq, nrmE10_eq, nLink1_0_eq, nLink1_1_eq, e10Four_eq, reflE10Vec_eq_cartan, closed_triple_props) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.FourMeetAlreadyAtTen

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE nrmE eVec)
open Physics.Tick.CountsOfARoot (Vec8)
open Physics.SpaceTime.SpaceTimeNullLinks (nLink)

def E10Mat : Matrix (Fin 10) (Fin 10) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  2]

private lemma cartanE10_eq : cartanE 10 = E10Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma pairE10_eq (u v : Fin 10 → ℤ) :
    pairE 10 u v = u ⬝ᵥ (E10Mat *ᵥ v) := by
  unfold pairE; rw [cartanE10_eq]

private lemma nrmE10_eq (u : Fin 10 → ℤ) :
    nrmE 10 u = u ⬝ᵥ (E10Mat *ᵥ u) := by
  unfold nrmE pairE; rw [cartanE10_eq]

def embed10 (a : Vec8) : Fin 10 → ℤ :=
  fun i => if h : i.1 < 8 then a ⟨i.1, h⟩ else 0

def aTriple : Vec8 := ![ -2, -3, -4, -6, -5, -4, -3, -2] -- -θ
def bTriple : Vec8 := ![  0,  0,  0,  0,  0,  0,  0,  1] -- α_8
def cTriple : Vec8 := ![  2,  3,  4,  6,  5,  4,  3,  1] -- θ - α_8

private def n1Vec : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0]
private def n2Vec : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 1]

private lemma nLink1_0_eq : nLink 1 0 = n1Vec := by
  ext i; fin_cases i <;> decide

private lemma nLink1_1_eq : nLink 1 1 = n2Vec := by
  ext i; fin_cases i <;> decide

def e10Four : Fin 4 → Fin 10 → ℤ
  | 0 => embed10 aTriple
  | 1 => embed10 bTriple
  | 2 => embed10 cTriple + nLink 1 0
  | 3 => embed10 cTriple + 3 • nLink 1 1

private def e10FourVec : Fin 4 → Fin 10 → ℤ
  | 0 => embed10 aTriple
  | 1 => embed10 bTriple
  | 2 => embed10 cTriple + n1Vec
  | 3 => embed10 cTriple + 3 • n2Vec

private lemma e10Four_eq (i : Fin 4) : e10Four i = e10FourVec i := by
  fin_cases i <;> simp [e10Four, e10FourVec, nLink1_0_eq, nLink1_1_eq]

/-- Reflection matrix of an `E_8` root `v` (`pair v v = 2`). -/
def reflE8Vec (v : Vec8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - v i * (E8 *ᵥ v) j

/-- Reflection matrix of an `E_{10}` root `v` (`pairE 10 v v = 2`). -/
def reflE10Vec (v : Fin 10 → ℤ) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - v i * (E10Mat *ᵥ v) j

private lemma reflE10Vec_eq_cartan (v : Fin 10 → ℤ) :
    reflE10Vec v = Matrix.of fun i j => (if i = j then 1 else 0) - v i * (cartanE 10 *ᵥ v) j := by
  simp [reflE10Vec, cartanE10_eq]

private lemma closed_triple_props :
    aTriple + bTriple + cTriple = 0 ∧
    pair aTriple aTriple = 2 ∧ pair bTriple bTriple = 2 ∧ pair cTriple cTriple = 2 ∧
    reflE8Vec aTriple * reflE8Vec bTriple * reflE8Vec cTriple = reflE8Vec bTriple := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private lemma e10Four_gram :
    (∀ i j : Fin 4, pairE 10 (e10Four i) (e10Four j) = if i = j then 2 else -1) ∧
    nrmE 10 (∑ i : Fin 4, e10Four i) = -4 := by
  have heq : ∑ i : Fin 4, e10Four i = ∑ i : Fin 4, e10FourVec i :=
    Finset.sum_congr rfl fun i _ => e10Four_eq i
  refine ⟨fun i j => ?_, ?_⟩
  · rw [e10Four_eq, e10Four_eq, pairE10_eq]
    fin_cases i <;> fin_cases j <;> decide +kernel
  · rw [heq, nrmE10_eq]
    decide +kernel

/-- The three roots `(u_0, u_1, u_2)` in `E_{10}` sum to the nonzero null vector `nLink 1 0`. -/
def triNullProd : Matrix (Fin 10) (Fin 10) ℤ :=
  reflE10Vec (e10FourVec 0) * reflE10Vec (e10FourVec 1) * reflE10Vec (e10FourVec 2)

private lemma e10_three_sum_null :
    e10Four 0 + e10Four 1 + e10Four 2 = nLink 1 0 ∧
    nrmE 10 (nLink 1 0) = 0 ∧
    nLink 1 0 ≠ 0 := by
  rw [e10Four_eq, e10Four_eq, e10Four_eq, nLink1_0_eq, nrmE10_eq]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private def vTest10 : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 3, 3, 0]
private def dTest10 : Fin 10 → ℤ := ![12, 18, 24, 36, 30, 24, 18, 12, 6, 0]

private lemma triNull_action :
    (triNullProd *ᵥ nLink 1 0 = nLink 1 0) ∧
    (dTest10 ≠ 0 ∧ (triNullProd ^ 2) *ᵥ vTest10 = vTest10 + dTest10 ∧
      (triNullProd ^ 2) *ᵥ dTest10 = dTest10) := by
  refine ⟨by rw [nLink1_0_eq]; decide +kernel, ?_⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma lin_growth_of_unipotent {M : Matrix (Fin 10) (Fin 10) ℤ} {v d : Fin 10 → ℤ}
    (hv : M *ᵥ v = v + d) (hd : M *ᵥ d = d) (m : ℕ) :
    (M ^ m) *ᵥ v = v + (m : ℤ) • d := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul, hv, hd]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]; ring

/-- **Main theorem (`P5b`, `CRY-1619`, `run 1954`):**
    1. Four norm-`2` roots pairwise `-1` (`e10Four`, sum norm `-4`) already exist inside `E_{10}`
       when their `E_8` projections are not mutually orthogonal.
    2. A closed triple `a + b + c = 0` in `E_8` has product of reflections equal to one reflection
       (`s_a s_b s_c = s_b`).
    3. The three `E_{10}` roots `e10Four 0..2` sum to the nonzero null vector `nLink 1 0`, and
       `T = reflE10Vec (e10Four 0) * reflE10Vec (e10Four 1) * reflE10Vec (e10Four 2)` has infinite
       order (`∀ m ≥ 1, T ^ m ≠ 1` via unipotent linear growth `(T ^ 2) ^ m *ᵥ v = v + m • d` with `d ≠ 0`). -/
theorem four_meet_already_at_ten :
    (∀ i j : Fin 4, pairE 10 (e10Four i) (e10Four j) = if i = j then 2 else -1) ∧
    (nrmE 10 (∑ i : Fin 4, e10Four i) = -4) ∧
    (aTriple + bTriple + cTriple = 0 ∧
     reflE8Vec aTriple * reflE8Vec bTriple * reflE8Vec cTriple = reflE8Vec bTriple) ∧
    (e10Four 0 + e10Four 1 + e10Four 2 = nLink 1 0 ∧ nrmE 10 (nLink 1 0) = 0 ∧ nLink 1 0 ≠ 0) ∧
    (∀ m : ℕ, 0 < m → triNullProd ^ m ≠ 1) := by
  obtain ⟨hd_ne, hv, hd⟩ := triNull_action.2
  refine ⟨e10Four_gram.1, e10Four_gram.2, ⟨closed_triple_props.1, closed_triple_props.2.2.2.2⟩,
    e10_three_sum_null, fun m hm h1 => ?_⟩
  have hpow2 : (triNullProd ^ 2) ^ m = 1 := by
    rw [pow_right_comm, h1, one_pow]
  have hact := lin_growth_of_unipotent hv hd m
  rw [hpow2, Matrix.one_mulVec] at hact
  have hmd : (m : ℤ) • dTest10 = 0 := by
    ext i
    have hi := congrFun hact i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have hm0 : (m : ℤ) ≠ 0 := by omega
  apply hd_ne
  ext i
  have hi := congrFun hmd i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  exact (mul_eq_zero.mp hi).resolve_left hm0

end Physics.SpaceTime.FourMeetAlreadyAtTen
