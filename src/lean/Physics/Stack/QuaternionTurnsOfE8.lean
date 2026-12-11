import Mathlib
import Physics.Stack.TheLatchTurnsInFour

/-!
# Quaternion Turns of E8 (`QuaternionTurnsOfE8`)

**Records:** CRY-1483
**Shows:**
- §1 `quat_algebra_and_isometry`: `qI² = -1`, `qJ² = -1`, `qK² = -1`, `qI * qJ = qK`, and each preserves `E8` (`Mᵀ * E8 * M = E8`).
- §2 `quat_roots_and_octets`: all three preserve `rl`, `χ, qI χ, qJ χ, qK χ` are mutually perpendicular for EVERY `χ ∈ rl`, and the `240` unordered octets `{±χ, ±qI χ, ±qJ χ, ±qK χ}` yield `30` distinct orbits (`octets_30`).
- §3 `quat_dayVec_gram`: `dayVec, qI dayVec, qJ dayVec, qK dayVec` are mutually perpendicular of squared length `30` each (`sum = 120`), and `daySum (qI *ᵥ χ) = -pair χ (qI *ᵥ dayVec)` etc.
**Does not show:**
- Explicit integer quaternion triple `qI, qJ, qK : Mat8` in Bourbaki simple-root coordinates (induced by left quaternion multiplication on `ℝ⁸ = ℍ ⊕ ℍ`), `rl` (`240` roots), `dayVec`.
- Uniqueness of `(qI, qJ, qK)` (no uniqueness exists: see `F7`, `362,880` triples in its class).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.QuaternionTurnsOfE8

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups
open Physics.Stack.TheLatchTurnsInFour

set_option maxHeartbeats 4000000

def qI : Mat8 := !![
  -1, 0, 0, 0, 0, 0, 0, 2;
  -1, 0, -1, 1, -1, 1, -1, 3;
  -2, 1, 0, 0, -1, 1, -1, 4;
  -3, 0, 0, 1, -2, 2, -2, 6;
  -3, 0, 0, 1, -1, 1, -2, 5;
  -2, 0, 0, 0, 0, 1, -2, 4;
  -2, 0, 0, 0, 0, 1, -1, 2;
  -1, 0, 0, 0, 0, 0, 0, 1
]

def qJ : Mat8 := !![
  1, 0, 0, 0, 0, 0, -2, 2;
  2, 0, -1, 0, 1, 0, -3, 2;
  2, 0, -1, 1, 0, 0, -4, 3;
  4, 0, -2, 1, 0, 1, -6, 4;
  3, -1, -1, 1, 0, 1, -5, 3;
  2, 0, 0, 0, 0, 1, -4, 2;
  1, 0, 0, 0, 0, 1, -3, 2;
  0, 0, 0, 0, 0, 1, -2, 1
]

def qK : Mat8 := !![
  -1, 0, 0, 0, 0, 2, -2, 0;
  -1, 1, 0, -1, 0, 3, -2, -1;
  -2, 1, 0, -1, 1, 3, -3, -1;
  -3, 2, 0, -1, 0, 5, -4, -2;
  -2, 1, -1, 0, 0, 4, -3, -2;
  -2, 0, 0, 0, 0, 3, -2, -2;
  -1, 0, 0, 0, 0, 2, -1, -2;
  -1, 0, 0, 0, 0, 1, 0, -1
]

theorem quat_algebra_and_isometry :
    qI * qI = (-1 : Mat8) ∧ qJ * qJ = (-1 : Mat8) ∧ qK * qK = (-1 : Mat8) ∧
    qI * qJ = qK ∧
    qIᵀ * E8 * qI = E8 ∧ qJᵀ * E8 * qJ = E8 ∧ qKᵀ * E8 * qK = E8 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem isom_pair (M : Mat8) (hM : Mᵀ * E8 * M = E8) (u v : Vec8) :
    pair (M *ᵥ u) (M *ᵥ v) = pair u v := by
  have hT : (M *ᵥ u) ⬝ᵥ (E8 *ᵥ (M *ᵥ v)) = u ⬝ᵥ ((Mᵀ * E8 * M) *ᵥ v) := by
    calc (M *ᵥ u) ⬝ᵥ (E8 *ᵥ (M *ᵥ v))
        = (u ᵥ* Mᵀ) ⬝ᵥ (E8 *ᵥ (M *ᵥ v)) := by
            congr 1; ext j
            simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
      _ = u ⬝ᵥ (Mᵀ *ᵥ (E8 *ᵥ (M *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ ((Mᵀ * E8 * M) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [pair]; rw [hT, hM]

private def listKey (v : Vec8) : List ℤ := List.ofFn v

private def rlKeys : List (List ℤ) := rl.map listKey

private def insInt (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insInt x ys

private def sortInts : List ℤ → List ℤ
  | [] => []
  | x :: xs => insInt x (sortInts xs)

private def octetKey (v : Vec8) : List ℤ :=
  let vI := mulVec8 qI v
  let vJ := mulVec8 qJ v
  let vK := mulVec8 qK v
  let all8 := [v, -v, vI, -vI, vJ, -vJ, vK, -vK]
  let ok : Bool :=
    all8.all (fun w => rlKeys.contains (listKey w)) &&
    pair8 v vI == 0 && pair8 v vJ == 0 && pair8 v vK == 0 &&
    pair8 vI vJ == 0 && pair8 vI vK == 0 && pair8 vJ vK == 0
  if ok then sortInts [vecKey v, vecKey (-v), vecKey vI, vecKey (-vI),
                       vecKey vJ, vecKey (-vJ), vecKey vK, vecKey (-vK)]
  else []

theorem quat_roots_and_octets :
    (rl.all fun v =>
      let vI := mulVec8 qI v
      let vJ := mulVec8 qJ v
      let vK := mulVec8 qK v
      pair8 v vI == 0 && pair8 v vJ == 0 && pair8 v vK == 0 &&
      pair8 vI vJ == 0 && pair8 vI vK == 0 && pair8 vJ vK == 0) = true ∧
    (rl.all fun v =>
      rlKeys.contains (listKey (mulVec8 qI v)) &&
      rlKeys.contains (listKey (mulVec8 qJ v)) &&
      rlKeys.contains (listKey (mulVec8 qK v))) = true ∧
    ((rl.map octetKey).filter (· ≠ [])).eraseDups.length = 30 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem quat_preserves_rl (v : Vec8) (hv : v ∈ rl) :
    qI *ᵥ v ∈ rl ∧ qJ *ᵥ v ∈ rl ∧ qK *ᵥ v ∈ rl := by
  have hmem : ∀ w : Vec8, rlKeys.contains (listKey w) = true → w ∈ rl := by
    intro w hw
    rw [List.contains_iff_mem, rlKeys, List.mem_map] at hw
    obtain ⟨u, hu, heq⟩ := hw
    have hu_eq : u = w := by
      simp [listKey] at heq
      ext i
      fin_cases i <;> simp [heq]
    subst hu_eq; exact hu
  have hall : (rl.all fun u =>
      rlKeys.contains (listKey (mulVec8 qI u)) &&
      rlKeys.contains (listKey (mulVec8 qJ u)) &&
      rlKeys.contains (listKey (mulVec8 qK u))) = true := quat_roots_and_octets.2.1
  have hthis := List.all_eq_true.mp hall v hv
  simp only [Bool.and_eq_true] at hthis
  simp only [mulVec8_eq]
  exact ⟨hmem _ hthis.1.1, hmem _ hthis.1.2, hmem _ hthis.2⟩

def quatBasisB : Fin 4 → Vec8 := ![dayVec, qI *ᵥ dayVec, qJ *ᵥ dayVec, qK *ᵥ dayVec]

theorem quat_dayVec_gram :
    (∀ i j : Fin 4, pair (quatBasisB i) (quatBasisB j) = if i = j then 30 else 0) ∧
    (∑ i : Fin 4, pair (quatBasisB i) (quatBasisB i)) = 120 := by
  refine ⟨fun i j => ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> decide

theorem quat_daySums_as_components (χ : Vec8) :
    daySum χ = pair χ (quatBasisB 0) ∧
    daySum (qI *ᵥ χ) = -pair χ (quatBasisB 1) ∧
    daySum (qJ *ᵥ χ) = -pair χ (quatBasisB 2) ∧
    daySum (qK *ᵥ χ) = -pair χ (quatBasisB 3) := by
  have hcomp : ∀ (M : Mat8), M * M = (-1 : Mat8) → Mᵀ * E8 * M = E8 →
      daySum (M *ᵥ χ) = -pair χ (M *ᵥ dayVec) := by
    intro M hsq hE
    rw [daySum_eq_pair_dayVec]
    have h1 := isom_pair M hE (M *ᵥ χ) dayVec
    rw [Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
    rw [← h1]
    simp only [pair, dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  refine ⟨daySum_eq_pair_dayVec χ,
    hcomp qI quat_algebra_and_isometry.1 quat_algebra_and_isometry.2.2.2.2.1,
    hcomp qJ quat_algebra_and_isometry.2.1 quat_algebra_and_isometry.2.2.2.2.2.1,
    hcomp qK quat_algebra_and_isometry.2.2.1 quat_algebra_and_isometry.2.2.2.2.2.2⟩

end Physics.Stack.QuaternionTurnsOfE8
