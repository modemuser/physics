import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.NoFamilySafeTickFrame
import Physics.Tick.CountsOfARoot

/-!
# Label-Free in All 256 Orders (`LabelFreeInAllOrders`)

**Records:** CRY-1643
**Shows:**
- Proves the main results (sFixTheta_preserves_E8, sFixTheta_sq, sFixTheta_fixes_theta, evalFix_preserves_E8, evalFix_inv, evalFix_fixes_theta, paired256_len, conj_slice_0) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.LabelFreeInAllOrders

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Tick.TickIsThreeClocks (W theta sTheta)
open Physics.Tick.NoFamilySafeTickFrame (WOfOrd entries256)
open Physics.Tick.CountsOfARoot (Mat8 Vec8)

/-- Reflection matrix `s_k` (`k : Fin 8` = Bourbaki `1..8`). -/
def reflE8 (k : Fin 8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then E8 k j else 0)

/-- Generators of the `θ`-stabilizer `⟨-s_θ, s_1, ..., s_7⟩`:
    `0 ↦ -sTheta`, `k + 1 ↦ reflE8 k` (`k = 0..6`, never node `8` = `7`). -/
def sFixTheta : Fin 8 → Mat8
  | 0 => -sTheta
  | ⟨k + 1, hk⟩ => reflE8 ⟨k, by omega⟩

private lemma sFixTheta_preserves_E8 (k : Fin 8) :
    (sFixTheta k)ᵀ * E8 * sFixTheta k = E8 := by
  fin_cases k <;> decide +kernel

private lemma sFixTheta_sq (k : Fin 8) : sFixTheta k * sFixTheta k = 1 := by
  fin_cases k <;> decide +kernel

private lemma sFixTheta_fixes_theta (k : Fin 8) : sFixTheta k *ᵥ theta = theta := by
  fin_cases k <;> decide +kernel

/-- Evaluate product of generators from `sFixTheta` (first listed applied first, on the right). -/
def evalFix (w : List (Fin 8)) : Mat8 :=
  w.foldl (fun acc k => sFixTheta k * acc) 1

lemma evalFix_preserves_E8 (w : List (Fin 8)) :
    (evalFix w)ᵀ * E8 * evalFix w = E8 := by
  have hfold : ∀ (l : List (Fin 8)) (A : Mat8),
      Aᵀ * E8 * A = E8 →
      let B := l.foldl (fun acc k => sFixTheta k * acc) A
      Bᵀ * E8 * B = E8 := by
    intro l
    induction l with
    | nil => intro A hA; exact hA
    | cons k ks ih =>
      intro A hA
      apply ih
      rw [Matrix.transpose_mul]
      calc (Aᵀ * (sFixTheta k)ᵀ) * E8 * (sFixTheta k * A)
          = Aᵀ * ((sFixTheta k)ᵀ * E8 * sFixTheta k) * A := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * E8 * A := by rw [sFixTheta_preserves_E8]
        _ = E8 := hA
  exact hfold w 1 (by simp)

lemma evalFix_inv (w : List (Fin 8)) :
    evalFix w.reverse * evalFix w = 1 ∧ evalFix w * evalFix w.reverse = 1 := by
  have hmul : ∀ (l₁ l₂ : List (Fin 8)),
      evalFix (l₁ ++ l₂) = evalFix l₂ * evalFix l₁ := by
    intro l₁ l₂
    have hfold : ∀ (l : List (Fin 8)) (A : Mat8),
        l.foldl (fun acc k => sFixTheta k * acc) A = evalFix l * A := by
      intro l
      induction l with
      | nil => intro A; simp [evalFix]
      | cons k ks ih =>
        intro A
        simp only [List.foldl_cons, evalFix] at ih ⊢
        rw [ih, ih (sFixTheta k * 1), Matrix.mul_one, Matrix.mul_assoc]
    unfold evalFix
    rw [List.foldl_append]
    exact hfold l₂ (evalFix l₁)
  have hrev : ∀ (l : List (Fin 8)), evalFix l.reverse * evalFix l = 1 := by
    intro l
    induction l with
    | nil => simp [evalFix]
    | cons k ks ih =>
      have h1 : evalFix [k] = sFixTheta k := by simp [evalFix]
      have hks : evalFix (k :: ks) = evalFix ks * sFixTheta k := by
        simpa only [List.singleton_append, h1] using hmul [k] ks
      rw [List.reverse_cons, hmul, hks, h1]
      calc (sFixTheta k * evalFix ks.reverse) * (evalFix ks * sFixTheta k)
          = sFixTheta k * (evalFix ks.reverse * evalFix ks) * sFixTheta k := by
            simp only [Matrix.mul_assoc]
        _ = sFixTheta k * sFixTheta k := by rw [ih, Matrix.mul_one]
        _ = 1 := sFixTheta_sq k
  refine ⟨hrev w, ?_⟩
  simpa only [List.reverse_reverse] using hrev w.reverse

lemma evalFix_fixes_theta (w : List (Fin 8)) : evalFix w *ᵥ theta = theta := by
  have hfold : ∀ (l : List (Fin 8)) (A : Mat8),
      A *ᵥ theta = theta →
      (l.foldl (fun acc k => sFixTheta k * acc) A) *ᵥ theta = theta := by
    intro l
    induction l with
    | nil => intro A hA; exact hA
    | cons k ks ih =>
      intro A hA
      apply ih
      rw [← Matrix.mulVec_mulVec, hA, sFixTheta_fixes_theta]
  exact hfold w 1 (by simp)

/-- All `256` conjugator words matching `NoFamilySafeTickFrame.entries256` index-by-index. -/
def conjWords256 : List (List (Fin 8)) := [
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 3, 1],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 3],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7, 6, 5, 4],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 2, 3, 1],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 2, 3],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 2],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7, 6, 5, 4, 2],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 1, 7, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 7, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 7, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 7, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 7, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 2, 7, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 1, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 2, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 3, 1, 6, 5, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 3, 6, 5, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 6, 5, 7, 6],
  [0, 4, 2, 3, 5, 4, 6, 5, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 6, 5, 7, 6],
  [0, 4, 2, 3, 5, 4, 2, 6, 5, 7, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 1, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 2, 7],
  [0, 4, 2, 3, 1, 5, 4, 3, 1, 6, 5, 7],
  [0, 4, 2, 3, 1, 5, 4, 3, 6, 5, 7],
  [0, 4, 2, 3, 1, 5, 4, 6, 5, 7],
  [0, 4, 2, 3, 5, 4, 6, 5, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 6, 5, 7],
  [0, 4, 2, 3, 5, 4, 2, 6, 5, 7],
  [0, 4, 2, 3, 1, 5, 4, 3, 1, 6, 7],
  [0, 4, 2, 3, 1, 5, 4, 3, 6, 7],
  [0, 4, 2, 3, 1, 5, 4, 6, 7],
  [0, 4, 2, 3, 5, 4, 6, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 6, 7],
  [0, 4, 2, 3, 5, 4, 2, 6, 7],
  [0, 4, 3, 1, 5, 6, 7],
  [0, 4, 3, 5, 6, 7],
  [0, 4, 5, 6, 7],
  [0, 1, 4, 5, 6, 7],
  [0, 4, 2, 3, 1, 5, 6, 7],
  [0, 4, 2, 3, 5, 6, 7],
  [0, 4, 2, 5, 6, 7],
  [0, 1, 4, 2, 5, 6, 7],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 1],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 2],
  [0, 4, 2, 3, 1, 5, 4, 3, 1, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 3, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 6, 5],
  [0, 4, 2, 3, 5, 4, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 2, 6, 5],
  [0, 4, 2, 3, 5, 4, 2, 6, 5],
  [0, 4, 2, 3, 1, 5, 4, 3, 1, 6],
  [0, 4, 2, 3, 1, 5, 4, 3, 6],
  [0, 4, 2, 3, 1, 5, 4, 6],
  [0, 4, 2, 3, 5, 4, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 6],
  [0, 4, 2, 3, 1, 5, 4, 2, 6],
  [0, 4, 2, 3, 5, 4, 2, 6],
  [0, 4, 3, 1, 5, 6],
  [0, 4, 3, 5, 6],
  [0, 4, 5, 6],
  [0, 1, 4, 5, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 4, 2, 3, 5, 6],
  [0, 4, 2, 5, 6],
  [0, 1, 4, 2, 5, 6],
  [0, 4, 2, 3, 1, 5, 4, 3, 1],
  [0, 4, 2, 3, 1, 5, 4, 3],
  [0, 4, 2, 3, 1, 5, 4],
  [0, 4, 2, 3, 5, 4],
  [0, 4, 2, 3, 1, 5, 4, 2, 3, 1],
  [0, 4, 2, 3, 1, 5, 4, 2, 3],
  [0, 4, 2, 3, 1, 5, 4, 2],
  [0, 4, 2, 3, 5, 4, 2],
  [0, 4, 3, 1, 5],
  [0, 4, 3, 5],
  [0, 4, 5],
  [0, 1, 4, 5],
  [0, 4, 2, 3, 1, 5],
  [0, 4, 2, 3, 5],
  [0, 4, 2, 5],
  [0, 1, 4, 2, 5],
  [0, 4, 3, 1],
  [0, 4, 3],
  [0, 4],
  [0, 1, 4],
  [0, 4, 2, 3, 1],
  [0, 4, 2, 3],
  [0, 4, 2],
  [0, 1, 4, 2],
  [0, 2],
  [0, 1, 2],
  [0, 1, 2, 3],
  [0, 1, 2, 3, 1],
  [0],
  [0, 1],
  [0, 1, 3],
  [0, 1, 3, 1],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 3, 1],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 3],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7, 6, 5, 4],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 2, 3, 1],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 2, 3],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5, 4, 2],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7, 6, 5, 4, 2],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 1, 7, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 7, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 7, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 7, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 7, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 2, 7, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 1, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 2, 7, 6],
  [4, 2, 3, 1, 5, 4, 3, 1, 6, 5, 7, 6],
  [4, 2, 3, 1, 5, 4, 3, 6, 5, 7, 6],
  [4, 2, 3, 1, 5, 4, 6, 5, 7, 6],
  [4, 2, 3, 5, 4, 6, 5, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 6, 5, 7, 6],
  [4, 2, 3, 5, 4, 2, 6, 5, 7, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 1, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 2, 7],
  [4, 2, 3, 1, 5, 4, 3, 1, 6, 5, 7],
  [4, 2, 3, 1, 5, 4, 3, 6, 5, 7],
  [4, 2, 3, 1, 5, 4, 6, 5, 7],
  [4, 2, 3, 5, 4, 6, 5, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 7],
  [4, 2, 3, 1, 5, 4, 2, 6, 5, 7],
  [4, 2, 3, 5, 4, 2, 6, 5, 7],
  [4, 2, 3, 1, 5, 4, 3, 1, 6, 7],
  [4, 2, 3, 1, 5, 4, 3, 6, 7],
  [4, 2, 3, 1, 5, 4, 6, 7],
  [4, 2, 3, 5, 4, 6, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 7],
  [4, 2, 3, 1, 5, 4, 2, 6, 7],
  [4, 2, 3, 5, 4, 2, 6, 7],
  [4, 3, 1, 5, 6, 7],
  [4, 3, 5, 6, 7],
  [4, 5, 6, 7],
  [1, 4, 5, 6, 7],
  [4, 2, 3, 1, 5, 6, 7],
  [4, 2, 3, 5, 6, 7],
  [4, 2, 5, 6, 7],
  [1, 4, 2, 5, 6, 7],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3, 1],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 3],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3, 1],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2, 3],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5, 4, 2],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5, 4, 2],
  [4, 2, 3, 1, 5, 4, 3, 1, 6, 5],
  [4, 2, 3, 1, 5, 4, 3, 6, 5],
  [4, 2, 3, 1, 5, 4, 6, 5],
  [4, 2, 3, 5, 4, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 3, 6, 5],
  [4, 2, 3, 1, 5, 4, 2, 6, 5],
  [4, 2, 3, 5, 4, 2, 6, 5],
  [4, 2, 3, 1, 5, 4, 3, 1, 6],
  [4, 2, 3, 1, 5, 4, 3, 6],
  [4, 2, 3, 1, 5, 4, 6],
  [4, 2, 3, 5, 4, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 1, 6],
  [4, 2, 3, 1, 5, 4, 2, 3, 6],
  [4, 2, 3, 1, 5, 4, 2, 6],
  [4, 2, 3, 5, 4, 2, 6],
  [4, 3, 1, 5, 6],
  [4, 3, 5, 6],
  [4, 5, 6],
  [1, 4, 5, 6],
  [4, 2, 3, 1, 5, 6],
  [4, 2, 3, 5, 6],
  [4, 2, 5, 6],
  [1, 4, 2, 5, 6],
  [4, 2, 3, 1, 5, 4, 3, 1],
  [4, 2, 3, 1, 5, 4, 3],
  [4, 2, 3, 1, 5, 4],
  [4, 2, 3, 5, 4],
  [4, 2, 3, 1, 5, 4, 2, 3, 1],
  [4, 2, 3, 1, 5, 4, 2, 3],
  [4, 2, 3, 1, 5, 4, 2],
  [4, 2, 3, 5, 4, 2],
  [4, 3, 1, 5],
  [4, 3, 5],
  [4, 5],
  [1, 4, 5],
  [4, 2, 3, 1, 5],
  [4, 2, 3, 5],
  [4, 2, 5],
  [1, 4, 2, 5],
  [4, 3, 1],
  [4, 3],
  [4],
  [1, 4],
  [4, 2, 3, 1],
  [4, 2, 3],
  [4, 2],
  [1, 4, 2],
  [2],
  [1, 2],
  [1, 2, 3],
  [1, 2, 3, 1],
  [],
  [1],
  [1, 3],
  [1, 3, 1]
]

private def paired256 : List ((List ℕ × (Fin 8 → ℤ)) × List (Fin 8)) :=
  entries256.zip conjWords256

private lemma paired256_len :
    entries256.length = 256 ∧ conjWords256.length = 256 ∧ paired256.length = 256 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma conj_slice_0 :
    ((paired256.drop 0).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel

private lemma conj_slice_1 :
    ((paired256.drop 32).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel

private lemma conj_slice_2 :
    ((paired256.drop 64).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel

private lemma conj_slice_3 :
    ((paired256.drop 96).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel

private lemma conj_slice_4 :
    ((paired256.drop 128).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel

private lemma conj_slice_5 :
    ((paired256.drop 160).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel

private lemma conj_slice_6 :
    ((paired256.drop 192).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel

private lemma conj_slice_7 :
    ((paired256.drop 224).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel

private lemma all_of_slices {α : Type*} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

private lemma conj_all_256 :
    paired256.all (fun p => decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  set p := fun (q : (List ℕ × (Fin 8 → ℤ)) × List (Fin 8)) =>
    decide (evalFix q.2.reverse * WOfOrd q.1.1 * evalFix q.2 = W)
  have hd0 : (paired256.drop 256).all p = true := by
    rw [List.drop_eq_nil_of_le (by rw [paired256_len.2.2])]
    rfl
  have hd224 : (paired256.drop 224).all p = true := by
    refine all_of_slices p (paired256.drop 224) 32 conj_slice_7 ?_
    rw [List.drop_drop]; exact hd0
  have hd192 : (paired256.drop 192).all p = true := by
    refine all_of_slices p (paired256.drop 192) 32 conj_slice_6 ?_
    rw [List.drop_drop]; exact hd224
  have hd160 : (paired256.drop 160).all p = true := by
    refine all_of_slices p (paired256.drop 160) 32 conj_slice_5 ?_
    rw [List.drop_drop]; exact hd192
  have hd128 : (paired256.drop 128).all p = true := by
    refine all_of_slices p (paired256.drop 128) 32 conj_slice_4 ?_
    rw [List.drop_drop]; exact hd160
  have hd96 : (paired256.drop 96).all p = true := by
    refine all_of_slices p (paired256.drop 96) 32 conj_slice_3 ?_
    rw [List.drop_drop]; exact hd128
  have hd64 : (paired256.drop 64).all p = true := by
    refine all_of_slices p (paired256.drop 64) 32 conj_slice_2 ?_
    rw [List.drop_drop]; exact hd96
  have hd32 : (paired256.drop 32).all p = true := by
    refine all_of_slices p (paired256.drop 32) 32 conj_slice_1 ?_
    rw [List.drop_drop]; exact hd64
  refine all_of_slices p paired256 32 conj_slice_0 hd32

private lemma bit_eq_of_conj (M G Ginv : Mat8)
    (hinv1 : G * Ginv = 1) (hconj : Ginv * M * G = W)
    (hGtheta : G *ᵥ theta = theta) (hGE : Gᵀ * E8 * G = E8)
    (r : Vec8) (t : ℕ) :
    pair ((M ^ t) *ᵥ r) theta = pair ((W ^ t) *ᵥ (Ginv *ᵥ r)) theta := by
  have hinv_r : G *ᵥ (Ginv *ᵥ r) = r := by
    rw [Matrix.mulVec_mulVec, hinv1, Matrix.one_mulVec]
  have hpow : M ^ t * G = G * W ^ t := by
    induction t with
    | zero => simp
    | succ k ih =>
      calc M ^ (k + 1) * G
          = M * (M ^ k * G) := by rw [pow_succ', Matrix.mul_assoc]
        _ = M * (G * W ^ k) := by rw [ih]
        _ = (G * Ginv) * (M * (G * W ^ k)) := by rw [hinv1, Matrix.one_mul]
        _ = G * (Ginv * M * G) * W ^ k := by simp only [Matrix.mul_assoc]
        _ = G * W * W ^ k := by rw [hconj]
        _ = G * W ^ (k + 1) := by rw [Matrix.mul_assoc, ← pow_succ']
  have hvec : (M ^ t) *ᵥ r = G *ᵥ ((W ^ t) *ᵥ (Ginv *ᵥ r)) := by
    conv_lhs => rw [← hinv_r]
    rw [Matrix.mulVec_mulVec, hpow, ← Matrix.mulVec_mulVec]
  rw [hvec]
  unfold pair
  calc (G *ᵥ (W ^ t *ᵥ (Ginv *ᵥ r))) ⬝ᵥ (E8 *ᵥ theta)
      = ((W ^ t *ᵥ (Ginv *ᵥ r)) ᵥ* Gᵀ) ⬝ᵥ (E8 *ᵥ theta) := by rw [Matrix.vecMul_transpose]
    _ = (W ^ t *ᵥ (Ginv *ᵥ r)) ⬝ᵥ (Gᵀ *ᵥ (E8 *ᵥ theta)) := by rw [← Matrix.dotProduct_mulVec]
    _ = (W ^ t *ᵥ (Ginv *ᵥ r)) ⬝ᵥ (Gᵀ *ᵥ (E8 *ᵥ (G *ᵥ theta))) := by rw [hGtheta]
    _ = (W ^ t *ᵥ (Ginv *ᵥ r)) ⬝ᵥ ((Gᵀ * E8 * G) *ᵥ theta) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (W ^ t *ᵥ (Ginv *ᵥ r)) ⬝ᵥ (E8 *ᵥ theta) := by rw [hGE]

/-- **Main theorem (`Q7`, `CRY-1567`, `CRY-979`):**
    For every entry `e ∈ NoFamilySafeTickFrame.entries256` (`256` acyclic orientations):
    There exists a conjugator `G = evalFix w` in the `θ`-fixing Weyl subgroup `⟨-s_θ, s_1..s_7⟩`
    such that `Gᵀ * E8 * G = E8`, `G *ᵥ theta = theta`, `G` has inverse `Ginv = evalFix w.reverse`,
    and `Ginv * WOfOrd e.1 * G = W`. Thus all `256` tick matrices are conjugate inside `W(E8)_θ`
    preserving `θ`, `E8`, and the `30`-tick bit spectrum (`pair ((WOfOrd e.1)^t *ᵥ r) theta =
    pair ((W^t) *ᵥ (Ginv *ᵥ r)) theta`). -/
theorem label_free_in_all_orders :
    ∀ e ∈ entries256,
      ∃ (w : List (Fin 8)),
        let G := evalFix w
        let Ginv := evalFix w.reverse
        Gᵀ * E8 * G = E8 ∧
        Ginv * G = 1 ∧ G * Ginv = 1 ∧
        G *ᵥ theta = theta ∧
        Ginv * WOfOrd e.1 * G = W ∧
        ∀ (r : Vec8) (t : ℕ),
          pair ((WOfOrd e.1 ^ t) *ᵥ r) theta = pair ((W ^ t) *ᵥ (Ginv *ᵥ r)) theta := by
  intro e he
  have hlen : entries256.length ≤ conjWords256.length := by
    rw [paired256_len.1, paired256_len.2.1]
  have hzip_fst : (entries256.zip conjWords256).map Prod.fst = entries256 :=
    List.map_fst_zip hlen
  rw [← hzip_fst, List.mem_map] at he
  obtain ⟨⟨e', w⟩, hmem, rfl⟩ := he
  have hconj : evalFix w.reverse * WOfOrd e'.1 * evalFix w = W :=
    decide_eq_true_eq.mp (List.all_eq_true.mp conj_all_256 (e', w) hmem)
  exact ⟨w,
    evalFix_preserves_E8 w, (evalFix_inv w).1, (evalFix_inv w).2,
    evalFix_fixes_theta w, hconj,
    bit_eq_of_conj (WOfOrd e'.1) (evalFix w) (evalFix w.reverse)
      (evalFix_inv w).2 hconj (evalFix_fixes_theta w) (evalFix_preserves_E8 w)⟩

end Physics.Tick.LabelFreeInAllOrders
