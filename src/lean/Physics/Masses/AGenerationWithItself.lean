import Mathlib
import Physics.Masses.TheUpTypeIsAntisymmetric

/-!
# A Generation With Itself (`AGenerationWithItself`)

**Records:** CRY-1711
**Shows:**
- Proves the main results (vQ_eig, uUm_eig, uUp_eig, generation_with_itself, witness_gen_with_itself) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.AGenerationWithItself

abbrev G := ℚ × ℚ

def gAdd (x y : G) : G := (x.1 + y.1, x.2 + y.2)
def gMul (x y : G) : G := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gScale (s : ℚ) (x : G) : G := (s * x.1, s * x.2)
def gNormSq (x : G) : ℚ := x.1 * x.1 + x.2 * x.2
def gZero : G := (0, 0)
def gOne : G := (1, 0)
def gI : G := (0, 1)
def gNegI : G := (0, -1)

def gSum5 (f : Fin 5 → G) : G :=
  (∑ k : Fin 5, (f k).1, ∑ k : Fin 5, (f k).2)

/-- Tits action `NQ` of `n_{4X}` on `Q_{0..4}`: `Q_3 ↦ -Q_4, Q_4 ↦ Q_3`. -/
def matNQ (i j : Fin 5) : ℚ :=
  if i = j ∧ i.1 < 3 then 1
  else if i = 4 ∧ j = 3 then -1
  else if i = 3 ∧ j = 4 then 1
  else 0

/-- Tits action `NU` of `n_{4X}` on `u^c_{0..4}`: `u^c_3 ↦ u^c_4, u^c_4 ↦ -u^c_3`. -/
def matNU (i j : Fin 5) : ℚ :=
  if i = j ∧ i.1 < 3 then 1
  else if i = 4 ∧ j = 3 then 1
  else if i = 3 ∧ j = 4 then -1
  else 0

/-- Unnormalised `{4, X}` up-type block `U_{4X}(a)` from `EPS0` (`U_{3,4} = U_{4,3} = a`). -/
def matU4X (a : ℚ) (i j : Fin 5) : ℚ :=
  if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then a else 0

def vQplusI : Fin 5 → G | 3 => gOne | 4 => gI | _ => gZero
def uUminusI : Fin 5 → G | 3 => gOne | 4 => gI | _ => gZero
def uUplusI : Fin 5 → G | 3 => gOne | 4 => gNegI | _ => gZero

theorem vQ_eig (i : Fin 5) :
    gSum5 (fun j => gScale (matNQ i j) (vQplusI j)) = gMul gI (vQplusI i) := by
  fin_cases i <;> simp [gSum5, gScale, matNQ, vQplusI, gMul, gZero, gOne, gI, Fin.sum_univ_five]

theorem uUm_eig (i : Fin 5) :
    gSum5 (fun j => gScale (matNU i j) (uUminusI j)) = gMul gNegI (uUminusI i) := by
  fin_cases i <;> simp [gSum5, gScale, matNU, uUminusI, gMul, gZero, gOne, gI, gNegI, Fin.sum_univ_five]

theorem uUp_eig (i : Fin 5) :
    gSum5 (fun j => gScale (matNU i j) (uUplusI j)) = gMul gI (uUplusI i) := by
  fin_cases i <;> simp [gSum5, gScale, matNU, uUplusI, gMul, gZero, gOne, gI, gNegI, Fin.sum_univ_five]

/-- Normalised bilinear projection `(1/2) vᵀ U_{4X}(a) u`. -/
def projBilin (a : ℚ) (v u : Fin 5 → G) : G :=
  gScale (1 / 2) (gSum5 fun i => gMul (v i) (gSum5 fun j => gScale (matU4X a i j) (u j)))

/-- **Main theorem (`E6`, `CRY-1632` P3):**
    Opposite eigen-sectors `(Q: +i, u^c: -i)` give rank-1 diagonal term `i * a` (squared norm `a²`),
    while same sectors `(Q: +i, u^c: +i)` give `0`. -/
theorem generation_with_itself (a : ℚ) :
    projBilin a vQplusI uUminusI = (0, a) ∧
    gNormSq (projBilin a vQplusI uUminusI) = a * a ∧
    projBilin a vQplusI uUplusI = (0, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [projBilin, gScale, gSum5, gMul, matU4X, vQplusI, uUminusI, gZero, gOne, gI, Fin.sum_univ_five] <;> ring
  · have hp : projBilin a vQplusI uUminusI = (0, a) := by
      ext <;> simp [projBilin, gScale, gSum5, gMul, matU4X, vQplusI, uUminusI, gZero, gOne, gI, Fin.sum_univ_five] <;> ring
    rw [hp]; simp [gNormSq]
  · ext <;> simp [projBilin, gScale, gSum5, gMul, matU4X, vQplusI, uUplusI, gZero, gOne, gI, gNegI, Fin.sum_univ_five]

theorem witness_gen_with_itself :
    projBilin 3 vQplusI uUminusI = (0, 3) ∧ gNormSq (projBilin 3 vQplusI uUminusI) = 9 := by
  have h := generation_with_itself 3
  exact ⟨h.1, by rw [h.2.1]; norm_num⟩

end Physics.Masses.AGenerationWithItself
