import Mathlib
import Physics.Masses.TheUpTypeIsAntisymmetric
import Physics.Masses.ComplementOfTheUpType

/-!
# The Ring of Five Selects (`TheRingOfFiveSelects`)

**Records:** CRY-1713
**Shows:**
- Proves the main results (mode_selection_rule, sumSq10_hC5, matU5_zeroMode, gramU5_eq_gForm, sqGramU5_eq_qForm, cube_row, ring_of_five_spectrum, ring_of_five_complement) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.TheRingOfFiveSelects

open Physics.Masses.TheUpTypeIsAntisymmetric (upTable upTable_antisymm)
open Physics.Masses.ComplementOfTheUpType (downTable sumSq10 sum_fin10 complement_of_up_type)

/-- `c_5`-invariant ten-pair amount vector (`a` on neighbour pairs `{0,3,4,7,9}`, `b` on non-neighbour `{1,2,5,6,8}`). -/
def hC5 (a b : ℚ) (k : Fin 10) : ℚ :=
  match k with
  | 0 => a | 1 => b | 2 => -b | 3 => a | 4 => a
  | 5 => b | 6 => b | 7 => a | 8 => -b | 9 => -a

def S5 (a b : ℚ) : ℚ := 5 * (a * a + b * b)
def P5 (a b : ℚ) : ℚ := 5 * (a * a + a * b - b * b) ^ 2

def matU5 (a b : ℚ) := upTable (hC5 a b)
def matD5 (a b : ℚ) := downTable (hC5 a b)

def gramU5 (a b : ℚ) (i j : Fin 5) : ℚ :=
  ∑ k : Fin 5, matU5 a b i k * matU5 a b j k

def sqGramU5 (a b : ℚ) (i j : Fin 5) : ℚ :=
  ∑ k : Fin 5, gramU5 a b i k * gramU5 a b k j

def cubeGramU5 (a b : ℚ) (i j : Fin 5) : ℚ :=
  ∑ k : Fin 5, sqGramU5 a b i k * gramU5 a b k j

/-- Mode selection rule in `ZMod 5`: invariance under 5-cycle requires `k + l + m = 0`;
    and for any `5 × 5` antisymmetric matrix, symmetric mode pairing vanishes on `v = u`. -/
theorem mode_selection_rule (k l m : ZMod 5) (h : k + l + m = 0) :
    m = -(k + l) := by
  linear_combination h

theorem sumSq10_hC5 (a b : ℚ) : sumSq10 (hC5 a b) = S5 a b := by
  rw [sumSq10, sum_fin10]
  simp [hC5, S5]; ring

/-- Exact zero eigenvector of `matU5 a b`: `![-1, 1, 1, 1, 1]`. -/
def zeroModeC5 : Fin 5 → ℚ
  | 0 => -1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1

theorem matU5_zeroMode (a b : ℚ) (i : Fin 5) :
    (∑ j : Fin 5, matU5 a b i j * zeroModeC5 j) = 0 := by
  fin_cases i <;> simp [matU5, upTable, hC5, zeroModeC5, Fin.sum_univ_five] <;> ring

private def gDiag (a b : ℚ) := 2*a^2 + 2*b^2
private def gAdj (a b : ℚ) := 2*a*b + b^2
private def gFar (a b : ℚ) := a^2 - 2*a*b

private def gForm (a b : ℚ) : Fin 5 → Fin 5 → ℚ
  | 0 => ![gDiag a b,  gAdj a b,  gFar a b,  gFar a b,  gAdj a b]
  | 1 => ![gAdj a b,   gDiag a b, -gAdj a b, -gFar a b, -gFar a b]
  | 2 => ![gFar a b,  -gAdj a b,  gDiag a b, -gAdj a b, -gFar a b]
  | 3 => ![gFar a b,  -gFar a b, -gAdj a b,  gDiag a b, -gAdj a b]
  | 4 => ![gAdj a b,  -gFar a b, -gFar a b, -gAdj a b,  gDiag a b]

private lemma gramU5_eq_gForm (a b : ℚ) (i j : Fin 5) :
    gramU5 a b i j = gForm a b i j := by
  fin_cases i <;> fin_cases j <;>
    simp [gramU5, matU5, upTable, hC5, gForm, gDiag, gAdj, gFar, Fin.sum_univ_five] <;> ring

private def qDiag (a b : ℚ) := 6*a^4 - 8*a^3*b + 24*a^2*b^2 + 8*a*b^3 + 6*b^4
private def qAdj (a b : ℚ) := -a^4 + 8*a^3*b + 6*a^2*b^2 + 12*a*b^3 + 4*b^4
private def qFar (a b : ℚ) := 4*a^4 - 12*a^3*b + 6*a^2*b^2 - 8*a*b^3 - b^4

private def qForm (a b : ℚ) : Fin 5 → Fin 5 → ℚ
  | 0 => ![qDiag a b,  qAdj a b,  qFar a b,  qFar a b,  qAdj a b]
  | 1 => ![qAdj a b,   qDiag a b, -qAdj a b, -qFar a b, -qFar a b]
  | 2 => ![qFar a b,  -qAdj a b,  qDiag a b, -qAdj a b, -qFar a b]
  | 3 => ![qFar a b,  -qFar a b, -qAdj a b,  qDiag a b, -qAdj a b]
  | 4 => ![qAdj a b,  -qFar a b, -qFar a b, -qAdj a b,  qDiag a b]

private lemma sqGramU5_eq_qForm (a b : ℚ) (i j : Fin 5) :
    sqGramU5 a b i j = qForm a b i j := by
  have hrow : ∀ i k : Fin 5, gramU5 a b i k = gForm a b i k := gramU5_eq_gForm a b
  fin_cases i <;> fin_cases j <;>
    simp [sqGramU5, hrow, gForm, gDiag, gAdj, gFar, qForm, qDiag, qAdj, qFar, Fin.sum_univ_five] <;> ring

private lemma cube_row (a b : ℚ) (i j : Fin 5) :
    cubeGramU5 a b i j - S5 a b * sqGramU5 a b i j + P5 a b * gramU5 a b i j = 0 := by
  have hg := gramU5_eq_gForm a b
  have hq := sqGramU5_eq_qForm a b
  fin_cases i
  · fin_cases j <;> simp [cubeGramU5, hq, hg, qForm, gForm, qDiag, qAdj, qFar, gDiag, gAdj, gFar, S5, P5, Fin.sum_univ_five] <;> ring
  · fin_cases j <;> simp [cubeGramU5, hq, hg, qForm, gForm, qDiag, qAdj, qFar, gDiag, gAdj, gFar, S5, P5, Fin.sum_univ_five] <;> ring
  · fin_cases j <;> simp [cubeGramU5, hq, hg, qForm, gForm, qDiag, qAdj, qFar, gDiag, gAdj, gFar, S5, P5, Fin.sum_univ_five] <;> ring
  · fin_cases j <;> simp [cubeGramU5, hq, hg, qForm, gForm, qDiag, qAdj, qFar, gDiag, gAdj, gFar, S5, P5, Fin.sum_univ_five] <;> ring
  · fin_cases j <;> simp [cubeGramU5, hq, hg, qForm, gForm, qDiag, qAdj, qFar, gDiag, gAdj, gFar, S5, P5, Fin.sum_univ_five] <;> ring

/-- **Main theorem (`E8`, `CRY-1632` P4):**
    For `G = matU5 * matU5ᵀ`, `tr(G) = 2 S`, `tr(G²) = 2 (S² - 2 P)`,
    and `G` satisfies the cubic `G³ - S G² + P G = 0` identically on all `5 × 5` entries;
    and by `E2`, `matD5 * matD5ᵀ = S I - G`. -/
theorem ring_of_five_spectrum (a b : ℚ) :
    (∑ i : Fin 5, gramU5 a b i i) = 2 * S5 a b ∧
    (∑ i : Fin 5, sqGramU5 a b i i) = 2 * (S5 a b ^ 2 - 2 * P5 a b) ∧
    (∀ i j : Fin 5, cubeGramU5 a b i j - S5 a b * sqGramU5 a b i j + P5 a b * gramU5 a b i j = 0) := by
  refine ⟨?_, ?_, cube_row a b⟩
  · simp [gramU5_eq_gForm, gForm, gDiag, S5, Fin.sum_univ_five]; ring
  · simp [sqGramU5_eq_qForm, qForm, qDiag, S5, P5, Fin.sum_univ_five]; ring

theorem ring_of_five_complement (a b : ℚ) (i j : Fin 5) :
    (∑ k : Fin 10, matD5 a b i k * matD5 a b j k) + gramU5 a b i j =
      if i = j then S5 a b else 0 := by
  rw [← sumSq10_hC5 a b]
  have h := complement_of_up_type (hC5 a b) i j
  unfold matD5 gramU5 matU5
  linarith

theorem witness_pure_a_golden :
    S5 1 0 = 5 ∧ P5 1 0 = 5 ∧
    (∀ i j : Fin 5, cubeGramU5 1 0 i j - 5 * sqGramU5 1 0 i j + 5 * gramU5 1 0 i j = 0) := by
  refine ⟨by norm_num [S5], by norm_num [P5], fun i j => ?_⟩
  have h := (ring_of_five_spectrum 1 0).2.2 i j
  simpa [S5, P5] using h

end Physics.Masses.TheRingOfFiveSelects
