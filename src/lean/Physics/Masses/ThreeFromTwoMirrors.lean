import Mathlib
import Physics.Masses.AGenerationWithItself

/-!
# Three From Two Mirrors (`ThreeFromTwoMirrors`)

**Records:** CRY-1712
**Shows:**
- Proves the main results (three_from_two_mirrors, witness_two_mirrors) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Masses.ThreeFromTwoMirrors

open Physics.Masses.AGenerationWithItself (G gZero)

/-- The `3 × 3` projected up-type matrix `M_u(a, b)` in the kept `{(i,1), (1,i), (1,1)}` vs
    `{(-i,1), (1,-i), (1,1)}` basis (`diag(i a, i b, 0)`). -/
def matUp3 (a b : ℚ) : Fin 3 → Fin 3 → G
  | 0 => ![(0, a), gZero, gZero]
  | 1 => ![gZero, (0, b), gZero]
  | 2 => ![gZero, gZero, gZero]

/-- The `3 × 4` projected down-type (= lepton) matrix `M_d(a, b)` (`CRY-1632`: rows `I, II, X`
    against the `4` kept five-bar states `(1, -i), (-i, 1), d^c_{12}, d^c_{34}`). -/
def matDn34 (a b : ℚ) : Fin 3 → Fin 4 → G
  | 0 => ![(0, b), gZero, gZero, gZero]
  | 1 => ![gZero, (0, a), gZero, gZero]
  | 2 => ![gZero, gZero, (a, 0), (b, 0)]

def gramUp (a b : ℚ) (i j : Fin 3) : G :=
  (∑ k : Fin 3, ((matUp3 a b i k).1 * (matUp3 a b j k).1 + (matUp3 a b i k).2 * (matUp3 a b j k).2),
   ∑ k : Fin 3, ((matUp3 a b i k).2 * (matUp3 a b j k).1 - (matUp3 a b i k).1 * (matUp3 a b j k).2))

def gramDn (a b : ℚ) (i j : Fin 3) : G :=
  (∑ k : Fin 4, ((matDn34 a b i k).1 * (matDn34 a b j k).1 + (matDn34 a b i k).2 * (matDn34 a b j k).2),
   ∑ k : Fin 4, ((matDn34 a b i k).2 * (matDn34 a b j k).1 - (matDn34 a b i k).1 * (matDn34 a b j k).2))

def expUp (a b : ℚ) : Fin 3 → Fin 3 → G
  | 0 => ![(a*a, 0), (0, 0), (0, 0)]
  | 1 => ![(0, 0), (b*b, 0), (0, 0)]
  | 2 => ![(0, 0), (0, 0), (0, 0)]

def expDn (a b : ℚ) : Fin 3 → Fin 3 → G
  | 0 => ![(b*b, 0), (0, 0), (0, 0)]
  | 1 => ![(0, 0), (a*a, 0), (0, 0)]
  | 2 => ![(0, 0), (0, 0), (a*a + b*b, 0)]

/-- **Main theorem (`E7`, `CRY-1632` P5/two mirrors):**
    In the hand-chosen kept sectors, up-type `(M_u M_u†)` is `diag(a², b², 0)`
    and down/lepton `(M_d M_d†)` is `diag(b², a², a² + b²)`. -/
theorem three_from_two_mirrors (a b : ℚ) (i j : Fin 3) :
    gramUp a b i j = expUp a b i j ∧ gramDn a b i j = expDn a b i j := by
  fin_cases i <;> fin_cases j <;>
    refine ⟨?_, ?_⟩ <;> ext <;>
      simp [gramUp, gramDn, matUp3, matDn34, expUp, expDn, gZero,
            Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

theorem witness_two_mirrors :
    gramUp 2 3 0 0 = (4, 0) ∧ gramUp 2 3 1 1 = (9, 0) ∧ gramUp 2 3 2 2 = (0, 0) ∧
    gramDn 2 3 0 0 = (9, 0) ∧ gramDn 2 3 1 1 = (4, 0) ∧ gramDn 2 3 2 2 = (13, 0) := by
  refine ⟨(three_from_two_mirrors 2 3 0 0).1.trans (by norm_num [expUp]),
    (three_from_two_mirrors 2 3 1 1).1.trans (by norm_num [expUp]),
    (three_from_two_mirrors 2 3 2 2).1.trans (by norm_num [expUp]),
    (three_from_two_mirrors 2 3 0 0).2.trans (by norm_num [expDn]),
    (three_from_two_mirrors 2 3 1 1).2.trans (by norm_num [expDn]),
    (three_from_two_mirrors 2 3 2 2).2.trans (by norm_num [expDn])⟩

end Physics.Masses.ThreeFromTwoMirrors
