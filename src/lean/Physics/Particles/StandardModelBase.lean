import Mathlib
import Physics.SpaceTime.Core

/-!
# Clean-lattice Standard Model Base (`E_8` Root Enumeration, `copy1..copy4`, and Fast Rational Helpers)

**Records:** none
**Shows:**
- Proves the main results (det_fin_four, e8Roots_length, e8Roots_nodup, mem_e8Roots_iff_isRoot, copyList4_eq_matter64, copyList4_length, copyList3_length, list_sum_sq_div) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.StandardModelBase

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.SpaceTime.Core

/-! ## §0 Common Fast Helpers, `4x4` Determinant Expansion, and Inner-Product Lemmas -/

/-- Exact cofactor expansion of a `4 x 4` determinant over any commutative ring (`Fin 4`). -/
theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
        - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
        + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
        - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
        - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
        - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
        + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  have hs : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  have h0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by ext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by ext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by ext i; fin_cases i <;> rfl
  have h3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by ext i; fin_cases i <;> rfl
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs, h0, h1, h2, h3,
    hv0, hv1, hv2, hv3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Canonical concrete list of all `240` roots of `E_8` (`rootList (k := 8) P8`). -/
def e8Roots : List (Fin 8 → ℤ) := rootList (k := 8) P8

theorem e8Roots_length : e8Roots.length = 240 := by
  unfold e8Roots
  decide +kernel

theorem e8Roots_nodup : e8Roots.Nodup := by
  unfold e8Roots
  exact cert8.nodup_rootList

theorem mem_e8Roots_iff_isRoot (v : Fin 8 → ℤ) : v ∈ e8Roots ↔ IsRoot E8 v := by
  unfold e8Roots
  exact cert8.mem_rootList.symm

/-- Canonical list of the `64` matter roots `copy1 ++ copy2 ++ copy3 ++ copy4` (`4 x 16`). -/
def copyList4 : List (Fin 8 → ℤ) :=
  EdgeAxes.copy1 ++ EdgeAxes.copy2 ++ EdgeAxes.copy3 ++ EdgeAxes.copy4

theorem copyList4_eq_matter64 : copyList4 = matter64 := rfl

theorem copyList4_length : copyList4.length = 64 := by decide +kernel

/-- Canonical `48` light-generation chiral roots `copy1 ++ copy2 ++ copy3`. -/
def copyList3 : List (Fin 8 → ℤ) :=
  EdgeAxes.copy1 ++ EdgeAxes.copy2 ++ EdgeAxes.copy3

theorem copyList3_length : copyList3.length = 48 := by decide +kernel

/-- Integer-vector-to-rational helper identity: sum of squares over a list scaled by `d`. -/
lemma list_sum_sq_div (L : List (Fin 8 → ℤ)) (f : (Fin 8 → ℤ) → ℚ) (fZ : (Fin 8 → ℤ) → ℤ)
    (d : ℚ) (hf : ∀ r : Fin 8 → ℤ, f r = (fZ r : ℚ) / d) :
    (L.map fun r => f r ^ 2).sum = (((L.map fun r => fZ r ^ 2).sum : ℤ) : ℚ) / d ^ 2 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, hf x]
    push_cast
    ring

/-- Integer-vector-to-rational helper identity: sum of products `f * g` scaled by `d1 * d2`. -/
lemma list_sum_mul_div (L : List (Fin 8 → ℤ)) (f g : (Fin 8 → ℤ) → ℚ)
    (fZ gZ : (Fin 8 → ℤ) → ℤ) (d1 d2 : ℚ)
    (hf : ∀ r : Fin 8 → ℤ, f r = (fZ r : ℚ) / d1)
    (hg : ∀ r : Fin 8 → ℤ, g r = (gZ r : ℚ) / d2) :
    (L.map fun r => f r * g r).sum =
      (((L.map fun r => fZ r * gZ r).sum : ℤ) : ℚ) / (d1 * d2) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, hf x, hg x]
    push_cast
    ring

/-- Sum of `cNormSq` / `Complex.normSq` on `Fin m → ℂ` vanishes iff the vector is zero. -/
lemma fin_cNormSq_eq_zero_iff {m : ℕ} (u : Fin m → ℂ) :
    cNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have hnonneg : ∀ j : Fin m, 0 ≤ ‖u j‖ ^ 2 := fun j => sq_nonneg _
    have hi : ‖u i‖ ^ 2 = 0 := by
      have hle : ‖u i‖ ^ 2 ≤ ∑ j : Fin m, ‖u j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
      unfold cNormSq at h
      linarith [hnonneg i]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · rintro rfl
    simp [cNormSq]

/-- Self complex inner product equals real `cNormSq` cast to `ℂ`. -/
lemma cInner_self_cast {m : ℕ} (u : Fin m → ℂ) :
    cInner u u = ((cNormSq u : ℝ) : ℂ) := by
  simp only [cInner, cNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Orthogonal decomposition of `cNormSq`: if `cInner u v = 0` then `‖u + v‖^2 = ‖u‖^2 + ‖v‖^2`. -/
lemma cNormSq_add_of_ortho {m : ℕ} (u v : Fin m → ℂ) (huv : cInner u v = 0) :
    cNormSq (u + v) = cNormSq u + cNormSq v := by
  have hvu : cInner v u = 0 := by
    have hs : star (cInner u v) = cInner v u := by
      simp only [cInner, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [huv, star_zero] at hs
    exact hs.symm
  have hc : cInner (u + v) (u + v) = cInner u u + cInner v v := by
    simp only [cInner, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
    change (cInner u u + cInner v u) + (cInner u v + cInner v v) = cInner u u + cInner v v
    rw [huv, hvu, add_zero, zero_add]
  have hre := congrArg Complex.re hc
  rw [cInner_self_cast, cInner_self_cast, cInner_self_cast] at hre
  simpa only [Complex.add_re, Complex.ofReal_re] using hre

/-- Casting `Fin n → ℤ` to `Fin n → ℝ`. -/
def intToReal {n : ℕ} (v : Fin n → ℤ) : Fin n → ℝ := fun i => (v i : ℝ)

lemma intToReal_add {n : ℕ} (u v : Fin n → ℤ) :
    intToReal (u + v) = intToReal u + intToReal v := by
  ext i; simp [intToReal]

lemma intToReal_neg {n : ℕ} (v : Fin n → ℤ) :
    intToReal (-v) = -intToReal v := by
  ext i; simp [intToReal]



end Physics.Particles.StandardModelBase
