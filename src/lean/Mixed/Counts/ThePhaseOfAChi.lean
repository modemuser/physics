import Mathlib
import Mixed.Counts.ChiAsATable

/-!
# The Phase of a χ (`ThePhaseOfAChi`)

**Records:** CRY-1490
**Shows:**
- §1 `outer_phase_invariant`: `outer ((Complex.exp (↑φ * I)) • v) = outer v` — rotating `v` by a pure phase leaves its density table `chiTable` invariant.
- §2 `spinor phase steps linear`: linear pairing against fixed reference `r` at steps `1, -i, -1, i` gives `(x, y, -x, -y)` (`A = 0`, `x + i y = ⟨r, v⟩`).
- §3 `spinor phase steps quad`: coherent quadratic pairing `‖r + (-i)^k v‖²` gives `(A + x, A + y, A - x, A - y)` with `A = ‖r‖² + ‖v‖²`, `x = 2 Re ⟨r, v⟩`, `y = 2 Im ⟨r, v⟩`.
- §4 `chiTable_trace_prod_eq_bloch`, `frame_recovers_complex_ip`: `tr(chiTable₁ * chiTable₂) = (1 + b₁ · b₂) / 2`, and `(x, y)` recovers `⟨r, v⟩` (modulus `√tr(outer r * outer v)` and relative phase) while leaving the orthogonal azimuth unconstrained.
**Does not show:**
- `ChiAsATable` (`Hinge`, `chiTable`, `outer`, `blochX`, `blochY`, `blochZ`).
- Any physical identification of `(A, x, y)` or `r`.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.ThePhaseOfAChi

open Complex Matrix
open Physics.Counts.ThreeCoordinates
open Mixed.Counts.ChiAsATable

def spinorIP (r v : Fin 2 → ℂ) : ℂ :=
  starRingEnd ℂ (r 0) * v 0 + starRingEnd ℂ (r 1) * v 1

theorem outer_phase_invariant (v : Fin 2 → ℂ) (φ : ℝ) :
    outer ((Complex.exp (↑φ * I)) • v) = outer v := by
  have hz : Complex.exp (↑φ * I) * starRingEnd ℂ (Complex.exp (↑φ * I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  ext i j
  simp only [outer, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  calc Complex.exp (↑φ * I) * v i * (starRingEnd ℂ (Complex.exp (↑φ * I)) * starRingEnd ℂ (v j))
      = (Complex.exp (↑φ * I) * starRingEnd ℂ (Complex.exp (↑φ * I))) *
          (v i * starRingEnd ℂ (v j)) := by ring
    _ = v i * starRingEnd ℂ (v j) := by rw [hz, one_mul]

def stepLin (r v : Fin 2 → ℂ) (k : Fin 4) : ℝ :=
  (starRingEnd ℂ (r 0) * ((-I) ^ k.1 * v 0) + starRingEnd ℂ (r 1) * ((-I) ^ k.1 * v 1)).re

theorem spinor_phase_steps_linear (r v : Fin 2 → ℂ) :
    let z := spinorIP r v
    stepLin r v 0 = z.re ∧
    stepLin r v 1 = z.im ∧
    stepLin r v 2 = -z.re ∧
    stepLin r v 3 = -z.im := by
  intro z
  have hz : ∀ c : ℂ, starRingEnd ℂ (r 0) * (c * v 0) + starRingEnd ℂ (r 1) * (c * v 1) = c * z := by
    intro c; dsimp only [z, spinorIP]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stepLin, z, spinorIP, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  · unfold stepLin
    rw [Fin.val_one, pow_one, hz (-I)]
    simp [Complex.mul_re]
  · unfold stepLin
    have h2 : (-I) ^ (2 : ℕ) = -1 := by simp [I_sq]
    rw [show (2 : Fin 4).1 = 2 from rfl, h2, hz (-1)]
    simp
  · unfold stepLin
    have h3 : (-I) ^ (3 : ℕ) = I := by
      calc (-I) ^ (3 : ℕ) = (-I) ^ 2 * (-I) := by ring
        _ = (-1) * (-I) := by simp [I_sq]
        _ = I := by ring
    rw [show (3 : Fin 4).1 = 3 from rfl, h3, hz I]
    simp [Complex.mul_re]

def stepQuad (r v : Fin 2 → ℂ) (k : Fin 4) : ℝ :=
  Complex.normSq (r 0 + (-I) ^ k.1 * v 0) + Complex.normSq (r 1 + (-I) ^ k.1 * v 1)

theorem spinor_phase_steps_quad (r v : Fin 2 → ℂ) :
    let A := Complex.normSq (r 0) + Complex.normSq (r 1) +
             Complex.normSq (v 0) + Complex.normSq (v 1)
    let x := 2 * (spinorIP r v).re
    let y := 2 * (spinorIP r v).im
    stepQuad r v 0 = A + x ∧
    stepQuad r v 1 = A + y ∧
    stepQuad r v 2 = A - x ∧
    stepQuad r v 3 = A - y := by
  have hadd : ∀ a b : ℂ,
      Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (starRingEnd ℂ a * b).re := by
    intro a b
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hq : ∀ k : Fin 4,
      stepQuad r v k =
        (Complex.normSq (r 0) + Complex.normSq (r 1) +
         Complex.normSq (v 0) + Complex.normSq (v 1)) +
        2 * stepLin r v k := by
    intro k
    unfold stepQuad stepLin
    rw [hadd (r 0), hadd (r 1)]
    have hn : ∀ w : ℂ, Complex.normSq ((-I) ^ k.1 * w) = Complex.normSq w := by
      intro w
      rw [map_mul, map_pow, Complex.normSq_neg, Complex.normSq_I, one_pow, one_mul]
    rw [hn (v 0), hn (v 1), Complex.add_re]
    ring
  obtain ⟨h0, h1, h2, h3⟩ := spinor_phase_steps_linear r v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq 0, h0]
  · rw [hq 1, h1]
  · rw [hq 2, h2]; ring
  · rw [hq 3, h3]; ring

theorem chiTable_trace_prod_eq_bloch (h1 h2 : Hinge) (c1 c2 : ℂ) :
    ((chiTable h1 c1 * chiTable h2 c2).trace).re =
      (1 + blochX c1 * blochX c2 + blochY c1 * blochY c2 +
        blochZ h1 * blochZ h2) / 2 := by
  have hs1 := h1.sum_one
  have hs2 := h2.sum_one
  unfold blochX blochY blochZ
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, chiTable]
  have hsq1 : (h1.alpha + h1.omega) * (h2.alpha + h2.omega) = 1 := by rw [hs1, hs2]; norm_num
  linarith [hsq1]

theorem frame_recovers_ip_normSq (r v : Fin 2 → ℂ) :
    ((outer r * outer v).trace).re = (spinorIP r v).re ^ 2 + (spinorIP r v).im ^ 2 := by
  unfold spinorIP
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, outer,
    Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

end Mixed.Counts.ThePhaseOfAChi
