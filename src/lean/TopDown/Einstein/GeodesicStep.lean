import Mathlib

/-!
# The step of a moving body, in rapidity and direction (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-065
**Shows:**
- Formalises top-down statements including dir_perp, d_mom, rapidity_along, direction_turns, energy_kept, light_colour.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.GeodesicStep

noncomputable section

variable {A : Type*} [Field A] [CharZero A] (d : Derivation ℚ A A)

/-- `a·b` for three components. -/
def dot3 (a b : Fin 3 → A) : A := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

variable {N L s ch e : A} {n gN gL : Fin 3 → A}

/-- A direction of length one does not change along itself: `n·dn = 0`. -/
lemma dir_perp (hn : dot3 n n = 1) : dot3 n (fun i => d (n i)) = 0 := by
  have h := congrArg d hn
  have d1 : d (1 : A) = 0 := d.map_one_eq_zero
  simp only [dot3, map_add, Derivation.leibniz, smul_eq_mul, d1] at h
  have h2 : (2 : A) ≠ 0 := two_ne_zero
  have : 2 * dot3 n (fun i => d (n i)) = 0 := by unfold dot3; linear_combination h
  exact (mul_eq_zero.mp this).resolve_left h2

variable {d}

lemma d_mom (x : A) (i : Fin 3) :
    d (L * x * n i) = L * x * d (n i) + L * n i * d x + x * n i * d L := by
  simp only [Derivation.leibniz, smul_eq_mul]; ring

/-- **The rapidity along the motion.** `d(sinh φ) = −cosh φ·(n·gN)/L`. -/
theorem rapidity_along (hL : L ≠ 0) (hn : dot3 n n = 1)
    (hdL : d L = N / L * (s / ch) * dot3 n gL)
    (hH : ∀ i, d (L * s * n i) = -ch * gN i + N * (s ^ 2 / ch) * gL i / L) :
    d s = -ch * dot3 n gN / L := by
  have hp := dir_perp d hn
  have h0 := hH 0; have h1 := hH 1; have h2 := hH 2
  rw [d_mom] at h0 h1 h2
  rw [eq_div_iff hL]
  unfold dot3 at hn hp hdL ⊢
  linear_combination n 0 * h0 + n 1 * h1 + n 2 * h2 - L * s * hp - (L * d s + s * d L) * hn
    - s * hdL

/-- **The direction turns** by the clock's slope across the motion and, when moving, by the
ruler's: `L·s·dnᵢ = −ch·(gNᵢ − nᵢ(n·gN)) + (N·s²/(ch·L))·(gLᵢ − nᵢ(n·gL))`. -/
theorem direction_turns (hL : L ≠ 0) (hn : dot3 n n = 1)
    (hdL : d L = N / L * (s / ch) * dot3 n gL)
    (hH : ∀ i, d (L * s * n i) = -ch * gN i + N * (s ^ 2 / ch) * gL i / L) (i : Fin 3) :
    L * s * d (n i) = -ch * (gN i - n i * dot3 n gN) +
      N * s ^ 2 / (ch * L) * (gL i - n i * dot3 n gL) := by
  have h1 : d s * L = -ch * dot3 n gN := by
    rw [rapidity_along hL hn hdL hH]; field_simp
  have hi := hH i
  rw [d_mom] at hi
  linear_combination hi - n i * h1 - s * n i * hdL

/-- **Clock times `cosh φ` is kept** along the path. -/
theorem energy_kept (hL : L ≠ 0) (hch : ch ≠ 0) (hcs : ch * ch - s * s = 1)
    (hn : dot3 n n = 1) (hdN : d N = N / L * (s / ch) * dot3 n gN)
    (hdL : d L = N / L * (s / ch) * dot3 n gL)
    (hH : ∀ i, d (L * s * n i) = -ch * gN i + N * (s ^ 2 / ch) * gL i / L) :
    d (N * ch) = 0 := by
  have h1 := rapidity_along hL hn hdL hH
  have hc := congrArg d hcs
  have d1 : d (1 : A) = 0 := d.map_one_eq_zero
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, d1] at hc
  have hdN' : d N * ch = N / L * s * dot3 n gN := by rw [hdN]; field_simp
  have key : ch * d (N * ch) = 0 := by
    simp only [Derivation.leibniz, smul_eq_mul]
    linear_combination ch * hdN' + (N / 2) * hc + N * s * h1
  exact (mul_eq_zero.mp key).resolve_left hch

/-! ## Light -/

/-- **Light's colour along its path**: `d e = −e·(n·gN)/L`. -/
theorem light_colour (hL : L ≠ 0) (hn : dot3 n n = 1) (hdL : d L = N / L * dot3 n gL)
    (hH : ∀ i, d (L * e * n i) = -e * gN i + N * e * gL i / L) :
    d e = -e * dot3 n gN / L := by
  have hp := dir_perp d hn
  have h0 := hH 0; have h1 := hH 1; have h2 := hH 2
  rw [d_mom] at h0 h1 h2
  rw [eq_div_iff hL]
  unfold dot3 at hn hp hdL ⊢
  linear_combination n 0 * h0 + n 1 * h1 + n 2 * h2 - L * e * hp - (L * d e + e * d L) * hn
    - e * hdL

/-- **Light turns towards where it is slower**: `L·dnᵢ = −(gNᵢ − nᵢ(n·gN)) + (N/L)(gLᵢ − nᵢ(n·gL))`;
the right side is minus `L` times the part across `n` of the slope of `N/L`. -/
theorem light_turns (hL : L ≠ 0) (he : e ≠ 0) (hn : dot3 n n = 1)
    (hdL : d L = N / L * dot3 n gL)
    (hH : ∀ i, d (L * e * n i) = -e * gN i + N * e * gL i / L) (i : Fin 3) :
    L * d (n i) = -(gN i - n i * dot3 n gN) + N / L * (gL i - n i * dot3 n gL) := by
  have h1 : d e * L = -e * dot3 n gN := by
    rw [light_colour hL hn hdL hH]; field_simp
  have hi := hH i
  rw [d_mom] at hi
  have key : e * (L * d (n i)) =
      e * (-(gN i - n i * dot3 n gN) + N / L * (gL i - n i * dot3 n gL)) := by
    linear_combination hi - n i * h1 - e * n i * hdL
  exact mul_left_cancel₀ he key

/-- **Light's energy is kept**: `d(N·e) = 0` (the redshift: colour goes as one over the clock). -/
theorem light_energy_kept (hL : L ≠ 0) (hn : dot3 n n = 1) (hdN : d N = N / L * dot3 n gN)
    (hdL : d L = N / L * dot3 n gL)
    (hH : ∀ i, d (L * e * n i) = -e * gN i + N * e * gL i / L) :
    d (N * e) = 0 := by
  have h1 := light_colour hL hn hdL hH
  simp only [Derivation.leibniz, smul_eq_mul]
  rw [hdN, h1]; ring

end

end TopDown.Einstein.GeodesicStep
