import Mathlib

/-!
# A path's two light-cone counts, and what their product depends on (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including len_eq, crossR_eq, crossL_eq, cross_perm, prod_eq, prod_eq_four.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.LightConeCounts

/-- steps left in a path (`false`) -/
def lefts (p : List Bool) : ℕ := p.count false
/-- steps right in a path (`true`) -/
def rights (p : List Bool) : ℕ := p.count true
/-- slots of right-movers crossed: two for each step left -/
def crossR (p : List Bool) : ℕ := 2 * lefts p
/-- slots of left-movers crossed: two for each step right -/
def crossL (p : List Bool) : ℕ := 2 * rights p
/-- net displacement -/
def disp (p : List Bool) : ℤ := (rights p : ℤ) - lefts p
/-- ones met in the right-moving stream of density `ρ` -/
def nR (ρ : ℚ) (p : List Bool) : ℚ := ρ * crossR p
/-- ones met in the left-moving stream of density `ρ` -/
def nL (ρ : ℚ) (p : List Bool) : ℚ := ρ * crossL p

theorem len_eq (p : List Bool) : (p.length : ℤ) = rights p + lefts p := by
  induction p with
  | nil => simp [rights, lefts]
  | cons a q ih =>
    cases a <;> simp [rights, lefts] at ih ⊢ <;> omega

theorem crossR_eq (p : List Bool) : (crossR p : ℤ) = p.length - disp p := by
  have := len_eq p
  unfold crossR disp; omega

theorem crossL_eq (p : List Bool) : (crossL p : ℤ) = p.length + disp p := by
  have := len_eq p
  unfold crossL disp; omega

/-- reordering the steps changes neither count -/
theorem cross_perm {p q : List Bool} (h : p.Perm q) : crossR p = crossR q ∧ crossL p = crossL q := by
  unfold crossR crossL lefts rights
  rw [h.count_eq false, h.count_eq true]; exact ⟨rfl, rfl⟩

variable (ρR ρL : ℚ) (p : List Bool)

/-- the product of the two counts is `ρR ρL (t² - x²)` -/
theorem prod_eq :
    nR ρR p * nL ρL p = ρR * ρL * ((p.length : ℚ) ^ 2 - (disp p : ℚ) ^ 2) := by
  have h1 : (crossR p : ℚ) = p.length - disp p := by exact_mod_cast crossR_eq p
  have h2 : (crossL p : ℚ) = p.length + disp p := by exact_mod_cast crossL_eq p
  unfold nR nL; rw [h1, h2]; ring

theorem prod_eq_four :
    nR ρR p * nL ρL p = ρR * ρL * 4 * (lefts p) * (rights p) := by
  unfold nR nL crossR crossL; push_cast; ring

/-- two paths with the same number of steps and the same displacement, in any order, give the same product -/
theorem prod_same_ends (p q : List Bool) (ht : p.length = q.length) (hx : disp p = disp q) :
    nR ρR p * nL ρL p = nR ρR q * nL ρL q := by
  rw [prod_eq, prod_eq, ht, hx]

/-- the product of one path against another is the same ratio for any two pairs of densities -/
theorem prod_ratio_free (ρR' ρL' : ℚ) (p q : List Bool) :
    (nR ρR p * nL ρL p) * (nR ρR' q * nL ρL' q) = (nR ρR q * nL ρL q) * (nR ρR' p * nL ρL' p) := by
  rw [prod_eq, prod_eq, prod_eq, prod_eq]; ring

/-- a change of frame in the streams' Doppler factor `k` keeps the product -/
theorem prod_doppler (k : ℚ) (hk : k ≠ 0) :
    nR (k * ρR) p * nL (ρL / k) p = nR ρR p * nL ρL p := by
  unfold nR nL; field_simp

theorem prod_swap : nR ρR p * nL ρL p = nR ρL p * nL ρR p := by
  rw [prod_eq, prod_eq]; ring

/-- the product over the net ticks is `1 - v²` times the densities' product, `v = x/t` -/
theorem prod_over_ticks (ht : (p.length : ℚ) ≠ 0) :
    nR ρR p * nL ρL p = ρR * ρL * (p.length : ℚ) ^ 2 * (1 - ((disp p : ℚ) / p.length) ^ 2) := by
  rw [prod_eq]; field_simp

/-- the SUM of the two counts, equal densities, is the net ticks: no slowing -/
theorem sum_equal (ρ : ℚ) : nR ρ p + nL ρ p = 2 * ρ * p.length := by
  have h1 : (crossR p : ℚ) = p.length - disp p := by exact_mod_cast crossR_eq p
  have h2 : (crossL p : ℚ) = p.length + disp p := by exact_mod_cast crossL_eq p
  unfold nR nL; rw [h1, h2]; ring

/-- On the walk `cos E = cos θ cos k`, with group speed `v = cos θ sin k / sin E`:
`1 - v² = sin² θ / sin² E` exactly (so `2√(f b) = sin θ / sin E`, since `f + b = 1`, `f - b = v`). -/
theorem root_is_sin_ratio (θ k E : ℝ) (hE : Real.cos E = Real.cos θ * Real.cos k)
    (hs : Real.sin E ≠ 0) :
    1 - (Real.cos θ * Real.sin k / Real.sin E) ^ 2 = Real.sin θ ^ 2 / Real.sin E ^ 2 := by
  have h1 := Real.sin_sq_add_cos_sq E
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 := Real.sin_sq_add_cos_sq k
  rw [hE] at h1
  field_simp
  nlinarith [h1, h2, h3]

end TopDown.Einstein.LightConeCounts
