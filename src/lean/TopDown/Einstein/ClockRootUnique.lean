import Mathlib
import TopDown.Einstein.RapiditiesAdd

/-!
# The only clock every observer agrees on that doubles with the path is the root of the product (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-131
**Shows:**
- (a) and (b) for every real `λ` and `s`: the proof uses `λ = √(v/u)` and `s = √(uv)`):
- `clock_eq_root`: (a) and (b) give `τ(u, v) = τ(1, 1) · √(u v)` for all `u, v > 0`. The proof is two lines: the boost `λ = √(v/u)` brings `(u, v)` to `(√(uv), √(uv))`, and (b) takes the common count out.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.ClockRootUnique

open Real

/-- every observer agrees: the boost `(λ u, v/λ)` leaves the clock alone -/
def Agrees (τ : ℝ → ℝ → ℝ) : Prop := ∀ u v l : ℝ, 0 < u → 0 < v → 0 < l → τ (l * u) (v / l) = τ u v

/-- the clock doubles with the path (scales with it) -/
def Scales (τ : ℝ → ℝ → ℝ) : Prop := ∀ u v s : ℝ, 0 < u → 0 < v → 0 < s → τ (s * u) (s * v) = s * τ u v

/-- the whole result -/
theorem clock_eq_root (τ : ℝ → ℝ → ℝ) (ha : Agrees τ) (hb : Scales τ) (u v : ℝ) (hu : 0 < u)
    (hv : 0 < v) : τ u v = τ 1 1 * √(u * v) := by
  have hs : 0 < √(u * v) := Real.sqrt_pos.mpr (mul_pos hu hv)
  have hl : 0 < √(v / u) := Real.sqrt_pos.mpr (div_pos hv hu)
  have e1 : √(v / u) * u = √(u * v) := by
    rw [show u * v = u ^ 2 * (v / u) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hu.le]
    ring
  have e2 : v / √(v / u) = √(u * v) := by
    have hsq : √(v / u) * √(v / u) = v / u := Real.mul_self_sqrt (div_pos hv hu).le
    have h3 : √(u * v) * √(v / u) = v := by
      rw [← e1]
      calc √(v / u) * u * √(v / u) = (√(v / u) * √(v / u)) * u := by ring
        _ = v := by rw [hsq]; field_simp
    rw [div_eq_iff hl.ne']
    exact h3.symm
  have h1 := ha u v (√(v / u)) hu hv hl
  rw [e1, e2] at h1
  have h2 := hb 1 1 (√(u * v)) one_pos one_pos hs
  rw [mul_one] at h2
  rw [← h1, h2]
  ring

/-- conversely the root family meets both requirements -/
theorem root_clock_ok (c : ℝ) :
    Agrees (fun u v => c * √(u * v)) ∧ Scales (fun u v => c * √(u * v)) := by
  constructor
  · intro u v l hu hv hl
    show c * √(l * u * (v / l)) = c * √(u * v)
    rw [show l * u * (v / l) = u * v by field_simp]
  · intro u v s hu hv hs
    show c * √(s * u * (s * v)) = s * (c * √(u * v))
    rw [show s * u * (s * v) = s ^ 2 * (u * v) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hs.le]
    ring

/-- two clocks meeting both requirements and the same unit are the same clock -/
theorem clock_unique (τ σ : ℝ → ℝ → ℝ) (ha : Agrees τ) (hb : Scales τ) (ha' : Agrees σ)
    (hb' : Scales σ) (h11 : τ 1 1 = σ 1 1) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : τ u v = σ u v := by
  rw [clock_eq_root τ ha hb u v hu hv, clock_eq_root σ ha' hb' u v hu hv, h11]

/-- the sum meets doubling, not agreement of observers -/
theorem sum_clock : Scales (fun u v => u + v) ∧ ¬ Agrees (fun u v => u + v) := by
  constructor
  · intro u v s _ _ _; show s * u + s * v = s * (u + v); ring
  · intro h
    have := h 1 1 2 one_pos one_pos two_pos
    norm_num at this

/-- the product meets agreement, not doubling -/
theorem product_clock : Agrees (fun u v => u * v) ∧ ¬ Scales (fun u v => u * v) := by
  constructor
  · intro u v l _ _ hl; show l * u * (v / l) = u * v; field_simp
  · intro h
    have := h 1 1 2 one_pos one_pos two_pos
    norm_num at this

/-- a boosted pair (`RapiditiesAdd.lc`) has the same clock -/
theorem boost_clock (τ : ℝ → ℝ → ℝ) (ha : Agrees τ) {k : ℝ} (hk : 0 < k) (a b : ℝ) (ha0 : 0 < a)
    (hb0 : 0 < b) :
    τ (RapiditiesAdd.lc k (a, b)).1 (RapiditiesAdd.lc k (a, b)).2 = τ a b := by
  unfold RapiditiesAdd.lc
  exact ha a b k ha0 hb0 hk

/-- a straight path `x = v t`: counts `(1 - v) t`, `(1 + v) t`; the clock is `c t √(1 - v²)` -/
theorem straight_path (τ : ℝ → ℝ → ℝ) (ha : Agrees τ) (hb : Scales τ) {v : ℝ} (hv : |v| < 1)
    {t : ℝ} (ht : 0 < t) : τ ((1 - v) * t) ((1 + v) * t) = τ 1 1 * (t * √(1 - v ^ 2)) := by
  have h1 : 0 < 1 - v := by have := (abs_lt.mp hv).2; linarith
  have h2 : 0 < 1 + v := by have := (abs_lt.mp hv).1; linarith
  rw [clock_eq_root τ ha hb _ _ (mul_pos h1 ht) (mul_pos h2 ht)]
  rw [show (1 - v) * t * ((1 + v) * t) = t ^ 2 * (1 - v ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]

end TopDown.Einstein.ClockRootUnique
