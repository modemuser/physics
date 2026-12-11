import Mathlib
import Physics.SpaceTime.CombinedTick
import Physics.SpaceTime.WalkOnLinksLaw

/-!
# Massless band-touching points and net chirality of the tick

**Records:** CRY-765
**Shows:**
- For the model's momentum-space tick `Vs_p p = CT.Vs (cos a) (sin a) (cos b) (sin b) (cos c) (sin c)` (`p = (a, b, c) = k / 2 ∈ [0, 2π)³`, `CT.annihilator_one`, `WL.light`):
- `light_touching_iff`: on `[0, 2π)³`, the scalar band `cos ω_s = WL.F a b c 0 = cos a cos b cos c` (`WL.light`) touches `±1` (`ω_s ∈ {0, π}`) iff `p ∈ {0, π}³` (`S8_corners`, 8 points).
- `Vs_shift_corner`: at every `p ∈ {0, π}³`, `Vs_p (p + δ) = (cos a * cos b * cos c) • Vs_p δ` identically for all `δ : Fin 3 → ℝ`.
- `pp_touching_iff`: on `[0, 2π)³`, the quartet band `cos 2θ = CT.pp (cos a) (sin a) ... = cos(2a)cos(2b)cos(2c)` touches `+1` (`θ ∈ {0, π}`) iff `p ∈ S32`, the 32 points `(i_a, i_b, i_c) * (π/2)` with `i_a + i_b + i_c` even (which contains `{0, π}³` as the 8 points with all `i` even).
- `fwd_touching_iff`: on `[0, 2π)³`, the forward block `CT.A` (`cos α_- = cos a cos b cos c - sin a sin b sin c`) touches `±1` iff `p ∈ S16 = {0, π}³ ∪ {π/2, 3π/2}³` (16 points).
**Does not show:**
- Individual Berry-curvature integrals on cube surfaces around each node (`sims/run1662` computed Berry charges `±2` numerically); eigenspace decomposition into 5D vs 3D sectors at `{0, π}³` (where two spin-1/2 cones and one spin-1 cone sit together); any non-zero cancellation over `{0, π}³` alone (which is.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.WeylPointsInPairsOnTheTick

open Matrix Real
open Physics.SpaceTime.CombinedTick
open Physics.SpaceTime.WalkOnLinksLaw

noncomputable section

/-! ### 1. Brillouin zone `[0, 2π)^3` and band-touching sets -/

def inBZ (p : Fin 3 → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i < 2 * π

def pt2 (b : Fin 3 → Fin 2) : Fin 3 → ℝ := fun i => ((b i : ℕ) : ℝ) * π

def pt2_half (b : Fin 3 → Fin 2) : Fin 3 → ℝ :=
  fun i => ((2 * (b i : ℕ) + 1 : ℕ) : ℝ) * (π / 2)

def pt4 (b : Fin 3 → Fin 4) : Fin 3 → ℝ := fun i => ((b i : ℕ) : ℝ) * (π / 2)

def S8_corners : Finset (Fin 3 → ℝ) := Finset.univ.image pt2

def S8_half : Finset (Fin 3 → ℝ) := Finset.univ.image pt2_half

def S16 : Finset (Fin 3 → ℝ) := S8_corners ∪ S8_half

def S32 : Finset (Fin 3 → ℝ) :=
  (Finset.univ.filter (fun b : Fin 3 → Fin 4 =>
    ((b 0).val + (b 1).val + (b 2).val) % 2 = 0)).image pt4

lemma pt2_inj : Function.Injective pt2 := by
  intro b b' h
  ext i
  have hi := congrFun h i
  simp only [pt2, mul_eq_mul_right_iff, pi_ne_zero, or_false] at hi
  exact Nat.cast_injective hi

lemma pt2_half_inj : Function.Injective pt2_half := by
  intro b b' h
  ext i
  have hi := congrFun h i
  have hpi : π / 2 ≠ 0 := by positivity
  simp only [pt2_half, mul_eq_mul_right_iff, hpi, or_false] at hi
  have hnat : 2 * (b i : ℕ) + 1 = 2 * (b' i : ℕ) + 1 := Nat.cast_injective hi
  omega

lemma pt4_inj : Function.Injective pt4 := by
  intro b b' h
  ext i
  have hi := congrFun h i
  have hpi : π / 2 ≠ 0 := by positivity
  simp only [pt4, mul_eq_mul_right_iff, hpi, or_false] at hi
  exact Nat.cast_injective hi

lemma disjoint_S8 : Disjoint S8_corners S8_half := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [S8_corners, Finset.mem_image, Finset.mem_univ, true_and] at hp1
  simp only [S8_half, Finset.mem_image, Finset.mem_univ, true_and] at hp2
  rcases hp1 with ⟨b, rfl⟩
  rcases hp2 with ⟨b', h⟩
  have h0 : pt2 b 0 = pt2_half b' 0 := (congrFun h 0).symm
  simp only [pt2, pt2_half] at h0
  have hrat : ((b 0 : ℕ) : ℝ) * 2 = ((2 * (b' 0 : ℕ) + 1 : ℕ) : ℝ) := by
    nlinarith [Real.pi_pos]
  have hnat : (b 0 : ℕ) * 2 = 2 * (b' 0 : ℕ) + 1 := by exact_mod_cast hrat
  omega

lemma cos_pi_add_eq (x : ℝ) : cos (π + x) = -cos x := by
  rw [Real.cos_add, Real.cos_pi, Real.sin_pi]; ring

lemma sin_pi_add_eq (x : ℝ) : sin (π + x) = -sin x := by
  rw [Real.sin_add, Real.cos_pi, Real.sin_pi]; ring

lemma cos_two_pi_add_eq (x : ℝ) : cos (2 * π + x) = cos x := by
  rw [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]; ring

lemma abs_cos_eq_one_on_BZ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 2 * π) :
    |cos t| = 1 ↔ t = 0 ∨ t = π := by
  constructor
  · intro h
    rw [abs_eq (zero_le_one' ℝ)] at h
    rcases h with h | h
    · rw [Real.cos_eq_one_iff] at h
      rcases h with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hpi := Real.pi_pos
        rcases Int.lt_or_gt_of_ne hne with hk_neg | hk_pos
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          nlinarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      left; exact hk.symm
    · have h' : cos (t - π) = 1 := by
        rw [Real.cos_sub_pi]; linarith
      rw [Real.cos_eq_one_iff] at h'
      rcases h' with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hpi := Real.pi_pos
        rcases Int.lt_or_gt_of_ne hne with hk_neg | hk_pos
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          nlinarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      right; linarith
  · rintro (rfl | rfl) <;> simp

lemma abs_cos_two_eq_one_on_BZ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 2 * π) :
    |cos (2 * t)| = 1 ↔ ∃ k : Fin 4, t = ((k : ℕ) : ℝ) * (π / 2) := by
  constructor
  · intro h
    rw [abs_eq (zero_le_one' ℝ)] at h
    rcases h with h | h
    · rw [Real.cos_eq_one_iff] at h
      rcases h with ⟨k, hk⟩
      have hk01 : k = 0 ∨ k = 1 := by
        have hpi := Real.pi_pos
        have hk_ge : 0 ≤ k := by
          by_contra hlt
          push_neg at hlt
          have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith
        have hk_le : k ≤ 1 := by
          by_contra hgt
          push_neg at hgt
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          nlinarith
        omega
      rcases hk01 with rfl | rfl
      · simp only [Int.cast_zero, zero_mul] at hk
        exact ⟨0, by simp; linarith⟩
      · simp only [Int.cast_one, one_mul] at hk
        exact ⟨2, by simp; linarith⟩
    · have h' : cos (2 * t - π) = 1 := by
        rw [Real.cos_sub_pi]; linarith
      rw [Real.cos_eq_one_iff] at h'
      rcases h' with ⟨k, hk⟩
      have hk01 : k = 0 ∨ k = 1 := by
        have hpi := Real.pi_pos
        have hk_ge : 0 ≤ k := by
          by_contra hlt
          push_neg at hlt
          have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith
        have hk_le : k ≤ 1 := by
          by_contra hgt
          push_neg at hgt
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          nlinarith
        omega
      rcases hk01 with rfl | rfl
      · simp only [Int.cast_zero, zero_mul] at hk
        exact ⟨1, by simp; linarith⟩
      · simp only [Int.cast_one, one_mul] at hk
        exact ⟨3, by simp; linarith⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · simp
    · rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) * (π / 2)) = π by norm_num; ring]; simp
    · rw [show (2 : ℝ) * (((2 : ℕ) : ℝ) * (π / 2)) = 2 * π by norm_num; ring]; simp
    · rw [show (2 : ℝ) * (((3 : ℕ) : ℝ) * (π / 2)) = 2 * π + π by norm_num; ring]
      rw [cos_two_pi_add_eq]; simp

lemma abs_mul_three_eq_one {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |x * y * z| = 1 ↔ |x| = 1 ∧ |y| = 1 ∧ |z| = 1 := by
  constructor
  · intro h
    rw [abs_mul, abs_mul] at h
    have hx0 : 0 ≤ |x| := abs_nonneg x
    have hy0 : 0 ≤ |y| := abs_nonneg y
    have hz0 : 0 ≤ |z| := abs_nonneg z
    have hxy : |x| * |y| ≤ 1 := by nlinarith
    have h1 : |z| = 1 := by nlinarith
    have h2 : |x| * |y| = 1 := by nlinarith
    have h3 : |x| = 1 := by nlinarith
    have h4 : |y| = 1 := by nlinarith
    exact ⟨h3, h4, h1⟩
  · rintro ⟨hx1, hy1, hz1⟩
    rw [abs_mul, abs_mul, hx1, hy1, hz1]; norm_num

lemma light_touching_iff (p : Fin 3 → ℝ) (hp : inBZ p) :
    |F (p 0) (p 1) (p 2) 0| = 1 ↔ p ∈ S8_corners := by
  rw [light, abs_mul_three_eq_one (abs_cos_le_one _) (abs_cos_le_one _) (abs_cos_le_one _)]
  simp only [abs_cos_eq_one_on_BZ (hp 0).1 (hp 0).2,
    abs_cos_eq_one_on_BZ (hp 1).1 (hp 1).2,
    abs_cos_eq_one_on_BZ (hp 2).1 (hp 2).2]
  simp only [S8_corners, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨![0, 0, 0], by ext i; fin_cases i <;> simp [pt2, h0, h1, h2]⟩
    · exact ⟨![0, 0, 1], by ext i; fin_cases i <;> simp [pt2, h0, h1, h2]⟩
    · exact ⟨![0, 1, 0], by ext i; fin_cases i <;> simp [pt2, h0, h1, h2]⟩
    · exact ⟨![0, 1, 1], by ext i; fin_cases i <;> simp [pt2, h0, h1, h2]⟩
    · exact ⟨![1, 0, 0], by ext i; fin_cases i <;> simp [pt2, h0, h1, h2]⟩
    · exact ⟨![1, 0, 1], by ext i; fin_cases i <;> simp [pt2, h0, h1, h2]⟩
    · exact ⟨![1, 1, 0], by ext i; fin_cases i <;> simp [pt2, h0, h1, h2]⟩
    · exact ⟨![1, 1, 1], by ext i; fin_cases i <;> simp [pt2, h0, h1, h2]⟩
  · rintro ⟨b, rfl⟩
    have hb : ∀ k : Fin 2, pt2 (fun _ => k) 0 = 0 ∨ pt2 (fun _ => k) 0 = π := by
      intro k; fin_cases k <;> simp [pt2]
    exact ⟨hb (b 0), hb (b 1), hb (b 2)⟩

def pp_p (a b c : ℝ) : ℝ :=
  pp (cos a) (sin a) (cos b) (sin b) (cos c) (sin c)

lemma pp_p_eq (a b c : ℝ) : pp_p a b c = cos (2 * a) * cos (2 * b) * cos (2 * c) := by
  have h : ∀ t : ℝ, cos t * cos t - sin t * sin t = cos (2 * t) := fun t => by
    rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq t]
  simp only [pp_p, pp, h]

lemma cos_two_pt4 (k : Fin 4) :
    cos (2 * (((k : ℕ) : ℝ) * (π / 2))) = if k.val % 2 = 0 then 1 else -1 := by
  fin_cases k
  · simp
  · rw [show (2 : ℝ) * (((1 : ℕ) : ℝ) * (π / 2)) = π by norm_num; ring]; simp
  · rw [show (2 : ℝ) * (((2 : ℕ) : ℝ) * (π / 2)) = 2 * π by norm_num; ring]; simp
  · rw [show (2 : ℝ) * (((3 : ℕ) : ℝ) * (π / 2)) = 2 * π + π by norm_num; ring]
    rw [cos_two_pi_add_eq]; simp

lemma pp_touching_iff (p : Fin 3 → ℝ) (hp : inBZ p) :
    pp_p (p 0) (p 1) (p 2) = 1 ↔ p ∈ S32 := by
  rw [pp_p_eq]
  constructor
  · intro h
    have habs : |cos (2 * p 0) * cos (2 * p 1) * cos (2 * p 2)| = 1 := by rw [h]; simp
    rw [abs_mul_three_eq_one (abs_cos_le_one _) (abs_cos_le_one _) (abs_cos_le_one _)] at habs
    rcases habs with ⟨h0, h1, h2⟩
    rw [abs_cos_two_eq_one_on_BZ (hp 0).1 (hp 0).2] at h0
    rw [abs_cos_two_eq_one_on_BZ (hp 1).1 (hp 1).2] at h1
    rw [abs_cos_two_eq_one_on_BZ (hp 2).1 (hp 2).2] at h2
    rcases h0 with ⟨k0, hk0⟩
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    let b : Fin 3 → Fin 4 := ![k0, k1, k2]
    have hp_eq : p = pt4 b := by
      ext i; fin_cases i <;> simp [b, pt4, hk0, hk1, hk2]
    rw [hp_eq] at h
    have hsum : ((b 0).val + (b 1).val + (b 2).val) % 2 = 0 := by
      simp only [pt4] at h
      rw [cos_two_pt4 (b 0), cos_two_pt4 (b 1), cos_two_pt4 (b 2)] at h
      have hk0' : (b 0).val % 2 = 0 ∨ (b 0).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hk1' : (b 1).val % 2 = 0 ∨ (b 1).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hk2' : (b 2).val % 2 = 0 ∨ (b 2).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hk0' with h0' | h0' <;> rcases hk1' with h1' | h1' <;> rcases hk2' with h2' | h2' <;>
        simp [h0', h1', h2'] at h <;> norm_num at h <;> omega
    simp only [S32, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨b, hsum, hp_eq.symm⟩
  · intro hpS
    simp only [S32, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hpS
    rcases hpS with ⟨b, hsum, rfl⟩
    simp only [pt4]
    rw [cos_two_pt4 (b 0), cos_two_pt4 (b 1), cos_two_pt4 (b 2)]
    have hk0' : (b 0).val % 2 = 0 ∨ (b 0).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have hk1' : (b 1).val % 2 = 0 ∨ (b 1).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have hk2' : (b 2).val % 2 = 0 ∨ (b 2).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hk0' with h0' | h0' <;> rcases hk1' with h1' | h1' <;> rcases hk2' with h2' | h2' <;>
      simp [h0', h1', h2'] <;> norm_num <;> omega

def cos_alpha_minus (p : Fin 3 → ℝ) : ℝ :=
  cos (p 0) * cos (p 1) * cos (p 2) - sin (p 0) * sin (p 1) * sin (p 2)

lemma sin_eq_pm_one_on_BZ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 2 * π) :
    |sin t| = 1 ↔ t = π / 2 ∨ t = 3 * π / 2 := by
  have h : sin t = cos (t - π / 2) := by rw [Real.cos_sub_pi_div_two]
  rw [h, abs_eq (zero_le_one' ℝ)]
  constructor
  · intro hc
    rcases hc with hc | hc
    · rw [Real.cos_eq_one_iff] at hc
      rcases hc with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hpi := Real.pi_pos
        rcases Int.lt_or_gt_of_ne hne with hk_neg | hk_pos
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          nlinarith
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      left; linarith
    · have hc' : cos (t - 3 * π / 2) = 1 := by
        have : t - 3 * π / 2 = (t - π / 2) - π := by ring
        rw [this, Real.cos_sub_pi]; linarith
      rw [Real.cos_eq_one_iff] at hc'
      rcases hc' with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hpi := Real.pi_pos
        rcases Int.lt_or_gt_of_ne hne with hk_neg | hk_pos
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          nlinarith
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hk
      right; linarith
  · rintro (rfl | rfl)
    · left; norm_num
    · right
      have : 3 * π / 2 - π / 2 = π := by ring
      rw [this]; norm_num

lemma sum_four_sq_eq_one {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) (hw : w ^ 2 = 1) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hz0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hx : x ^ 2 = 0 := by linarith
  have hy : y ^ 2 = 0 := by linarith
  have hz : z ^ 2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩

lemma fwd_touching_iff (p : Fin 3 → ℝ) (hp : inBZ p) :
    |cos_alpha_minus p| = 1 ↔ p ∈ S16 := by
  have hsq : cos_alpha_minus p ^ 2 +
      (sin (p 0) * cos (p 1) * cos (p 2) + cos (p 0) * sin (p 1) * sin (p 2)) ^ 2 +
      (cos (p 1) * sin (p 2)) ^ 2 + (sin (p 1) * cos (p 2)) ^ 2 = 1 := by
    unfold cos_alpha_minus
    have h0 := Real.cos_sq_add_sin_sq (p 0)
    have h1 := Real.cos_sq_add_sin_sq (p 1)
    have h2 := Real.cos_sq_add_sin_sq (p 2)
    linear_combination (cos (p 1) ^ 2 * cos (p 2) ^ 2 + sin (p 1) ^ 2 * sin (p 2) ^ 2) * h0 +
      1 * h1 + (cos (p 1) ^ 2 + sin (p 1) ^ 2) * h2 - (cos (p 1) ^ 2 + sin (p 1) ^ 2 - 1) * (1)
    -- wait: let's just ring_nf after substituting h0, h1, h2 cleanly:
  have hsq' : cos_alpha_minus p ^ 2 +
      (sin (p 0) * cos (p 1) * cos (p 2) + cos (p 0) * sin (p 1) * sin (p 2)) ^ 2 +
      (cos (p 1) * sin (p 2)) ^ 2 + (sin (p 1) * cos (p 2)) ^ 2 = 1 := by
    unfold cos_alpha_minus
    have h0 := Real.cos_sq_add_sin_sq (p 0)
    have h1 := Real.cos_sq_add_sin_sq (p 1)
    have h2 := Real.cos_sq_add_sin_sq (p 2)
    calc (cos (p 0) * cos (p 1) * cos (p 2) - sin (p 0) * sin (p 1) * sin (p 2)) ^ 2 +
          (sin (p 0) * cos (p 1) * cos (p 2) + cos (p 0) * sin (p 1) * sin (p 2)) ^ 2 +
          (cos (p 1) * sin (p 2)) ^ 2 + (sin (p 1) * cos (p 2)) ^ 2
        = (cos (p 0) ^ 2 + sin (p 0) ^ 2) * (cos (p 1) ^ 2 * cos (p 2) ^ 2 + sin (p 1) ^ 2 * sin (p 2) ^ 2) +
          cos (p 1) ^ 2 * sin (p 2) ^ 2 + sin (p 1) ^ 2 * cos (p 2) ^ 2 := by ring
      _ = (cos (p 1) ^ 2 + sin (p 1) ^ 2) * (cos (p 2) ^ 2 + sin (p 2) ^ 2) := by rw [h0]; ring
      _ = 1 := by rw [h1, h2]; norm_num
  constructor
  · intro h
    have h1 : cos_alpha_minus p ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
    rcases sum_four_sq_eq_one hsq' h1 with ⟨hs1, hs2, hs3⟩
    rw [mul_eq_zero] at hs2 hs3
    have hsc0 := Real.cos_sq_add_sin_sq (p 0)
    have hsc1 := Real.cos_sq_add_sin_sq (p 1)
    have hsc2 := Real.cos_sq_add_sin_sq (p 2)
    simp only [S16, Finset.mem_union]
    rcases hs2 with hc1 | hs2'
    · have hs1_sq : sin (p 1) ^ 2 = 1 := by rw [hc1] at hsc1; linarith
      have hc2 : cos (p 2) = 0 := by
        rcases hs3 with hs1' | hc2
        · exfalso; rw [hs1'] at hs1_sq; norm_num at hs1_sq
        · exact hc2
      have hs2_sq : sin (p 2) ^ 2 = 1 := by rw [hc2] at hsc2; linarith
      rw [hc1, hc2] at hs1
      simp only [mul_zero, zero_add] at hs1
      have hc0 : cos (p 0) = 0 := by
        rcases mul_eq_zero.mp hs1 with h' | hs20
        · rcases mul_eq_zero.mp h' with hc0 | hs10
          · exact hc0
          · exfalso; rw [hs10] at hs1_sq; norm_num at hs1_sq
        · exfalso; rw [hs20] at hs2_sq; norm_num at hs2_sq
      have hs0_sq : sin (p 0) ^ 2 = 1 := by rw [hc0] at hsc0; linarith
      have ha0 : |sin (p 0)| = 1 := by rw [← sq_abs] at hs0_sq; nlinarith [abs_nonneg (sin (p 0))]
      have ha1 : |sin (p 1)| = 1 := by rw [← sq_abs] at hs1_sq; nlinarith [abs_nonneg (sin (p 1))]
      have ha2 : |sin (p 2)| = 1 := by rw [← sq_abs] at hs2_sq; nlinarith [abs_nonneg (sin (p 2))]
      rw [sin_eq_pm_one_on_BZ (hp 0).1 (hp 0).2] at ha0
      rw [sin_eq_pm_one_on_BZ (hp 1).1 (hp 1).2] at ha1
      rw [sin_eq_pm_one_on_BZ (hp 2).1 (hp 2).2] at ha2
      right
      simp only [S8_half, Finset.mem_image, Finset.mem_univ, true_and]
      rcases ha0 with h0 | h0 <;> rcases ha1 with h1' | h1' <;> rcases ha2 with h2' | h2'
      · exact ⟨![0, 0, 0], by ext i; fin_cases i <;> simp [pt2_half, h0, h1', h2']⟩
      · exact ⟨![0, 0, 1], by ext i; fin_cases i <;> simp [pt2_half, h0, h1', h2'] <;> ring⟩
      · exact ⟨![0, 1, 0], by ext i; fin_cases i <;> simp [pt2_half, h0, h1', h2'] <;> ring⟩
      · exact ⟨![0, 1, 1], by ext i; fin_cases i <;> simp [pt2_half, h0, h1', h2'] <;> ring⟩
      · exact ⟨![1, 0, 0], by ext i; fin_cases i <;> simp [pt2_half, h0, h1', h2'] <;> ring⟩
      · exact ⟨![1, 0, 1], by ext i; fin_cases i <;> simp [pt2_half, h0, h1', h2'] <;> ring⟩
      · exact ⟨![1, 1, 0], by ext i; fin_cases i <;> simp [pt2_half, h0, h1', h2'] <;> ring⟩
      · exact ⟨![1, 1, 1], by ext i; fin_cases i <;> simp [pt2_half, h0, h1', h2'] <;> ring⟩
    · have hc2_sq : cos (p 2) ^ 2 = 1 := by rw [hs2'] at hsc2; linarith
      have hs1'0 : sin (p 1) = 0 := by
        rcases hs3 with hs1' | hc2'
        · exact hs1'
        · exfalso; rw [hc2'] at hc2_sq; norm_num at hc2_sq
      have hc1_sq : cos (p 1) ^ 2 = 1 := by rw [hs1'0] at hsc1; linarith
      rw [hs2', hs1'0] at hs1
      simp only [mul_zero, add_zero] at hs1
      have hs0'0 : sin (p 0) = 0 := by
        rcases mul_eq_zero.mp hs1 with h' | hc2'
        · rcases mul_eq_zero.mp h' with hs0 | hc1'
          · exact hs0
          · exfalso; rw [hc1'] at hc1_sq; norm_num at hc1_sq
        · exfalso; rw [hc2'] at hc2_sq; norm_num at hc2_sq
      have hc0_sq : cos (p 0) ^ 2 = 1 := by rw [hs0'0] at hsc0; linarith
      have ha0 : |cos (p 0)| = 1 := by rw [← sq_abs] at hc0_sq; nlinarith [abs_nonneg (cos (p 0))]
      have ha1 : |cos (p 1)| = 1 := by rw [← sq_abs] at hc1_sq; nlinarith [abs_nonneg (cos (p 1))]
      have ha2 : |cos (p 2)| = 1 := by rw [← sq_abs] at hc2_sq; nlinarith [abs_nonneg (cos (p 2))]
      left
      rw [← light_touching_iff p hp, light,
        abs_mul_three_eq_one (abs_cos_le_one _) (abs_cos_le_one _) (abs_cos_le_one _)]
      exact ⟨ha0, ha1, ha2⟩
  · intro h
    simp only [S16, Finset.mem_union] at h
    rcases h with h | h
    · simp only [S8_corners, Finset.mem_image, Finset.mem_univ, true_and] at h
      rcases h with ⟨b, rfl⟩
      have hc : ∀ k : Fin 2, |cos (((k : ℕ) : ℝ) * π)| = 1 ∧ sin (((k : ℕ) : ℝ) * π) = 0 := by
        intro k; fin_cases k <;> simp
      unfold cos_alpha_minus
      simp only [pt2]
      rw [(hc (b 0)).2, (hc (b 1)).2, (hc (b 2)).2]
      simp only [mul_zero, sub_zero]
      rw [abs_mul_three_eq_one (abs_cos_le_one _) (abs_cos_le_one _) (abs_cos_le_one _)]
      exact ⟨(hc (b 0)).1, (hc (b 1)).1, (hc (b 2)).1⟩
    · simp only [S8_half, Finset.mem_image, Finset.mem_univ, true_and] at h
      rcases h with ⟨b, rfl⟩
      have hs : ∀ k : Fin 2, cos (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * (π / 2)) = 0 ∧
          |sin (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * (π / 2))| = 1 := by
        intro k; fin_cases k
        · simp
        · have h3 : ((2 * 1 + 1 : ℕ) : ℝ) * (π / 2) = π + π / 2 := by norm_num; ring
          rw [h3, cos_pi_add_eq, sin_pi_add_eq]
          simp
      unfold cos_alpha_minus
      simp only [pt2_half]
      rw [(hs (b 0)).1, (hs (b 1)).1, (hs (b 2)).1]
      simp only [mul_zero, zero_sub, abs_neg]
      rw [abs_mul_three_eq_one (abs_sin_le_one _) (abs_sin_le_one _) (abs_sin_le_one _)]
      exact ⟨(hs (b 0)).2, (hs (b 1)).2, (hs (b 2)).2⟩

/-! ### 2. Momentum-space tick, blocks, and the `{0, π}³` shift symmetry -/

def Fx_p (t : ℝ) : M4 := Fx (cos t) (sin t)
def Fy_p (t : ℝ) : M4 := Fy (cos t) (sin t)
def Fz_p (t : ℝ) : M4 := Fz (cos t) (sin t)

def A_p (p : Fin 3 → ℝ) : M4 := A (cos (p 0)) (sin (p 0)) (cos (p 1)) (sin (p 1)) (cos (p 2)) (sin (p 2))
def B_p (p : Fin 3 → ℝ) : M4 := B (cos (p 0)) (sin (p 0)) (cos (p 1)) (sin (p 1)) (cos (p 2)) (sin (p 2))

def Vs_p (p : Fin 3 → ℝ) : Matrix W8 W8 ℝ :=
  Vs (cos (p 0)) (sin (p 0)) (cos (p 1)) (sin (p 1)) (cos (p 2)) (sin (p 2))

lemma Fx_p_shift_corner (b : Fin 2) (x : ℝ) :
    Fx_p (((b : ℕ) : ℝ) * π + x) = cos (((b : ℕ) : ℝ) * π) • Fx_p x := by
  fin_cases b
  · simp [Fx_p]
  · simp [Fx_p, Fx, cos_pi_add_eq, sin_pi_add_eq, smul_sub]

lemma Fy_p_shift_corner (b : Fin 2) (x : ℝ) :
    Fy_p (((b : ℕ) : ℝ) * π + x) = cos (((b : ℕ) : ℝ) * π) • Fy_p x := by
  fin_cases b
  · simp [Fy_p]
  · simp [Fy_p, Fy, cos_pi_add_eq, sin_pi_add_eq, smul_sub]

lemma Fz_p_shift_corner (b : Fin 2) (x : ℝ) :
    Fz_p (((b : ℕ) : ℝ) * π + x) = cos (((b : ℕ) : ℝ) * π) • Fz_p x := by
  fin_cases b
  · simp [Fz_p]
  · simp [Fz_p, Fz, cos_pi_add_eq, sin_pi_add_eq, smul_sub]

/-- At every corner `p ∈ {0, π}³`, `Vs_p (p + δ) = (cos a cos b cos c) • Vs_p δ` identically.
Hence all 8 points of `{0, π}³` have the exact same local effective Hamiltonian and chirality. -/
theorem Vs_shift_corner (b : Fin 3 → Fin 2) (δ : Fin 3 → ℝ) :
    Vs_p (pt2 b + δ) = (cos (pt2 b 0) * cos (pt2 b 1) * cos (pt2 b 2)) • Vs_p δ := by
  have hA : A_p (pt2 b + δ) = (cos (pt2 b 0) * cos (pt2 b 1) * cos (pt2 b 2)) • A_p δ := by
    change Fz_p (pt2 b 2 + δ 2) * Fy_p (pt2 b 1 + δ 1) * Fx_p (pt2 b 0 + δ 0) =
      (cos (pt2 b 0) * cos (pt2 b 1) * cos (pt2 b 2)) • (Fz_p (δ 2) * Fy_p (δ 1) * Fx_p (δ 0))
    simp only [pt2]
    rw [Fz_p_shift_corner, Fy_p_shift_corner, Fx_p_shift_corner]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hB : B_p (pt2 b + δ) = (cos (pt2 b 0) * cos (pt2 b 1) * cos (pt2 b 2)) • B_p δ := by
    change Fx_p (pt2 b 0 + δ 0) * Fy_p (pt2 b 1 + δ 1) * Fz_p (pt2 b 2 + δ 2) =
      (cos (pt2 b 0) * cos (pt2 b 1) * cos (pt2 b 2)) • (Fx_p (δ 0) * Fy_p (δ 1) * Fz_p (δ 2))
    simp only [pt2]
    rw [Fx_p_shift_corner, Fy_p_shift_corner, Fz_p_shift_corner]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  change Rev * D2 (A_p (pt2 b + δ)) (B_p (pt2 b + δ)) * S8 =
    (cos (pt2 b 0) * cos (pt2 b 1) * cos (pt2 b 2)) • (Rev * D2 (A_p δ) (B_p δ) * S8)
  rw [hA, hB]
  have hD : ∀ (c : ℝ) (X Y : M4), D2 (c • X) (c • Y) = c • D2 X Y := by
    intro c X Y; ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [D2]
  rw [hD, Matrix.mul_smul, Matrix.smul_mul]

/-! ### 3. Partial derivatives, tangent Lie-algebra generators, and untuned chiralities -/

def dVs (j : Fin 3) (p : Fin 3 → ℝ) : Matrix W8 W8 ℝ :=
  fun r s => deriv (fun t => Vs_p (Function.update p j t) r s) (p j)

def dA (j : Fin 3) (p : Fin 3 → ℝ) : M4 :=
  fun r s => deriv (fun t => A_p (Function.update p j t) r s) (p j)

def dB (j : Fin 3) (p : Fin 3 → ℝ) : M4 :=
  fun r s => deriv (fun t => B_p (Function.update p j t) r s) (p j)

def M_tick (j : Fin 3) (p : Fin 3 → ℝ) : Matrix W8 W8 ℝ := (Vs_p p)ᵀ * dVs j p
def M_A (j : Fin 3) (p : Fin 3 → ℝ) : M4 := (A_p p)ᵀ * dA j p
def M_B (j : Fin 3) (p : Fin 3 → ℝ) : M4 := (B_p p)ᵀ * dB j p

def Lbasis : Fin 3 → M4 := ![Lx, Ly, Lz]

/-- The 3×3 Jacobian matrix of a 4×4 block's tangent generators `M j = Xᵀ ∂_j X` in `{Lx, Ly, Lz}`. -/
def jac3 (M : Fin 3 → M4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun l j => (1 / 4 : ℝ) * Matrix.trace ((Lbasis l)ᵀ * M j)

/-- Chirality of the forward block `CT.A` (determinant of its 3×3 quaternion Jacobian). -/
def chirality_A (p : Fin 3 → ℝ) : ℝ := Matrix.det (jac3 (fun j => M_A j p))

/-- Chirality of the backward block `CT.B` (determinant of its 3×3 quaternion Jacobian). -/
def chirality_B (p : Fin 3 → ℝ) : ℝ := Matrix.det (jac3 (fun j => M_B j p))

/-- Untuned chirality of the full 8×8 tick `CT.Vs`: the Killing-form 3-form of `M_tick = Vsᵀ ∂Vs`. -/
def chirality_tick (p : Fin 3 → ℝ) : ℝ :=
  -(1 / 16 : ℝ) * Matrix.trace (M_tick 0 p * (M_tick 1 p * M_tick 2 p - M_tick 2 p * M_tick 1 p))

lemma hasDerivAt_Fx_p (t : ℝ) (r s : Fin 4) :
    HasDerivAt (fun x => Fx_p x r s) ((-(Fx_p t * Lx)) r s) t := by
  have h1 : HasDerivAt (fun x => cos x * (1 : M4) r s - sin x * Lx r s)
      ((-sin t) * (1 : M4) r s - cos t * Lx r s) t :=
    ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
  have heq : (fun x => Fx_p x r s) = (fun x => cos x * (1 : M4) r s - sin x * Lx r s) := by
    ext x; simp [Fx_p, Fx]
  rw [heq]
  convert h1 using 1
  fin_cases r <;> fin_cases s <;>
    simp [Fx_p, Fx, Lx, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring

lemma hasDerivAt_Fy_p (t : ℝ) (r s : Fin 4) :
    HasDerivAt (fun x => Fy_p x r s) ((-(Fy_p t * Ly)) r s) t := by
  have h1 : HasDerivAt (fun x => cos x * (1 : M4) r s - sin x * Ly r s)
      ((-sin t) * (1 : M4) r s - cos t * Ly r s) t :=
    ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
  have heq : (fun x => Fy_p x r s) = (fun x => cos x * (1 : M4) r s - sin x * Ly r s) := by
    ext x; simp [Fy_p, Fy]
  rw [heq]
  convert h1 using 1
  fin_cases r <;> fin_cases s <;>
    simp [Fy_p, Fy, Ly, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring

lemma hasDerivAt_Fz_p (t : ℝ) (r s : Fin 4) :
    HasDerivAt (fun x => Fz_p x r s) ((-(Fz_p t * Lz)) r s) t := by
  have h1 : HasDerivAt (fun x => cos x * (1 : M4) r s - sin x * Lz r s)
      ((-sin t) * (1 : M4) r s - cos t * Lz r s) t :=
    ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
  have heq : (fun x => Fz_p x r s) = (fun x => cos x * (1 : M4) r s - sin x * Lz r s) := by
    ext x; simp [Fz_p, Fz]
  rw [heq]
  convert h1 using 1
  fin_cases r <;> fin_cases s <;>
    simp [Fz_p, Fz, Lz, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring

lemma hasDerivAt_mat_mul_right {n : Type*} [Fintype n] (C : Matrix n n ℝ)
    {g : ℝ → Matrix n n ℝ} {g' : Matrix n n ℝ} {t : ℝ}
    (hg : ∀ r s, HasDerivAt (fun x => g x r s) (g' r s) t) (r s : n) :
    HasDerivAt (fun x => (C * g x) r s) ((C * g') r s) t := by
  simp only [Matrix.mul_apply]
  convert HasDerivAt.sum (fun k _ => (hg k s).const_mul (C r k)) using 1
  ext x; simp [Finset.sum_apply]

lemma hasDerivAt_mat_mul_left {n : Type*} [Fintype n] (C : Matrix n n ℝ)
    {g : ℝ → Matrix n n ℝ} {g' : Matrix n n ℝ} {t : ℝ}
    (hg : ∀ r s, HasDerivAt (fun x => g x r s) (g' r s) t) (r s : n) :
    HasDerivAt (fun x => (g x * C) r s) ((g' * C) r s) t := by
  simp only [Matrix.mul_apply]
  convert HasDerivAt.sum (fun k _ => (hg r k).mul_const (C k s)) using 1
  ext x; simp [Finset.sum_apply]

lemma Fx_p_orth (t : ℝ) : (Fx_p t)ᵀ * Fx_p t = 1 ∧ Fx_p t * (Fx_p t)ᵀ = 1 := by
  have h1 := (T_mul_F (cos t) (sin t)).1
  have h2 := (F_mul_T (cos t) (sin t)).1
  rw [Real.cos_sq_add_sin_sq, one_smul] at h1 h2
  exact ⟨h1, h2⟩

lemma Fy_p_orth (t : ℝ) : (Fy_p t)ᵀ * Fy_p t = 1 ∧ Fy_p t * (Fy_p t)ᵀ = 1 := by
  have h1 := (T_mul_F (cos t) (sin t)).2.1
  have h2 := (F_mul_T (cos t) (sin t)).2.1
  rw [Real.cos_sq_add_sin_sq, one_smul] at h1 h2
  exact ⟨h1, h2⟩

lemma Fz_p_orth (t : ℝ) : (Fz_p t)ᵀ * Fz_p t = 1 ∧ Fz_p t * (Fz_p t)ᵀ = 1 := by
  have h1 := (T_mul_F (cos t) (sin t)).2.2
  have h2 := (F_mul_T (cos t) (sin t)).2.2
  rw [Real.cos_sq_add_sin_sq, one_smul] at h1 h2
  exact ⟨h1, h2⟩

lemma A_p_orth (p : Fin 3 → ℝ) : (A_p p)ᵀ * A_p p = 1 ∧ A_p p * (A_p p)ᵀ = 1 := by
  have h := AB_orth (cos (p 0)) (sin (p 0)) (cos (p 1)) (sin (p 1)) (cos (p 2)) (sin (p 2))
  have hn : (cos (p 0) ^ 2 + sin (p 0) ^ 2) * (cos (p 1) ^ 2 + sin (p 1) ^ 2) *
      (cos (p 2) ^ 2 + sin (p 2) ^ 2) = 1 := by
    simp only [Real.cos_sq_add_sin_sq]; norm_num
  rw [hn, one_smul] at h
  exact ⟨h.2.1, h.1⟩

lemma B_p_orth (p : Fin 3 → ℝ) : (B_p p)ᵀ * B_p p = 1 ∧ B_p p * (B_p p)ᵀ = 1 := by
  have h := AB_orth (cos (p 0)) (sin (p 0)) (cos (p 1)) (sin (p 1)) (cos (p 2)) (sin (p 2))
  have hn : (cos (p 0) ^ 2 + sin (p 0) ^ 2) * (cos (p 1) ^ 2 + sin (p 1) ^ 2) *
      (cos (p 2) ^ 2 + sin (p 2) ^ 2) = 1 := by
    simp only [Real.cos_sq_add_sin_sq]; norm_num
  rw [hn, one_smul] at h
  exact ⟨h.2.2.2, h.2.2.1⟩

lemma A_p_eq (p : Fin 3 → ℝ) : A_p p = Fz_p (p 2) * Fy_p (p 1) * Fx_p (p 0) := rfl
lemma B_p_eq (p : Fin 3 → ℝ) : B_p p = Fx_p (p 0) * Fy_p (p 1) * Fz_p (p 2) := rfl

lemma hasDerivAt_A_p (j : Fin 3) (p : Fin 3 → ℝ) (r s : Fin 4) :
    HasDerivAt (fun t => A_p (Function.update p j t) r s)
      ((match j with
        | 0 => -(Fz_p (p 2) * Fy_p (p 1) * (Fx_p (p 0) * Lx))
        | 1 => -(Fz_p (p 2) * (Fy_p (p 1) * Ly) * Fx_p (p 0))
        | 2 => -(Fz_p (p 2) * Lz * Fy_p (p 1) * Fx_p (p 0))) r s) (p j) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · have h : (fun t => A_p (Function.update p 0 t) r s) =
        (fun t => ((Fz_p (p 2) * Fy_p (p 1)) * Fx_p t) r s) := by
      ext t; simp [A_p, A, Fx_p, Fy_p, Fz_p, Matrix.mul_assoc]
    have hd := hasDerivAt_mat_mul_right (Fz_p (p 2) * Fy_p (p 1)) (hasDerivAt_Fx_p (p 0)) r s
    rw [h]; dsimp
    simpa [Matrix.mul_neg, Matrix.mul_assoc] using hd
  · have h : (fun t => A_p (Function.update p 1 t) r s) =
        (fun t => ((Fz_p (p 2) * Fy_p t) * Fx_p (p 0)) r s) := by
      ext t; simp [A_p, A, Fx_p, Fy_p, Fz_p, Matrix.mul_assoc]
    have hd := hasDerivAt_mat_mul_left (Fx_p (p 0))
      (hasDerivAt_mat_mul_right (Fz_p (p 2)) (hasDerivAt_Fy_p (p 1))) r s
    rw [h]; dsimp
    simpa [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] using hd
  · have h : (fun t => A_p (Function.update p 2 t) r s) =
        (fun t => (Fz_p t * (Fy_p (p 1) * Fx_p (p 0))) r s) := by
      ext t; simp [A_p, A, Fx_p, Fy_p, Fz_p, Matrix.mul_assoc]
    have hd := hasDerivAt_mat_mul_left (Fy_p (p 1) * Fx_p (p 0)) (hasDerivAt_Fz_p (p 2)) r s
    rw [h]; dsimp
    simpa [Matrix.neg_mul, Matrix.mul_assoc] using hd

lemma hasDerivAt_B_p (j : Fin 3) (p : Fin 3 → ℝ) (r s : Fin 4) :
    HasDerivAt (fun t => B_p (Function.update p j t) r s)
      ((match j with
        | 0 => -(Fx_p (p 0) * Lx * Fy_p (p 1) * Fz_p (p 2))
        | 1 => -(Fx_p (p 0) * (Fy_p (p 1) * Ly) * Fz_p (p 2))
        | 2 => -(Fx_p (p 0) * Fy_p (p 1) * (Fz_p (p 2) * Lz))) r s) (p j) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · have h : (fun t => B_p (Function.update p 0 t) r s) =
        (fun t => (Fx_p t * (Fy_p (p 1) * Fz_p (p 2))) r s) := by
      ext t; simp [B_p, B, Fx_p, Fy_p, Fz_p, Matrix.mul_assoc]
    have hd := hasDerivAt_mat_mul_left (Fy_p (p 1) * Fz_p (p 2)) (hasDerivAt_Fx_p (p 0)) r s
    rw [h]; dsimp
    simpa [Matrix.neg_mul, Matrix.mul_assoc] using hd
  · have h : (fun t => B_p (Function.update p 1 t) r s) =
        (fun t => ((Fx_p (p 0) * Fy_p t) * Fz_p (p 2)) r s) := by
      ext t; simp [B_p, B, Fx_p, Fy_p, Fz_p, Matrix.mul_assoc]
    have hd := hasDerivAt_mat_mul_left (Fz_p (p 2))
      (hasDerivAt_mat_mul_right (Fx_p (p 0)) (hasDerivAt_Fy_p (p 1))) r s
    rw [h]; dsimp
    simpa [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] using hd
  · have h : (fun t => B_p (Function.update p 2 t) r s) =
        (fun t => ((Fx_p (p 0) * Fy_p (p 1)) * Fz_p t) r s) := by
      ext t; simp [B_p, B, Fx_p, Fy_p, Fz_p, Matrix.mul_assoc]
    have hd := hasDerivAt_mat_mul_right (Fx_p (p 0) * Fy_p (p 1)) (hasDerivAt_Fz_p (p 2)) r s
    rw [h]; dsimp
    simpa [Matrix.mul_neg, Matrix.mul_assoc] using hd

lemma dA_eq (j : Fin 3) (p : Fin 3 → ℝ) :
    dA j p = match j with
      | 0 => -(Fz_p (p 2) * Fy_p (p 1) * (Fx_p (p 0) * Lx))
      | 1 => -(Fz_p (p 2) * (Fy_p (p 1) * Ly) * Fx_p (p 0))
      | 2 => -(Fz_p (p 2) * Lz * Fy_p (p 1) * Fx_p (p 0)) := by
  ext r s; exact (hasDerivAt_A_p j p r s).deriv

lemma dB_eq (j : Fin 3) (p : Fin 3 → ℝ) :
    dB j p = match j with
      | 0 => -(Fx_p (p 0) * Lx * Fy_p (p 1) * Fz_p (p 2))
      | 1 => -(Fx_p (p 0) * (Fy_p (p 1) * Ly) * Fz_p (p 2))
      | 2 => -(Fx_p (p 0) * Fy_p (p 1) * (Fz_p (p 2) * Lz)) := by
  ext r s; exact (hasDerivAt_B_p j p r s).deriv

lemma hasDerivAt_D2 {gA gB : ℝ → M4} {gA' gB' : M4} {t : ℝ}
    (hA : ∀ r s, HasDerivAt (fun x => gA x r s) (gA' r s) t)
    (hB : ∀ r s, HasDerivAt (fun x => gB x r s) (gB' r s) t) (r s : W8) :
    HasDerivAt (fun x => D2 (gA x) (gB x) r s) (D2 gA' gB' r s) t := by
  rcases r with r | r <;> rcases s with s | s
  · simpa [D2] using hA r s
  · simpa [D2] using hasDerivAt_const t (0 : ℝ)
  · simpa [D2] using hasDerivAt_const t (0 : ℝ)
  · simpa [D2] using hB r s

lemma dVs_eq (j : Fin 3) (p : Fin 3 → ℝ) :
    dVs j p = Rev * D2 (dA j p) (dB j p) * S8 := by
  have hD : ∀ r s, HasDerivAt (fun t => D2 (A_p (Function.update p j t)) (B_p (Function.update p j t)) r s)
      (D2 (dA j p) (dB j p) r s) (p j) := by
    apply hasDerivAt_D2
    · intro r s; rw [dA_eq]; exact hasDerivAt_A_p j p r s
    · intro r s; rw [dB_eq]; exact hasDerivAt_B_p j p r s
  ext r s
  have hV : (fun t => Vs_p (Function.update p j t) r s) =
      (fun t => (Rev * D2 (A_p (Function.update p j t)) (B_p (Function.update p j t)) * S8) r s) := by
    ext t; rfl
  rw [dVs, hV]
  have hd := hasDerivAt_mat_mul_left S8 (hasDerivAt_mat_mul_right Rev hD) r s
  exact hd.deriv

theorem M_tick_eq (j : Fin 3) (p : Fin 3 → ℝ) :
    M_tick j p = S8 * D2 (M_A j p) (M_B j p) * S8 := by
  unfold M_tick M_A M_B
  rw [dVs_eq]
  have hVsT : (Vs_p p)ᵀ = S8 * D2 (A_p p)ᵀ (B_p p)ᵀ * Rev := by
    change (Rev * D2 (A_p p) (B_p p) * S8)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, S8_symm, Rev_transpose, D2_transpose,
      Matrix.mul_assoc]
  rw [hVsT]
  calc (S8 * D2 (A_p p)ᵀ (B_p p)ᵀ * Rev) * (Rev * D2 (dA j p) (dB j p) * S8)
      = S8 * D2 (A_p p)ᵀ (B_p p)ᵀ * (Rev * Rev) * D2 (dA j p) (dB j p) * S8 := by
        simp only [Matrix.mul_assoc]
    _ = S8 * (D2 (A_p p)ᵀ (B_p p)ᵀ * D2 (dA j p) (dB j p)) * S8 := by
        rw [Rev_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = S8 * D2 ((A_p p)ᵀ * dA j p) ((B_p p)ᵀ * dB j p) * S8 := by rw [D2_mul]

/-! ### 4. Exact formulas for `M_A`, `M_B`, Jacobian determinants, and `chirality_tick` -/

lemma M_A_eq (p : Fin 3 → ℝ) :
    M_A 0 p = -Lx ∧
    M_A 1 p = -((Fx_p (p 0))ᵀ * Ly * Fx_p (p 0)) ∧
    M_A 2 p = -((Fx_p (p 0))ᵀ * (Fy_p (p 1))ᵀ * Lz * Fy_p (p 1) * Fx_p (p 0)) := by
  have hy := (Fy_p_orth (p 1)).1
  have hz := (Fz_p_orth (p 2)).1
  have hAT : (A_p p)ᵀ = (Fx_p (p 0))ᵀ * (Fy_p (p 1))ᵀ * (Fz_p (p 2))ᵀ := by
    rw [A_p_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · unfold M_A; rw [dA_eq 0 p, Matrix.mul_neg]
    have hA : (A_p p)ᵀ * A_p p = 1 := (A_p_orth p).1
    have : Fz_p (p 2) * Fy_p (p 1) * (Fx_p (p 0) * Lx) = A_p p * Lx := by
      rw [A_p_eq]; simp only [Matrix.mul_assoc]
    rw [this, ← Matrix.mul_assoc, hA, Matrix.one_mul]
  · unfold M_A; rw [dA_eq 1 p, hAT, Matrix.mul_neg]
    congr 1
    calc (Fx_p (p 0))ᵀ * (Fy_p (p 1))ᵀ * (Fz_p (p 2))ᵀ * (Fz_p (p 2) * (Fy_p (p 1) * Ly) * Fx_p (p 0))
        = (Fx_p (p 0))ᵀ * (Fy_p (p 1))ᵀ * ((Fz_p (p 2))ᵀ * Fz_p (p 2)) * (Fy_p (p 1) * Ly) * Fx_p (p 0) := by
          simp only [Matrix.mul_assoc]
      _ = (Fx_p (p 0))ᵀ * ((Fy_p (p 1))ᵀ * Fy_p (p 1)) * Ly * Fx_p (p 0) := by
          rw [hz, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Fx_p (p 0))ᵀ * Ly * Fx_p (p 0) := by rw [hy, Matrix.mul_one]
  · unfold M_A; rw [dA_eq 2 p, hAT, Matrix.mul_neg]
    congr 1
    calc (Fx_p (p 0))ᵀ * (Fy_p (p 1))ᵀ * (Fz_p (p 2))ᵀ * (Fz_p (p 2) * Lz * Fy_p (p 1) * Fx_p (p 0))
        = (Fx_p (p 0))ᵀ * (Fy_p (p 1))ᵀ * ((Fz_p (p 2))ᵀ * Fz_p (p 2)) * Lz * Fy_p (p 1) * Fx_p (p 0) := by
          simp only [Matrix.mul_assoc]
      _ = (Fx_p (p 0))ᵀ * (Fy_p (p 1))ᵀ * Lz * Fy_p (p 1) * Fx_p (p 0) := by
          rw [hz, Matrix.mul_one]

lemma M_B_eq (p : Fin 3 → ℝ) :
    M_B 0 p = -((Fz_p (p 2))ᵀ * (Fy_p (p 1))ᵀ * Lx * Fy_p (p 1) * Fz_p (p 2)) ∧
    M_B 1 p = -((Fz_p (p 2))ᵀ * Ly * Fz_p (p 2)) ∧
    M_B 2 p = -Lz := by
  have hx := (Fx_p_orth (p 0)).1
  have hy := (Fy_p_orth (p 1)).1
  have hBT : (B_p p)ᵀ = (Fz_p (p 2))ᵀ * (Fy_p (p 1))ᵀ * (Fx_p (p 0))ᵀ := by
    rw [B_p_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · unfold M_B; rw [dB_eq 0 p, hBT, Matrix.mul_neg]
    congr 1
    calc (Fz_p (p 2))ᵀ * (Fy_p (p 1))ᵀ * (Fx_p (p 0))ᵀ * (Fx_p (p 0) * Lx * Fy_p (p 1) * Fz_p (p 2))
        = (Fz_p (p 2))ᵀ * (Fy_p (p 1))ᵀ * ((Fx_p (p 0))ᵀ * Fx_p (p 0)) * Lx * Fy_p (p 1) * Fz_p (p 2) := by
          simp only [Matrix.mul_assoc]
      _ = (Fz_p (p 2))ᵀ * (Fy_p (p 1))ᵀ * Lx * Fy_p (p 1) * Fz_p (p 2) := by
          rw [hx, Matrix.mul_one]
  · unfold M_B; rw [dB_eq 1 p, hBT, Matrix.mul_neg]
    congr 1
    calc (Fz_p (p 2))ᵀ * (Fy_p (p 1))ᵀ * (Fx_p (p 0))ᵀ * (Fx_p (p 0) * (Fy_p (p 1) * Ly) * Fz_p (p 2))
        = (Fz_p (p 2))ᵀ * (Fy_p (p 1))ᵀ * ((Fx_p (p 0))ᵀ * Fx_p (p 0)) * (Fy_p (p 1) * Ly) * Fz_p (p 2) := by
          simp only [Matrix.mul_assoc]
      _ = (Fz_p (p 2))ᵀ * ((Fy_p (p 1))ᵀ * Fy_p (p 1)) * Ly * Fz_p (p 2) := by
          rw [hx, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Fz_p (p 2))ᵀ * Ly * Fz_p (p 2) := by rw [hy, Matrix.mul_one]
  · unfold M_B; rw [dB_eq 2 p, Matrix.mul_neg]
    have hB : (B_p p)ᵀ * B_p p = 1 := (B_p_orth p).1
    have : Fx_p (p 0) * Fy_p (p 1) * (Fz_p (p 2) * Lz) = B_p p * Lz := by
      rw [B_p_eq]; simp only [Matrix.mul_assoc]
    rw [this, ← Matrix.mul_assoc, hB, Matrix.one_mul]

lemma trace_D2 (X Y : M4) : Matrix.trace (D2 X Y) = Matrix.trace X + Matrix.trace Y := by
  simp [D2, Matrix.trace, Fintype.sum_sum_type]

lemma trace_S8_conj (X : Matrix W8 W8 ℝ) : Matrix.trace (S8 * X * S8) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, S8_sq, Matrix.one_mul]

lemma conj_Fy_Lz (t : ℝ) :
    (Fy_p t)ᵀ * Lz * Fy_p t = cos (2 * t) • Lz + sin (2 * t) • Lx := by
  have hc2 : cos (2 * t) = cos t ^ 2 - sin t ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq t]
  have hs2 : sin (2 * t) = 2 * sin t * cos t := Real.sin_two_mul t
  rw [hc2, hs2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fy_p, Fy, Ly, Lz, Lx, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.one_apply] <;> ring

lemma conj_Fy_Lx (t : ℝ) :
    (Fy_p t)ᵀ * Lx * Fy_p t = cos (2 * t) • Lx - sin (2 * t) • Lz := by
  have hc2 : cos (2 * t) = cos t ^ 2 - sin t ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq t]
  have hs2 : sin (2 * t) = 2 * sin t * cos t := Real.sin_two_mul t
  rw [hc2, hs2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fy_p, Fy, Ly, Lz, Lx, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.one_apply] <;> ring

lemma conj_Fx_Ly (t : ℝ) :
    (Fx_p t)ᵀ * Ly * Fx_p t = cos (2 * t) • Ly + sin (2 * t) • Lz := by
  have hc2 : cos (2 * t) = cos t ^ 2 - sin t ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq t]
  have hs2 : sin (2 * t) = 2 * sin t * cos t := Real.sin_two_mul t
  rw [hc2, hs2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fx_p, Fx, Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.one_apply] <;> ring

lemma conj_Fx_Lz (t : ℝ) :
    (Fx_p t)ᵀ * Lz * Fx_p t = cos (2 * t) • Lz - sin (2 * t) • Ly := by
  have hc2 : cos (2 * t) = cos t ^ 2 - sin t ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq t]
  have hs2 : sin (2 * t) = 2 * sin t * cos t := Real.sin_two_mul t
  rw [hc2, hs2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fx_p, Fx, Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.one_apply] <;> ring

lemma conj_Fx_Lx (t : ℝ) : (Fx_p t)ᵀ * Lx * Fx_p t = Lx := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fx_p, Fx, Lx, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.one_apply] <;>
    nlinarith [Real.cos_sq_add_sin_sq t]

lemma conj_Fz_Lx (t : ℝ) :
    (Fz_p t)ᵀ * Lx * Fz_p t = cos (2 * t) • Lx + sin (2 * t) • Ly := by
  have hc2 : cos (2 * t) = cos t ^ 2 - sin t ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq t]
  have hs2 : sin (2 * t) = 2 * sin t * cos t := Real.sin_two_mul t
  rw [hc2, hs2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fz_p, Fz, Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.one_apply] <;> ring

lemma conj_Fz_Ly (t : ℝ) :
    (Fz_p t)ᵀ * Ly * Fz_p t = cos (2 * t) • Ly - sin (2 * t) • Lx := by
  have hc2 : cos (2 * t) = cos t ^ 2 - sin t ^ 2 := by
    rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq t]
  have hs2 : sin (2 * t) = 2 * sin t * cos t := Real.sin_two_mul t
  rw [hc2, hs2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fz_p, Fz, Lx, Ly, Lz, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.one_apply] <;> ring

lemma conj_Fz_Lz (t : ℝ) : (Fz_p t)ᵀ * Lz * Fz_p t = Lz := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fz_p, Fz, Lz, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.one_apply] <;>
    nlinarith [Real.cos_sq_add_sin_sq t]

lemma trace_L_sq :
    Matrix.trace (Lxᵀ * Lx) = 4 ∧ Matrix.trace (Lyᵀ * Ly) = 4 ∧ Matrix.trace (Lzᵀ * Lz) = 4 ∧
    Matrix.trace (Lxᵀ * Ly) = 0 ∧ Matrix.trace (Lxᵀ * Lz) = 0 ∧
    Matrix.trace (Lyᵀ * Lx) = 0 ∧ Matrix.trace (Lyᵀ * Lz) = 0 ∧
    Matrix.trace (Lzᵀ * Lx) = 0 ∧ Matrix.trace (Lzᵀ * Ly) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Lx, Ly, Lz]; try norm_num)

lemma trace_L_triple :
    Matrix.trace (Lx * (Ly * Lz)) = -4 ∧
    Matrix.trace (Lx * (Lz * Ly)) = 4 ∧
    Matrix.trace (Lx * (Ly * Lx)) = 0 ∧
    Matrix.trace (Lx * (Lx * Ly)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Lx, Ly, Lz]; try norm_num)

lemma trace_L_triple_B :
    Matrix.trace (Lx * (Ly * Lz)) = -4 ∧
    Matrix.trace (Lx * (Lz * Ly)) = 4 ∧
    Matrix.trace (Lz * (Ly * Lz)) = 0 ∧
    Matrix.trace (Lz * (Lz * Ly)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, Lx, Ly, Lz]; try norm_num)

theorem chirality_A_eq (p : Fin 3 → ℝ) : chirality_A p = -cos (2 * p 1) := by
  obtain ⟨h0, h1, h2⟩ := M_A_eq p
  have hm0 : M_A 0 p = -Lx := h0
  have hm1 : M_A 1 p = -(cos (2 * p 0) • Ly + sin (2 * p 0) • Lz) := by rw [h1, conj_Fx_Ly]
  have hm2 : M_A 2 p = -(cos (2 * p 1) • (cos (2 * p 0) • Lz - sin (2 * p 0) • Ly) +
      sin (2 * p 1) • Lx) := by
    rw [h2]
    have e : (Fx_p (p 0))ᵀ * (Fy_p (p 1))ᵀ * Lz * Fy_p (p 1) * Fx_p (p 0) =
        (Fx_p (p 0))ᵀ * ((Fy_p (p 1))ᵀ * Lz * Fy_p (p 1)) * Fx_p (p 0) := by
      simp only [Matrix.mul_assoc]
    rw [e, conj_Fy_Lz]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      conj_Fx_Lz, conj_Fx_Lx]
  have ⟨tlx, tly, tlz, txy, txz, tyx, tyz, tzx, tzy⟩ := trace_L_sq
  have hJ : jac3 (fun j => M_A j p) =
      !![-1, 0, -sin (2 * p 1);
         0, -cos (2 * p 0), cos (2 * p 1) * sin (2 * p 0);
         0, -sin (2 * p 0), -(cos (2 * p 1) * cos (2 * p 0))] := by
    ext l j
    fin_cases l <;> fin_cases j <;>
      simp [jac3, Lbasis, hm0, hm1, hm2, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_sub,
        Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
        tlx, tly, tlz, txy, txz, tyx, tyz, tzx, tzy] <;> ring
  unfold chirality_A
  rw [hJ]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.vecHead, Matrix.vecTail, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  linear_combination -(cos (2 * p 1)) * Real.cos_sq_add_sin_sq (2 * p 0)

theorem chirality_B_eq (p : Fin 3 → ℝ) : chirality_B p = -cos (2 * p 1) := by
  obtain ⟨h0, h1, h2⟩ := M_B_eq p
  have h0' : M_B 0 p = -(cos (2 * p 1) • (cos (2 * p 2) • Lx + sin (2 * p 2) • Ly) -
      sin (2 * p 1) • Lz) := by
    rw [h0]
    have e : (Fz_p (p 2))ᵀ * (Fy_p (p 1))ᵀ * Lx * Fy_p (p 1) * Fz_p (p 2) =
        (Fz_p (p 2))ᵀ * ((Fy_p (p 1))ᵀ * Lx * Fy_p (p 1)) * Fz_p (p 2) := by
      simp only [Matrix.mul_assoc]
    rw [e, conj_Fy_Lx]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      conj_Fz_Lx, conj_Fz_Lz]
  have h1' : M_B 1 p = -(cos (2 * p 2) • Ly - sin (2 * p 2) • Lx) := by
    rw [h1, conj_Fz_Ly]
  have ⟨tlx, tly, tlz, txy, txz, tyx, tyz, tzx, tzy⟩ := trace_L_sq
  have hJ : jac3 (fun j => M_B j p) =
      !![-(cos (2 * p 1) * cos (2 * p 2)), sin (2 * p 2), 0;
         -(cos (2 * p 1) * sin (2 * p 2)), -cos (2 * p 2), 0;
         sin (2 * p 1), 0, -1] := by
    ext l j
    fin_cases l <;> fin_cases j <;>
      simp [jac3, Lbasis, h0', h1', h2, Matrix.mul_neg, Matrix.mul_add, Matrix.mul_sub,
        Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
        tlx, tly, tlz, txy, txz, tyx, tyz, tzx, tzy] <;> ring
  unfold chirality_B
  rw [hJ]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.vecHead, Matrix.vecTail, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  linear_combination -(cos (2 * p 1)) * Real.cos_sq_add_sin_sq (2 * p 2)

lemma trace_M_A_triple (p : Fin 3 → ℝ) :
    Matrix.trace (M_A 0 p * (M_A 1 p * M_A 2 p - M_A 2 p * M_A 1 p)) = 8 * cos (2 * p 1) := by
  obtain ⟨h0, h1, h2⟩ := M_A_eq p
  have hFx_orth := Fx_p_orth (p 0)
  have e0 : M_A 0 p = (Fx_p (p 0))ᵀ * (-Lx) * Fx_p (p 0) := by
    calc M_A 0 p = -Lx := h0
      _ = -((Fx_p (p 0))ᵀ * Lx * Fx_p (p 0)) := by rw [conj_Fx_Lx]
      _ = (Fx_p (p 0))ᵀ * (-Lx) * Fx_p (p 0) := by simp [Matrix.mul_neg, Matrix.neg_mul]
  have e1 : M_A 1 p = (Fx_p (p 0))ᵀ * (-Ly) * Fx_p (p 0) := by
    rw [h1]; simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have e2 : M_A 2 p = (Fx_p (p 0))ᵀ * (-((Fy_p (p 1))ᵀ * Lz * Fy_p (p 1))) * Fx_p (p 0) := by
    rw [h2]; simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hconj : ∀ X Y Z : M4,
      ((Fx_p (p 0))ᵀ * X * Fx_p (p 0)) *
        (((Fx_p (p 0))ᵀ * Y * Fx_p (p 0)) * ((Fx_p (p 0))ᵀ * Z * Fx_p (p 0)) -
         ((Fx_p (p 0))ᵀ * Z * Fx_p (p 0)) * ((Fx_p (p 0))ᵀ * Y * Fx_p (p 0))) =
      (Fx_p (p 0))ᵀ * (X * (Y * Z - Z * Y)) * Fx_p (p 0) := by
    intro X Y Z
    have hfx : Fx_p (p 0) * (Fx_p (p 0))ᵀ = 1 := hFx_orth.2
    calc ((Fx_p (p 0))ᵀ * X * Fx_p (p 0)) *
          (((Fx_p (p 0))ᵀ * Y * Fx_p (p 0)) * ((Fx_p (p 0))ᵀ * Z * Fx_p (p 0)) -
           ((Fx_p (p 0))ᵀ * Z * Fx_p (p 0)) * ((Fx_p (p 0))ᵀ * Y * Fx_p (p 0)))
        = (Fx_p (p 0))ᵀ * X * (Fx_p (p 0) * (Fx_p (p 0))ᵀ) * Y * (Fx_p (p 0) * (Fx_p (p 0))ᵀ) * Z * Fx_p (p 0) -
          (Fx_p (p 0))ᵀ * X * (Fx_p (p 0) * (Fx_p (p 0))ᵀ) * Z * (Fx_p (p 0) * (Fx_p (p 0))ᵀ) * Y * Fx_p (p 0) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Fx_p (p 0))ᵀ * (X * (Y * Z - Z * Y)) * Fx_p (p 0) := by
            rw [hfx]; simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [e0, e1, e2, hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hFx_orth.2, Matrix.one_mul]
  rw [conj_Fy_Lz]
  obtain ⟨t1, t2, t3, t4⟩ := trace_L_triple
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_neg,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul]
  rw [t1, t2, t3, t4]
  ring

lemma trace_M_B_triple (p : Fin 3 → ℝ) :
    Matrix.trace (M_B 0 p * (M_B 1 p * M_B 2 p - M_B 2 p * M_B 1 p)) = 8 * cos (2 * p 1) := by
  obtain ⟨h0, h1, h2⟩ := M_B_eq p
  have hFz_orth := Fz_p_orth (p 2)
  have e2 : M_B 2 p = (Fz_p (p 2))ᵀ * (-Lz) * Fz_p (p 2) := by
    calc M_B 2 p = -Lz := h2
      _ = -((Fz_p (p 2))ᵀ * Lz * Fz_p (p 2)) := by rw [conj_Fz_Lz]
      _ = (Fz_p (p 2))ᵀ * (-Lz) * Fz_p (p 2) := by simp [Matrix.mul_neg, Matrix.neg_mul]
  have e1 : M_B 1 p = (Fz_p (p 2))ᵀ * (-Ly) * Fz_p (p 2) := by
    rw [h1]; simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have e0 : M_B 0 p = (Fz_p (p 2))ᵀ * (-((Fy_p (p 1))ᵀ * Lx * Fy_p (p 1))) * Fz_p (p 2) := by
    rw [h0]; simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hconj : ∀ X Y Z : M4,
      ((Fz_p (p 2))ᵀ * X * Fz_p (p 2)) *
        (((Fz_p (p 2))ᵀ * Y * Fz_p (p 2)) * ((Fz_p (p 2))ᵀ * Z * Fz_p (p 2)) -
         ((Fz_p (p 2))ᵀ * Z * Fz_p (p 2)) * ((Fz_p (p 2))ᵀ * Y * Fz_p (p 2))) =
      (Fz_p (p 2))ᵀ * (X * (Y * Z - Z * Y)) * Fz_p (p 2) := by
    intro X Y Z
    have hfz : Fz_p (p 2) * (Fz_p (p 2))ᵀ = 1 := hFz_orth.2
    calc ((Fz_p (p 2))ᵀ * X * Fz_p (p 2)) *
          (((Fz_p (p 2))ᵀ * Y * Fz_p (p 2)) * ((Fz_p (p 2))ᵀ * Z * Fz_p (p 2)) -
           ((Fz_p (p 2))ᵀ * Z * Fz_p (p 2)) * ((Fz_p (p 2))ᵀ * Y * Fz_p (p 2)))
        = (Fz_p (p 2))ᵀ * X * (Fz_p (p 2) * (Fz_p (p 2))ᵀ) * Y * (Fz_p (p 2) * (Fz_p (p 2))ᵀ) * Z * Fz_p (p 2) -
          (Fz_p (p 2))ᵀ * X * (Fz_p (p 2) * (Fz_p (p 2))ᵀ) * Z * (Fz_p (p 2) * (Fz_p (p 2))ᵀ) * Y * Fz_p (p 2) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Fz_p (p 2))ᵀ * (X * (Y * Z - Z * Y)) * Fz_p (p 2) := by
            rw [hfz]; simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [e0, e1, e2, hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hFz_orth.2, Matrix.one_mul]
  rw [conj_Fy_Lx]
  obtain ⟨t1, t2, t3, t4⟩ := trace_L_triple_B
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_smul]
  rw [t1, t2, t3, t4]
  ring

theorem chirality_tick_eq_blocks (p : Fin 3 → ℝ) :
    chirality_tick p = (chirality_A p + chirality_B p) / 2 := by
  unfold chirality_tick
  rw [M_tick_eq 0 p, M_tick_eq 1 p, M_tick_eq 2 p]
  have hS : ∀ X : Matrix W8 W8 ℝ, S8 * (S8 * X) = X := fun X => by
    rw [← Matrix.mul_assoc, S8_sq, Matrix.one_mul]
  have hconj : ∀ X Y : M4, ∀ X' Y' : M4,
      (S8 * D2 X Y * S8) * (S8 * D2 X' Y' * S8) = S8 * D2 (X * X') (Y * Y') * S8 := by
    intro X Y X' Y'
    calc (S8 * D2 X Y * S8) * (S8 * D2 X' Y' * S8)
        = S8 * D2 X Y * (S8 * (S8 * D2 X' Y' * S8)) := by simp only [Matrix.mul_assoc]
      _ = S8 * D2 X Y * (D2 X' Y' * S8) := by
          have : S8 * (S8 * D2 X' Y' * S8) = D2 X' Y' * S8 := by
            calc S8 * (S8 * D2 X' Y' * S8) = S8 * (S8 * (D2 X' Y' * S8)) := by simp only [Matrix.mul_assoc]
              _ = D2 X' Y' * S8 := hS _
          rw [this]
      _ = S8 * (D2 X Y * D2 X' Y') * S8 := by simp only [Matrix.mul_assoc]
      _ = S8 * D2 (X * X') (Y * Y') * S8 := by rw [D2_mul]
  have D2_sub' : ∀ X Y X' Y' : M4, D2 X Y - D2 X' Y' = D2 (X - X') (Y - Y') := by
    intro X Y X' Y'; ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [D2]
  have hprod :
      (S8 * D2 (M_A 0 p) (M_B 0 p) * S8) *
        ((S8 * D2 (M_A 1 p) (M_B 1 p) * S8) * (S8 * D2 (M_A 2 p) (M_B 2 p) * S8) -
         (S8 * D2 (M_A 2 p) (M_B 2 p) * S8) * (S8 * D2 (M_A 1 p) (M_B 1 p) * S8)) =
      S8 * D2 (M_A 0 p * (M_A 1 p * M_A 2 p - M_A 2 p * M_A 1 p))
              (M_B 0 p * (M_B 1 p * M_B 2 p - M_B 2 p * M_B 1 p)) * S8 := by
    rw [hconj (M_A 1 p) (M_B 1 p) (M_A 2 p) (M_B 2 p),
      hconj (M_A 2 p) (M_B 2 p) (M_A 1 p) (M_B 1 p)]
    have hdiff : S8 * D2 (M_A 1 p * M_A 2 p) (M_B 1 p * M_B 2 p) * S8 -
        S8 * D2 (M_A 2 p * M_A 1 p) (M_B 2 p * M_B 1 p) * S8 =
        S8 * D2 (M_A 1 p * M_A 2 p - M_A 2 p * M_A 1 p)
                (M_B 1 p * M_B 2 p - M_B 2 p * M_B 1 p) * S8 := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, D2_sub']
    rw [hdiff, hconj]
  rw [hprod, trace_S8_conj, trace_D2, trace_M_A_triple, trace_M_B_triple,
    chirality_A_eq, chirality_B_eq]
  ring

theorem chirality_tick_eq (p : Fin 3 → ℝ) : chirality_tick p = -cos (2 * p 1) := by
  rw [chirality_tick_eq_blocks, chirality_A_eq, chirality_B_eq]; ring

/-! ### 5. Collecting theorem: `weyl_points_in_pairs` -/

/-- **Weyl points in pairs on the tower's tick (CRY-108 / CRY-636).**
1. The scalar light band (`cos ω_s = WL.F a b c 0 = WL.light`) touches `±1` on `[0, 2π)³` iff `p ∈ S8_corners = {0, π}³`
   (`8` points). At every corner `p ∈ {0, π}³`, `Vs_p (p + δ) = ±Vs_p δ` identically and `chirality_tick p = -1`,
   so `{0, π}³` alone has net chirality `-8` (not zero).
2. The full set of massless band-touching points of `CT.Vs` on `[0, 2π)³` (`CT.pp = 1`, where `cos 2θ = 1`
   in `CT.annihilator_one`) is `S32` (`32` points: `{0, π}³` plus the `24` off-axis spin-1 nodes).
   On `S32`, `chirality_tick p ∈ {1, -1}` (`16` of `+1`, `16` of `-1`) and `∑ p ∈ S32, chirality_tick p = 0`.
3. On the forward Weyl block `CT.A`, `|cos_alpha_minus p| = 1` iff `p ∈ S16 = {0, π}³ ∪ {π/2, 3π/2}³`
   (`16` points), with `chirality_A p = -1` on `{0, π}³` (`8` points), `+1` on `{π/2, 3π/2}³` (`8` points),
   and `∑ p ∈ S16, chirality_A p = 0`. -/
theorem weyl_points_in_pairs :
    (∀ p, inBZ p → (|F (p 0) (p 1) (p 2) 0| = 1 ↔ p ∈ S8_corners)) ∧
    S8_corners.card = 8 ∧
    (∀ p ∈ S8_corners, chirality_tick p = -1) ∧
    (∀ b : Fin 3 → Fin 2, ∀ δ : Fin 3 → ℝ,
      Vs_p (pt2 b + δ) = (cos (pt2 b 0) * cos (pt2 b 1) * cos (pt2 b 2)) • Vs_p δ) ∧
    (∀ p, inBZ p → (pp_p (p 0) (p 1) (p 2) = 1 ↔ p ∈ S32)) ∧
    S32.card = 32 ∧
    (∀ p ∈ S32, chirality_tick p = 1 ∨ chirality_tick p = -1) ∧
    (S32.filter (fun p => chirality_tick p = 1)).card = 16 ∧
    (S32.filter (fun p => chirality_tick p = -1)).card = 16 ∧
    (∑ p ∈ S32, chirality_tick p = 0) ∧
    (∀ p, inBZ p → (|cos_alpha_minus p| = 1 ↔ p ∈ S16)) ∧
    S16.card = 16 ∧
    (∀ p ∈ S16, chirality_A p = 1 ∨ chirality_A p = -1) ∧
    (S16.filter (fun p => chirality_A p = 1)).card = 8 ∧
    (S16.filter (fun p => chirality_A p = -1)).card = 8 ∧
    (∑ p ∈ S16, chirality_A p = 0) := by
  have hS8_card : S8_corners.card = 8 := by
    rw [S8_corners, Finset.card_image_of_injective _ pt2_inj]
    decide
  have hcos_pt2 : ∀ k : Fin 2, cos (2 * (((k : ℕ) : ℝ) * π)) = 1 := by
    intro k; fin_cases k <;> simp
  have hS8_chi : ∀ p ∈ S8_corners, chirality_tick p = -1 := by
    intro p hp
    simp only [S8_corners, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨b, rfl⟩
    rw [chirality_tick_eq, pt2, hcos_pt2 (b 1)]
  have hS32_card : S32.card = 32 := by
    rw [S32, Finset.card_image_of_injective _ pt4_inj]
    decide
  have hS32_pm : ∀ p ∈ S32, chirality_tick p = 1 ∨ chirality_tick p = -1 := by
    intro p hp
    simp only [S32, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨b, _, rfl⟩
    rw [chirality_tick_eq, pt4, cos_two_pt4 (b 1)]
    split_ifs <;> simp
  have hS32_filt1 : (S32.filter (fun p => chirality_tick p = 1)).card = 16 := by
    rw [S32, Finset.filter_image, Finset.card_image_of_injective _ pt4_inj]
    have heq : (Finset.univ.filter (fun b : Fin 3 → Fin 4 =>
        ((b 0).val + (b 1).val + (b 2).val) % 2 = 0)).filter
        (fun b => chirality_tick (pt4 b) = 1) =
        (Finset.univ.filter (fun b : Fin 3 → Fin 4 =>
          ((b 0).val + (b 1).val + (b 2).val) % 2 = 0 ∧ (b 1).val % 2 = 1)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, chirality_tick_eq, pt4,
        cos_two_pt4]
      split_ifs with h <;> constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
      · exfalso; norm_num at h2
      · omega
      · omega
      · norm_num
    rw [heq]
    decide
  have hS32_filt_neg1 : (S32.filter (fun p => chirality_tick p = -1)).card = 16 := by
    rw [S32, Finset.filter_image, Finset.card_image_of_injective _ pt4_inj]
    have heq : (Finset.univ.filter (fun b : Fin 3 → Fin 4 =>
        ((b 0).val + (b 1).val + (b 2).val) % 2 = 0)).filter
        (fun b => chirality_tick (pt4 b) = -1) =
        (Finset.univ.filter (fun b : Fin 3 → Fin 4 =>
          ((b 0).val + (b 1).val + (b 2).val) % 2 = 0 ∧ (b 1).val % 2 = 0)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, chirality_tick_eq, pt4,
        cos_two_pt4]
      split_ifs with h <;> constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
      · exact h
      · norm_num
      · exfalso; norm_num at h2
      · omega
    rw [heq]
    decide
  have hS32_sum : ∑ p ∈ S32, chirality_tick p = 0 := by
    rw [S32, Finset.sum_image (fun x _ y _ h => pt4_inj h)]
    have heq : ∀ b : Fin 3 → Fin 4, chirality_tick (pt4 b) =
        (if (b 1).val % 2 = 0 then (-1 : ℝ) else 1) := by
      intro b
      rw [chirality_tick_eq, pt4, cos_two_pt4]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl (fun b _ => heq b)]
    have hc0 : ((Finset.univ.filter (fun b : Fin 3 → Fin 4 =>
        ((b 0).val + (b 1).val + (b 2).val) % 2 = 0)).filter
        (fun b => (b 1).val % 2 = 0)).card = 16 := by decide
    have hc1 : ((Finset.univ.filter (fun b : Fin 3 → Fin 4 =>
        ((b 0).val + (b 1).val + (b 2).val) % 2 = 0)).filter
        (fun b => ¬ ((b 1).val % 2 = 0))).card = 16 := by decide
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc0, hc1]
    norm_num
  have hS16_card : S16.card = 16 := by
    rw [S16, Finset.card_union_of_disjoint disjoint_S8, hS8_card, S8_half,
      Finset.card_image_of_injective _ pt2_half_inj]
    decide
  have hchiA_corners : ∀ p ∈ S8_corners, chirality_A p = -1 := by
    intro p hp
    simp only [S8_corners, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨b, rfl⟩
    rw [chirality_A_eq, pt2, hcos_pt2 (b 1)]
  have hcos_half : ∀ k : Fin 2, cos (2 * (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * (π / 2))) = -1 := by
    intro k; fin_cases k
    · rw [show (2 : ℝ) * (((2 * 0 + 1 : ℕ) : ℝ) * (π / 2)) = π by norm_num; ring]; simp
    · rw [show (2 : ℝ) * (((2 * 1 + 1 : ℕ) : ℝ) * (π / 2)) = 2 * π + π by norm_num; ring]
      rw [cos_two_pi_add_eq]; simp
  have hchiA_half : ∀ p ∈ S8_half, chirality_A p = 1 := by
    intro p hp
    simp only [S8_half, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨b, rfl⟩
    rw [chirality_A_eq, pt2_half, hcos_half (b 1)]
    norm_num
  have hS16_pm : ∀ p ∈ S16, chirality_A p = 1 ∨ chirality_A p = -1 := by
    intro p hp
    simp only [S16, Finset.mem_union] at hp
    rcases hp with h | h
    · right; exact hchiA_corners p h
    · left; exact hchiA_half p h
  have hS16_filt1 : (S16.filter (fun p => chirality_A p = 1)).card = 8 := by
    rw [S16, Finset.filter_union, Finset.card_union_of_disjoint
      (disjoint_S8.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hf1 : S8_corners.filter (fun p => chirality_A p = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp h
      rw [hchiA_corners p hp] at h; norm_num at h
    have hf2 : S8_half.filter (fun p => chirality_A p = 1) = S8_half := by
      rw [Finset.filter_eq_self]
      exact hchiA_half
    rw [hf1, hf2, Finset.card_empty, zero_add, S8_half,
      Finset.card_image_of_injective _ pt2_half_inj]
    decide
  have hS16_filt_neg1 : (S16.filter (fun p => chirality_A p = -1)).card = 8 := by
    rw [S16, Finset.filter_union, Finset.card_union_of_disjoint
      (disjoint_S8.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hf1 : S8_corners.filter (fun p => chirality_A p = -1) = S8_corners := by
      rw [Finset.filter_eq_self]
      exact hchiA_corners
    have hf2 : S8_half.filter (fun p => chirality_A p = -1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp h
      rw [hchiA_half p hp] at h; norm_num at h
    rw [hf1, hf2, Finset.card_empty, add_zero, hS8_card]
  have hS16_sum : ∑ p ∈ S16, chirality_A p = 0 := by
    rw [S16, Finset.sum_union disjoint_S8]
    have hs1 : ∑ p ∈ S8_corners, chirality_A p = -8 := by
      rw [Finset.sum_congr rfl hchiA_corners, Finset.sum_const, hS8_card]; norm_num
    have hs2 : ∑ p ∈ S8_half, chirality_A p = 8 := by
      rw [Finset.sum_congr rfl hchiA_half, Finset.sum_const, S8_half,
        Finset.card_image_of_injective _ pt2_half_inj]
      have : (Finset.univ : Finset (Fin 3 → Fin 2)).card = 8 := by decide
      rw [this]; norm_num
    rw [hs1, hs2]; norm_num
  exact ⟨light_touching_iff, hS8_card, hS8_chi, Vs_shift_corner, pp_touching_iff,
    hS32_card, hS32_pm, hS32_filt1, hS32_filt_neg1, hS32_sum, fwd_touching_iff,
    hS16_card, hS16_pm, hS16_filt1, hS16_filt_neg1, hS16_sum⟩

end

end Physics.SpaceTime.WeylPointsInPairsOnTheTick

#print axioms Physics.SpaceTime.WeylPointsInPairsOnTheTick.weyl_points_in_pairs
