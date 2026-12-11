import Mathlib
import Physics.E8.Basic

/-!
# The pairing identities of the tick's bands (trigonometry only)

**Records:** CRY-671
**Shows:**
- `Cs_double` : `Cs (2k) = Ct k` (the two band laws are one function at doubled momentum).
- `cos_omS`, `cos_two_theta` : the defining equations hold (`cos omS = Cs`, `cos 2θ = Ct`).
- `omS_eq_two_theta_half` : `omS k = 2 theta (k/2)`; `theta_eq_half_omS_double` : `theta k = omS (2k) / 2`.
- `triplet_cos`, `triplet_sin` : `cos (2(π - θ(k/2))) = cos (omS k)`, `sin (2(π - θ(k/2))) = - sin (omS k)` (so the triplet band is `-omS` mod `2π`).
- `omS_axis` : `omS (x,0,0) = x/2` for `0 ≤ x ≤ 2π`; `theta_axis` : `theta (x,0,0) = x/2` for `0 ≤ x ≤ π` (speed exactly 1/2 on a cube axis).
**Does not show:**
- That these functions are the bands of the tick `V*` (proven in `CombinedTick.lean`, the annihilating identity, and computed in the runs); that a rigid pair of two θ-band quanta is a physical object (it is a construction of run 1688, not produced by the tick); anything about helicity content.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.PairingIdentities

open Real

noncomputable def Cs (x y z : ℝ) : ℝ := cos (x / 2) * cos (y / 2) * cos (z / 2)
noncomputable def Ct (x y z : ℝ) : ℝ := cos x * cos y * cos z
noncomputable def omS (x y z : ℝ) : ℝ := arccos (Cs x y z)
noncomputable def theta (x y z : ℝ) : ℝ := arccos (Ct x y z) / 2

/-- cos φ+ and cos φ-: the published Weyl walk and its mirror. -/
noncomputable def Cplus (x y z : ℝ) : ℝ :=
  cos (x / 2) * cos (y / 2) * cos (z / 2) - sin (x / 2) * sin (y / 2) * sin (z / 2)
noncomputable def Cminus (x y z : ℝ) : ℝ :=
  cos (x / 2) * cos (y / 2) * cos (z / 2) + sin (x / 2) * sin (y / 2) * sin (z / 2)
noncomputable def phiP (x y z : ℝ) : ℝ := arccos (Cplus x y z)
noncomputable def phiM (x y z : ℝ) : ℝ := arccos (Cminus x y z)

/-! ## 1. Doubling -/

theorem Cs_double (x y z : ℝ) : Cs (2 * x) (2 * y) (2 * z) = Ct x y z := by
  have h : ∀ t : ℝ, 2 * t / 2 = t := fun t => by ring
  simp only [Cs, Ct, h]

theorem Ct_half (x y z : ℝ) : Ct (x / 2) (y / 2) (z / 2) = Cs x y z := rfl

theorem abs_Cs_le (x y z : ℝ) : |Cs x y z| ≤ 1 := by
  unfold Cs
  rw [abs_mul, abs_mul]
  have h1 := abs_cos_le_one (x / 2)
  have h2 := abs_cos_le_one (y / 2)
  have h3 := abs_cos_le_one (z / 2)
  have := abs_nonneg (cos (x / 2)); have := abs_nonneg (cos (y / 2))
  have := abs_nonneg (cos (z / 2))
  have h12 : |cos (x / 2)| * |cos (y / 2)| ≤ 1 := by nlinarith
  nlinarith

theorem abs_Ct_le (x y z : ℝ) : |Ct x y z| ≤ 1 := by
  rw [← Cs_double]; exact abs_Cs_le _ _ _

theorem cos_omS (x y z : ℝ) : cos (omS x y z) = Cs x y z :=
  cos_arccos (abs_le.mp (abs_Cs_le x y z)).1 (abs_le.mp (abs_Cs_le x y z)).2

theorem cos_two_theta (x y z : ℝ) : cos (2 * theta x y z) = Ct x y z := by
  unfold theta
  rw [show 2 * (arccos (Ct x y z) / 2) = arccos (Ct x y z) by ring]
  exact cos_arccos (abs_le.mp (abs_Ct_le x y z)).1 (abs_le.mp (abs_Ct_le x y z)).2

/-! ## 2. The web with arccos -/

theorem omS_eq_two_theta_half (x y z : ℝ) :
    omS x y z = 2 * theta (x / 2) (y / 2) (z / 2) := by
  unfold omS theta
  rw [Ct_half]; ring

theorem theta_eq_half_omS_double (x y z : ℝ) :
    theta x y z = omS (2 * x) (2 * y) (2 * z) / 2 := by
  unfold omS theta
  rw [Cs_double]

theorem two_theta_half_eq (x y z : ℝ) :
    2 * theta (x / 2) (y / 2) (z / 2) = omS x y z := (omS_eq_two_theta_half x y z).symm

theorem triplet_cos (x y z : ℝ) :
    cos (2 * (π - theta (x / 2) (y / 2) (z / 2))) = cos (omS x y z) := by
  rw [show 2 * (π - theta (x / 2) (y / 2) (z / 2)) = 2 * π - 2 * theta (x / 2) (y / 2) (z / 2)
    by ring, cos_two_pi_sub, two_theta_half_eq]

theorem triplet_sin (x y z : ℝ) :
    sin (2 * (π - theta (x / 2) (y / 2) (z / 2))) = - sin (omS x y z) := by
  rw [show 2 * (π - theta (x / 2) (y / 2) (z / 2)) = 2 * π - 2 * theta (x / 2) (y / 2) (z / 2)
    by ring, sin_two_pi_sub, two_theta_half_eq]

theorem triplet_cos_eq_Cs (x y z : ℝ) :
    cos (2 * (π - theta (x / 2) (y / 2) (z / 2))) = Cs x y z := by
  rw [triplet_cos, cos_omS]

/-! ## 3. On a cube axis -/

theorem omS_axis (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 2 * π) : omS x 0 0 = x / 2 := by
  have : Cs x 0 0 = cos (x / 2) := by simp [Cs]
  unfold omS
  rw [this]
  exact arccos_cos (by linarith) (by linarith)

theorem theta_axis (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π) : theta x 0 0 = x / 2 := by
  have : Ct x 0 0 = cos x := by simp [Ct]
  unfold theta
  rw [this, arccos_cos h0 h1]

/-! ## 4. Small-momentum bounds -/

/-- one factor: `q = 1 - cos a` satisfies `0 ≤ q ≤ a²/2` and `|q - a²/2| ≤ (5/96) a⁴`. -/
theorem one_factor (a : ℝ) (ha : |a| ≤ 1) :
    0 ≤ 1 - cos a ∧ 1 - cos a ≤ a ^ 2 / 2 ∧ |(1 - cos a) - a ^ 2 / 2| ≤ 5 / 96 * a ^ 4 := by
  refine ⟨by linarith [cos_le_one a], by linarith [one_sub_sq_div_two_le_cos (x := a)], ?_⟩
  have h := Real.cos_bound ha
  have e : |a| ^ 4 = a ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [e] at h
  have : (1 - cos a) - a ^ 2 / 2 = -(cos a - (1 - a ^ 2 / 2)) := by ring
  rw [this, abs_neg]; linarith

/-- the product bound in half-angle variables `a,b,c`, `A = a²+b²+c²`. -/
theorem prod_bound (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    (1 - cos a * cos b * cos c) - (a ^ 2 + b ^ 2 + c ^ 2) / 2 ≤ 5 / 96 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ∧
    -((1 - cos a * cos b * cos c) - (a ^ 2 + b ^ 2 + c ^ 2) / 2)
      ≤ 17 / 96 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  obtain ⟨a0, a1, a2⟩ := one_factor a ha
  obtain ⟨b0, b1, b2⟩ := one_factor b hb
  obtain ⟨c0, c1, c2⟩ := one_factor c hc
  set p := 1 - cos a with hp
  set q := 1 - cos b with hq
  set r := 1 - cos c with hr
  have e : (1 - cos a * cos b * cos c) = p + q + r - (p * q + q * r + r * p) + p * q * r := by
    rw [hp, hq, hr]; ring
  have d : (1 - cos a * cos b * cos c) - (a ^ 2 + b ^ 2 + c ^ 2) / 2
      = (p - a ^ 2 / 2) + (q - b ^ 2 / 2) + (r - c ^ 2 / 2) - (p * q + q * r + r * p)
        + p * q * r := by rw [e]; ring
  rw [abs_le] at a2 b2 c2
  have pq0 : 0 ≤ p * q := mul_nonneg a0 b0
  have qr0 : 0 ≤ q * r := mul_nonneg b0 c0
  have rp0 : 0 ≤ r * p := mul_nonneg c0 a0
  have pqr0 : 0 ≤ p * q * r := mul_nonneg pq0 c0
  have c3 : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).mpr hc
  have r1 : r ≤ 1 := by linarith
  have pqr1 : p * q * r ≤ p * q := by nlinarith
  have pq1 : p * q ≤ a ^ 2 / 2 * (b ^ 2 / 2) := mul_le_mul a1 b1 b0 (by positivity)
  have qr1 : q * r ≤ b ^ 2 / 2 * (c ^ 2 / 2) := mul_le_mul b1 c1 c0 (by positivity)
  have rp1 : r * p ≤ c ^ 2 / 2 * (a ^ 2 / 2) := mul_le_mul c1 a1 a0 (by positivity)
  have s1 : a ^ 4 + b ^ 4 + c ^ 4 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, mul_nonneg (sq_nonneg a) (sq_nonneg b),
      mul_nonneg (sq_nonneg b) (sq_nonneg c), mul_nonneg (sq_nonneg c) (sq_nonneg a)]
  have s2 : a ^ 2 / 2 * (b ^ 2 / 2) + b ^ 2 / 2 * (c ^ 2 / 2) + c ^ 2 / 2 * (a ^ 2 / 2)
      ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 / 8 := by
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, mul_nonneg (sq_nonneg a) (sq_nonneg b),
      mul_nonneg (sq_nonneg b) (sq_nonneg c), mul_nonneg (sq_nonneg c) (sq_nonneg a),
      sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]
  rw [d]
  constructor <;> nlinarith

theorem cs_half_bound (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |(1 - cos a * cos b * cos c) - (a ^ 2 + b ^ 2 + c ^ 2) / 2|
      ≤ 1 / 5 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
  obtain ⟨h1, h2⟩ := prod_bound a b c ha hb hc
  have : 0 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := sq_nonneg _
  rw [abs_le]; constructor <;> nlinarith

/-- `|(1 - Cs k) - S/8| ≤ S²/80` for `|x|,|y|,|z| ≤ 2`. -/
theorem Cs_bound (x y z : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hz : |z| ≤ 2) :
    |(1 - Cs x y z) - (x ^ 2 + y ^ 2 + z ^ 2) / 8| ≤ 1 / 80 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by
  have h : ∀ t : ℝ, |t| ≤ 2 → |t / 2| ≤ 1 := fun t ht => by
    rw [abs_div, abs_two]; linarith
  have := cs_half_bound (x / 2) (y / 2) (z / 2) (h x hx) (h y hy) (h z hz)
  unfold Cs
  have e1 : (x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2 = (x ^ 2 + y ^ 2 + z ^ 2) / 4 := by ring
  rw [e1] at this
  have e2 : (1 - cos (x / 2) * cos (y / 2) * cos (z / 2)) - (x ^ 2 + y ^ 2 + z ^ 2) / 8
      = (1 - cos (x / 2) * cos (y / 2) * cos (z / 2)) - (x ^ 2 + y ^ 2 + z ^ 2) / 4 / 2 := by ring
  rw [e2]
  calc _ ≤ _ := this
    _ = _ := by ring

/-- `|(1 - Ct k) - S/2| ≤ S²/5` for `|x|,|y|,|z| ≤ 1` (the law at doubled momentum). -/
theorem Ct_bound (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(1 - Ct x y z) - (x ^ 2 + y ^ 2 + z ^ 2) / 2| ≤ 1 / 5 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by
  have h : ∀ t : ℝ, |t| ≤ 1 → |2 * t| ≤ 2 := fun t ht => by
    rw [abs_mul, abs_two]; linarith
  have := Cs_bound (2 * x) (2 * y) (2 * z) (h x hx) (h y hy) (h z hz)
  rw [Cs_double] at this
  have e : ((2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2) / 8 = (x ^ 2 + y ^ 2 + z ^ 2) / 2 := by ring
  rw [e] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- `|omS² - S/4| ≤ (3/80) S²` for `|x|,|y|,|z| ≤ 1`. -/
theorem omS_sq_bound (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |omS x y z ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) / 4| ≤ 3 / 80 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by
  -- half-angle variables a = x/2 etc., A = S/4 ≤ 3/4
  have hh : ∀ t : ℝ, |t| ≤ 1 → |t / 2| ≤ 1 := fun t ht => by
    rw [abs_div, abs_two]; linarith
  have hh' : ∀ t : ℝ, |t| ≤ 1 → t ^ 2 ≤ 1 := fun t ht => by
    have := sq_le_one_iff_abs_le_one t |>.mpr ht; exact this
  obtain ⟨u1, u2⟩ := prod_bound (x / 2) (y / 2) (z / 2) (hh x hx) (hh y hy) (hh z hz)
  have hS : x ^ 2 + y ^ 2 + z ^ 2 ≤ 3 := by
    linarith [hh' x hx, hh' y hy, hh' z hz]
  set A := (x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2 with hA
  have hA' : A = (x ^ 2 + y ^ 2 + z ^ 2) / 4 := by rw [hA]; ring
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hA1 : A ≤ 3 / 4 := by linarith
  set P := cos (x / 2) * cos (y / 2) * cos (z / 2) with hP
  have hCs : Cs x y z = P := rfl
  set w := omS x y z with hw
  have hw0 : 0 ≤ w := arccos_nonneg _
  have hwpi : w ≤ π := arccos_le_pi _
  have hcos : cos w = P := by rw [hw, cos_omS, hCs]
  -- upper bound for 1 - P
  have hP1 : 1 - P ≤ 3 / 8 + 5 / 96 * (9 / 16) := by
    have : A ^ 2 ≤ 9 / 16 := by nlinarith
    nlinarith
  -- w ≤ 1
  have hw1 : w ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hc := cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 1) hwpi hlt
    have hb := Real.cos_bound (x := 1) (by norm_num)
    rw [abs_le] at hb
    norm_num at hb
    rw [hcos] at hc
    linarith [hb.2]
  have hb := Real.cos_bound (x := w) (by rw [abs_of_nonneg hw0]; exact hw1)
  rw [abs_of_nonneg hw0, abs_le, hcos] at hb
  have hw21 : w ^ 2 ≤ 1 := by nlinarith
  have hw4 : w ^ 4 ≤ w ^ 2 := by nlinarith [sq_nonneg w]
  have hAA : A ^ 2 ≤ 3 / 4 * A := by nlinarith
  have hw2 : w ^ 2 ≤ 5 / 4 * A := by
    have h1 := hb.1
    linarith
  have hw42 : w ^ 4 ≤ 25 / 16 * A ^ 2 := by
    have : w ^ 4 = (w ^ 2) ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg w]
  have : |w ^ 2 - A| ≤ 3 / 5 * A ^ 2 := by
    have h1 := hb.1
    have h2 := hb.2
    rw [abs_le]; constructor <;> linarith
  have hfin : w ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) / 4 = w ^ 2 - A := by rw [hA']
  rw [hfin]
  calc _ ≤ 3 / 5 * A ^ 2 := this
    _ = _ := by rw [hA']; ring

/-- `|4 theta² - S| ≤ (3/5) S²` for `|x|,|y|,|z| ≤ 1/2`. -/
theorem theta_sq_bound (x y z : ℝ) (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) :
    |4 * theta x y z ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)| ≤ 3 / 5 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by
  have h : ∀ t : ℝ, |t| ≤ 1 / 2 → |2 * t| ≤ 1 := fun t ht => by
    rw [abs_mul, abs_two]; linarith
  have := omS_sq_bound (2 * x) (2 * y) (2 * z) (h x hx) (h y hy) (h z hz)
  rw [← show 2 * theta x y z = omS (2 * x) (2 * y) (2 * z) by
    rw [theta_eq_half_omS_double]; ring] at this
  calc _ = |(2 * theta x y z) ^ 2 - ((2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2) / 4| := by ring_nf
    _ ≤ 3 / 80 * ((2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2) ^ 2 := this
    _ = _ := by ring

/-! ## 5. The average of the two hands -/

theorem key_le_one (c1 s1 c2 s2 c3 s3 : ℝ) (h1 : c1 ^ 2 + s1 ^ 2 = 1) (h2 : c2 ^ 2 + s2 ^ 2 = 1)
    (h3 : c3 ^ 2 + s3 ^ 2 = 1) :
    (c1 * c2 * c3 - s1 * s2 * s3) * (c1 * c2 * c3 - s1 * s2 * s3) ≤ 1 := by
  have huv : (c1 * c2) ^ 2 + (s1 * s2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (c1 * s2), sq_nonneg (s1 * c2)]
  have key : (c1 * c2 * c3 - s1 * s2 * s3) * (c1 * c2 * c3 - s1 * s2 * s3)
      = ((c1 * c2) ^ 2 + (s1 * s2) ^ 2) * (c3 ^ 2 + s3 ^ 2)
        - (c1 * c2 * s3 + s1 * s2 * c3) ^ 2 := by ring
  rw [key, h3]; nlinarith [sq_nonneg (c1 * c2 * s3 + s1 * s2 * c3)]

theorem abs_Cplus_le (x y z : ℝ) : |Cplus x y z| ≤ 1 := by
  rw [abs_le_one_iff_mul_self_le_one]
  exact key_le_one _ _ _ _ _ _ (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _)

theorem abs_Cminus_le (x y z : ℝ) : |Cminus x y z| ≤ 1 := by
  rw [abs_le_one_iff_mul_self_le_one]
  have := key_le_one (cos (x / 2)) (-sin (x / 2)) (cos (y / 2)) (sin (y / 2)) (cos (z / 2))
    (sin (z / 2)) (by nlinarith [cos_sq_add_sin_sq (x / 2)]) (cos_sq_add_sin_sq _)
    (cos_sq_add_sin_sq _)
  unfold Cminus
  nlinarith [this]

theorem cos_phiP (x y z : ℝ) : cos (phiP x y z) = Cplus x y z :=
  cos_arccos (abs_le.mp (abs_Cplus_le x y z)).1 (abs_le.mp (abs_Cplus_le x y z)).2

theorem cos_phiM (x y z : ℝ) : cos (phiM x y z) = Cminus x y z :=
  cos_arccos (abs_le.mp (abs_Cminus_le x y z)).1 (abs_le.mp (abs_Cminus_le x y z)).2

/-- The average of the two hands' cosines is the scalar band's cosine (at the same momentum). -/
theorem cos_omS_eq_mean (x y z : ℝ) :
    cos (omS x y z) = (cos (phiP x y z) + cos (phiM x y z)) / 2 := by
  rw [cos_omS, cos_phiP, cos_phiM]; unfold Cs Cplus Cminus; ring

/-- The phases do not add: at `k = (π,π,π)`, `φ+(k/2) + φ-(k/2)` has cosine `-√2/2`,
while `cos omS k = 0`. -/
theorem phases_not_additive :
    cos (phiP (π / 2) (π / 2) (π / 2) + phiM (π / 2) (π / 2) (π / 2)) = -(√2 / 2) ∧
    cos (omS π π π) = 0 ∧
    cos (phiP (π / 2) (π / 2) (π / 2) + phiM (π / 2) (π / 2) (π / 2)) ≠ cos (omS π π π) := by
  have hc : cos (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring]; exact cos_pi_div_four
  have hs : sin (π / 2 / 2) = √2 / 2 := by
    rw [show π / 2 / 2 = π / 4 by ring]; exact sin_pi_div_four
  have hp : phiP (π / 2) (π / 2) (π / 2) = π / 2 := by
    have : Cplus (π / 2) (π / 2) (π / 2) = 0 := by unfold Cplus; rw [hc, hs]; ring
    unfold phiP; rw [this, arccos_zero]
  have hm : phiM (π / 2) (π / 2) (π / 2) = π / 4 := by
    have : Cminus (π / 2) (π / 2) (π / 2) = cos (π / 4) := by
      unfold Cminus; rw [hc, hs, cos_pi_div_four]
      have h2 : (√2) ^ 2 = 2 := sq_sqrt (by norm_num)
      linear_combination (√2 / 4) * h2
    unfold phiM; rw [this]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  have h1 : cos (phiP (π / 2) (π / 2) (π / 2) + phiM (π / 2) (π / 2) (π / 2)) = -(√2 / 2) := by
    rw [hp, hm, cos_add, cos_pi_div_two, sin_pi_div_two, sin_pi_div_four]; ring
  have h2 : cos (omS π π π) = 0 := by
    rw [cos_omS]; unfold Cs; rw [cos_pi_div_two]; ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have : 0 < √2 := by positivity
  linarith

/-! ## 6. The rigid pair -/

/-- The rigid pair of two θ-band quanta at half momentum each has the scalar law:
`cos (2 theta (K/2)) = Cs K`. -/
theorem rigid_pair_cos (x y z : ℝ) :
    cos (2 * theta (x / 2) (y / 2) (z / 2)) = Cs x y z := by
  rw [cos_two_theta]; rfl

theorem rigid_pair_phase (x y z : ℝ) :
    2 * theta (x / 2) (y / 2) (z / 2) = omS x y z := two_theta_half_eq x y z

end Physics.SpaceTime.PairingIdentities
