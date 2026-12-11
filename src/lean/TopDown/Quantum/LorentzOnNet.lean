import TopDown.Quantum.SpecialRelativity
import TopDown.Dynamics.Field.Tick
import TopDown.Dynamics.Body.DiracWalk

/-!
# How the net departs from special relativity, and at what order (QUA-118, EIN-119) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-126, QUA-127
**Shows:**
- `cos_four`, `field_symbol`: `1 − ccc = k²/2 − P₄/24 − Q₄/4 + R`, `|R| ≤ k⁶/40`.
- `handed_cubic`: `sss = sin x sin y sin z = xyz + R`, `|R| ≤ |xyz|·k²/5`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.LorentzOnNet

open Real

/-- Fourth-order cosine: `cos x = 1 − x²/2 + x⁴/24 + ε` with `|ε| ≤ x⁶/500` for `|x| ≤ 1`. -/
lemma cos_four {x : ℝ} (hx : |x| ≤ 1) :
    |cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 500 := by
  set h := x / 2 with hh
  have hh1 : |h| ≤ 1 / 2 := by
    rw [hh, abs_div]; norm_num; linarith
  have hb := Real.sin_bound (x := h) (by linarith)
  set e := sin h - (h - h ^ 3 / 6) with he
  have hc : cos x = 1 - 2 * sin h ^ 2 := by
    have : x = 2 * h := by rw [hh]; ring
    rw [this, Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq h]
  have hs : sin h = h - h ^ 3 / 6 + e := by rw [he]; ring
  set t := |h| with ht
  have t0 : 0 ≤ t := abs_nonneg _
  have t2 : t ≤ 1 / 2 := hh1
  have et : |e| ≤ t ^ 5 / 100 := hb
  have hA : |h - h ^ 3 / 6| ≤ t := by
    have : h - h ^ 3 / 6 = h * (1 - h ^ 2 / 6) := by ring
    rw [this, abs_mul]
    have h2 : h ^ 2 = t ^ 2 := by rw [ht, sq_abs]
    have : |1 - h ^ 2 / 6| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |h| * |1 - h ^ 2 / 6| ≤ |h| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = t := by rw [mul_one]
  have hx6 : x ^ 6 = 64 * t ^ 6 := by
    have : x = 2 * h := by rw [hh]; ring
    have h6 : h ^ 6 = t ^ 6 := by
      rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
    rw [this]; nlinarith [h6]
  have eps : cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)
      = -2 * (h ^ 6 / 36 + 2 * (h - h ^ 3 / 6) * e + e ^ 2) := by
    rw [hc, hs]; have : x = 2 * h := by rw [hh]; ring
    rw [this]; ring
  rw [eps, hx6]
  have h6 : h ^ 6 = t ^ 6 := by
    rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
  have b1 : |2 * (h - h ^ 3 / 6) * e| ≤ 2 * t * (t ^ 5 / 100) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) et (abs_nonneg _) (by positivity)
  have b2 : e ^ 2 ≤ (t ^ 5 / 100) ^ 2 := by
    have := sq_le_sq' (by linarith [abs_nonneg e, neg_abs_le e]) (le_trans (le_abs_self e) et)
    exact this
  have t6 : t ^ 10 ≤ t ^ 6 / 16 := by
    have : t ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ t0 t2 4
    have h10 : t ^ 10 = t ^ 6 * t ^ 4 := by ring
    rw [h10]; nlinarith [pow_nonneg t0 6]
  rw [abs_mul, abs_of_neg (by norm_num : (-2:ℝ) < 0), h6]
  have s1 : |t ^ 6 / 36 + 2 * (h - h ^ 3 / 6) * e + e ^ 2| ≤ t ^ 6 / 36 + 2 * t * (t ^ 5 / 100) + (t ^ 5 / 100) ^ 2 := by
    have := abs_add_three (t ^ 6 / 36) (2 * (h - h ^ 3 / 6) * e) (e ^ 2)
    have a1 : |t ^ 6 / 36| = t ^ 6 / 36 := abs_of_nonneg (by positivity)
    have a3 : |e ^ 2| = e ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [a1, a3] at this
    linarith
  have : (t ^ 5 / 100) ^ 2 ≤ t ^ 6 / 160000 := by
    have : (t ^ 5 / 100) ^ 2 = t ^ 10 / 10000 := by ring
    rw [this]; linarith
  have t6n : 0 ≤ t ^ 6 := pow_nonneg t0 6
  calc -(-2) * |t ^ 6 / 36 + 2 * (h - h ^ 3 / 6) * e + e ^ 2|
      ≤ 2 * (t ^ 6 / 36 + 2 * t * (t ^ 5 / 100) + t ^ 6 / 160000) := by
        have := (by linarith : |t ^ 6 / 36 + 2 * (h - h ^ 3 / 6) * e + e ^ 2| ≤ t ^ 6 / 36 + 2 * t * (t ^ 5 / 100) + t ^ 6 / 160000)
        nlinarith
    _ ≤ 64 * t ^ 6 / 500 := by nlinarith


/-- Per axis: `u = 1 − cos x` has `0 ≤ x²/2 − u ≤ x⁴/22` and `|u − (x²/2 − x⁴/24)| ≤ x⁶/500`. -/
lemma axis_u {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ x ^ 2 / 2 - (1 - cos x) ∧ x ^ 2 / 2 - (1 - cos x) ≤ (x ^ 2) ^ 2 / 22 ∧
      |(1 - cos x) - (x ^ 2 / 2 - x ^ 4 / 24)| ≤ x ^ 6 / 500 := by
  obtain ⟨a0, a1, -⟩ := TopDown.Quantum.SpecialRelativity.one_sub_cos hx
  have hb := cos_four hx
  have hx2 : x ^ 2 ≤ 1 := by
    have := sq_le_one_iff_abs_le_one x |>.2 hx; simpa using this
  have h6 : x ^ 6 ≤ x ^ 4 := by
    have : x ^ 6 = x ^ 4 * x ^ 2 := by ring
    rw [this]; nlinarith [pow_nonneg (sq_nonneg x) 2]
  have hb' := abs_le.1 hb
  refine ⟨by linarith, ?_, ?_⟩
  · have : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [this]; nlinarith [hb'.2, pow_nonneg (sq_nonneg x) 2]
  · have : |(1 - cos x) - (x ^ 2 / 2 - x ^ 4 / 24)| = |cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| := by
      rw [← abs_neg]; congr 1; ring
    rw [this]; exact hb

lemma pair_bound {X Y u v : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hu : 0 ≤ X / 2 - u) (hu2 : X / 2 - u ≤ X ^ 2 / 22)
    (hv : 0 ≤ Y / 2 - v) (hv2 : Y / 2 - v ≤ Y ^ 2 / 22) :
    |u * v - X * Y / 4| ≤ (X ^ 2 * Y + Y ^ 2 * X) / 44 + X ^ 2 * Y ^ 2 / 484 := by
  have e : u * v - X * Y / 4 = -((X / 2 - u) * Y / 2) - ((Y / 2 - v) * X / 2) + (X / 2 - u) * (Y / 2 - v) := by ring
  have p1 : (X / 2 - u) * Y ≤ X ^ 2 / 22 * Y := mul_le_mul_of_nonneg_right hu2 hY
  have p2 : (Y / 2 - v) * X ≤ Y ^ 2 / 22 * X := mul_le_mul_of_nonneg_right hv2 hX
  have p3 : (X / 2 - u) * (Y / 2 - v) ≤ X ^ 2 / 22 * (Y ^ 2 / 22) :=
    mul_le_mul hu2 hv2 hv (by positivity)
  have p4 : 0 ≤ (X / 2 - u) * (Y / 2 - v) := mul_nonneg hu hv
  have p5 : 0 ≤ (X / 2 - u) * Y := mul_nonneg hu hY
  have p6 : 0 ≤ (Y / 2 - v) * X := mul_nonneg hv hX
  rw [e, abs_le]; constructor <;> nlinarith

/-- **The field's symbol to fourth order.** With `k² = x²+y²+z²`, `P₄ = x⁴+y⁴+z⁴`,
`Q₄ = x²y²+x²z²+y²z²`: `1 − cos x cos y cos z = k²/2 − P₄/24 − Q₄/4 + R`, `|R| ≤ k⁶/40`
for `|x|,|y|,|z| ≤ 1`. -/
theorem field_symbol {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(1 - cos x * cos y * cos z) -
      ((x ^ 2 + y ^ 2 + z ^ 2) / 2 - (x ^ 4 + y ^ 4 + z ^ 4) / 24
        - (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 4)| ≤ (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 / 40 := by
  obtain ⟨gx0, gx1, dx⟩ := axis_u hx
  obtain ⟨gy0, gy1, dy⟩ := axis_u hy
  obtain ⟨gz0, gz1, dz⟩ := axis_u hz
  obtain ⟨ux0, ux1, -⟩ := TopDown.Quantum.SpecialRelativity.one_sub_cos hx
  obtain ⟨uy0, uy1, -⟩ := TopDown.Quantum.SpecialRelativity.one_sub_cos hy
  obtain ⟨uz0, uz1, -⟩ := TopDown.Quantum.SpecialRelativity.one_sub_cos hz
  set u := 1 - cos x with hu
  set v := 1 - cos y with hv
  set w := 1 - cos z with hw
  have key : 1 - cos x * cos y * cos z = (u + v + w) - (u * v + u * w + v * w) + u * v * w := by
    simp only [hu, hv, hw]; ring
  set X := x ^ 2 with hX
  set Y := y ^ 2 with hY
  set Z := z ^ 2 with hZ
  have hX0 : 0 ≤ X := sq_nonneg _
  have hY0 : 0 ≤ Y := sq_nonneg _
  have hZ0 : 0 ≤ Z := sq_nonneg _
  have hX1 : X ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have hY1 : Y ≤ 1 := (sq_le_one_iff_abs_le_one y).2 hy
  have hZ1 : Z ≤ 1 := (sq_le_one_iff_abs_le_one z).2 hz
  have pxy := pair_bound hX0 hY0 gx0 gx1 gy0 gy1
  have pxz := pair_bound hX0 hZ0 gx0 gx1 gz0 gz1
  have pyz := pair_bound hY0 hZ0 gy0 gy1 gz0 gz1
  have x4 : x ^ 4 = X ^ 2 := by rw [hX]; ring
  have y4 : y ^ 4 = Y ^ 2 := by rw [hY]; ring
  have z4 : z ^ 4 = Z ^ 2 := by rw [hZ]; ring
  have x6 : x ^ 6 = X ^ 3 := by rw [hX]; ring
  have y6 : y ^ 6 = Y ^ 3 := by rw [hY]; ring
  have z6 : z ^ 6 = Z ^ 3 := by rw [hZ]; ring
  rw [x6] at dx; rw [y6] at dy; rw [z6] at dz
  rw [x4] at dx; rw [y4] at dy; rw [z4] at dz
  rw [x4, y4, z4]
  have tri : u * v * w ≤ X * Y * Z / 8 := by
    have a : u * v ≤ X / 2 * (Y / 2) := mul_le_mul (by linarith) (by linarith) uy0 (by positivity)
    have : u * v * w ≤ X / 2 * (Y / 2) * (Z / 2) :=
      mul_le_mul a (by linarith) uz0 (by positivity)
    linarith
  have tri0 : 0 ≤ u * v * w := by positivity
  have dxl := abs_le.1 dx
  have dyl := abs_le.1 dy
  have dzl := abs_le.1 dz
  have pxyl := abs_le.1 pxy
  have pxzl := abs_le.1 pxz
  have pyzl := abs_le.1 pyz
  clear_value X Y Z u v w
  have m1 : X ^ 2 * Y ^ 2 ≤ X ^ 2 * Y := by
    rw [pow_two Y]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hY0 hY1) (sq_nonneg X)
  have m2 : X ^ 2 * Z ^ 2 ≤ X ^ 2 * Z := by
    rw [pow_two Z]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hZ0 hZ1) (sq_nonneg X)
  have m3 : Y ^ 2 * Z ^ 2 ≤ Y ^ 2 * Z := by
    rw [pow_two Z]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hZ0 hZ1) (sq_nonneg Y)
  have m1' : X ^ 2 * Y ^ 2 ≤ Y ^ 2 * X := by
    calc X ^ 2 * Y ^ 2 = (Y ^ 2 * X) * X := by ring
      _ ≤ (Y ^ 2 * X) * 1 := mul_le_mul_of_nonneg_left hX1 (by positivity)
      _ = Y ^ 2 * X := by ring
  have m2' : X ^ 2 * Z ^ 2 ≤ Z ^ 2 * X := by
    calc X ^ 2 * Z ^ 2 = (Z ^ 2 * X) * X := by ring
      _ ≤ (Z ^ 2 * X) * 1 := mul_le_mul_of_nonneg_left hX1 (by positivity)
      _ = Z ^ 2 * X := by ring
  have m3' : Y ^ 2 * Z ^ 2 ≤ Z ^ 2 * Y := by
    calc Y ^ 2 * Z ^ 2 = (Z ^ 2 * Y) * Y := by ring
      _ ≤ (Z ^ 2 * Y) * 1 := mul_le_mul_of_nonneg_left hY1 (by positivity)
      _ = Z ^ 2 * Y := by ring
  have mono : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ a ^ 2 * b := fun a b c ha hb hc => by positivity
  rw [key, abs_le]
  have q1 := mono X Y Z hX0 hY0 hZ0
  have q2 := mono X Z Y hX0 hZ0 hY0
  have q3 := mono Y X Z hY0 hX0 hZ0
  have q4 := mono Y Z X hY0 hZ0 hX0
  have q5 := mono Z X Y hZ0 hX0 hY0
  have q6 := mono Z Y X hZ0 hY0 hX0
  have q7 : 0 ≤ X * Y * Z := by positivity
  have q8 : 0 ≤ X ^ 3 := by positivity
  have q9 : 0 ≤ Y ^ 3 := by positivity
  have q10 : 0 ≤ Z ^ 3 := by positivity
  constructor <;> linarith

lemma sin_cube {x : ℝ} (hx : |x| ≤ 1) : |sin x - x| ≤ |x| ^ 3 / 5 := by
  have hb := Real.sin_bound hx
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := by
    have : |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
    rw [this]
    have h2 : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  have e : sin x - x = (sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6 := by ring
  have h3 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  rw [e]
  calc |(sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6| ≤ |sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := abs_sub _ _
    _ ≤ |x| ^ 5 / 100 + |x| ^ 3 / 6 := by rw [h3]; linarith
    _ ≤ |x| ^ 3 / 5 := by linarith [pow_nonneg (abs_nonneg x) 3]

/-- The handed product of sines is the product of the momenta up to relative size `k²/5`. -/
theorem handed_cubic {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |sin x * sin y * sin z - x * y * z| ≤ |x * y * z| * (x ^ 2 + y ^ 2 + z ^ 2) / 5 := by
  have a := sin_cube hx
  have b := sin_cube hy
  have c := sin_cube hz
  have sx : |sin x| ≤ |x| := Real.abs_sin_le_abs
  have sy : |sin y| ≤ |y| := Real.abs_sin_le_abs
  have sz : |sin z| ≤ |z| := Real.abs_sin_le_abs
  have e : sin x * sin y * sin z - x * y * z =
      (sin x - x) * (sin y * sin z) + x * ((sin y - y) * sin z) + (x * y) * (sin z - z) := by ring
  rw [e]
  have t1 : |(sin x - x) * (sin y * sin z)| ≤ |x| ^ 3 / 5 * (|y| * |z|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul a (mul_le_mul sy sz (abs_nonneg _) (abs_nonneg _)) (by positivity) (by positivity)
  have t2 : |x * ((sin y - y) * sin z)| ≤ |x| * (|y| ^ 3 / 5 * |z|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul b sz (abs_nonneg _) (by positivity)) (abs_nonneg _)
  have t3 : |(x * y) * (sin z - z)| ≤ (|x| * |y|) * (|z| ^ 3 / 5) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left c (by positivity)
  have hxyz : |x * y * z| = |x| * |y| * |z| := by rw [abs_mul, abs_mul]
  have sq1 : |x| ^ 2 = x ^ 2 := sq_abs x
  have sq2 : |y| ^ 2 = y ^ 2 := sq_abs y
  have sq3 : |z| ^ 2 = z ^ 2 := sq_abs z
  have tri := abs_add_three ((sin x - x) * (sin y * sin z)) (x * ((sin y - y) * sin z)) ((x * y) * (sin z - z))
  rw [hxyz]
  have : |x| ^ 3 / 5 * (|y| * |z|) + |x| * (|y| ^ 3 / 5 * |z|) + (|x| * |y|) * (|z| ^ 3 / 5)
      = |x| * |y| * |z| * (|x| ^ 2 + |y| ^ 2 + |z| ^ 2) / 5 := by ring
  rw [sq1, sq2, sq3] at this
  linarith

lemma abs_le_k {x y z : ℝ} : |x| ≤ √(x ^ 2 + y ^ 2 + z ^ 2) :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg y, sq_nonneg z])

/-- **The body's `1 − r²` to fourth order.** With `r = cos x cos y cos z + sin x sin y sin z` (the half trace of the
move, `DiracWalk.weyl_re`), `k = √(x²+y²+z²)` and `|x|,|y|,|z| ≤ 1/2`:
`1 − r² = k² − 2xyz − (k⁴ + Q₄)/3 + R`, `|R| ≤ 3k⁵`. -/
theorem body_D {x y z : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) :
    |(1 - (cos x * cos y * cos z + sin x * sin y * sin z) ^ 2) -
      ((x ^ 2 + y ^ 2 + z ^ 2) - 2 * (x * y * z)
        - ((x ^ 2 + y ^ 2 + z ^ 2) ^ 2 + (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)) / 3)|
      ≤ 3 * √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5 := by
  have hx1 : |x| ≤ 1 := by linarith
  have hy1 : |y| ≤ 1 := by linarith
  have hz1 : |z| ≤ 1 := by linarith
  have hF := field_symbol hx1 hy1 hz1
  obtain ⟨l0, l1⟩ := TopDown.Quantum.SpecialRelativity.ccc_long_wave hx1 hy1 hz1
  have hS := handed_cubic hx1 hy1 hz1
  set K2 := x ^ 2 + y ^ 2 + z ^ 2 with hK2
  have K0 : 0 ≤ K2 := by positivity
  set k := √K2 with hk
  have kk : k ^ 2 = K2 := Real.sq_sqrt K0
  have k0 : 0 ≤ k := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg y, sq_abs y]
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg z, sq_abs z]
  have k1 : k ≤ 1 := by
    rw [hk]; apply Real.sqrt_le_one.mpr; linarith
  set a := |x * y * z| with ha
  have a0 : 0 ≤ a := abs_nonneg _
  have akk : a ≤ k ^ 3 := by
    have h1 : |x| ≤ k := abs_le_k
    have h2 : |y| ≤ k := by
      have : y ^ 2 + x ^ 2 + z ^ 2 = K2 := by rw [hK2]; ring
      rw [hk, ← this]; exact abs_le_k
    have h3 : |z| ≤ k := by
      have : z ^ 2 + x ^ 2 + y ^ 2 = K2 := by rw [hK2]; ring
      rw [hk, ← this]; exact abs_le_k
    rw [ha, abs_mul, abs_mul]
    calc |x| * |y| * |z| ≤ k * k * k :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) k0) h3 (abs_nonneg _) (by positivity)
      _ = k ^ 3 := by ring
  have Sabs : |sin x * sin y * sin z| ≤ a := by
    rw [ha, abs_mul, abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _))
      Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
  set F := 1 - cos x * cos y * cos z with hFd
  set S := sin x * sin y * sin z with hSd
  set F4 := K2 / 2 - (x ^ 4 + y ^ 4 + z ^ 4) / 24 - (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 4 with hF4
  have hF' : |F - F4| ≤ K2 ^ 3 / 40 := hF
  have hFa : |F - K2 / 2| ≤ K2 ^ 2 / 4 := by
    rw [abs_le]; constructor <;> linarith
  have hD : (1 - (cos x * cos y * cos z + S) ^ 2) -
      (K2 - 2 * (x * y * z) - (K2 ^ 2 + (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)) / 3)
      = 2 * (F - F4) - 2 * (S - x * y * z) - (F - K2 / 2) * (F + K2 / 2) - S ^ 2 + 2 * F * S := by
    rw [hFd, hF4, hK2]; ring
  rw [hD]
  clear_value F S F4 a k K2
  have b1 : |2 * (F - F4)| ≤ 2 * (K2 ^ 3 / 40) := by
    rw [abs_mul]; norm_num; linarith
  have b2 : |2 * (S - x * y * z)| ≤ 2 * (a * K2 / 5) := by
    rw [abs_mul]; norm_num; exact hS
  have hK2le : K2 ≤ 3 / 4 := by rw [hK2]; linarith
  have F0 : 0 ≤ F := by nlinarith [K0, hK2le]
  have F1 : F ≤ K2 / 2 := by linarith
  have b3 : |(F - K2 / 2) * (F + K2 / 2)| ≤ K2 ^ 2 / 4 * K2 := by
    rw [abs_mul]
    refine mul_le_mul hFa ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by linarith)]; linarith
  have b4 : |S ^ 2| ≤ a ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) Sabs 2
  have b5 : |2 * F * S| ≤ K2 * a := by
    have e1 : |2 * F * S| = 2 * F * |S| := by
      rw [abs_mul, abs_mul, abs_of_nonneg F0]; norm_num
    rw [e1]
    have := mul_le_mul F1 Sabs (abs_nonneg _) (by linarith)
    linarith
  have d : ∀ p q r s t : ℝ, |p - q - r - s + t| ≤ |p| + |q| + |r| + |s| + |t| := by
    intro p q r s t
    calc |p - q - r - s + t| = |p - q - r - s - -t| := by ring_nf
      _ ≤ |p - q - r| + |s| + |t| := by
          have h1 := abs_sub (p - q - r - s) (-t); have h2 := abs_sub (p - q - r) s
          rw [abs_neg] at h1; linarith
      _ ≤ _ := by
          have h3 := abs_sub (p - q) r; have h4 := abs_sub p q; linarith
  refine le_trans (d _ _ _ _ _) ?_
  have hk6 : k ^ 6 ≤ k ^ 5 := by
    calc k ^ 6 = k ^ 5 * k := by ring
      _ ≤ k ^ 5 * 1 := mul_le_mul_of_nonneg_left k1 (pow_nonneg k0 5)
      _ = k ^ 5 := by ring
  have a2 : a ^ 2 ≤ k ^ 6 := by
    calc a ^ 2 ≤ (k ^ 3) ^ 2 := pow_le_pow_left₀ a0 akk 2
      _ = k ^ 6 := by ring
  have ak : a * K2 ≤ k ^ 5 := by
    rw [← kk]; calc a * k ^ 2 ≤ k ^ 3 * k ^ 2 := mul_le_mul_of_nonneg_right akk (by positivity)
      _ = k ^ 5 := by ring
  have K3 : K2 ^ 3 = k ^ 6 := by rw [← kk]; ring
  have K2' : K2 ^ 2 / 4 * K2 = k ^ 6 / 4 := by rw [← kk]; ring
  have k5 : 0 ≤ k ^ 5 := pow_nonneg k0 5
  linarith [b1, b2, b3, b4, b5, K3, K2', ak, a2, hk6]

/-- **From `1 − cos` to the phase.** If `cos E = 1 − G` and `|E| ≤ 1` then `E² = 2G + G²/3 + R`, `|R| ≤ G³/4`. -/
theorem phase_sq {E G : ℝ} (hE : |E| ≤ 1) (hG : cos E = 1 - G) :
    |E ^ 2 - 2 * G - G ^ 2 / 3| ≤ G ^ 3 / 4 := by
  have hb := cos_four hE
  obtain ⟨g0, -, -⟩ := TopDown.Quantum.SpecialRelativity.one_sub_cos hE
  have G0 : 0 ≤ G := by linarith
  set y := E ^ 2 with hy
  have y0 : 0 ≤ y := sq_nonneg _
  have y1 : y ≤ 1 := (sq_le_one_iff_abs_le_one E).2 hE
  have h4 : E ^ 4 = y ^ 2 := by rw [hy]; ring
  have h6 : E ^ 6 = y ^ 3 := by rw [hy]; ring
  rw [h4, h6] at hb
  set ε := cos E - (1 - y / 2 + y ^ 2 / 24) with hε
  have hε' := abs_le.1 hb
  have key : y = 2 * G + y ^ 2 / 12 + 2 * ε := by rw [hε]; linarith
  clear_value ε y
  have y2 : y ^ 2 ≤ y := by nlinarith
  have y3 : y ^ 3 ≤ y := by nlinarith [pow_nonneg y0 2]
  have ys : y ≤ 11 / 5 * G := by nlinarith [hε'.1, hε'.2]
  have yG : |y - 2 * G| ≤ 11 / 25 * G ^ 2 := by
    have e : y - 2 * G = y ^ 2 / 12 + 2 * ε := by linarith
    have y2G : y ^ 2 ≤ (11 / 5 * G) ^ 2 := pow_le_pow_left₀ y0 ys 2
    have y3G : y ^ 3 ≤ y ^ 2 := by nlinarith
    rw [e, abs_le]; constructor <;> nlinarith [hε'.1, hε'.2]
  have y3G : y ^ 3 ≤ (11 / 5 * G) ^ 3 := pow_le_pow_left₀ y0 ys 3
  have e2 : y - 2 * G - G ^ 2 / 3 = (y - 2 * G) * (y + 2 * G) / 12 + 2 * ε := by
    have : y ^ 2 = (y - 2 * G) * (y + 2 * G) + 4 * G ^ 2 := by ring
    nlinarith
  rw [e2]
  have yG' := abs_le.1 yG
  have prod : |(y - 2 * G) * (y + 2 * G)| ≤ 11 / 25 * G ^ 2 * (21 / 5 * G) := by
    rw [abs_mul]
    exact mul_le_mul yG (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _) (by positivity)
  have pa := abs_le.1 prod
  have G3 : 0 ≤ G ^ 3 := pow_nonneg G0 3
  rw [abs_le]; constructor <;> nlinarith [hε'.1, hε'.2]

/-- **The field's waves** (`Tick.plane_wave`: `cos ω = csym q`): `ω² = k² − Q₄/3 + R`, `|R| ≤ k⁶/5`, for
`|x|,|y|,|z| ≤ 1/2` and the branch `|ω| ≤ 1`. There is no term of order three, and the term of order four,
`−Q₄/3 = −(x²y²+x²z²+y²z²)/3`, is zero exactly on the axes. -/
theorem field_omega {x y z ω : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2)
    (hω : |ω| ≤ 1) (hc : cos ω = cos x * cos y * cos z) :
    |ω ^ 2 - ((x ^ 2 + y ^ 2 + z ^ 2) - (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 3)|
      ≤ (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 / 5 := by
  have hx1 : |x| ≤ 1 := by linarith
  have hy1 : |y| ≤ 1 := by linarith
  have hz1 : |z| ≤ 1 := by linarith
  have hF := field_symbol hx1 hy1 hz1
  obtain ⟨l0, l1⟩ := TopDown.Quantum.SpecialRelativity.ccc_long_wave hx1 hy1 hz1
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg y, sq_abs y]
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg z, sq_abs z]
  have hph := phase_sq (E := ω) (G := 1 - cos x * cos y * cos z) hω (by rw [hc]; ring)
  set K2 := x ^ 2 + y ^ 2 + z ^ 2 with hK2
  have K0 : 0 ≤ K2 := by positivity
  have hK2le : K2 ≤ 3 / 4 := by rw [hK2]; linarith
  set F := 1 - cos x * cos y * cos z with hFd
  set F4 := K2 / 2 - (x ^ 4 + y ^ 4 + z ^ 4) / 24 - (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 4 with hF4
  set Q := x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 with hQ
  have hF' : |F - F4| ≤ K2 ^ 3 / 40 := hF
  have F0 : 0 ≤ F := by nlinarith [K0, hK2le]
  have F1 : F ≤ K2 / 2 := by linarith
  have hFa : |F - K2 / 2| ≤ K2 ^ 2 / 4 := by rw [abs_le]; constructor <;> linarith
  have e : ω ^ 2 - (K2 - Q / 3) = (ω ^ 2 - 2 * F - F ^ 2 / 3) + 2 * (F - F4)
      + ((F - K2 / 2) * (F + K2 / 2)) / 3 := by
    rw [hF4, hQ, hK2]; ring
  clear_value F F4 Q K2
  have b3 : |(F - K2 / 2) * (F + K2 / 2)| ≤ K2 ^ 2 / 4 * K2 := by
    rw [abs_mul]
    refine mul_le_mul hFa ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by linarith)]; linarith
  have F3 : F ^ 3 ≤ (K2 / 2) ^ 3 := pow_le_pow_left₀ F0 F1 3
  have h1 := abs_le.1 hph
  have h2 := abs_le.1 hF'
  have h3 := abs_le.1 b3
  rw [e, abs_le]; constructor <;> nlinarith [pow_nonneg K0 3]

/-- **Light as the massless body** (`cos E = r` with `r = ccc + sss`, the walk at rest mass zero and light at one
link a tick): `E² = k² − 2xyz − Q₄/3 + R`, `|R| ≤ 3k⁵` with `k = √(x²+y²+z²)`, for `|x|,|y|,|z| ≤ 1/2`,
`|E| ≤ 1`. The first departure is the handed cubic `−2xyz`, relative size `k`, not `k²`. -/
theorem light_E {x y z E : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2)
    (hE : |E| ≤ 1) (hc : cos E = cos x * cos y * cos z + sin x * sin y * sin z) :
    |E ^ 2 - ((x ^ 2 + y ^ 2 + z ^ 2) - 2 * (x * y * z)
        - (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 3)|
      ≤ 3 * √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5 := by
  have hx1 : |x| ≤ 1 := by linarith
  have hy1 : |y| ≤ 1 := by linarith
  have hz1 : |z| ≤ 1 := by linarith
  have hF := field_symbol hx1 hy1 hz1
  obtain ⟨l0, l1⟩ := TopDown.Quantum.SpecialRelativity.ccc_long_wave hx1 hy1 hz1
  have hS := handed_cubic hx1 hy1 hz1
  have hph := phase_sq (E := E) (G := (1 - cos x * cos y * cos z) - sin x * sin y * sin z) hE
    (by rw [hc]; ring)
  set K2 := x ^ 2 + y ^ 2 + z ^ 2 with hK2
  have K0 : 0 ≤ K2 := by positivity
  set k := √K2 with hk
  have kk : k ^ 2 = K2 := Real.sq_sqrt K0
  have k0 : 0 ≤ k := Real.sqrt_nonneg _
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg y, sq_abs y]
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg z, sq_abs z]
  have hK2le : K2 ≤ 3 / 4 := by rw [hK2]; linarith
  have k1 : k ≤ 1 := by rw [hk]; apply Real.sqrt_le_one.mpr; linarith
  set a := |x * y * z| with ha
  have a0 : 0 ≤ a := abs_nonneg _
  have akk : a ≤ k ^ 3 := by
    have h1 : |x| ≤ k := abs_le_k
    have h2 : |y| ≤ k := by
      have : y ^ 2 + x ^ 2 + z ^ 2 = K2 := by rw [hK2]; ring
      rw [hk, ← this]; exact abs_le_k
    have h3 : |z| ≤ k := by
      have : z ^ 2 + x ^ 2 + y ^ 2 = K2 := by rw [hK2]; ring
      rw [hk, ← this]; exact abs_le_k
    rw [ha, abs_mul, abs_mul]
    calc |x| * |y| * |z| ≤ k * k * k :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) k0) h3 (abs_nonneg _) (by positivity)
      _ = k ^ 3 := by ring
  have Sabs : |sin x * sin y * sin z| ≤ a := by
    rw [ha, abs_mul, abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _))
      Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
  set F := 1 - cos x * cos y * cos z with hFd
  set S := sin x * sin y * sin z with hSd
  set F4 := K2 / 2 - (x ^ 4 + y ^ 4 + z ^ 4) / 24 - (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2) / 4 with hF4
  set Q := x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 with hQ
  set xyz := x * y * z with hxyz
  have hF' : |F - F4| ≤ K2 ^ 3 / 40 := hF
  have hq : K2 ^ 2 / 4 ≤ K2 / 2 := by nlinarith only [K0, hK2le]
  have F0 : 0 ≤ F := by linarith only [l1, hq, hFd]
  have F1 : F ≤ K2 / 2 := by linarith only [l0, hFd]
  have hFa : |F - K2 / 2| ≤ K2 ^ 2 / 4 := by
    rw [abs_le]; constructor <;> linarith only [l0, l1, hFd]
  have e : E ^ 2 - (K2 - 2 * xyz - Q / 3) = (E ^ 2 - 2 * (F - S) - (F - S) ^ 2 / 3)
      + 2 * (F - F4) - 2 * (S - xyz) + (((F - S) - K2 / 2) * ((F - S) + K2 / 2)) / 3 := by
    rw [hF4, hQ, hK2]; ring
  clear_value F S F4 Q xyz K2 a k
  have Sl := abs_le.1 Sabs
  have GK : F - S ≤ 3 / 2 * k ^ 2 := by
    have : a ≤ k ^ 2 := by
      calc a ≤ k ^ 3 := akk
        _ ≤ k ^ 2 * 1 := by
          have : k ^ 3 = k ^ 2 * k := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left k1 (by positivity)
        _ = k ^ 2 := by ring
    linarith
  have G0 : 0 ≤ F - S := by
    have := TopDown.Quantum.SpecialRelativity.one_sub_cos hE
    have h := this.1; rw [hc] at h; linarith
  have G3 : (F - S) ^ 3 ≤ (3 / 2 * k ^ 2) ^ 3 := pow_le_pow_left₀ G0 GK 3
  have b3 : |(((F - S) - K2 / 2) * ((F - S) + K2 / 2))| ≤ (K2 ^ 2 / 4 + a) * (K2 + a) := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · have : (F - S) - K2 / 2 = (F - K2 / 2) - S := by ring
      rw [this]
      calc |(F - K2 / 2) - S| ≤ |F - K2 / 2| + |S| := abs_sub _ _
        _ ≤ _ := by linarith
    · rw [abs_le]; constructor <;> linarith
  have K3 : K2 ^ 3 = k ^ 6 := by rw [← kk]; ring
  have hk6 : k ^ 6 ≤ k ^ 5 := by
    calc k ^ 6 = k ^ 5 * k := by ring
      _ ≤ k ^ 5 * 1 := mul_le_mul_of_nonneg_left k1 (pow_nonneg k0 5)
      _ = k ^ 5 := by ring
  have hk7 : k ^ 7 ≤ k ^ 5 := by
    calc k ^ 7 = k ^ 5 * k ^ 2 := by ring
      _ ≤ k ^ 5 * 1 := mul_le_mul_of_nonneg_left (by nlinarith only [k0, k1]) (pow_nonneg k0 5)
      _ = k ^ 5 := by ring
  have b3' : (K2 ^ 2 / 4 + a) * (K2 + a) ≤ 5 / 2 * k ^ 5 := by
    rw [← kk]
    have h1 : a * k ^ 2 ≤ k ^ 5 := by
      calc a * k ^ 2 ≤ k ^ 3 * k ^ 2 := mul_le_mul_of_nonneg_right akk (by positivity)
        _ = k ^ 5 := by ring
    have h2 : a * a ≤ k ^ 6 := by
      calc a * a ≤ k ^ 3 * k ^ 3 := mul_le_mul akk akk a0 (by positivity)
        _ = k ^ 6 := by ring
    have h3 : (k ^ 2) ^ 2 / 4 * a ≤ k ^ 7 / 4 := by
      calc (k ^ 2) ^ 2 / 4 * a ≤ (k ^ 2) ^ 2 / 4 * k ^ 3 := mul_le_mul_of_nonneg_left akk (by positivity)
        _ = k ^ 7 / 4 := by ring
    linarith only [h1, h2, h3, hk6, hk7]
  have hak : a * K2 ≤ k ^ 5 := by
    rw [← kk]; calc a * k ^ 2 ≤ k ^ 3 * k ^ 2 := mul_le_mul_of_nonneg_right akk (by positivity)
      _ = k ^ 5 := by ring
  have k5 : 0 ≤ k ^ 5 := pow_nonneg k0 5
  have c1 : |E ^ 2 - 2 * (F - S) - (F - S) ^ 2 / 3| ≤ 27 / 32 * k ^ 5 := by
    have : (F - S) ^ 3 / 4 ≤ 27 / 32 * k ^ 6 := by
      have : (3 / 2 * k ^ 2) ^ 3 = 27 / 8 * k ^ 6 := by ring
      linarith only [G3, this]
    linarith only [hph, this, hk6, k5]
  have c2 : |2 * (F - F4)| ≤ 1 / 20 * k ^ 5 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hF', K3, hk6, k5]
  have c3 : |2 * (S - xyz)| ≤ 2 / 5 * k ^ 5 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hS, hak]
  have c4 : |(((F - S) - K2 / 2) * ((F - S) + K2 / 2)) / 3| ≤ 5 / 6 * k ^ 5 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3), div_le_iff₀ (by norm_num)]
    linarith only [b3, b3']
  rw [e]
  have t := abs_add_three (E ^ 2 - 2 * (F - S) - (F - S) ^ 2 / 3 + 2 * (F - F4) - 2 * (S - xyz)) (0:ℝ) 0
  have d5 : ∀ p q r s : ℝ, |p + q - r + s| ≤ |p| + |q| + |r| + |s| := by
    intro p q r s
    have h1 := abs_add_le (p + q - r) s
    have h2 := abs_sub (p + q) r
    have h3 := abs_add_le p q
    linarith
  refine le_trans (d5 _ _ _ _) ?_
  linarith only [c1, c2, c3, c4, k5]

/-! ## The same statements on the map's own objects, and the shape of the departures -/

/-- The field's symbol is `cos x cos y cos z` (the map's `Tick.csym`). -/
lemma csym_eq (p : Fin 3 → ℝ) :
    TopDown.Dynamics.Field.Tick.csym p = cos (p 0) * cos (p 1) * cos (p 2) := by
  simp [TopDown.Dynamics.Field.Tick.csym, Fin.prod_univ_three]

/-- **Waves of the field** (`Tick.plane_wave`: `cos ω = csym q`) on the map's momenta `p : Fin 3 → ℝ`. -/
theorem field_omega_net (p : Fin 3 → ℝ) (hp : ∀ i, |p i| ≤ 1 / 2) (ω : ℝ) (hω : |ω| ≤ 1)
    (hc : cos ω = TopDown.Dynamics.Field.Tick.csym p) :
    |ω ^ 2 - ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
        - (p 0 ^ 2 * p 1 ^ 2 + p 0 ^ 2 * p 2 ^ 2 + p 1 ^ 2 * p 2 ^ 2) / 3)|
      ≤ (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ^ 3 / 5 := by
  rw [csym_eq] at hc
  exact field_omega (hp 0) (hp 1) (hp 2) hω hc

/-- **Light as the massless walk** (`cos E = r`, `r = (weyl p).re`, `DiracWalk.weyl_re`) on the map's momenta. -/
theorem light_E_net (p : Fin 3 → ℝ) (hp : ∀ i, |p i| ≤ 1 / 2) (E : ℝ) (hE : |E| ≤ 1)
    (hc : cos E = (TopDown.Dynamics.Body.DiracWalk.weyl p).re) :
    |E ^ 2 - ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) - 2 * (p 0 * p 1 * p 2)
        - (p 0 ^ 2 * p 1 ^ 2 + p 0 ^ 2 * p 2 ^ 2 + p 1 ^ 2 * p 2 ^ 2) / 3)|
      ≤ 3 * √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ^ 5 := by
  rw [TopDown.Dynamics.Body.DiracWalk.weyl_re] at hc
  exact light_E (hp 0) (hp 1) (hp 2) hE hc

/-- **The body, with mass, in the exact form.** The map's law (`DiracWalk.dirac3_dispersion` with `θ = 0`, the
two angles equal: light at one link a tick) in terms of `sin E` reads `sin² E − sin² μ = cos² μ · (1 − r²)`. All of
the departure from special relativity is in `1 − r²`, whose expansion is `body_D`. -/
theorem body_sin (μ E r : ℝ) (h : sin E ^ 2 = sin μ ^ 2 * r ^ 2 + 1 * (1 - r ^ 2)) :
    sin E ^ 2 - sin μ ^ 2 = cos μ ^ 2 * (1 - r ^ 2) := by
  have := Real.sin_sq_add_cos_sq μ
  nlinarith

/-- With the expansion: `sin² E − sin² μ = cos² μ·(k² − 2xyz − (k⁴+Q₄)/3) + R`, `|R| ≤ 3k⁵`. -/
theorem body_sin_expansion {x y z μ E : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2)
    (h : sin E ^ 2 = sin μ ^ 2 * (cos x * cos y * cos z + sin x * sin y * sin z) ^ 2
      + 1 * (1 - (cos x * cos y * cos z + sin x * sin y * sin z) ^ 2)) :
    |(sin E ^ 2 - sin μ ^ 2) - cos μ ^ 2 * ((x ^ 2 + y ^ 2 + z ^ 2) - 2 * (x * y * z)
        - ((x ^ 2 + y ^ 2 + z ^ 2) ^ 2 + (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)) / 3)|
      ≤ 3 * √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5 := by
  rw [body_sin μ E _ h]
  have hD := body_D hx hy hz
  have e : cos μ ^ 2 * (1 - (cos x * cos y * cos z + sin x * sin y * sin z) ^ 2) -
      cos μ ^ 2 * ((x ^ 2 + y ^ 2 + z ^ 2) - 2 * (x * y * z)
        - ((x ^ 2 + y ^ 2 + z ^ 2) ^ 2 + (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)) / 3)
      = cos μ ^ 2 * ((1 - (cos x * cos y * cos z + sin x * sin y * sin z) ^ 2) -
        ((x ^ 2 + y ^ 2 + z ^ 2) - 2 * (x * y * z)
        - ((x ^ 2 + y ^ 2 + z ^ 2) ^ 2 + (x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2)) / 3)) := by ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have c1 : cos μ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq μ, sq_nonneg (sin μ)]
  have : 0 ≤ 3 * √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5 := by positivity
  calc cos μ ^ 2 * _ ≤ 1 * (3 * √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5) :=
        mul_le_mul c1 hD (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- **The anisotropic quartic is a sum of squares, between zero and a third of `k⁴`.**
`Q₄ = x²y²+x²z²+y²z²` has `0 ≤ Q₄ ≤ k⁴/3`; it is zero exactly when at most one component is not zero (an axis),
and equal to `k⁴/3` on the body diagonals. So along an axis the field's `ω² = k²` is exact to this order, and the
largest relative slowing is `k²/9` in `ω²`, along a body diagonal. -/
theorem Q4_bounds (x y z : ℝ) :
    0 ≤ x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 ∧
      x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 ≤ (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 / 3 := by
  constructor
  · positivity
  · nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x ^ 2 - z ^ 2), sq_nonneg (y ^ 2 - z ^ 2)]

theorem Q4_zero_iff (x y z : ℝ) :
    x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 = 0 ↔ (x * y = 0 ∧ x * z = 0 ∧ y * z = 0) := by
  constructor
  · intro h
    have a : 0 ≤ x ^ 2 * y ^ 2 := by positivity
    have b : 0 ≤ x ^ 2 * z ^ 2 := by positivity
    have c : 0 ≤ y ^ 2 * z ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have : (x * y) ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    · have : (x * z) ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    · have : (y * z) ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (by norm_num) |>.1 this
  · rintro ⟨a, b, c⟩
    have : x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 = (x * y) ^ 2 + (x * z) ^ 2 + (y * z) ^ 2 := by ring
    rw [this, a, b, c]; norm_num

/-- On a body diagonal `x = y = z = a`: `K₂ = 3a²`, `Q₄ = 3a⁴ = K₂²/3`. So `ω² = 3a² − a⁴` to the order shown. -/
theorem field_diagonal {a ω : ℝ} (ha : |a| ≤ 1 / 2) (hω : |ω| ≤ 1)
    (hc : cos ω = cos a * cos a * cos a) :
    |ω ^ 2 - (3 * a ^ 2 - a ^ 4)| ≤ 27 * a ^ 6 / 5 := by
  have := field_omega ha ha ha hω hc
  have e1 : a ^ 2 + a ^ 2 + a ^ 2 = 3 * a ^ 2 := by ring
  have e2 : (a ^ 2 * a ^ 2 + a ^ 2 * a ^ 2 + a ^ 2 * a ^ 2) / 3 = a ^ 4 := by ring
  rw [e1, e2] at this
  have e3 : (3 * a ^ 2) ^ 3 / 5 = 27 * a ^ 6 / 5 := by ring
  rw [e3] at this
  exact this

/-- **The handed part is odd, everything else is even.** `r(−p) = ccc − sss` while `r(p) = ccc + sss`, so
`r(p)² − r(−p)² = 4·ccc·sss`; and `sss = 0` whenever one component is `0` (or a multiple of `π`). -/
theorem handed_odd (x y z : ℝ) :
    (cos x * cos y * cos z + sin x * sin y * sin z) ^ 2 -
      (cos (-x) * cos (-y) * cos (-z) + sin (-x) * sin (-y) * sin (-z)) ^ 2
      = 4 * (cos x * cos y * cos z) * (sin x * sin y * sin z) := by
  simp only [cos_neg, sin_neg]; ring

theorem handed_zero_of_axis {x y z : ℝ} (h : x = 0 ∨ y = 0 ∨ z = 0) :
    sin x * sin y * sin z = 0 := by
  rcases h with h | h | h <;> simp [h]

/-- **The field and light, compared** (`field_omega`, `light_E`): for the same momentum, light as the massless
walk and the field's wave differ by `E² − ω² = −2xyz`, up to `4k⁵`. -/
theorem field_vs_light {x y z ω E : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) (hz : |z| ≤ 1 / 2)
    (hω : |ω| ≤ 1) (hE : |E| ≤ 1)
    (hcω : cos ω = cos x * cos y * cos z)
    (hcE : cos E = cos x * cos y * cos z + sin x * sin y * sin z) :
    |(E ^ 2 - ω ^ 2) + 2 * (x * y * z)| ≤ 4 * √(x ^ 2 + y ^ 2 + z ^ 2) ^ 5 := by
  have h1 := light_E hx hy hz hE hcE
  have h2 := field_omega hx hy hz hω hcω
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
  have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg y, sq_abs y]
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg z, sq_abs z]
  set K2 := x ^ 2 + y ^ 2 + z ^ 2 with hK2
  have K0 : 0 ≤ K2 := by positivity
  have hK2le : K2 ≤ 3 / 4 := by rw [hK2]; linarith
  set k := √K2 with hk
  have kk : k ^ 2 = K2 := Real.sq_sqrt K0
  have k0 : 0 ≤ k := Real.sqrt_nonneg _
  have k1 : k ≤ 1 := by rw [hk]; apply Real.sqrt_le_one.mpr; linarith
  have K3 : K2 ^ 3 = k ^ 6 := by rw [← kk]; ring
  have hk6 : k ^ 6 ≤ k ^ 5 := by
    calc k ^ 6 = k ^ 5 * k := by ring
      _ ≤ k ^ 5 * 1 := mul_le_mul_of_nonneg_left k1 (pow_nonneg k0 5)
      _ = k ^ 5 := by ring
  have k5 : 0 ≤ k ^ 5 := pow_nonneg k0 5
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 h2
  rw [abs_le]; constructor <;> nlinarith only [a1.1, a1.2, a2.1, a2.2, K3, hk6, k5]

/-- **The corners where `sin = 0` (momenta `0` or `π` on each axis): `1 − r² = 0`.** These are the points where a
body has the energy of one at rest, whatever the direction. Modulo the walk's half turns in two coordinates these are
the particle itself and the point at quasi-energy `π`; the doubler of the other hand, `(π/2)³`, is not a corner (MAT-119). -/
theorem corners_D {x y z : ℝ} (hx : sin x = 0) (hy : sin y = 0) (hz : sin z = 0) :
    1 - (cos x * cos y * cos z + sin x * sin y * sin z) ^ 2 = 0 := by
  have cx : cos x ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq x]
  have cy : cos y ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq y]
  have cz : cos z ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq z]
  rw [hx]
  have : (cos x * cos y * cos z + 0 * sin y * sin z) ^ 2 = cos x ^ 2 * cos y ^ 2 * cos z ^ 2 := by ring
  rw [this, cx, cy, cz]; norm_num

end TopDown.Quantum.LorentzOnNet

