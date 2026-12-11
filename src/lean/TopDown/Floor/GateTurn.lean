import Mathlib
import TopDown.Floor.Twist
import TopDown.Horizon.MirrorIsSignFlip

/-!
# The wall's complex turn built from nodes: the quarter turn, exactly (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-254, BOT-255, BOT-256, BOT-257
**Shows:**
- Formalises top-down statements including sgnR_one, sgnR_zero, zmod2_cases, one_add_one_z2, sgnR_add, sgnR_sq.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Our question, whether the chronon at the horizon (BOT-241) is the seam, is not answered: what in the machine carries the rapidity's imaginary part is open; whether a stream of a place's ticks could run the ring of two is untested;.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.GateTurn

open Complex TopDown.Floor.Twist

/-! ## Signs and amounts -/

/-- A bit read as a sign: nought is `+1`, one is `−1`. -/
def sgnR (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem sgnR_one : sgnR 1 = -1 := by
  have : (1 : ZMod 2) ≠ 0 := by decide
  simp [sgnR, this]
theorem sgnR_zero : sgnR 0 = 1 := by simp [sgnR]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma one_add_one_z2 : (1 : ZMod 2) + 1 = 0 := by decide

theorem sgnR_add (a b : ZMod 2) : sgnR (a + b) = sgnR a * sgnR b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgnR_zero, sgnR_one, one_add_one_z2]

theorem sgnR_sq (a : ZMod 2) : sgnR a * sgnR a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgnR_zero, sgnR_one]

theorem abs_sgnR (a : ZMod 2) : |sgnR a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgnR_zero, sgnR_one]

/-- An amount read from a real wire `w 0` and an imaginary wire `w 1`. -/
noncomputable def amt (w : Fin 2 → ZMod 2) : ℂ := (sgnR (w 0) : ℂ) + (sgnR (w 1) : ℂ) * I

lemma sub_one_fin2 : ((0 : Fin 2) - 1) = 1 := by decide
lemma one_sub_one_fin2 : ((1 : Fin 2) - 1) = 0 := by decide

/-- A ring of two, by components. -/
theorem amt_ring (f w : Fin 2 → ZMod 2) :
    amt (twistStep (m := 1) f w) =
      (sgnR (f 0) * sgnR (w 1) : ℝ) + (sgnR (f 1) * sgnR (w 0) : ℝ) * I := by
  simp only [amt, twistStep, sgnR_add]
  rw [sub_one_fin2, one_sub_one_fin2]
  push_cast; ring

/-- A relabelling, by components. -/
theorem amt_relabel (g w : Fin 2 → ZMod 2) :
    amt (relabel (m := 1) g w) =
      (sgnR (g 0) * sgnR (w 0) : ℝ) + (sgnR (g 1) * sgnR (w 1) : ℝ) * I := by
  simp only [amt, relabel, sgnR_add]
  push_cast; ring

theorem conj_amt (w : Fin 2 → ZMod 2) :
    (starRingEnd ℂ) (amt w) = (sgnR (w 0) : ℂ) - (sgnR (w 1) : ℂ) * I := by
  simp [amt, Complex.conj_ofReal, sub_eq_add_neg]

/-! ## Part 1: multiplying by `i` is Twist's odd ring of two -/

/-- **(T1)** The ring of two with flips `(1, 0)`, `(x, y) ↦ (not y, x)`, is multiplication by `i`. -/
theorem ring_i (w : Fin 2 → ZMod 2) : amt (twistStep (m := 1) ![1, 0] w) = I * amt w := by
  rw [amt_ring]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sgnR_one, sgnR_zero, amt]
  push_cast; ring_nf; rw [I_sq]; ring

/-- The ring with flips `(0, 1)` is multiplication by `−i`. -/
theorem ring_neg_i (w : Fin 2 → ZMod 2) : amt (twistStep (m := 1) ![0, 1] w) = -I * amt w := by
  rw [amt_ring]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sgnR_one, sgnR_zero, amt]
  push_cast; ring_nf; rw [I_sq]; ring

theorem parity_i : parity (m := 1) ![1, 0] = 1 ∧ parity (m := 1) ![0, 1] = 1 := by
  constructor <;> simp [parity, Fin.sum_univ_succ]

/-- Two ticks of the `i` ring complement both wires: multiplication by `−1`. -/
theorem ring_i_two (w : Fin 2 → ZMod 2) :
    (twistStep (m := 1) ![1, 0])^[2] w = (fun i => w i + 1) ∧
      amt ((twistStep (m := 1) ![1, 0])^[2] w) = -amt w := by
  have h := odd_lap_complement (m := 1) ![1, 0] parity_i.1 w
  refine ⟨h, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one, ring_i, ring_i]
  ring_nf; rw [I_sq]; ring

/-- Four ticks return. -/
theorem ring_i_four (w : Fin 2 → ZMod 2) : (twistStep (m := 1) ![1, 0])^[4] w = w :=
  two_laps_back (m := 1) ![1, 0] w

/-! ## Part 2: the eight signed permutations of two wires -/

theorem relabel_none (w : Fin 2 → ZMod 2) : amt (relabel (m := 1) ![0, 0] w) = amt w := by
  rw [amt_relabel]; simp [sgnR_zero, amt]

theorem relabel_both (w : Fin 2 → ZMod 2) : amt (relabel (m := 1) ![1, 1] w) = -amt w := by
  rw [amt_relabel]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    sgnR_one, amt]; push_cast; ring

/-- **Conjugation is the relabelling of the imaginary wire alone.** -/
theorem relabel_imag (w : Fin 2 → ZMod 2) :
    amt (relabel (m := 1) ![0, 1] w) = (starRingEnd ℂ) (amt w) := by
  rw [amt_relabel, conj_amt]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    sgnR_one, sgnR_zero]; push_cast; ring

theorem relabel_real (w : Fin 2 → ZMod 2) :
    amt (relabel (m := 1) ![1, 0] w) = -(starRingEnd ℂ) (amt w) := by
  rw [amt_relabel, conj_amt]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    sgnR_one, sgnR_zero]; push_cast; ring

/-- The plain swap is `i·conj`. -/
theorem ring_none (w : Fin 2 → ZMod 2) :
    amt (twistStep (m := 1) ![0, 0] w) = I * (starRingEnd ℂ) (amt w) := by
  rw [amt_ring, conj_amt]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    sgnR_zero]; push_cast; ring_nf; rw [I_sq]; ring

theorem ring_both (w : Fin 2 → ZMod 2) :
    amt (twistStep (m := 1) ![1, 1] w) = -I * (starRingEnd ℂ) (amt w) := by
  rw [amt_ring, conj_amt]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    sgnR_one]; push_cast; ring_nf; rw [I_sq]; ring

/-- **(T2) Odd parity: a turn.** -/
theorem ring_odd_turn (f : Fin 2 → ZMod 2) (h : parity (m := 1) f = 1) :
    ∃ c : ℂ, (c = I ∨ c = -I) ∧ ∀ w, amt (twistStep (m := 1) f w) = c * amt w := by
  have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
  have h' : f 0 + f 1 = parity (m := 1) f := by simp [parity, Fin.sum_univ_succ]
  rw [← h'] at h
  rcases zmod2_cases (f 0) with h0 | h0 <;> rcases zmod2_cases (f 1) with h1 | h1 <;>
    rw [h0, h1] at h <;> (try exact absurd h (by decide))
  · refine ⟨-I, Or.inr rfl, fun w => ?_⟩; rw [hf, h0, h1]; exact ring_neg_i w
  · refine ⟨I, Or.inl rfl, fun w => ?_⟩; rw [hf, h0, h1]; exact ring_i w

/-- **(T2) Even parity: a mirror.** -/
theorem ring_even_mirror (f : Fin 2 → ZMod 2) (h : parity (m := 1) f = 0) :
    ∃ c : ℂ, (c = I ∨ c = -I) ∧ ∀ w, amt (twistStep (m := 1) f w) = c * (starRingEnd ℂ) (amt w) := by
  have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
  have h' : f 0 + f 1 = parity (m := 1) f := by simp [parity, Fin.sum_univ_succ]
  rw [← h'] at h
  rcases zmod2_cases (f 0) with h0 | h0 <;> rcases zmod2_cases (f 1) with h1 | h1 <;>
    rw [h0, h1] at h <;> (try exact absurd h (by decide))
  · refine ⟨I, Or.inl rfl, fun w => ?_⟩; rw [hf, h0, h1]; exact ring_none w
  · refine ⟨-I, Or.inr rfl, fun w => ?_⟩; rw [hf, h0, h1]; exact ring_both w

/-- **Conjugation moves the flip.** Relabelling the imaginary wire turns the `i` ring into the
`−i` ring (Twist's `relabel_step`, with `moved`). -/
theorem conj_moves_flip :
    moved (m := 1) ![1, 0] ![0, 1] = ![0, 1] ∧
      ∀ w, relabel (m := 1) ![0, 1] (twistStep ![1, 0] w) =
        twistStep ![0, 1] (relabel (m := 1) ![0, 1] w) := by
  have hm : moved (m := 1) ![1, 0] ![0, 1] = ![0, 1] := by
    funext i; fin_cases i <;> simp [moved]
  refine ⟨hm, fun w => ?_⟩
  rw [relabel_step, hm]

/-! ## Part 3: on means, gates turn only by quarter turns -/

section Means

variable {n : ℕ}

/-- The mean of a stream of ones and noughts, a bit read as `±1`. -/
noncomputable def meanR (b : Fin n → ZMod 2) : ℝ := (∑ t, sgnR (b t)) / n

/-- The mean amount of a stream of wire pairs. -/
noncomputable def meanAmt (st : Fin n → Fin 2 → ZMod 2) : ℂ := (∑ t, amt (st t)) / n

theorem meanAmt_eq (st : Fin n → Fin 2 → ZMod 2) :
    meanAmt st = (meanR (fun t => st t 0) : ℂ) + (meanR (fun t => st t 1) : ℂ) * I := by
  simp only [meanAmt, meanR, amt, Finset.sum_add_distrib, ← Finset.sum_mul]; push_cast; ring

/-- **A turn at every tick turns the mean.** -/
theorem mean_turn (F : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)) (c : ℂ)
    (hF : ∀ w, amt (F w) = c * amt w) (st : Fin n → Fin 2 → ZMod 2) :
    meanAmt (fun t => F (st t)) = c * meanAmt st := by
  simp only [meanAmt, hF, ← Finset.mul_sum]; ring

/-- **A mirror at every tick mirrors the mean.** -/
theorem mean_mirror (F : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)) (c : ℂ)
    (hF : ∀ w, amt (F w) = c * (starRingEnd ℂ) (amt w)) (st : Fin n → Fin 2 → ZMod 2) :
    meanAmt (fun t => F (st t)) = c * (starRingEnd ℂ) (meanAmt st) := by
  simp only [meanAmt, hF, ← Finset.mul_sum, map_div₀, map_sum, map_natCast]; ring

theorem abs_meanR_le (hn : 0 < n) (b : Fin n → ZMod 2) : |meanR b| ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold meanR
  rw [abs_div, abs_of_pos hn', div_le_one hn']
  calc |∑ t, sgnR (b t)| ≤ ∑ t, |sgnR (b t)| := Finset.abs_sum_le_sum_abs _ _
    _ = n := by simp [abs_sgnR]

/-- A mean of a finite stream is a fraction. -/
theorem meanR_rat (b : Fin n → ZMod 2) : ∃ q : ℚ, meanR b = q := by
  refine ⟨(∑ t, (if b t = 0 then (1 : ℚ) else -1)) / n, ?_⟩
  simp only [meanR, sgnR]; push_cast
  congr 1; refine Finset.sum_congr rfl (fun t _ => ?_); split_ifs <;> simp

theorem meanR_zero (hn : 0 < n) : meanR (fun _ : Fin n => (0 : ZMod 2)) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [meanR, sgnR_zero, hn']

/-- **The corner.** A turn `(c, s)` that keeps the corner `(1, 1)` in the square is a whole number
of quarter turns. -/
theorem corner (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (h1 : |c - s| ≤ 1) (h2 : |s + c| ≤ 1) :
    (c = 1 ∧ s = 0) ∨ (c = 0 ∧ s = 1) ∨ (c = -1 ∧ s = 0) ∨ (c = 0 ∧ s = -1) := by
  have a1 : (c - s) ^ 2 ≤ 1 := by
    have := sq_abs (c - s); nlinarith [abs_nonneg (c - s)]
  have a2 : (s + c) ^ 2 ≤ 1 := by
    have := sq_abs (s + c); nlinarith [abs_nonneg (s + c)]
  have e1 : (c - s - 1) * (c - s + 1) = 0 := by nlinarith
  have e2 : (s + c - 1) * (s + c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp e1 with f1 | f1 <;> rcases mul_eq_zero.mp e2 with f2 | f2
  · left; constructor <;> linarith
  · right; right; right; constructor <;> linarith
  · right; left; constructor <;> linarith
  · right; right; left; constructor <;> linarith

/-- **(T3) Only quarter turns.** Any map whatever from streams of ones and noughts to streams of
ones and noughts that turns the pair of means of every start by `(c, s)`, `c² + s² = 1`, turns by
a whole number of quarter turns. -/
theorem only_quarter_turns {k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (M : (Fin n → Fin 2 → ZMod 2) → (Fin k → Fin 2 → ZMod 2)) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hM : ∀ st, meanR (fun t => M st t 0) =
        c * meanR (fun t => st t 0) - s * meanR (fun t => st t 1) ∧
      meanR (fun t => M st t 1) = s * meanR (fun t => st t 0) + c * meanR (fun t => st t 1)) :
    (c = 1 ∧ s = 0) ∨ (c = 0 ∧ s = 1) ∨ (c = -1 ∧ s = 0) ∨ (c = 0 ∧ s = -1) := by
  obtain ⟨h0, h1⟩ := hM (fun _ _ => 0)
  have e := meanR_zero hn
  simp only [e, mul_one] at h0 h1
  apply corner c s hcs
  · rw [← h0]; exact abs_meanR_le hk _
  · rw [← h1]; exact abs_meanR_le hk _

/-- **The largest size of a scaled turn.** `k·(turn by (c, s))` sends the square of means into
itself exactly when `k (|c| + |s|) ≤ 1`. -/
theorem scaled_turn_iff (k c s : ℝ) (hk : 0 ≤ k) :
    (∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      |k * (c * a - s * b)| ≤ 1 ∧ |k * (s * a + c * b)| ≤ 1) ↔ k * (|c| + |s|) ≤ 1 := by
  constructor
  · intro h
    rcases le_total 0 c with hc | hc <;> rcases le_total 0 s with hs | hs
    · obtain ⟨h1, -⟩ := h 1 (-1) (by norm_num) (by norm_num)
      rw [abs_of_nonneg hc, abs_of_nonneg hs]; nlinarith [(abs_le.mp h1).2]
    · obtain ⟨h1, -⟩ := h 1 1 (by norm_num) (by norm_num)
      rw [abs_of_nonneg hc, abs_of_nonpos hs]; nlinarith [(abs_le.mp h1).2]
    · obtain ⟨h1, -⟩ := h (-1) (-1) (by norm_num) (by norm_num)
      rw [abs_of_nonpos hc, abs_of_nonneg hs]; nlinarith [(abs_le.mp h1).2]
    · obtain ⟨h1, -⟩ := h (-1) 1 (by norm_num) (by norm_num)
      rw [abs_of_nonpos hc, abs_of_nonpos hs]; nlinarith [(abs_le.mp h1).2]
  · intro hk1 a b ha hb
    have key : ∀ x y p q : ℝ, |p| ≤ 1 → |q| ≤ 1 → |x| + |y| = |c| + |s| →
        |k * (x * p + y * q)| ≤ 1 := by
      intro x y p q hp hq hxy
      calc |k * (x * p + y * q)| = k * |x * p + y * q| := by rw [abs_mul, abs_of_nonneg hk]
        _ ≤ k * (|x| * |p| + |y| * |q|) := by
          gcongr
          calc |x * p + y * q| ≤ |x * p| + |y * q| := abs_add_le _ _
            _ = |x| * |p| + |y| * |q| := by rw [abs_mul, abs_mul]
        _ ≤ k * (|x| + |y|) := by
          refine mul_le_mul_of_nonneg_left ?_ hk
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg x) hp)
            (mul_le_of_le_one_right (abs_nonneg y) hq)
        _ ≤ 1 := by rw [hxy]; exact hk1
    constructor
    · have := key c (-s) a b ha hb (by rw [abs_neg])
      rwa [show c * a + -s * b = c * a - s * b by ring] at this
    · exact key s c a b ha hb (by ring)

/-- At an eighth of a turn the largest size is `1/√2`. -/
theorem eighth_size :
    (1 / Real.sqrt 2) * (|Real.cos (Real.pi / 4)| + |Real.sin (Real.pi / 4)|) = 1 := by
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [abs_of_pos (by positivity)]
  field_simp; ring

/-- At a third of a turn the largest size is `√3 − 1`. -/
theorem third_size :
    (Real.sqrt 3 - 1) * (|Real.cos (2 * Real.pi / 3)| + |Real.sin (2 * Real.pi / 3)|) = 1 := by
  have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [abs_of_neg (by norm_num), abs_of_pos (by positivity)]
  nlinarith [h3]

/-- **(T3) No third of a turn on means of finite streams.** No map from streams of ones and noughts
to such streams turns the means of every start by a third of a turn scaled by any `κ ≠ 0`. -/
theorem no_third_turn {k : ℕ} (hn : 0 < n)
    (M : (Fin n → Fin 2 → ZMod 2) → (Fin k → Fin 2 → ZMod 2)) (κ : ℝ) (hκ : κ ≠ 0)
    (hM : ∀ st, meanR (fun t => M st t 0) = κ * (Real.cos (2 * Real.pi / 3) * meanR (fun t => st t 0)
        - Real.sin (2 * Real.pi / 3) * meanR (fun t => st t 1)) ∧
      meanR (fun t => M st t 1) = κ * (Real.sin (2 * Real.pi / 3) * meanR (fun t => st t 0)
        + Real.cos (2 * Real.pi / 3) * meanR (fun t => st t 1))) : False := by
  have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  obtain ⟨h0, h1⟩ := hM (fun _ _ => 0)
  simp only [meanR_zero hn, mul_one, e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at h0 h1
  obtain ⟨q1, hq1⟩ := meanR_rat (fun t => M (fun _ _ => 0) t 0)
  obtain ⟨q2, hq2⟩ := meanR_rat (fun t => M (fun _ _ => 0) t 1)
  rw [hq1] at h0; rw [hq2] at h1
  have hsum : (q1 : ℝ) + q2 = -κ := by rw [h0, h1]; ring
  have hdiff : (q1 : ℝ) - q2 = -κ * Real.sqrt 3 := by rw [h0, h1]; ring
  have hne : (q1 : ℝ) + q2 ≠ 0 := by rw [hsum]; exact neg_ne_zero.mpr hκ
  have hs3 : Real.sqrt 3 = (((q1 - q2) / (q1 + q2) : ℚ) : ℝ) := by
    push_cast
    rw [hdiff, hsum]; field_simp
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using Nat.prime_three.irrational_sqrt
  exact hirr.ne_rat _ hs3

end Means

/-! ## Part 4: the heaviest body as gates on a line, and the horizon's seam -/

section Line

/-- The gate machine's state: at each place two amounts (`A` = 0, `B` = 1), each two wires
(real = 0, imaginary = 1). -/
abbrev GSt := ℤ → Fin 2 → Fin 2 → ZMod 2

/-- The coin at a quarter turn on four wires, `(A, B) ↦ −i(B, A)` read on wires; every output
flipped when `m = 1`. -/
def coinW (m : ZMod 2) (v : Fin 2 → Fin 2 → ZMod 2) : Fin 2 → Fin 2 → ZMod 2 :=
  ![![v 1 1 + m, v 1 0 + 1 + m], ![v 0 1 + m, v 0 0 + 1 + m]]

variable (S : ℤ → Prop) [DecidablePred S]

/-- One on the stretch, nought off it. -/
def mS (x : ℤ) : ZMod 2 := if S x then 1 else 0

/-- One tick of the gate machine: the coin at each place, then `A` up one place, `B` down one. -/
def gateStep (X : GSt) : GSt := fun x =>
  ![coinW (mS S (x - 1)) (X (x - 1)) 0, coinW (mS S (x + 1)) (X (x + 1)) 1]

/-- The amounts the machine's wires carry. -/
noncomputable def decodeSt (X : GSt) : TopDown.Horizon.MirrorIsSignFlip.St := fun x a => amt (X x a)

/-- The quarter turn, as the map's turn. -/
noncomputable def qt : ℂ := ((Real.pi / 2 : ℝ) : ℂ)

theorem amt_coinW0 (m : ZMod 2) (v : Fin 2 → Fin 2 → ZMod 2) :
    amt (coinW m v 0) = (sgnR m : ℂ) * (-I * amt (v 1)) := by
  simp only [coinW, amt, Matrix.cons_val_zero, Matrix.cons_val_one, sgnR_add, sgnR_one]
  push_cast; ring_nf; rw [I_sq]; ring

theorem amt_coinW1 (m : ZMod 2) (v : Fin 2 → Fin 2 → ZMod 2) :
    amt (coinW m v 1) = (sgnR m : ℂ) * (-I * amt (v 0)) := by
  simp only [coinW, amt, Matrix.cons_val_zero, Matrix.cons_val_one, sgnR_add, sgnR_one]
  push_cast; ring_nf; rw [I_sq]; ring

/-- **(T5) The mirrored coin at a quarter turn** sends `(A, B)` to `+i(B, A)`. -/
theorem neg_quarter_coin (A B : ℂ) :
    (TopDown.Horizon.QuarterCircle.coin (-qt)).mulVec ![A, B] = ![I * B, I * A] := by
  have hc : Complex.cos (-qt) = 0 := by
    rw [qt, Complex.cos_neg, ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hs : Complex.sin (-qt) = -1 := by
    rw [qt, Complex.sin_neg, ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  unfold TopDown.Horizon.QuarterCircle.coin
  rw [hc, hs]
  ext i
  fin_cases i <;> simp [TopDown.Body.TurnFromBounce.alike, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **(T5)** The mirrored coin does to `(cosh φ, sinh φ)` exactly what the rapidity's quarter turn
`φ ↦ φ + iπ/2` does (`QuarterCircle.shift_pair`). -/
theorem neg_quarter_coin_is_shift (φ : ℂ) :
    (TopDown.Horizon.QuarterCircle.coin (-qt)).mulVec ![Complex.cosh φ, Complex.sinh φ] =
      ![Complex.cosh (TopDown.Horizon.QuarterTurn.shift φ), Complex.sinh (TopDown.Horizon.QuarterTurn.shift φ)] := by
  rw [neg_quarter_coin, TopDown.Horizon.QuarterCircle.shift_pair]

theorem coin_turn (x : ℤ) (v : Fin 2 → ℂ) :
    (TopDown.Horizon.QuarterCircle.coin (TopDown.Horizon.MirrorIsSignFlip.mirrorTurn S (fun _ => qt) x)).mulVec v =
      ![(sgnR (mS S x) : ℂ) * (-I * v 1), (sgnR (mS S x) : ℂ) * (-I * v 0)] := by
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  unfold TopDown.Horizon.MirrorIsSignFlip.mirrorTurn mS
  split_ifs with h
  · rw [hv, neg_quarter_coin]; ext i; fin_cases i <;> simp [sgnR_one]
  · rw [hv, qt, TopDown.Horizon.QuarterCircle.coin_quarter]; ext i; fin_cases i <;> simp [sgnR_zero]

/-- **(T4) The gate machine is the walk.** Decoded, one tick of the gate machine is one tick of
the map's line walk with the turn `π/2` off the stretch and `−π/2` on it, for every start of
`±1 ± i` amounts and every stretch. -/
theorem gate_is_walk (X : GSt) :
    decodeSt (gateStep S X) =
      TopDown.Horizon.MirrorIsSignFlip.step (TopDown.Horizon.MirrorIsSignFlip.mirrorTurn S (fun _ => qt))
        (decodeSt X) := by
  funext x a
  fin_cases a
  · simp only [TopDown.Horizon.MirrorIsSignFlip.step, coin_turn, decodeSt, gateStep]
    simp [amt_coinW0]
  · simp only [TopDown.Horizon.MirrorIsSignFlip.step, coin_turn, decodeSt, gateStep]
    simp [amt_coinW1]

/-- The first loop through `x`: the real wire of `A` at `x` and the imaginary wire of `B` at
`x − 1`. -/
def loop1 (X : GSt) (x : ℤ) : Fin 2 → ZMod 2 := ![X x 0 0, X (x - 1) 1 1]
/-- The second loop: the imaginary wire of `A` at `x` and the real wire of `B` at `x − 1`. -/
def loop2 (X : GSt) (x : ℤ) : Fin 2 → ZMod 2 := ![X x 0 1, X (x - 1) 1 0]

/-- **The machine is Twist rings of two.** -/
theorem loop1_step (X : GSt) (x : ℤ) :
    loop1 (gateStep S X) x = twistStep (m := 1) ![mS S (x - 1), mS S x + 1] (loop1 X x) := by
  funext i; fin_cases i
  · simp [loop1, gateStep, coinW, twistStep]
  · simp [loop1, gateStep, coinW, twistStep]; ring

theorem loop2_step (X : GSt) (x : ℤ) :
    loop2 (gateStep S X) x = twistStep (m := 1) ![mS S (x - 1) + 1, mS S x] (loop2 X x) := by
  funext i; fin_cases i
  · simp [loop2, gateStep, coinW, twistStep]; ring
  · simp [loop2, gateStep, coinW, twistStep]

theorem loop1_parity (x : ℤ) :
    parity (m := 1) ![mS S (x - 1), mS S x + 1] = 1 + mS S (x - 1) + mS S x := by
  simp [parity, Fin.sum_univ_succ]; ring

theorem loop2_parity (x : ℤ) :
    parity (m := 1) ![mS S (x - 1) + 1, mS S x] = 1 + mS S (x - 1) + mS S x := by
  simp [parity, Fin.sum_univ_succ]; ring

/-- The loop's parity: odd off the edge, even at the edge. -/
theorem loop_parity_edge (x : ℤ) :
    ((S (x - 1) ↔ S x) → 1 + mS S (x - 1) + mS S x = 1) ∧
      (¬(S (x - 1) ↔ S x) → 1 + mS S (x - 1) + mS S x = 0) := by
  unfold mS
  constructor <;> intro h <;> by_cases h1 : S (x - 1) <;> by_cases h2 : S x <;>
    simp only [h1, h2, ite_true, ite_false] at h ⊢ <;> first | decide | tauto

/-- **Off the edge the loop never stands still** (an odd ring: a turn by `±i`). -/
theorem plain_loop_never_still (x : ℤ) (h : S (x - 1) ↔ S x) (w : Fin 2 → ZMod 2) :
    twistStep (m := 1) ![mS S (x - 1), mS S x + 1] w ≠ w := by
  apply odd_no_still
  rw [loop1_parity]; exact (loop_parity_edge S x).1 h

/-- **At the edge the loop has still states** (an even ring: a mirror), and no relabelling
makes it odd (`Twist.parity_moved`). -/
theorem edge_loop_still (x : ℤ) (h : ¬(S (x - 1) ↔ S x)) :
    (∃ x₀ : Fin 2 → ZMod 2, x₀ ≠ (fun i => x₀ i + 1) ∧
      ∀ y, twistStep (m := 1) ![mS S (x - 1), mS S x + 1] y = y ↔
        (y = x₀ ∨ y = fun i => x₀ i + 1)) ∧
    ∀ g, parity (m := 1) (moved ![mS S (x - 1), mS S x + 1] g) = 0 := by
  have hp : parity (m := 1) ![mS S (x - 1), mS S x + 1] = 0 := by
    rw [loop1_parity]; exact (loop_parity_edge S x).2 h
  exact ⟨even_still_two _ hp, fun g => by rw [parity_moved, hp]⟩

/-- Flip both wires of `B` (WAL-160's `D`, read on wires: `−1` on `B`). -/
def flipBw (v : Fin 2 → Fin 2 → ZMod 2) : Fin 2 → Fin 2 → ZMod 2 := ![v 0, fun j => v 1 j + 1]

/-- **One place's mirrored coin is the plain coin relabelled by `D`.** -/
theorem mirrored_coin_is_relabelled (v : Fin 2 → Fin 2 → ZMod 2) :
    coinW 1 v = flipBw (coinW 0 (flipBw v)) := by
  funext a j
  fin_cases a <;> fin_cases j <;> simp [coinW, flipBw]

end Line

end TopDown.Floor.GateTurn
