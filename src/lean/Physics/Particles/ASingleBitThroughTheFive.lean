import Mathlib
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame
import Physics.Particles.TheFiveChi

/-!
# A Single Bit Through the Five (`ASingleBitThroughTheFive`)

**Records:** CRY-1714
**Shows:**
- Proves the main results (E8_mulVec_perp6, pair_perp6_eq_dotV8, perp6_ortho_chi, perp6 norm sq, perp6_sum_zero, bit_decomp_all_check, mover_perp_zero_check, bit_through_five_int) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ASingleBitThroughTheFive

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
  (Vec8 V8 toV8 ofV8 dotV8 bit daySum thetaDualV8 bDualV8
   bit_eq_dotV8 bDualV8_eq)
open Physics.Tick.ClassesInTheTicksFrame (TickKind tickKind)
open Physics.Particles.TheFiveChi
  (chiFive chiFiveDualV8 pair_chiFive_eq_dotV8 the_five_chi)

/-- Index `(3 - t) mod 5` as `Fin 5` for `t : Fin 30` (explicitly `(33 - t.1) % 5`). -/
def idx5 (t : Fin 30) : Fin 5 :=
  ⟨(33 - t.1) % 5, Nat.mod_lt _ (by decide)⟩

/-- Six-fold scaled `(W^{-t} θ)^⊥` in `(A_2 × A_1) ⊂ E_8`, of exact period `6`. -/
def perp6 : Fin 6 → Vec8
  | 0 => ![ 9,  12,  14,  21,  16,  12,  9,  7]
  | 1 => ![-9, -12, -16, -21, -14, -12, -9, -5]
  | 2 => ![ 3,   6,   8,   9,   4,   6,  3,  1]
  | 3 => ![ 3,   0,   2,   3,   4,   0,  3,  1]
  | 4 => ![-3,   0,  -4,  -3,  -2,   0, -3,  1]
  | 5 => ![-3,  -6,  -4,  -9,  -8,  -6, -3, -5]

def perp6DualV8 : Fin 6 → V8
  | 0 => ⟨ 4,  3, -2, 0, -1, -1, -1,  5⟩
  | 1 => ⟨-2, -3, -2, 0,  5, -1, -1, -1⟩
  | 2 => ⟨-2,  3,  4, 0, -7,  5, -1, -1⟩
  | 3 => ⟨ 4, -3, -2, 0,  5, -7,  5, -1⟩
  | 4 => ⟨-2,  3, -2, 0, -1,  5, -7,  5⟩
  | 5 => ⟨-2, -3,  4, 0, -1, -1,  5, -7⟩

private lemma E8_mulVec_perp6 (s : Fin 6) :
    E8 *ᵥ perp6 s = ofV8 (perp6DualV8 s) := by
  fin_cases s <;> ext j <;> fin_cases j <;> decide

lemma pair_perp6_eq_dotV8 (r : Vec8) (s : Fin 6) :
    pair r (perp6 s) = dotV8 (toV8 r) (perp6DualV8 s) := by
  unfold pair
  rw [E8_mulVec_perp6 s]
  simp only [dotProduct, dotV8, toV8, ofV8, Fin.sum_univ_eight]

lemma perp6_ortho_chi (s : Fin 6) (k : Fin 5) :
    pair (perp6 s) (chiFive k) = 0 := by
  fin_cases s <;> fin_cases k <;> decide

lemma perp6_norm_sq (s : Fin 6) :
    pair (perp6 s) (perp6 s) = 42 := by
  fin_cases s <;> decide

lemma perp6_sum_zero : (∑ s : Fin 6, perp6 s) = 0 := by
  ext i; fin_cases i <;> decide

private lemma bit_decomp_all_check :
    (rl.all fun r =>
      let u := toV8 r
      let f := dotV8 u bDualV8
      (List.finRange 30).all fun t =>
        let c := dotV8 u (chiFiveDualV8 (idx5 t))
        let p := dotV8 u (perp6DualV8 ⟨t.1 % 6, Nat.mod_lt _ (by decide)⟩)
        decide (6 * dotV8 u (thetaDualV8 t) = -6 * c - f + p)) = true := by
  decide +kernel

private lemma mover_perp_zero_check :
    (rl.all fun r =>
      !decide (tickKind r = .nuCSinglet) ||
      (decide (dotV8 (toV8 r) bDualV8 = 0) &&
       (List.finRange 6).all fun s => decide (dotV8 (toV8 r) (perp6DualV8 s) = 0))) = true := by
  decide +kernel

/-- **Integer identity (`E9`, `B 70`):** for every root `r ∈ rl` and tick `t : Fin 30`,
    `6 * bit r t = -6 * pair r (chiFive (idx5 t)) - daySum r + pair r (perp6 (t mod 6))`. -/
theorem bit_through_five_int (r : Vec8) (hr : r ∈ rl) (t : Fin 30) :
    6 * bit r t =
      -6 * pair r (chiFive (idx5 t)) - daySum r +
        pair r (perp6 ⟨t.1 % 6, Nat.mod_lt _ (by decide)⟩) := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp bit_decomp_all_check r hr) t (List.mem_finRange t)
  simp only [decide_eq_true_eq] at hchk
  rw [bit_eq_dotV8, pair_chiFive_eq_dotV8, ← bDualV8_eq, pair_perp6_eq_dotV8]
  exact hchk

/-- **Rational identity matching `paper/article.tex` (`B 70`):**
    `(bit r t : ℚ) = -(pair r (chiFive (idx5 t)) : ℚ) - (daySum r : ℚ) / 6 + (pair r (perp6 (t mod 6)) : ℚ) / 6`. -/
theorem bit_through_five_rat (r : Vec8) (hr : r ∈ rl) (t : Fin 30) :
    (bit r t : ℚ) =
      -(pair r (chiFive (idx5 t)) : ℚ) - (daySum r : ℚ) / 6 +
        (pair r (perp6 ⟨t.1 % 6, Nat.mod_lt _ (by decide)⟩) : ℚ) / 6 := by
  have hi := bit_through_five_int r hr t
  have hq : ((6 * bit r t : ℤ) : ℚ) =
      ((-6 * pair r (chiFive (idx5 t)) - daySum r +
        pair r (perp6 ⟨t.1 % 6, Nat.mod_lt _ (by decide)⟩) : ℤ) : ℚ) := by
    exact_mod_cast hi
  push_cast at hq
  linarith

/-- **Movers:** every mover (`tickKind r = .nuCSinglet`) has `daySum r = 0` and vanishes on `perp6`,
    so every bit is strictly `-pair r (chiFive (idx5 t))`. -/
theorem mover_pure_five_meeting (r : Vec8) (hr : r ∈ rl) (hm : tickKind r = .nuCSinglet) :
    daySum r = 0 ∧ (∀ s : Fin 6, pair r (perp6 s) = 0) ∧
    (∀ t : Fin 30, bit r t = -pair r (chiFive (idx5 t))) := by
  have hchk := List.all_eq_true.mp mover_perp_zero_check r hr
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with hne | ⟨hd, hp⟩
  · exact absurd hm hne
  have hday : daySum r = 0 := by rw [← bDualV8_eq]; exact hd
  have hperp : ∀ s : Fin 6, pair r (perp6 s) = 0 := fun s => by
    rw [pair_perp6_eq_dotV8]
    exact hp s (List.mem_finRange s)
  refine ⟨hday, hperp, fun t => ?_⟩
  have hi := bit_through_five_int r hr t
  rw [hday, hperp ⟨t.1 % 6, Nat.mod_lt _ (by decide)⟩] at hi
  omega

/-- **Six-tick sum:** over `{t, t+5, ..., t+25}`, the `perp6` contributions sum to zero. -/
theorem six_tick_sum_eq (r : Vec8) (hr : r ∈ rl) (t : Fin 5) :
    (∑ b : Fin 6, bit r ⟨(t.1 + 5 * b.1) % 30, Nat.mod_lt _ (by decide)⟩) =
      -6 * pair r (chiFive (idx5 ⟨t.1, Nat.lt_trans t.isLt (by decide)⟩)) - daySum r := by
  have hsum : ∑ b : Fin 6, (6 * bit r ⟨(t.1 + 5 * b.1) % 30, Nat.mod_lt _ (by decide)⟩) =
      ∑ b : Fin 6, (-6 * pair r (chiFive (idx5 ⟨(t.1 + 5 * b.1) % 30, Nat.mod_lt _ (by decide)⟩)) -
        daySum r + pair r (perp6 ⟨((t.1 + 5 * b.1) % 30) % 6, Nat.mod_lt _ (by decide)⟩)) := by
    refine Finset.sum_congr rfl fun b _ => bit_through_five_int r hr _
  have hidx : ∀ b : Fin 6, idx5 ⟨(t.1 + 5 * b.1) % 30, Nat.mod_lt _ (by decide)⟩ =
      idx5 ⟨t.1, Nat.lt_trans t.isLt (by decide)⟩ := by
    intro b; fin_cases t <;> fin_cases b <;> decide
  have hmod : ∀ b : Fin 6, (⟨((t.1 + 5 * b.1) % 30) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
      ⟨(t.1 + 5 * b.1) % 6, Nat.mod_lt _ (by decide)⟩ := by
    intro b; fin_cases t <;> fin_cases b <;> decide
  have hperm : (∑ b : Fin 6, perp6 ⟨(t.1 + 5 * b.1) % 6, Nat.mod_lt _ (by decide)⟩) = 0 := by
    ext i; fin_cases t <;> fin_cases i <;> decide
  have hzero : (∑ b : Fin 6, pair r (perp6 ⟨(t.1 + 5 * b.1) % 6, Nat.mod_lt _ (by decide)⟩)) = 0 := by
    simp only [pair, ← dotProduct_sum, ← Matrix.mulVec_sum, hperm, Matrix.mulVec_zero, dotProduct_zero]
  simp_rw [hidx, hmod] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hzero, add_zero] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  omega

/-- Explicit non-vacuity witness: `chiFive 0 ∈ rl`. -/
theorem witness_chi0_in_rl : chiFive 0 ∈ rl := the_five_chi.1 0 |>.1

end Physics.Particles.ASingleBitThroughTheFive
