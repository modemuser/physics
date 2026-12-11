import Mathlib
import TopDown.Rule.TickAsRounds

/-!
# The thirds with amounts in a non-commutative ring (BOT-339; the hostile read's piece 3) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-369
**Shows:**
- `rnd_mul`, `rounds_commute_any_ring`: **(1) with plain sums and differences and no turns the three rounds still commute, over any ring, commutative or not.** The coefficients are the integers +1 and -1, which are central in every ring.
- `tickForm_comp`: a round followed by the same turn `u` on the left and `w` on the right on every wire (`tickForm M u w`) composes as `tickForm (M*M') (u*u') (w'*w)`. So the amounts' non-commutation only ever shows in the product of the turns, in the order taken.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.ThirdsQuaternion

open TopDown.Rule.TickAsRounds

section AnyRing

variable {A : Type*} [Ring A]

/-- A round: the integer matrix `M` acts on the eight amounts. Integer coefficients, so the plain
meaning of "sum and difference" in any ring. -/
def rnd (M : Matrix Link Link ℤ) (v : Link → A) : Link → A :=
  fun s => ∑ t, ((M s t : ℤ) : A) * v t

theorem rnd_mul (M N : Matrix Link Link ℤ) (v : Link → A) :
    rnd (M * N) v = rnd M (rnd N v) := by
  funext s
  simp only [rnd, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [mul_assoc]

theorem rnd_one (v : Link → A) : rnd (1 : Matrix Link Link ℤ) v = v := by
  funext s
  simp [rnd, Matrix.one_apply]

/-- **(1) The three rounds commute over any ring.** -/
theorem rounds_commute_any_ring (v : Link → A) :
    rnd round1 (rnd round2 v) = rnd round2 (rnd round1 v) ∧
    rnd round1 (rnd round3 v) = rnd round3 (rnd round1 v) ∧
    rnd round2 (rnd round3 v) = rnd round3 (rnd round2 v) := by
  obtain ⟨h12, h13, h23⟩ := rounds_commute
  refine ⟨?_, ?_, ?_⟩
  · rw [← rnd_mul, ← rnd_mul, h12]
  · rw [← rnd_mul, ← rnd_mul, h13]
  · rw [← rnd_mul, ← rnd_mul, h23]

/-- A round, then the turn `p` on the left and `q` on the right of every wire. -/
def tickForm (M : Matrix Link Link ℤ) (p q : A) (v : Link → A) : Link → A :=
  fun s => p * rnd M v s * q

theorem rnd_turn (M : Matrix Link Link ℤ) (p q : A) (v : Link → A) :
    rnd M (fun s => p * v s * q) = fun s => p * rnd M v s * q := by
  funext s
  simp only [rnd, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have h : ((M s t : ℤ) : A) * p = p * ((M s t : ℤ) : A) := (Int.cast_commute _ _).eq
  calc ((M s t : ℤ) : A) * (p * v t * q) = (((M s t : ℤ) : A) * p) * v t * q := by
        simp only [mul_assoc]
    _ = p * ((M s t : ℤ) : A) * v t * q := by rw [h]
    _ = p * (((M s t : ℤ) : A) * v t) * q := by simp only [mul_assoc]

/-- **Composition:** the turns compose in the order taken (left ones one way, right ones the other). -/
theorem tickForm_comp (M M' : Matrix Link Link ℤ) (p q p' q' : A) (v : Link → A) :
    tickForm M p q (tickForm M' p' q' v) = tickForm (M * M') (p * p') (q' * q) v := by
  have h : tickForm M' p' q' v = fun s => p' * rnd M' v s * q' := rfl
  funext s
  show p * rnd M (tickForm M' p' q' v) s * q = p * p' * rnd (M * M') v s * (q' * q)
  rw [h, rnd_turn, rnd_mul]
  simp only [mul_assoc]

/-- A left turn and a right turn commute. -/
theorem right_left_commute (u w : A) (v : Link → A) :
    (fun s => u * (fun t => v t * w) s) = fun s => (fun t => u * v t) s * w := by
  funext s
  simp [mul_assoc]

end AnyRing

/-- The product of the three rounds. -/
def T : Matrix Link Link ℤ := round1 * round2 * round3

/-- The rounds' product does not depend on the order (integer matrices, a finite check on the eight
links of a place: `decide`). -/
theorem rounds_any_order :
    round1 * (round2 * round3) = T ∧ round1 * (round3 * round2) = T ∧
    round2 * (round1 * round3) = T ∧ round2 * (round3 * round1) = T ∧
    round3 * (round1 * round2) = T ∧ round3 * (round2 * round1) = T := by
  unfold T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem T_entry : T (false, false, false) (false, false, false) = 1 := by
  unfold T; decide

section AnyRing2

variable {A : Type*} [Ring A]

/-- Three thirds taken in the order given: round and turn, then the next, then the next. -/
def seq3 (M1 M2 M3 : Matrix Link Link ℤ) (p1 p2 p3 q1 q2 q3 : A) (v : Link → A) : Link → A :=
  tickForm M3 p3 q3 (tickForm M2 p2 q2 (tickForm M1 p1 q1 v))

theorem seq3_eq (M1 M2 M3 : Matrix Link Link ℤ) (p1 p2 p3 q1 q2 q3 : A) (v : Link → A) :
    seq3 M1 M2 M3 p1 p2 p3 q1 q2 q3 v
      = tickForm (M3 * (M2 * M1)) (p3 * (p2 * p1)) ((q1 * q2) * q3) v := by
  unfold seq3
  rw [tickForm_comp, tickForm_comp]
  simp only [mul_assoc]

theorem seq3_eq' (M1 M2 M3 M : Matrix Link Link ℤ) (p1 p2 p3 q1 q2 q3 P Q : A)
    (hM : M3 * (M2 * M1) = M) (hp : p3 * (p2 * p1) = P) (hq : (q1 * q2) * q3 = Q)
    (v : Link → A) : seq3 M1 M2 M3 p1 p2 p3 q1 q2 q3 v = tickForm M P Q v := by
  rw [seq3_eq, hM, hp, hq]

/-- `tickForm M p q` at the first link's amount `x` and nothing elsewhere, read at the first link,
when `M` has 1 there. -/
theorem tickForm_probe (M : Matrix Link Link ℤ) (hM : M (false, false, false) (false, false, false) = 1)
    (p q x : A) :
    tickForm M p q (fun s => if s = (false, false, false) then x else 0) (false, false, false)
      = p * x * q := by
  simp only [tickForm, rnd]
  rw [Finset.sum_eq_single (false, false, false)]
  · simp [hM]
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

end AnyRing2

open Quaternion in
/-- The unit i as a quaternion. -/
def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
/-- The unit j. -/
def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
/-- The unit k. -/
def qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩

theorem ij_k : qi * qj = qk := by ext <;> simp [qi, qj, qk]
theorem ji_k : qj * qi = -qk := by ext <;> simp [qi, qj, qk]
theorem jk_i : qj * qk = qi := by ext <;> simp [qi, qj, qk]
theorem kj_i : qk * qj = -qi := by ext <;> simp [qi, qj, qk]
theorem ki_j : qk * qi = qj := by ext <;> simp [qi, qj, qk]
theorem ik_j : qi * qk = -qj := by ext <;> simp [qi, qj, qk]

/-- `ijk = -1`. -/
theorem ijk : qi * (qj * qk) = -1 := by rw [jk_i]; ext <;> simp [qi]
/-- `kji = 1`. -/
theorem kji : qk * (qj * qi) = 1 := by rw [ji_k]; ext <;> simp [qk]

/-- **(2) Left turns i, j, k, one per third: six orders, two ticks.** Thirds are
`(round1, i)`, `(round2, j)`, `(round3, k)`, taken in the order named (`seq3` first to last). -/
theorem left_turns_six_orders (v : Link → Quaternion ℝ) :
    -- the three cyclic orders: kji = 1
    seq3 round1 round2 round3 qi qj qk 1 1 1 v = tickForm T 1 1 v ∧
    seq3 round2 round3 round1 qj qk qi 1 1 1 v = tickForm T 1 1 v ∧
    seq3 round3 round1 round2 qk qi qj 1 1 1 v = tickForm T 1 1 v ∧
    -- the three others: ijk = -1
    seq3 round3 round2 round1 qk qj qi 1 1 1 v = tickForm T (-1) 1 v ∧
    seq3 round1 round3 round2 qi qk qj 1 1 1 v = tickForm T (-1) 1 v ∧
    seq3 round2 round1 round3 qj qi qk 1 1 1 v = tickForm T (-1) 1 v := by
  obtain ⟨a, b, c, d, e, f⟩ := rounds_any_order
  have e1 : qk * (qj * qi) = (1 : Quaternion ℝ) := kji
  have e2 : qi * (qk * qj) = (1 : Quaternion ℝ) := by rw [kj_i]; ext <;> simp [qi]
  have e3 : qj * (qi * qk) = (1 : Quaternion ℝ) := by rw [ik_j]; ext <;> simp [qj]
  have f1 : qi * (qj * qk) = (-1 : Quaternion ℝ) := ijk
  have f2 : qj * (qk * qi) = (-1 : Quaternion ℝ) := by rw [ki_j]; ext <;> simp [qj]
  have f3 : qk * (qi * qj) = (-1 : Quaternion ℝ) := by rw [ij_k]; ext <;> simp [qk]
  have q1 : ((1 : Quaternion ℝ) * 1) * 1 = 1 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ f e1 q1 v
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ b e2 q1 v
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ c e3 q1 v
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ a f1 q1 v
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ d f2 q1 v
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ e f3 q1 v

/-- **The two ticks are different maps:** the cyclic orders and the others differ by the sign -1
on every amount. -/
theorem cyclic_ne_anticyclic :
    tickForm T (1 : Quaternion ℝ) 1 ≠ tickForm T (-1 : Quaternion ℝ) 1 := by
  intro h
  have := congrFun (congrFun h (fun s => if s = (false, false, false) then (1 : Quaternion ℝ) else 0))
    (false, false, false)
  rw [tickForm_probe T T_entry, tickForm_probe T T_entry] at this
  have h2 := congrArg (fun q : Quaternion ℝ => q.re) this
  norm_num at h2

/-- **The thirds with turns i and j do not commute.** (Round 1 with i, round 2 with j.) -/
theorem thirds_dont_commute :
    tickForm (round2) qj (1 : Quaternion ℝ) ∘ tickForm (round1) qi 1
      ≠ tickForm (round1) qi 1 ∘ tickForm (round2) qj 1 := by
  intro h
  have h' := congrFun h (fun s => if s = (false, false, false) then (1 : Quaternion ℝ) else 0)
  have h3 := congrFun h' (false, false, false)
  simp only [Function.comp_apply] at h3
  rw [tickForm_comp, tickForm_comp] at h3
  have e1 : (round2 * round1) (false, false, false) (false, false, false) = 1 := by decide
  have e2 : (round1 * round2) (false, false, false) (false, false, false) = 1 := by decide
  rw [tickForm_probe _ e1, tickForm_probe _ e2, ji_k, ij_k] at h3
  have h2 := congrArg (fun q : Quaternion ℝ => q.imK) h3
  simp [qk] at h2
  norm_num at h2

/-- **Conjugation turns (left by u, right by -u, which is u⁻¹): all six orders are one tick.** -/
theorem conj_turns_one_tick (v : Link → Quaternion ℝ) :
    seq3 round1 round2 round3 qi qj qk (-qi) (-qj) (-qk) v = tickForm T 1 1 v ∧
    seq3 round2 round3 round1 qj qk qi (-qj) (-qk) (-qi) v = tickForm T 1 1 v ∧
    seq3 round3 round1 round2 qk qi qj (-qk) (-qi) (-qj) v = tickForm T 1 1 v ∧
    seq3 round3 round2 round1 qk qj qi (-qk) (-qj) (-qi) v = tickForm T 1 1 v ∧
    seq3 round1 round3 round2 qi qk qj (-qi) (-qk) (-qj) v = tickForm T 1 1 v ∧
    seq3 round2 round1 round3 qj qi qk (-qj) (-qi) (-qk) v = tickForm T 1 1 v := by
  obtain ⟨a, b, c, d, e, f⟩ := rounds_any_order
  have e1 : qk * (qj * qi) = (1 : Quaternion ℝ) := kji
  have e2 : qi * (qk * qj) = (1 : Quaternion ℝ) := by rw [kj_i]; ext <;> simp [qi]
  have e3 : qj * (qi * qk) = (1 : Quaternion ℝ) := by rw [ik_j]; ext <;> simp [qj]
  have f1 : qi * (qj * qk) = (-1 : Quaternion ℝ) := ijk
  have f2 : qj * (qk * qi) = (-1 : Quaternion ℝ) := by rw [ki_j]; ext <;> simp [qj]
  have f3 : qk * (qi * qj) = (-1 : Quaternion ℝ) := by rw [ij_k]; ext <;> simp [qk]
  -- the left product is ±1; the right product is the same sign
  have nn : tickForm T (-1 : Quaternion ℝ) (-1) v = tickForm T 1 1 v := by
    funext s; simp [tickForm]
  have g1 : ((-qi) * (-qj)) * (-qk) = (1 : Quaternion ℝ) := by ext <;> simp [qi, qj, qk]
  have g2 : ((-qj) * (-qk)) * (-qi) = (1 : Quaternion ℝ) := by ext <;> simp [qi, qj, qk]
  have g3 : ((-qk) * (-qi)) * (-qj) = (1 : Quaternion ℝ) := by ext <;> simp [qi, qj, qk]
  have h1 : ((-qk) * (-qj)) * (-qi) = (-1 : Quaternion ℝ) := by ext <;> simp [qi, qj, qk]
  have h2 : ((-qi) * (-qk)) * (-qj) = (-1 : Quaternion ℝ) := by ext <;> simp [qi, qj, qk]
  have h3 : ((-qj) * (-qi)) * (-qk) = (-1 : Quaternion ℝ) := by ext <;> simp [qi, qj, qk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ f e1 g1 v
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ b e2 g2 v
  · exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ c e3 g3 v
  · rw [seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ a f1 h1 v, nn]
  · rw [seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ d f2 h2 v, nn]
  · rw [seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ e f3 h3 v, nn]

end TopDown.Rule.ThirdsQuaternion
