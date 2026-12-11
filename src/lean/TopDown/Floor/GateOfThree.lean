import Mathlib
import TopDown.Floor.StreamSpread

/-!
# The node of three wires: small exact facts (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-183, BOT-184, BOT-185, BOT-189
**Shows:**
- G1 `step Two repeats`, `step Two states`, `step Two ones`, `step Two spread`, `step Two loses`: one boolean map fed its own answers of the last two ticks, `x (n+2) = boolean map(x (n+1), x n)`: from each of the four starts the stream repeats with period three from tick 1 on, every window of three ticks from tick 1.
- G2 `rule30_eq`, `write_eq_not_rule30`, `write_eq_rule225`: with Wolfram's numbering (`rule n l c r` is bit `4l + 2c + r` of `n`), rule 30 is `l xor (c or r)`, and the node's write `r xor boolean map(p, q)` is `NOT rule 30 (r, p, q)`, which is rule 225 of `(r, p, q)`, for all eight inputs.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- First reader and a hostile second reader (.json). 2^14 to 2^16 ticks; the speeds computed, not proven; the shifts chosen.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.GateOfThree

open Finset TopDown.Floor.NoGrowthNoReals TopDown.Floor.StreamSpread

/-- NOR of two ones-and-zeros (tick `false`, bit `true`). -/
def nor (a b : Bool) : Bool := !(a || b)

/-- NAND of two ones-and-zeros. -/
def nand (a b : Bool) : Bool := !(a && b)

/-! ## G1. One NOR fed its own last two answers -/

/-- `x 0 = a`, `x 1 = b`, `x (n+2) = NOR(x (n+1), x n)`. -/
def norTwo (a b : Bool) : ℕ → Bool
  | 0 => a
  | 1 => b
  | (n + 2) => nor (norTwo a b (n + 1)) (norTwo a b n)

lemma norTwo_no_two (a b : Bool) (n : ℕ) :
    ¬ (norTwo a b (n + 1) = true ∧ norTwo a b (n + 2) = true) := by
  rintro ⟨h1, h2⟩
  have : norTwo a b (n + 2) = nor (norTwo a b (n + 1)) (norTwo a b n) := rfl
  rw [this, h1] at h2; simp [nor] at h2

/-- **Period three from tick 1, from every start.** -/
theorem norTwo_repeats (a b : Bool) : RepeatsFrom (norTwo a b) 1 3 := by
  refine ⟨by norm_num, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := norTwo_no_two a b m
  have e3 : norTwo a b (m + 1 + 3) =
      nor (nor (norTwo a b (m + 2)) (norTwo a b (m + 1))) (norTwo a b (m + 2)) := rfl
  have e2 : norTwo a b (m + 2) = nor (norTwo a b (m + 1)) (norTwo a b m) := rfl
  rw [e3]
  rw [e2] at h ⊢
  cases norTwo a b m <;> cases norTwo a b (m + 1) <;> simp_all [nor]

/-- **From tick 1 the state (now, next, after) is one of the three turns of 1, 0, 0.** -/
theorem norTwo_states (a b : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (norTwo a b n, norTwo a b (n + 1), norTwo a b (n + 2)) ∈
      ({(true, false, false), (false, true, false), (false, false, true)} :
        Finset (Bool × Bool × Bool)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := norTwo_no_two a b m
  have e3 : norTwo a b (m + 1 + 2) = nor (norTwo a b (m + 2)) (norTwo a b (m + 1)) := rfl
  have e2 : norTwo a b (m + 2) = nor (norTwo a b (m + 1)) (norTwo a b m) := rfl
  rw [e3, e2]; rw [e2] at h
  cases norTwo a b m <;> cases norTwo a b (m + 1) <;> simp_all [nor]

/-- The stream read from tick 1 on. -/
def norTwo1 (a b : Bool) (n : ℕ) : Bool := norTwo a b (n + 1)

theorem norTwo1_repeats (a b : Bool) : RepeatsFrom (norTwo1 a b) 0 3 :=
  ⟨by norm_num, fun n _ => (norTwo_repeats a b).2 (n + 1) (by omega)⟩

/-- **Exactly one bit in three.** -/
theorem norTwo_ones (a b : Bool) : ones (norTwo1 a b) 3 = 1 := by
  cases a <;> cases b <;> decide

/-- **Share of bits 1/3, of ticks 2/3; spread 2/9.** -/
theorem norTwo_spread (a b : Bool) :
    omegaS (norTwo1 a b) 3 = 1 / 3 ∧ alphaS (norTwo1 a b) 3 * omegaS (norTwo1 a b) 3 = 2 / 9 := by
  refine ⟨?_, ?_⟩
  · unfold omegaS; rw [norTwo_ones]; norm_num
  · rw [stream_two_ninths_iff _ (by norm_num), norTwo_ones]; left; rfl

/-- **The NOR loses:** on (last, now) the step `(u, v) ↦ (v, NOR(v, u))` sends two states to one. -/
theorem norTwo_loses : ¬ Function.Injective (fun s : Bool × Bool => (s.2, nor s.2 s.1)) := by
  intro h
  have := @h (true, true) (false, true) rfl
  simp at this

/-- The mirror: `x (n+2) = NAND(x (n+1), x n)`. -/
def nandTwo (a b : Bool) : ℕ → Bool
  | 0 => a
  | 1 => b
  | (n + 2) => nand (nandTwo a b (n + 1)) (nandTwo a b n)

lemma nandTwo_mirror (a b : Bool) : ∀ n, nandTwo a b n = !norTwo (!a) (!b) n
  | 0 => by simp [nandTwo, norTwo]
  | 1 => by simp [nandTwo, norTwo]
  | (n + 2) => by
      show nand (nandTwo a b (n + 1)) (nandTwo a b n) =
        !nor (norTwo (!a) (!b) (n + 1)) (norTwo (!a) (!b) n)
      rw [nandTwo_mirror a b (n + 1), nandTwo_mirror a b n]
      cases norTwo (!a) (!b) (n + 1) <;> cases norTwo (!a) (!b) n <;> rfl

theorem nandTwo_repeats (a b : Bool) : RepeatsFrom (nandTwo a b) 1 3 := by
  refine ⟨by norm_num, fun n hn => ?_⟩
  rw [nandTwo_mirror, nandTwo_mirror, (norTwo_repeats (!a) (!b)).2 n hn]

/-- **NAND: two bits in three, share 2/3, spread 2/9.** -/
theorem nandTwo_ones (a b : Bool) : ones (fun n => nandTwo a b (n + 1)) 3 = 2 := by
  cases a <;> cases b <;> decide

theorem nandTwo_spread (a b : Bool) :
    alphaS (fun n => nandTwo a b (n + 1)) 3 * omegaS (fun n => nandTwo a b (n + 1)) 3 = 2 / 9 := by
  rw [stream_two_ninths_iff _ (by norm_num), nandTwo_ones]; right; rfl

/-- A NOR fed its last answer on both inputs: `x (n+1) = NOR(x n, x n)`. -/
def norOne (a : Bool) : ℕ → Bool
  | 0 => a
  | (n + 1) => nor (norOne a n) (norOne a n)

/-- **It is NOT: 1, 0, period two, never all alike.** -/
theorem norOne_flips (a : Bool) (n : ℕ) :
    norOne a (n + 1) = !norOne a n ∧ norOne a (n + 2) = norOne a n := by
  refine ⟨?_, ?_⟩
  · show nor (norOne a n) (norOne a n) = _; cases norOne a n <;> rfl
  · show nor (nor (norOne a n) (norOne a n)) (nor (norOne a n) (norOne a n)) = _
    cases norOne a n <;> rfl

/-! ## G2. The gate's write is rule 30 flipped -/

/-- Wolfram's numbering: the answer of rule `n` on `(l, c, r)` is bit `4l + 2c + r` of `n`. -/
def rule (n : ℕ) (l c r : Bool) : Bool := Nat.testBit n (4 * l.toNat + 2 * c.toNat + r.toNat)

theorem rule30_eq : ∀ l c r : Bool, rule 30 l c r = xor l (c || r) := by decide

/-- **The write `r xor NOR(p, q)` is NOT rule 30 of `(r, p, q)`**, for all eight inputs. -/
theorem write_eq_not_rule30 : ∀ p q r : Bool, xor r (nor p q) = !rule 30 r p q := by decide

/-- **…which is rule 225 of `(r, p, q)`.** -/
theorem write_eq_rule225 : ∀ p q r : Bool, xor r (nor p q) = rule 225 r p q := by decide

/-! ## G3. The step loses nothing -/

/-- The gate at one place: slot 2 (`r`) takes `r xor NOR(p, q)`; slots 0, 1 pass. -/
def gate (w : Fin 3 → Bool) : Fin 3 → Bool :=
  fun k => if k = 2 then xor (w 2) (nor (w 0) (w 1)) else w k

/-- **The gate is its own inverse.** -/
theorem gate_gate (w : Fin 3 → Bool) : gate (gate w) = w := by
  funext k
  fin_cases k <;> simp [gate]

variable {G : Type*} [AddCommGroup G]

/-- One tick: gate everywhere, roles turned by `π` (new slot `j` takes old slot `π j`), then the
wire in slot `j` moves `s j` places (so it is read at place `i` from place `i − s j`). -/
def step (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) (x : G → Fin 3 → Bool) : G → Fin 3 → Bool :=
  fun i j => gate (x (i - s j)) (π j)

/-- The inverse: move back, turn back, gate again. -/
def back (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) (y : G → Fin 3 → Bool) : G → Fin 3 → Bool :=
  fun m => gate (fun k => y (m + s (π.symm k)) (π.symm k))

theorem back_step (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) (x : G → Fin 3 → Bool) :
    back π s (step π s x) = x := by
  funext m
  simp only [back, step, add_sub_cancel_right, Equiv.apply_symm_apply]
  exact gate_gate (x m)

theorem step_back (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) (y : G → Fin 3 → Bool) :
    step π s (back π s y) = y := by
  funext i j
  simp only [step, back]
  rw [gate_gate]
  simp

/-- **The step, as a one-to-one and onto map of the states**, for any group of places. -/
def stepEquiv (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) : Equiv.Perm (G → Fin 3 → Bool) where
  toFun := step π s
  invFun := back π s
  left_inv := back_step π s
  right_inv := step_back π s

/-- **On a ring of `N ≥ 1` places every start comes back**, for any turn and any shifts. -/
theorem ring_returns (N : ℕ) [NeZero N] (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ZMod N)
    (x : ZMod N → Fin 3 → Bool) : ∃ k, 0 < k ∧ (step π s)^[k] x = x := by
  refine ⟨orderOf (stepEquiv π s), orderOf_pos _, ?_⟩
  have h : (⇑(stepEquiv π s))^[orderOf (stepEquiv π s)] = ⇑((stepEquiv π s) ^ orderOf (stepEquiv π s)) :=
    (Equiv.Perm.coe_pow _ _).symm
  have e : (⇑(stepEquiv π s)) = step π s := rfl
  rw [← e, h, pow_orderOf_eq_one]; rfl

/-! ## G4. Odd shifts split the line into two halves that never meet -/

/-- **Two halves.** On the line, if every shift is odd, two starts that agree on the places of one
parity agree, after `t` ticks, at every place `i` with `i + t` of that parity. -/
theorem halves_never_meet (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) (hs : ∀ j, Odd (s j))
    (c : ℤ) (x y : ℤ → Fin 3 → Bool) (h0 : ∀ i, Even (i + c) → x i = y i) :
    ∀ t : ℕ, ∀ i : ℤ, Even (i + t + c) → (step π s)^[t] x i = (step π s)^[t] y i := by
  intro t
  induction t with
  | zero => intro i hi; simpa using h0 i (by simpa using hi)
  | succ t ih =>
    intro i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    funext j
    simp only [step]
    have hij : Even (i - s j + t + c) := by
      obtain ⟨k, hk⟩ := hs j
      have : i - s j + t + c = (i + ((t + 1 : ℕ) : ℤ) + c) - 2 * (k + 1) := by push_cast; omega
      rw [this]; exact hi.sub (even_two_mul _)
    rw [ih _ hij]

/-- **A start on one place stirs one half.** If two starts differ at place 0 only, then at every
place and tick with `i + t` odd they agree for ever. -/
theorem one_place_stirs_one_half (π : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) (hs : ∀ j, Odd (s j))
    (x y : ℤ → Fin 3 → Bool) (h0 : ∀ i, i ≠ 0 → x i = y i) (t : ℕ) (i : ℤ) (hi : Odd (i + t)) :
    (step π s)^[t] x i = (step π s)^[t] y i := by
  refine halves_never_meet π s hs 1 x y (fun i hi' => h0 i ?_) t i ?_
  · rintro rfl; simp at hi'
  · obtain ⟨k, hk⟩ := hi; exact ⟨k + 1, by omega⟩

/-- The place map alone (one place, no shifts) with the turn `p ← q, q ← r, r ← p`. -/
def placeStep (w : Fin 3 → Bool) : Fin 3 → Bool := fun j => gate w (finRotate 3 j)

/-- **The all-ticks background cycles with period four:** `(0,0,0) → (0,1,0) → (1,0,0) →
(0,0,1) → (0,0,0)` as `(p, q, r)`; slot `r` reads 0, 0, 0, 1. -/
theorem background_cycle :
    placeStep ![false, false, false] = ![false, true, false] ∧
    placeStep ![false, true, false] = ![true, false, false] ∧
    placeStep ![true, false, false] = ![false, false, true] ∧
    placeStep ![false, false, true] = ![false, false, false] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- **All bits is fixed.** -/
theorem all_bits_fixed : placeStep ![true, true, true] = ![true, true, true] := by
  funext j; fin_cases j <;> rfl

/-! ## G5. A row of one NOR on a ring repeats with a period dividing `2N` -/

/-- `x'(i) = NOR(x i, x (i+1))` on a ring of `N` places. -/
def norRow (N : ℕ) (x : ZMod N → Bool) : ZMod N → Bool := fun i => nor (x i) (x (i + 1))

/-- **Two ticks:** `x''(i) = x(i+1) or (x(i) and x(i+2))`. -/
theorem norRow_twice (N : ℕ) (x : ZMod N → Bool) (i : ZMod N) :
    norRow N (norRow N x) i = (x (i + 1) || (x i && x (i + 2))) := by
  simp only [norRow, nor]
  have : i + 1 + 1 = i + 2 := by ring
  rw [this]
  cases x i <;> cases x (i + 1) <;> cases x (i + 2) <;> rfl

/-- An inflationary map of `α → Bool` on a finite `α` settles within `card α` steps. -/
lemma settles {α : Type*} [Fintype α] [DecidableEq α] (F : (α → Bool) → (α → Bool))
    (hF : ∀ z i, z i = true → F z i = true) (z : α → Bool) :
    ∀ k, F^[k + 1] z = F^[k] z ∨ k ≤ (univ.filter fun i => F^[k] z i = true).card := by
  intro k
  induction k with
  | zero => right; exact Nat.zero_le _
  | succ k ih =>
    by_cases hfix : F^[k + 1 + 1] z = F^[k + 1] z
    · left; exact hfix
    · right
      rcases ih with h | h
      · exfalso; apply hfix
        rw [Function.iterate_succ_apply', h, ← Function.iterate_succ_apply' F k z, h]
      · have hsub : (univ.filter fun i => F^[k] z i = true) ⊆
            (univ.filter fun i => F^[k + 1] z i = true) := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          rw [Function.iterate_succ_apply']; exact hF _ _ hi
        have hne : (univ.filter fun i => F^[k] z i = true) ≠
            (univ.filter fun i => F^[k + 1] z i = true) := by
          intro he
          -- then the two maps are equal, so k + 1 + 1 is fixed as well
          have hfun : F^[k + 1] z = F^[k] z := by
            funext i
            have := congrArg (fun S => i ∈ S) he
            simp only [mem_filter, mem_univ, true_and] at this
            cases h1 : F^[k + 1] z i <;> cases h2 : F^[k] z i <;> simp_all
          apply hfix
          rw [Function.iterate_succ_apply', hfun, ← Function.iterate_succ_apply' F k z, hfun]
        have := card_lt_card (lt_of_le_of_ne hsub hne)
        omega

lemma settles_at {α : Type*} [Fintype α] [DecidableEq α] (F : (α → Bool) → (α → Bool))
    (hF : ∀ z i, z i = true → F z i = true) (z : α → Bool) :
    ∀ m, F^[Fintype.card α + m] z = F^[Fintype.card α] z := by
  have key : F^[Fintype.card α + 1] z = F^[Fintype.card α] z := by
    rcases settles F hF z (Fintype.card α) with h | h
    · exact h
    · have hle := card_le_univ (univ.filter fun i => F^[Fintype.card α] z i = true)
      have hall : ∀ i, F^[Fintype.card α] z i = true := by
        have heq : (univ.filter fun i => F^[Fintype.card α] z i = true) = univ :=
          eq_univ_of_card _ (le_antisymm hle h)
        intro i
        have : i ∈ (univ.filter fun i => F^[Fintype.card α] z i = true) := by
          rw [heq]; exact mem_univ i
        simpa using this
      rw [Function.iterate_succ_apply']
      funext i; rw [hall i]; exact hF _ _ (hall i)
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' F, key]

/-- The two-tick map seen from the frame moving one place per two ticks. -/
def grow (N : ℕ) (z : ZMod N → Bool) : ZMod N → Bool := fun i => (z i || (z (i - 1) && z (i + 1)))

/-- The row after `2k` ticks, read from the moving frame. -/
def frame (N : ℕ) (x : ZMod N → Bool) (k : ℕ) : ZMod N → Bool :=
  fun i => (norRow N)^[2 * k] x (i - k)

lemma frame_succ (N : ℕ) (x : ZMod N → Bool) (k : ℕ) :
    frame N x (k + 1) = grow N (frame N x k) := by
  funext i
  simp only [frame, grow]
  have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply', norRow_twice]
  have a1 : i - ((k + 1 : ℕ) : ZMod N) + 1 = i - k := by push_cast; ring
  have a2 : i - ((k + 1 : ℕ) : ZMod N) = i - 1 - k := by push_cast; ring
  have a3 : i - ((k + 1 : ℕ) : ZMod N) + 2 = i + 1 - k := by push_cast; ring
  rw [a3, a1, a2]

lemma frame_eq (N : ℕ) (x : ZMod N → Bool) (k : ℕ) : frame N x k = (grow N)^[k] (frame N x 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [frame_succ, ih, Function.iterate_succ_apply']

/-- **The row of one NOR on a ring repeats with a period dividing `2N`, after at most `2N` ticks**,
from every start. -/
theorem norRow_repeats (N : ℕ) [NeZero N] (x : ZMod N → Bool) (t : ℕ) (ht : 2 * N ≤ t) :
    (norRow N)^[t + 2 * N] x = (norRow N)^[t] x := by
  have hF : ∀ z i, z i = true → grow N z i = true := by
    intro z i h; simp [grow, h]
  have hcard : Fintype.card (ZMod N) = N := ZMod.card N
  -- even times
  have heven : ∀ k, N ≤ k → (norRow N)^[2 * k + 2 * N] x = (norRow N)^[2 * k] x := by
    intro k hk
    have hz : ∀ m, frame N x (N + m) = frame N x N := by
      intro m
      rw [frame_eq N x (N + m), frame_eq N x N]
      have := settles_at (grow N) hF (frame N x 0) m
      rw [hcard] at this; exact this
    have hA : ∀ K, (norRow N)^[2 * K] x = fun i => frame N x K (i + K) := by
      intro K; funext i; simp [frame]
    obtain ⟨m, rfl⟩ : ∃ m, k = N + m := ⟨k - N, by omega⟩
    rw [show 2 * (N + m) + 2 * N = 2 * (N + (m + N)) by ring, hA, hA, hz, hz]
    funext i
    congr 1
    push_cast
    simp only [ZMod.natCast_self]
    ring
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' t
  · subst hk; exact heven k (by omega)
  · subst hk
    have : 2 * k + 1 + 2 * N = (2 * k + 2 * N) + 1 := by ring
    rw [this, Function.iterate_succ_apply', Function.iterate_succ_apply', heven k (by omega)]

/-! ## G6. One bit a place: every role-turn wiring is a third-order rule on the written values -/

/-- The value the gate writes at place `m` in tick `t` (slot `r` after the gate). -/
def written (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) (x : G → Fin 3 → Bool) (t : ℕ) (m : G) : Bool :=
  gate ((step π s)^[t] x m) 2

lemma iter_succ (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) (x : G → Fin 3 → Bool) (t : ℕ) (i : G)
    (j : Fin 3) : (step π s)^[t + 1] x i j = gate ((step π s)^[t] x (i - s j)) (π j) := by
  rw [Function.iterate_succ_apply']; rfl

/-- **The turn `p ← q, q ← r, r ← p`:** the written value at `(m, t + 3)` is the written value at
`(m − s_r − s_p − s_q, t)` xor the NOR of the written values at `(m − s_p − s_q, t + 1)` and
`(m − s_q, t + 2)`. For the shifts `(−1, 1, −1)` the three inputs sit at `m + 1`, `m`, `m − 1`. -/
theorem written_rotate (s : Fin 3 → G) (x : G → Fin 3 → Bool) (t : ℕ) (m : G) :
    written (finRotate 3) s x (t + 3) m =
      xor (written (finRotate 3) s x t (m - s 2 - s 0 - s 1))
        (nor (written (finRotate 3) s x (t + 1) (m - s 0 - s 1))
             (written (finRotate 3) s x (t + 2) (m - s 1))) := by
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have e2 : ∀ (u : ℕ) (i : G), (step (finRotate 3) s)^[u + 1] x i 2 =
      (step (finRotate 3) s)^[u] x (i - s 2) 0 := by
    intro u i; rw [iter_succ, r2]; simp [gate]
  have e0 : ∀ (u : ℕ) (i : G), (step (finRotate 3) s)^[u + 1] x i 0 =
      (step (finRotate 3) s)^[u] x (i - s 0) 1 := by
    intro u i; rw [iter_succ, r0]; simp [gate]
  have e1 : ∀ (u : ℕ) (i : G), (step (finRotate 3) s)^[u + 1] x i 1 =
      written (finRotate 3) s x u (i - s 1) := by
    intro u i; rw [iter_succ, r1]; rfl
  show gate _ 2 = _
  unfold gate
  rw [show t + 3 = (t + 2) + 1 from rfl, e2, e0, e1, e0, e1, e1]
  simp

/-- **The other turn `p ← r, q ← p, r ← q`:** the same rule with the NOR's inputs at
`(m − s_p, t + 2)` and `(m − s_q − s_p, t + 1)`. -/
theorem written_rotate_back (s : Fin 3 → G) (x : G → Fin 3 → Bool) (t : ℕ) (m : G) :
    written (finRotate 3).symm s x (t + 3) m =
      xor (written (finRotate 3).symm s x t (m - s 2 - s 1 - s 0))
        (nor (written (finRotate 3).symm s x (t + 2) (m - s 0))
             (written (finRotate 3).symm s x (t + 1) (m - s 1 - s 0))) := by
  have r0 : (finRotate 3).symm 0 = 2 := by decide
  have r1 : (finRotate 3).symm 1 = 0 := by decide
  have r2 : (finRotate 3).symm 2 = 1 := by decide
  have e2 : ∀ (u : ℕ) (i : G), (step (finRotate 3).symm s)^[u + 1] x i 2 =
      (step (finRotate 3).symm s)^[u] x (i - s 2) 1 := by
    intro u i; rw [iter_succ, r2]; simp [gate]
  have e1 : ∀ (u : ℕ) (i : G), (step (finRotate 3).symm s)^[u + 1] x i 1 =
      (step (finRotate 3).symm s)^[u] x (i - s 1) 0 := by
    intro u i; rw [iter_succ, r1]; simp [gate]
  have e0 : ∀ (u : ℕ) (i : G), (step (finRotate 3).symm s)^[u + 1] x i 0 =
      written (finRotate 3).symm s x u (i - s 0) := by
    intro u i; rw [iter_succ, r0]; rfl
  show gate _ 2 = _
  unfold gate
  rw [show t + 3 = (t + 2) + 1 from rfl, e2, e1, e0, e0, e1, e0]
  simp

/-! ## G7. Not rule 30 in disguise: a rule-30 row on a ring loses, the gate's net does not -/

/-- A row of rule 30 on a ring of `N` places: `x'(i) = x(i−1) xor (x(i) or x(i+1))`. -/
def rule30Row (N : ℕ) (x : ZMod N → Bool) : ZMod N → Bool :=
  fun i => xor (x (i - 1)) (x i || x (i + 1))

/-- **Rule 30 on any ring loses:** all bits and all ticks both go to all ticks. -/
theorem rule30Row_loses (N : ℕ) [NeZero N] : ¬ Function.Injective (rule30Row N) := by
  intro h
  have : rule30Row N (fun _ => true) = rule30Row N (fun _ => false) := by
    funext i; simp [rule30Row]
  have := congrFun (h this) 0
  simp at this

/-- **No one-to-one relabelling of states turns a tick of a machine that loses nothing into a tick
of a rule-30 ring.** So neither the gate's net on a ring (G3) nor either of its halves is a rule-30
row by any such relabelling. (A many-to-one reading is not excluded here.) -/
theorem not_rule30_relabelled {S : Type*} (f : S → S) (hf : Function.Injective f) (N : ℕ) [NeZero N]
    (e : S ≃ (ZMod N → Bool)) : ¬ ∀ y, e (f y) = rule30Row N (e y) := by
  intro h
  apply rule30Row_loses N
  intro a b hab
  have ha := h (e.symm a); have hb := h (e.symm b)
  simp only [Equiv.apply_symm_apply] at ha hb
  rw [← ha, ← hb] at hab
  exact e.symm.injective (hf (e.injective hab))

end TopDown.Floor.GateOfThree
