import TopDown.Floor.ArmLoops
import TopDown.Floor.NandValve

/-!
# The two hand steps of BOT-215, in Lean (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-215
**Shows:**
- `decode_loopStep`, `decode_iterate`: the numbered states of `step Loop` (`loopStep`) and the ten-node states (`netStep`) are the same machine: decoding a numbered state after `k` ticks is `k` ticks of `netStep` on the decoded state.
- `pinned_ticking_of_class`: every one of the 1024 starts whose class under the complement boolean map valve and the full loop is `(6, 6, 1, true)` (the class of the 600) is, after the 32 ticks that `attractor` uses, a state with the latch pinned (`l0 = 1`, `l1 = 0`) and the triangle not on `000`/`111`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.ArmLoopsJoin
open TopDown.Floor.ArmLoops

open TopDown.Floor.NandLoop TopDown.Floor.NandValve TopDown.Floor.RegionBehindHorizon TopDown.Floor.RingClocks TopDown.Floor.RingLinks Function Fin.CommRing

/-! ## 1. Numbered states and gate states are one machine -/

theorem decode_encode : ∀ x : Fin 10 → Bool, decode (encode x) = x := by
  decide +kernel

theorem decode_loopStep (v : Bool → Bool → Bool) (full : Bool) (n : ℕ) :
    decode (loopStep v full n) = netStep v full (decode n) := by
  unfold loopStep; exact decode_encode _

theorem decode_iterate (v : Bool → Bool → Bool) (full : Bool) (k n : ℕ) :
    decode ((loopStep v full)^[k] n) = (netStep v full)^[k] (decode n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, iterate_succ_apply, ih, decode_loopStep]

/-! ## 2. The class of the 600 is pinned and ticking after 32 ticks -/

/-- The check on the fast form, for one start: if its class is that of the 600 then its attractor state
has the latch `1` and a colour that is neither `0` nor `7`. -/
def joinOk (f : ℕ → ℕ) (n : ℕ) : Bool :=
  cls f n != (6, 6, 1, true) ||
    (latchOf (attractor f n) == 1 && colourOf (attractor f n) != 0 && colourOf (attractor f n) != 7)

set_option Elab.async false in
theorem joinOk_fast : ∀ n < 1024, joinOk (fastStep nandN true) n = true := by
  decide +kernel

theorem joinOk_loop (n : ℕ) (hn : n < 1024) : joinOk (loopStep nandV true) n = true := by
  have h := agree_spec fastStep_agrees.1
  have hc := cls_agree h hn
  have ha : attractor (loopStep nandV true) n = attractor (fastStep nandN true) n :=
    (iterate_agree h 32 n hn).1
  unfold joinOk
  rw [hc, ha]
  exact joinOk_fast n hn

/-- The three low bits of a number are the triangle: its ring state is read off `n % 8`. -/
theorem ticking_of_colour (a : ℕ) (h0 : a % 8 ≠ 0) (h7 : a % 8 ≠ 7) :
    ringStep^[2] (aOf (decode a)) ≠ aOf (decode a) := by
  have key : aOf (decode a) = aOf (decode (a % 8)) := by
    funext i; fin_cases i <;> simp [aOf, decode, bitN] <;> omega
  rw [key]
  have hr : a % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize a % 8 = c at h0 h7 hr ⊢
  interval_cases c <;> first | exact absurd rfl h0 | exact absurd rfl h7 | decide

/-- **The class of the 600 is pinned and ticking.** After the 32 ticks of `attractor`, every start whose
class (NAND valve, full loop) is `(6, 6, 1, true)` has `l0 = 1`, `l1 = 0` and its triangle not on
`000`/`111`. -/
theorem pinned_ticking_of_class (n : ℕ) (hn : n < 1024)
    (hc : cls (loopStep nandV true) n = (6, 6, 1, true)) :
    ((netStep nandV true)^[32] (decode n)) 8 = true ∧ ((netStep nandV true)^[32] (decode n)) 9 = false ∧
      ringStep^[2] (aOf ((netStep nandV true)^[32] (decode n))) ≠
        aOf ((netStep nandV true)^[32] (decode n)) := by
  have h := joinOk_loop n hn
  unfold joinOk at h
  rw [hc] at h
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hl, hc0⟩, hc7⟩ := h
  have e : (netStep nandV true)^[32] (decode n) = decode (attractor (loopStep nandV true) n) := by
    unfold attractor; rw [decode_iterate]
  rw [e]
  unfold latchOf at hl
  unfold colourOf at hc0 hc7
  refine ⟨?_, ?_, ticking_of_colour _ hc0 hc7⟩
  · have : ((8 : Fin 10) : ℕ) = 8 := rfl
    simp only [decode, bitN, beq_iff_eq, this]; omega
  · have : ((9 : Fin 10) : ℕ) = 9 := rfl
    simp only [decode, bitN, this, beq_eq_false_iff_ne, ne_eq]; omega

/-- **The join.** The 600 starts of the NAND valve and full loop that end on the colour clock with the
latch pinned (`nand_full_survives`), and for each of them: after 32 ticks, the pentagon's entry `b0`
follows `thirdPat s` for some phase `s`, from 20 ticks later on. -/
theorem six_hundred_join :
    (classes (loopStep nandV true) 1024).count (6, 6, 1, true) = 600 ∧
    ∀ n < 1024, cls (loopStep nandV true) n = (6, 6, 1, true) →
      ∃ s, ∀ t, ((netStep nandV true)^[t + 20] ((netStep nandV true)^[32] (decode n))) 3 =
        thirdPat s (t + 20) := by
  refine ⟨nand_full_survives.1, fun n hn hc => ?_⟩
  obtain ⟨h8, h9, ht⟩ := pinned_ticking_of_class n hn hc
  exact closed_pentagon_thirds _ h8 h9 ht

/-! ## 3. From the entry to every pentagon gate -/

/-- **Every pentagon gate.** From a pinned state with the triangle ticking: pentagon gate `j` at tick
`t + 20 + j` holds `thirdPat s (t + 20)`, flipped when `j` is odd. -/
theorem pentagon_gate_thirds (x : Fin 10 → Bool) (h8 : x 8 = true) (h9 : x 9 = false)
    (htri : ringStep^[2] (aOf x) ≠ aOf x) :
    ∃ s, ∀ (t j : ℕ), j ≤ 4 →
      bOf ((netStep nandV true)^[t + 20 + j] x) (j : Fin 5) = (thirdPat s (t + 20) ^^ odd? j) := by
  obtain ⟨s, hs⟩ := triangle_stream (aOf x) htri 2
  refine ⟨s, fun t j hj => ?_⟩
  rw [(pinned_forever x h8 h9 (t + 20 + j)).2.2]
  have hb := congrFun (oneway_run nandV x (t + 20 + j)).2 (j : Fin 5)
  rw [hb, show (fun k => (ringStep^[k] (aOf x)) 2) = six s from funext hs]
  exact coprime_gate (m := 4) (Or.inr rfl) s (bOf x) t j hj

/-- **Thirds or two thirds at every pentagon gate.** Over any six consecutive ticks from tick `20 + j`
on, pentagon gate `j` is on 2 times if `j` is even and 4 times if `j` is odd. -/
theorem pentagon_gate_window (x : Fin 10 → Bool) (h8 : x 8 = true) (h9 : x 9 = false)
    (htri : ringStep^[2] (aOf x) ≠ aOf x) (t j : ℕ) (hj : j ≤ 4) :
    ((List.range 6).map (fun k =>
        bOf ((netStep nandV true)^[t + 20 + j + k] x) (j : Fin 5))).count true =
      if odd? j then 4 else 2 := by
  obtain ⟨s, hs⟩ := pentagon_gate_thirds x h8 h9 htri
  have : (List.range 6).map (fun k => bOf ((netStep nandV true)^[t + 20 + j + k] x) (j : Fin 5)) =
      (List.range 6).map (fun k => thirdPat s (t + 20 + k) ^^ odd? j) := by
    apply List.map_congr_left
    intro k _
    have := hs (t + k) j hj
    rw [show t + k + 20 + j = t + 20 + j + k by ring] at this
    rw [this, Nat.add_right_comm t k 20]
  rw [this, thirdPat_window_flip]

/-- **The 600 and every pentagon gate.** For every start of the class of the 600, after 32 ticks every
pentagon gate is on a third or two thirds of the time (six-tick windows from 20 + j ticks later). -/
theorem six_hundred_pentagon_windows :
    (classes (loopStep nandV true) 1024).count (6, 6, 1, true) = 600 ∧
    ∀ n < 1024, cls (loopStep nandV true) n = (6, 6, 1, true) →
      ∀ (t j : ℕ), j ≤ 4 →
        ((List.range 6).map (fun k =>
          bOf ((netStep nandV true)^[t + 20 + j + k] ((netStep nandV true)^[32] (decode n)))
            (j : Fin 5))).count true = if odd? j then 4 else 2 := by
  refine ⟨nand_full_survives.1, fun n hn hc t j hj => ?_⟩
  obtain ⟨h8, h9, ht⟩ := pinned_ticking_of_class n hn hc
  exact pentagon_gate_window _ h8 h9 ht t j hj

end TopDown.Floor.ArmLoopsJoin
