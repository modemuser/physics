import TopDown.Floor.RingLinks
import TopDown.Floor.NandLoop
import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# The model's arm rule: loops fed the triangle, the hub, the closed E8 machine (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-211, BOT-212, BOT-213, BOT-214, BOT-215
**Shows:**
- The law of a loop fed the triangle, for EVERY length `N` (the slot argument of `RingLinks`):
- `odd_lap`: in an odd loop one lap clears the slot where the stream is 1 and flips it where it is 0.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- the E8 construction redone, stage 3b. First reader and a hostile second reader (.json).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.ArmLoops

open TopDown.Floor.RingClocks TopDown.Floor.RingLinks Function Fin.CommRing

variable {m : ℕ}

/-! ## 1. A loop that listens: the lap of an odd loop -/

/-- **An odd loop's lap.** In a ring of `N = m + 1` NOT gates, `N` odd, whose gate 0 is
`NOR(own last, f)`: one lap later the entry holds `NOT y AND NOT f`. Where the stream is 1 the slot is
cleared; where it is 0 the slot is flipped. -/
theorem odd_lap (ho : Even m) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun eraseE f x (t + (m + 1)) 0 = (!(entryRun eraseE f x t 0) && !f (t + m)) := by
  have h : odd? m = false := by
    rcases ho with ⟨r, hr⟩; simp [odd?, hr]; omega
  rw [entry_lap, h]
  cases entryRun eraseE f x t 0 <;> cases f (t + m) <;> rfl

/-- The settled stream of every loop coprime to 6: on at the ticks with `(t + s) mod 6` equal to 0 or 4,
two ticks in six. -/
def pat (r : ℕ) : Bool := r == 0 || r == 4

def thirdPat (s t : ℕ) : Bool := pat ((t + s) % 6)

/-- **The law for a loop coprime to 6.** A ring of `N` NOT gates, `N` sharing no factor with 6, whose
gate 0 is `NOR(own last, the six-tick stream at phase s)`: from tick `4N` on the entry gate holds
`thirdPat s t`, whatever the loop's start. -/
theorem coprime_settles (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5) (s : ℕ) (x : Fin (m + 1) → Bool)
    (t : ℕ) : entryRun eraseE (six s) x (t + 4 * (m + 1)) 0 = thirdPat s (t + 4 * (m + 1)) := by
  have ho : Even m := by rcases hN with h | h <;> exact ⟨m / 2, by omega⟩
  have e4 := odd_lap ho (six s) x (t + 3 * (m + 1))
  have e3 := odd_lap ho (six s) x (t + 2 * (m + 1))
  have e2 := odd_lap ho (six s) x (t + 1 * (m + 1))
  have e1 := odd_lap ho (six s) x t
  rw [show t + 3 * (m + 1) + (m + 1) = t + 4 * (m + 1) by ring] at e4
  rw [show t + 2 * (m + 1) + (m + 1) = t + 3 * (m + 1) by ring] at e3
  rw [show t + 1 * (m + 1) + (m + 1) = t + 2 * (m + 1) by ring] at e2
  rw [show t + (m + 1) = t + 1 * (m + 1) by ring] at e1
  rw [e4, e3, e2, e1]
  generalize entryRun eraseE (six s) x t 0 = a
  unfold six thirdPat
  have hr6 : (t + s) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h0 : (t + m + s) % 6 = ((t + s) % 6 + (m + 1) % 6 + 5) % 6 := by omega
  have h1 : (t + 1 * (m + 1) + m + s) % 6 = ((t + s) % 6 + 2 * ((m + 1) % 6) + 5) % 6 := by omega
  have h2 : (t + 2 * (m + 1) + m + s) % 6 = ((t + s) % 6 + 3 * ((m + 1) % 6) + 5) % 6 := by omega
  have h3 : (t + 3 * (m + 1) + m + s) % 6 = ((t + s) % 6 + 4 * ((m + 1) % 6) + 5) % 6 := by omega
  have h4 : (t + 4 * (m + 1) + s) % 6 = ((t + s) % 6 + 4 * ((m + 1) % 6)) % 6 := by omega
  rw [h0, h1, h2, h3, h4]
  generalize (t + s) % 6 = r at hr6
  rcases hN with h | h <;> rw [h] <;> interval_cases r <;> revert a <;> decide

/-- **The loop forgets its start.** Two starts of a loop coprime to 6, under the same stream, agree at
the entry from tick `4N` on. -/
theorem coprime_forgets (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5) (s : ℕ) (x x' : Fin (m + 1) → Bool)
    (t : ℕ) : entryRun eraseE (six s) x (t + 4 * (m + 1)) 0 = entryRun eraseE (six s) x' (t + 4 * (m + 1)) 0 := by
  rw [coprime_settles hN, coprime_settles hN]

/-- **Every gate of the loop.** Gate `j` at tick `t + j` (from `t = 4N` on) holds the settled stream,
flipped when `j` is odd. -/
theorem coprime_gate (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5) (s : ℕ) (x : Fin (m + 1) → Bool)
    (t j : ℕ) (hj : j ≤ m) :
    entryRun eraseE (six s) x (t + 4 * (m + 1) + j) (j : Fin (m + 1)) = (thirdPat s (t + 4 * (m + 1)) ^^ odd? j) := by
  rw [entry_travel _ _ _ _ _ hj, coprime_settles hN]

/-- **Two in six.** The settled stream is on at exactly two of any six consecutive ticks. -/
theorem thirdPat_window (s t : ℕ) :
    ((List.range 6).map (fun k => thirdPat s (t + k))).count true = 2 := by
  have : (List.range 6).map (fun k => thirdPat s (t + k)) =
      (List.range 6).map (fun k => pat (((t + s) % 6 + k) % 6)) := by
    apply List.map_congr_left; intro k _; unfold thirdPat; congr 1; omega
  rw [this]
  have hr6 : (t + s) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize (t + s) % 6 = r at hr6
  interval_cases r <;> decide

/-- **Thirds at every gate.** Flipped, the stream is on at four of any six consecutive ticks: so an
even-numbered gate of the loop is on a third of the time and an odd-numbered gate two thirds. -/
theorem thirdPat_window_flip (s t : ℕ) (b : Bool) :
    ((List.range 6).map (fun k => thirdPat s (t + k) ^^ b)).count true = if b then 4 else 2 := by
  have : (List.range 6).map (fun k => thirdPat s (t + k) ^^ b) =
      (List.range 6).map (fun k => pat (((t + s) % 6 + k) % 6) ^^ b) := by
    apply List.map_congr_left; intro k _; unfold thirdPat; congr 2; omega
  rw [this]
  have hr6 : (t + s) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize (t + s) % 6 = r at hr6
  cases b <;> interval_cases r <;> decide

/-! ## 2. Loops sharing the factor 3: halves -/

/-- **A stream that flips every lap.** If `f (u + N) = NOT f u` for every `u` (`N` odd), then from tick
`2N` on the entry holds `NOT f` one tick back: it forgets its start. -/
theorem flip_stream_settles (ho : Even m) (f : ℕ → Bool) (hf : ∀ u, f (u + (m + 1)) = !f u)
    (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun eraseE f x (t + 2 * (m + 1)) 0 = !f (t + (m + 1) + m) := by
  have e2 := odd_lap ho f x (t + (m + 1))
  have e1 := odd_lap ho f x t
  rw [show t + (m + 1) + (m + 1) = t + 2 * (m + 1) by ring] at e2
  rw [e2, e1, show t + (m + 1) + m = t + m + (m + 1) by ring, hf]
  cases entryRun eraseE f x t 0 <;> cases f (t + m) <;> rfl

lemma six_flip (s u N : ℕ) (hN : N % 6 = 3) : six s (u + N) = !six s u := by
  unfold six
  have h : (u + N + s) % 6 = ((u + s) % 6 + 3) % 6 := by omega
  rw [h]
  have hr6 : (u + s) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize (u + s) % 6 = r at hr6
  interval_cases r <;> decide

/-- **The law for an odd multiple of 3.** From tick `2N` on the entry is the NOT of the six-tick stream
one tick back: three ticks in six, halves, whatever the start. -/
theorem three_settles (hN : (m + 1) % 6 = 3) (s : ℕ) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun eraseE (six s) x (t + 2 * (m + 1)) 0 = !six s (t + (m + 1) + m) := by
  have ho : Even m := ⟨m / 2, by omega⟩
  exact flip_stream_settles ho (six s) (fun u => six_flip s u (m + 1) hN) x t

/-- Halves: the NOT of the six-tick stream is on at three of any six consecutive ticks. -/
theorem six_window (s t : ℕ) (b : Bool) :
    ((List.range 6).map (fun k => six s (t + k) ^^ b)).count true = 3 := by
  have : (List.range 6).map (fun k => six s (t + k) ^^ b) =
      (List.range 6).map (fun k => decide (((t + s) % 6 + k) % 6 < 3) ^^ b) := by
    apply List.map_congr_left; intro k _; unfold six; congr 3; omega
  rw [this]
  have hr6 : (t + s) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize (t + s) % 6 = r at hr6
  cases b <;> interval_cases r <;> decide

/-! ## 3. The driver: a ring of three NOT gates -/

/-- **The triangle's stream.** At any gate of a ring of three NOT gates that ticks (does not repeat after
two ticks: 6 of the 8 starts, `RingClocks.count_three_six`), the stream is three ones and three zeros
at some phase. -/
theorem triangle_stream (x : Fin 3 → Bool) (hx : ringStep^[2] x ≠ x) (i : Fin 3) :
    ∃ s, ∀ t, (ringStep^[t] x) i = six s t := by
  have key : ∀ x : Fin 3 → Bool, ringStep^[2] x ≠ x → ∀ i : Fin 3,
      ∃ s < 6, ∀ t < 6, (ringStep^[t] x) i = six s t := by decide
  obtain ⟨s, -, h⟩ := key x hx i
  refine ⟨s, fun t => ?_⟩
  have per : IsPeriodicPt ringStep 6 x := ringStep_returns (m := 2) x
  rw [← per.iterate_mod_apply, h (t % 6) (Nat.mod_lt _ (by norm_num))]
  simp only [six]; rw [show (t % 6 + s) % 6 = (t + s) % 6 by omega]

/-- **The triangle's other cycle.** On the two starts that repeat after two ticks (`000`, `111`) every
gate flips every tick. -/
theorem triangle_still_pair (x : Fin 3 → Bool) (hx : ringStep^[2] x = x) (i : Fin 3) (t : ℕ) :
    (ringStep^[t] x) i = (x i ^^ odd? t) := by
  have key : ∀ x : Fin 3 → Bool, ringStep^[2] x = x → ∀ i j : Fin 3, x i = x j := by decide
  rw [ringStep_iterate, key x hx (i - (t : Fin 3)) i]

/-! ## 4. The listening net: a triangle drives a loop, nothing writes back -/

/-- The triangle runs free; the loop's gate 0 is `NOR(own last, triangle gate g)`. -/
def listenStep (g : Fin 3) (z : (Fin 3 → Bool) × (Fin (m + 1) → Bool)) :
    (Fin 3 → Bool) × (Fin (m + 1) → Bool) :=
  (ringStep z.1, entryStep eraseE (z.1 g) z.2)

/-- The listening net is the free triangle beside a loop fed the triangle's stream (by construction:
nothing writes back). -/
theorem listen_run (g : Fin 3) (z : (Fin 3 → Bool) × (Fin (m + 1) → Bool)) (t : ℕ) :
    (listenStep g)^[t] z = (ringStep^[t] z.1, entryRun eraseE (fun k => (ringStep^[k] z.1) g) z.2 t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; rfl

/-- **Thirds.** A loop of `N` gates, `N` sharing no factor with 6, listening to a ticking triangle: from
tick `4N` on its entry follows `thirdPat s` for a phase `s` set by the triangle alone (whatever the
loop's start). -/
theorem listen_thirds (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5) (g : Fin 3) (d : Fin 3 → Bool)
    (hd : ringStep^[2] d ≠ d) :
    ∃ s, ∀ (y : Fin (m + 1) → Bool) (t : ℕ),
      ((listenStep g)^[t + 4 * (m + 1)] (d, y)).2 0 = thirdPat s (t + 4 * (m + 1)) := by
  obtain ⟨s, hs⟩ := triangle_stream d hd g
  refine ⟨s, fun y t => ?_⟩
  rw [listen_run]
  show entryRun eraseE (fun k => (ringStep^[k] d) g) y (t + 4 * (m + 1)) 0 = _
  rw [show (fun k => (ringStep^[k] d) g) = six s from funext hs]
  exact coprime_settles hN s y t

/-- **Halves at an odd multiple of 3**, from every start, when the triangle ticks. -/
theorem listen_three (hN : (m + 1) % 6 = 3) (g : Fin 3) (d : Fin 3 → Bool) (hd : ringStep^[2] d ≠ d) :
    ∃ s, ∀ (y : Fin (m + 1) → Bool) (t : ℕ),
      ((listenStep g)^[t + 2 * (m + 1)] (d, y)).2 0 = !six s (t + (m + 1) + m) := by
  obtain ⟨s, hs⟩ := triangle_stream d hd g
  refine ⟨s, fun y t => ?_⟩
  rw [listen_run]
  show entryRun eraseE (fun k => (ringStep^[k] d) g) y (t + 2 * (m + 1)) 0 = _
  rw [show (fun k => (ringStep^[k] d) g) = six s from funext hs]
  exact three_settles hN s y t

/-- **Halves on the triangle's other cycle**, for every odd loop. -/
theorem listen_still_pair (ho : Even m) (g : Fin 3) (d : Fin 3 → Bool) (hd : ringStep^[2] d = d)
    (y : Fin (m + 1) → Bool) (t : ℕ) :
    ((listenStep g)^[t + 2 * (m + 1)] (d, y)).2 0 = !(d g ^^ odd? (t + (m + 1) + m)) := by
  rw [listen_run]
  show entryRun eraseE (fun k => (ringStep^[k] d) g) y (t + 2 * (m + 1)) 0 = _
  rw [show (fun k => (ringStep^[k] d) g) = (fun k => d g ^^ odd? k) from
    funext (triangle_still_pair d hd g)]
  apply flip_stream_settles ho
  intro u
  have : odd? (u + (m + 1)) = !odd? u := by
    rcases ho with ⟨r, hr⟩; simp only [odd?]; subst hr
    rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h] <;> omega
  rw [this]; cases d g <;> cases odd? u <;> rfl

/-- **Even and not a multiple of 6: the loop freezes** when the triangle ticks (stage 2's theorem,
`RingLinks.return_even_freezes`, read in the listening net). -/
theorem listen_even_freezes (he : Even (m + 1)) (h6 : ¬ 6 ∣ (m + 1)) (g : Fin 3) (d : Fin 3 → Bool)
    (hd : ringStep^[2] d ≠ d) (y : Fin (m + 1) → Bool) (t : ℕ) :
    ((listenStep g)^[t + 4 * (m + 1)] (d, y)).2 = fun i => odd? i.val := by
  obtain ⟨s, hs⟩ := triangle_stream d hd g
  rw [listen_run]
  show entryRun eraseE (fun k => (ringStep^[k] d) g) y (t + 4 * (m + 1)) = _
  rw [show (fun k => (ringStep^[k] d) g) = six s from funext hs, erase_run_is_fed]
  exact return_even_freezes he h6 s y t

/-- **A multiple of 6 keeps part of its start.** The loop of six fed at phase 0: from the start with
only gate 1 on its entry is never on in ticks 12 to 17; from the start with only gate 2 on it is on two
ticks in six (a third). -/
theorem six_keeps_start :
    ((List.range 6).map (fun k => entryRun eraseE (six 0) (fun i : Fin 6 => decide (i.val = 1)) (12 + k) 0)).count true = 0 ∧
    ((List.range 6).map (fun k => entryRun eraseE (six 0) (fun i : Fin 6 => decide (i.val = 2)) (12 + k) 0)).count true = 2 := by
  decide

/-- **Three eighths.** Of the 64 starts of the loop of six fed at phase 0, exactly 24 have the entry on
two ticks in six over ticks 12 to 17 (the law: `C(3, 2) / 2^3 = 3/8`). -/
theorem six_thirds_count :
    (Finset.univ.filter (fun x : Fin 6 → Bool =>
      ((List.range 6).map (fun k => entryRun eraseE (six 0) x (12 + k) 0)).count true = 2)).card = 24 := by
  decide +kernel

/-- **One stream for every length coprime to 6.** Two loops of different lengths, both sharing no
factor with 6, fed the same stream, carry the identical entry stream once both have settled. So the
settled entry of a loop of 5 (E8) and of 7 (E10) or 11 cannot be told apart. -/
theorem coprime_same_stream {m' : ℕ} (hN : (m + 1) % 6 = 1 ∨ (m + 1) % 6 = 5)
    (hN' : (m' + 1) % 6 = 1 ∨ (m' + 1) % 6 = 5) (s : ℕ) (x : Fin (m + 1) → Bool)
    (x' : Fin (m' + 1) → Bool) (t : ℕ) (h1 : 4 * (m + 1) ≤ t) (h2 : 4 * (m' + 1) ≤ t) :
    entryRun eraseE (six s) x t 0 = entryRun eraseE (six s) x' t 0 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' h2
  rw [coprime_settles hN, hu', coprime_settles hN', ← hu']

/-! ## 5. The closed machine: NandLoop is E8's three loops in one cycle -/

/-- The triangle `a0 a1 a2` and the pentagon `b0 … b4` of NandLoop's ten nodes. -/
def aOf (x : Fin 10 → Bool) : Fin 3 → Bool := ![x 0, x 1, x 2]
def bOf (x : Fin 10 → Bool) : Fin 5 → Bool := ![x 3, x 4, x 5, x 6, x 7]

/-- In NandLoop's one-way net the triangle runs free and the pentagon listens to `a2`: it is
`listenStep 2` on (triangle, pentagon), with the latch hanging off the pentagon. -/
theorem oneway_is_listening (v : Bool → Bool → Bool) (x : Fin 10 → Bool) :
    aOf (TopDown.Floor.NandLoop.netStep v false x) = ringStep (aOf x) ∧
      bOf (TopDown.Floor.NandLoop.netStep v false x) = entryStep eraseE (aOf x 2) (bOf x) := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [aOf, bOf, TopDown.Floor.NandLoop.netStep, ringStep, entryStep, eraseE, TopDown.Floor.RegionBehindHorizon.norB, RingClocks.nor]

theorem oneway_run (v : Bool → Bool → Bool) (x : Fin 10 → Bool) (t : ℕ) :
    aOf ((TopDown.Floor.NandLoop.netStep v false)^[t] x) = ringStep^[t] (aOf x) ∧
      bOf ((TopDown.Floor.NandLoop.netStep v false)^[t] x) =
        entryRun eraseE (fun k => (ringStep^[k] (aOf x)) 2) (bOf x) t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [iterate_succ_apply', (oneway_is_listening v _).1, (oneway_is_listening v _).2, ih.1, ih.2,
      iterate_succ_apply']
    exact ⟨rfl, rfl⟩

/-- **The closed machine keeps the thirds.** NandLoop (NAND valve, full loop: the latch writes back into
the triangle): from any state with the latch pinned (`l0 = 1, l1 = 0`) and the triangle ticking, the
pentagon's entry `b0` follows `thirdPat s` from tick 20 on, whatever the pentagon held. -/
theorem closed_pentagon_thirds (x : Fin 10 → Bool) (h8 : x 8 = true) (h9 : x 9 = false)
    (htri : ringStep^[2] (aOf x) ≠ aOf x) :
    ∃ s, ∀ t, ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.nandV true)^[t + 20] x) 3 = thirdPat s (t + 20) := by
  obtain ⟨s, hs⟩ := triangle_stream (aOf x) htri 2
  refine ⟨s, fun t => ?_⟩
  rw [(TopDown.Floor.NandLoop.pinned_forever x h8 h9 (t + 20)).2.2]
  have hb := congrFun (oneway_run TopDown.Floor.NandLoop.nandV x (t + 20)).2 0
  have e : ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.nandV false)^[t + 20] x) 3 =
      bOf ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.nandV false)^[t + 20] x) 0 := rfl
  rw [e, hb, show (fun k => (ringStep^[k] (aOf x)) 2) = six s from funext hs]
  exact coprime_settles (m := 4) (Or.inr rfl) s (bOf x) t

/-! ## 6. The hub of run 794 is the same net -/

/-- The hub: a ring of `N` gates entered at gate `e`, fed by gate `g` of the triangle (run 1266's
rebuild of run 794). With `e = 0` it is `listenStep g`. -/
def hubStep (e : Fin (m + 1)) (g : Fin 3) (z : (Fin 3 → Bool) × (Fin (m + 1) → Bool)) :
    (Fin 3 → Bool) × (Fin (m + 1) → Bool) :=
  (ringStep z.1, fun i => if i = e then RingClocks.nor (z.2 (i - 1)) (z.1 g) else !(z.2 (i - 1)))

theorem hub_entry_zero (g : Fin 3) : hubStep (m := m) 0 g = listenStep g := by
  funext z; rfl

/-- A box: the hub's six states from tick 30, the triangle started at `100` (it is back at `100` at
tick 30), the hub started at all zeros. -/
def box (N : ℕ) (e : Fin (N + 1)) (g : Fin 3) : List (Fin (N + 1) → Bool) :=
  (List.range 6).map fun k => ((hubStep e g)^[30 + k] (![true, false, false], fun _ => false)).2

/-- **Nine boxes at a hub of five.** The nine (tap, entry) pairs give nine different boxes. -/
theorem nine_boxes_five :
    ((List.finRange 3).flatMap fun g => (List.finRange 3).map fun e =>
      box 4 (Fin.castLE (by omega) e) g).Nodup := by
  decide +kernel

/-- **Three boxes at a hub of three.** The nine pairs give only three different boxes. -/
theorem three_boxes_three :
    (((List.finRange 3).flatMap fun g => (List.finRange 3).map fun e => box 2 e g).dedup).length = 3 := by
  decide +kernel

/-- **The hub of five forgets its start** for every tap and entry: every one of its 32 starts gives the
same box (so each box is one cycle). -/
theorem hub_five_forgets :
    ∀ g : Fin 3, ∀ e : Fin 3, ∀ y : Fin 5 → Bool,
      (List.range 6).map (fun k => ((hubStep (Fin.castLE (by omega) e) g)^[30 + k] (![true, false, false], y)).2) =
        box 4 (Fin.castLE (by omega) e) g := by
  decide +kernel

/-! ## 7. The diagrams: arm arithmetic -/

/-- **E8's diagram (Mathlib, Bourbaki order).** Node index 3 (Bourbaki node 4) is the only node with
three neighbours, and the edges are 0–2, 2–3, 3–1, 3–4, 4–5, 5–6, 6–7: removing node 3 leaves arms
{2, 0} (two nodes), {1} (one node) and {4, 5, 6, 7} (four nodes). -/
theorem e8_edges : (List.finRange 8).map (fun i => (List.finRange 8).filter (fun j => CoxeterMatrix.E₈.M i j == 3)) =
    [[2], [3], [0, 3], [1, 2, 4], [3, 5], [4, 6], [5, 7], [6]] := by decide

theorem e8_branch_node : ∀ i : Fin 8,
    (Finset.univ.filter (fun j => CoxeterMatrix.E₈.M i j = 3)).card = 3 ↔ i = 3 := by decide

/-- A loop's length class under listening: `true` when a loop of that length, fed the ticking triangle,
puts every one of its gates on a third or two thirds from every start (`listen_thirds`). -/
def thirdsLen (L : ℕ) : Bool := Nat.gcd L 6 == 1

/-- The arm rule under listening, read as arithmetic: loops `a + 1`; a triangle drives; the net has
thirds from every ticking start when some other loop's length shares no factor with 6. -/
def treeThirds (arms : List ℕ) : Bool :=
  let loops := arms.map (· + 1)
  loops.contains 3 && (loops.erase 3).any thirdsLen

/-- **Eight nodes: E8 alone.** Among the trees with one branch node of degree 3 on eight nodes (arms
`a ≤ b ≤ c`, `a + b + c = 7`), only arms `1, 2, 4` give a listening net with thirds. -/
theorem eight_nodes_E8_alone : ∀ a b c : Fin 8, 1 ≤ a.val → a ≤ b → b ≤ c → a.val + b.val + c.val = 7 →
    (treeThirds [a.val, b.val, c.val] = true ↔ (a.val, b.val, c.val) = (1, 2, 4)) := by decide

set_option synthInstance.maxSize 1024 in
/-- **E8 is the smallest.** No tree with one branch node of degree 3 or 4 on fewer than eight nodes has
a listening net with thirds. -/
theorem none_below_eight :
    (∀ a b c : Fin 7, 1 ≤ a.val → 1 ≤ b.val → 1 ≤ c.val → a.val + b.val + c.val ≤ 6 →
      treeThirds [a.val, b.val, c.val] = false) ∧
    (∀ a < 7, ∀ b < 7, ∀ c < 7, ∀ d < 7, (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ a + b + c + d ≤ 7) →
      treeThirds [a, b, c, d] = false) := by decide

/-- **The E series.** `E_n` (arms `1, 2, n - 4`) has thirds exactly when `n - 3` shares no
factor with 6 (`E8`, `E10`, `E14`, `E16`, …): true by the definition of `treeThirds`. -/
theorem E_series (k : ℕ) : treeThirds [1, 2, k] = thirdsLen (k + 1) := by
  have h2 : [2, 3, k + 1].erase 3 = [2, k + 1] := by simp
  simp only [treeThirds, List.map, h2]
  simp [thirdsLen]

/-- The D series and every tree with two arms of one: no thirds (two latches beside one loop). -/
theorem D_series (k : ℕ) : treeThirds [1, 1, k] = false := by
  unfold treeThirds
  by_cases hk : k = 2
  · subst hk; decide
  · have : ([1, 1, k].map (· + 1)).contains 3 = false := by simp; omega
    simp only [this, Bool.false_and]

/-- **Textbook (the finite list).** Loops `2 ≤ p ≤ q ≤ r` with `1/p + 1/q + 1/r > 1` (here
`qr + pr + pq > pqr`) are `(2, 2, r)`, `(2, 3, 3)`, `(2, 3, 4)`, `(2, 3, 5)`. -/
theorem finite_list (p q r : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : p * q * r < q * r + p * r + p * q) :
    p = 2 ∧ (q = 2 ∨ (q = 3 ∧ r ≤ 5)) := by
  have hp2 : p = 2 := by
    by_contra hne
    have : 3 ≤ p := by omega
    have h1 : 3 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ this
    have h2 : p * r ≤ q * r := Nat.mul_le_mul_right _ hpq
    have h3 : p * q ≤ q * r := by nlinarith
    nlinarith
  subst hp2
  refine ⟨rfl, ?_⟩
  by_cases hq : q = 2
  · exact Or.inl hq
  · right
    have hq3 : q = 3 := by
      by_contra hne
      have : 4 ≤ q := by omega
      nlinarith
    subst hq3
    exact ⟨rfl, by omega⟩

/-- **Among the finite-type diagrams only E8's listening net has thirds.** For loops `2 ≤ p ≤ q ≤ r`
with `1/p + 1/q + 1/r > 1`, the arm rule's net has thirds exactly at `(2, 3, 5)`. The reason is
arithmetic: the finite list ends at 5, and 5 is the first length above 1 sharing no factor with 6. -/
theorem finite_type_thirds (p q r : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : p * q * r < q * r + p * r + p * q) :
    treeThirds [p - 1, q - 1, r - 1] = true ↔ (p, q, r) = (2, 3, 5) := by
  obtain ⟨rfl, hq⟩ := finite_list p q r hp hpq hqr h
  rcases hq with rfl | ⟨rfl, hr⟩
  · -- loops 2, 2, r
    have e := D_series (r - 1)
    simp [e]
  · interval_cases r <;> decide

/-- A free ring of `L` NOT gates: its main period (`RingClocks.oneBit_period`), `2L` for odd `L`, `L` for
even `L`. -/
def freePeriod (L : ℕ) : ℕ := if L % 2 = 1 then 2 * L else L

/-- **The 30 of E8.** The joint period of E8's three loops running free, `lcm(2, 6, 10) = 30`, equals
E8's Coxeter number 30 (textbook); for E6 and E7 it does not (6 against 12, 12 against 18), nor for any
`D_n` (loops `2, 2, n - 2`; Coxeter number `2n - 2`, textbook): there the free period is at most
`2(n - 2)`. Arithmetic of the loop lengths only; the coupled listening net runs at period 6. -/
theorem coxeter_match (n : ℕ) (hn : 4 ≤ n) :
    Nat.lcm (Nat.lcm 2 2) (freePeriod (n - 2)) ≠ 2 * n - 2 ∧
    Nat.lcm (Nat.lcm (freePeriod 2) (freePeriod 3)) (freePeriod 3) = 6 ∧
    Nat.lcm (Nat.lcm (freePeriod 2) (freePeriod 3)) (freePeriod 4) = 12 ∧
    Nat.lcm (Nat.lcm (freePeriod 2) (freePeriod 3)) (freePeriod 5) = 30 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have hle : Nat.lcm (Nat.lcm 2 2) (freePeriod (n - 2)) ≤ 2 * (n - 2) := by
    have h22 : Nat.lcm 2 2 = 2 := by decide
    rw [h22]
    unfold freePeriod
    split_ifs with h
    · have : 2 ∣ 2 * (n - 2) := dvd_mul_right 2 _
      rw [Nat.lcm_eq_right this]
    · have h2 : 2 ∣ n - 2 := Nat.dvd_of_mod_eq_zero (by omega)
      rw [Nat.lcm_eq_right h2]; omega
  omega

end TopDown.Floor.ArmLoops

