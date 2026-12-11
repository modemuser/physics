import TopDown.Floor.RingClocks
import TopDown.Floor.NandLoop

/-!
# The model's links: what a link into a ring of NOT nodes can do (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-199, BOT-200, BOT-201, BOT-202, BOT-203
**Shows:**
- `entry_travel`, `entry_lap` (any `g`, any `N`): one lap later node 0 holds `g (y(t) xor (N - 1 odd)) f(t + N - 1)`, where `y(t)` is node 0's value at tick `t`. Each slot is updated from its OWN value and the link, and from nothing else.
- The three kinds of two-input entry (`erase_lap`, `write_lap`, `flip_lap`, even rings): an erase entry `boolean map(p, f)` only clears (`y AND NOT f`); a write entry `complement boolean map(p, f)` only sets (`y OR NOT f`); a flip entry `NOT(p XOR f)` flips (`y XOR f`), which is one-to-one (`flip_lap_injective`): it.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- the E8 construction redone, stage 2. First reader and a hostile second reader (.json). Put in: RING_WIRING (a ring of NOTs), one global tick, and the kind of link (LINK_ENTRY).
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.RingLinks

open TopDown.Floor.RingClocks Function Fin.CommRing

variable {m : ℕ}

/-! ## 1. A ring of NOT gates with one entry gate of any kind -/

/-- Gate 0 reads its predecessor and the link through `g`; every other gate is the NOT of the one
before. -/
def entryStep (g : Bool → Bool → Bool) (f : Bool) (x : Fin (m + 1) → Bool) : Fin (m + 1) → Bool :=
  fun i => if i = 0 then g (x (i - 1)) f else !(x (i - 1))

/-- The run under a link stream `f`. -/
def entryRun (g : Bool → Bool → Bool) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) : ℕ → Fin (m + 1) → Bool
  | 0 => x
  | t + 1 => entryStep g (f t) (entryRun g f x t)

lemma pred_zero : (0 : Fin (m + 1)) - 1 = (m : Fin (m + 1)) := by
  rw [zero_sub]
  have : ((m + 1 : ℕ) : Fin (m + 1)) = 0 := Fin.natCast_self _
  push_cast at this
  exact neg_eq_of_add_eq_zero_left this

/-- Along gates `1, …, m` gate 0's value travels on, flipped each step (any entry kind). -/
theorem entry_travel (g : Bool → Bool → Bool) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t j : ℕ)
    (hj : j ≤ m) : entryRun g f x (t + j) (j : Fin (m + 1)) = (entryRun g f x t 0 ^^ odd? j) := by
  induction j with
  | zero => simp [odd?]
  | succ j ih =>
    have hne : ((j + 1 : ℕ) : Fin (m + 1)) ≠ 0 := by
      intro h
      have := Fin.natCast_eq_zero.1 h
      exact absurd (Nat.le_of_dvd (Nat.succ_pos _) this) (by omega)
    rw [← add_assoc, entryRun, entryStep, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have hp : ((j + 1 : ℕ) : Fin (m + 1)) - 1 = (j : Fin (m + 1)) := by push_cast; ring
    rw [hp, ih (by omega), odd?_succ]
    cases entryRun g f x t 0 <;> cases odd? j <;> rfl

/-- **One lap, any entry.** Gate 0 one lap later is `g` of its own old value (flipped when `N - 1` is
odd) and the link: each slot is updated from itself and the link alone. -/
theorem entry_lap (g : Bool → Bool → Bool) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun g f x (t + (m + 1)) 0 = g (entryRun g f x t 0 ^^ odd? m) (f (t + m)) := by
  rw [← add_assoc, entryRun, entryStep, ite_eq_left_of_eq_true _ _ (eq_true rfl), pred_zero,
    entry_travel g f x t m le_rfl]

/-- **Slots never mix.** Under one and the same link stream, two runs whose gate 0 agrees at one tick
agree at that tick on every later lap, whatever the rest of the two rings holds. -/
theorem slot_keeps_its_own (g : Bool → Bool → Bool) (f : ℕ → Bool) (x x' : Fin (m + 1) → Bool) (t : ℕ)
    (h : entryRun g f x t 0 = entryRun g f x' t 0) (k : ℕ) :
    entryRun g f x (t + k * (m + 1)) 0 = entryRun g f x' (t + k * (m + 1)) 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, entry_lap, entry_lap, ih]

/-- **The ring is its slots.** At tick `t + m` gate `j` holds gate 0's value of tick `t + m - j`,
flipped when `j` is odd: two runs whose gate-0 streams agree over one lap agree everywhere. -/
theorem state_from_slots (g : Bool → Bool → Bool) (f : ℕ → Bool) (x x' : Fin (m + 1) → Bool) (t : ℕ)
    (h : ∀ j ≤ m, entryRun g f x (t + j) 0 = entryRun g f x' (t + j) 0) :
    entryRun g f x (t + m) = entryRun g f x' (t + m) := by
  funext i
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  have e : t + m = (t + (m - i.val)) + i.val := by omega
  have hc : ((i.val : ℕ) : Fin (m + 1)) = i := Fin.cast_val_eq_self i
  have t1 := entry_travel g f x (t + (m - i.val)) i.val hi
  have t2 := entry_travel g f x' (t + (m - i.val)) i.val hi
  rw [hc] at t1 t2
  rw [e, t1, t2, h _ (by omega)]

/-! ## 2. The three kinds of two-input entry -/

/-- The erase entry `NOR(p, f)`, the write entry `NAND(p, f)`, the OR entry `OR(NOT p, f)`, the flip
entry `NOT(p XOR f)`. -/
def eraseE (p f : Bool) : Bool := !(p || f)
def writeE (p f : Bool) : Bool := !(p && f)
def orE (p f : Bool) : Bool := !p || f
def flipE (p f : Bool) : Bool := !(p ^^ f)

lemma odd?_of_even (he : Even (m + 1)) : odd? m = true := by
  have hm : m % 2 = 1 := by rcases he with ⟨r, hr⟩; omega
  simp [odd?, hm]

/-- **Erase** (even ring): a slot only loses its one. -/
theorem erase_lap (he : Even (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun eraseE f x (t + (m + 1)) 0 = (entryRun eraseE f x t 0 && !f (t + m)) := by
  rw [entry_lap, odd?_of_even he]; cases entryRun eraseE f x t 0 <;> cases f (t + m) <;> rfl

/-- **Write** (even ring): a slot only gains a one. -/
theorem write_lap (he : Even (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun writeE f x (t + (m + 1)) 0 = (entryRun writeE f x t 0 || !f (t + m)) := by
  rw [entry_lap, odd?_of_even he]; cases entryRun writeE f x t 0 <;> cases f (t + m) <;> rfl

/-- **Flip** (even ring): a slot is flipped where the link is 1. -/
theorem flip_lap (he : Even (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun flipE f x (t + (m + 1)) 0 = (entryRun flipE f x t 0 ^^ f (t + m)) := by
  rw [entry_lap, odd?_of_even he]; cases entryRun flipE f x t 0 <;> cases f (t + m) <;> rfl

/-- **The flip entry sets nothing**: one lap later a slot still tells its old value (any ring size). -/
theorem flip_lap_injective (f : ℕ → Bool) (x x' : Fin (m + 1) → Bool) (t : ℕ)
    (h : entryRun flipE f x (t + (m + 1)) 0 = entryRun flipE f x' (t + (m + 1)) 0) :
    entryRun flipE f x t 0 = entryRun flipE f x' t 0 := by
  rw [entry_lap, entry_lap] at h
  cases h1 : entryRun flipE f x t 0 <;> cases h2 : entryRun flipE f x' t 0 <;>
    cases odd? m <;> cases f (t + m) <;> simp_all [flipE]

/-- Complement every gate. -/
def compl (x : Fin (m + 1) → Bool) : Fin (m + 1) → Bool := fun i => !x i

/-- **A write entry is an erase entry seen with ones and zeros swapped** (De Morgan): on the
complemented ring, a NAND entry fed `f` steps exactly as an erase entry fed `NOT f`. -/
theorem nand_entry_is_erase (f : Bool) (x : Fin (m + 1) → Bool) :
    entryStep writeE f (compl x) = compl (entryStep eraseE (!f) x) := by
  funext i; unfold entryStep compl
  by_cases hi : i = 0
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hi)]; generalize x (i - 1) = b; cases b <;> cases f <;> rfl
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hi)]

/-- **An OR entry is an erase entry seen with ones and zeros swapped**, fed the same link. -/
theorem or_entry_is_erase (f : Bool) (x : Fin (m + 1) → Bool) :
    entryStep orE f (compl x) = compl (entryStep eraseE f x) := by
  funext i; unfold entryStep compl
  by_cases hi : i = 0
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hi)]; generalize x (i - 1) = b; cases b <;> cases f <;> rfl
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hi)]

/-- `eraseE` is stage 1's link: `entryStep eraseE = RingClocks.fedStep`. -/
theorem erase_is_fed (f : Bool) (x : Fin (m + 1) → Bool) : entryStep eraseE f x = fedStep f x := by
  funext i; rfl

theorem erase_run_is_fed (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ) :
    entryRun eraseE f x t = fedRun f x t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [entryRun, fedRun, ih, erase_is_fed]

/-! ## 3. The tower's closed loop (BOT-066) with the gates as parameters -/

/-- NandLoop's 10-node network with the two entry gates (`a0`, `b0`) and the valve as parameters.
Node order `a0 a1 a2 b0 b1 b2 b3 b4 l0 l1`. -/
def loopE (entry valve : Bool → Bool → Bool) (full : Bool) (x : Fin 10 → Bool) : Fin 10 → Bool :=
  fun i =>
    match i with
    | 0 => if full then entry (x 2) (x 9) else !(x 2)
    | 1 => !(x 0)
    | 2 => !(x 1)
    | 3 => entry (x 7) (x 2)
    | 4 => !(x 3)
    | 5 => !(x 4)
    | 6 => !(x 5)
    | 7 => !(x 6)
    | 8 => valve (x 9) (x 7)
    | 9 => !(x 8)

/-- It is the tower's network: NOR entries and the valve of `NandLoop`. -/
theorem loopE_tower (valve : Bool → Bool → Bool) (full : Bool) :
    loopE TopDown.Floor.RegionBehindHorizon.norB valve full = TopDown.Floor.NandLoop.netStep valve full := by
  funext x i; fin_cases i <;> rfl

def nandB (x y : Bool) : Bool := !(x && y)

/-- **De Morgan for the whole loop.** Complementing every wire turns NOR entries with a NAND valve
into NAND entries with a NOR valve, and NOR entries with a NOR valve into NAND entries with a NAND
valve. So the counts of BOT-066 belong to "valve unlike the entries" and "valve like the entries",
not to NAND and NOR as such. -/
theorem loop_dual (full : Bool) (x : Fin 10 → Bool) :
    loopE nandB TopDown.Floor.NandLoop.norV full (fun i => !x i) = (fun i => !(loopE TopDown.Floor.RegionBehindHorizon.norB TopDown.Floor.NandLoop.nandV full x i)) ∧
    loopE nandB TopDown.Floor.NandLoop.nandV full (fun i => !x i) = (fun i => !(loopE TopDown.Floor.RegionBehindHorizon.norB TopDown.Floor.NandLoop.norV full x i)) := by
  constructor <;> funext i <;> fin_cases i <;>
    cases full <;> simp [loopE, nandB, TopDown.Floor.RegionBehindHorizon.norB, TopDown.Floor.NandLoop.norV, TopDown.Floor.NandLoop.nandV]

/-- **The NOR valve's own pin.** With the NOR valve, `l0 = 0, l1 = 1` stays for good. -/
theorem nor_pin_stays (full : Bool) (x : Fin 10 → Bool) (h8 : x 8 = false) (h9 : x 9 = true) :
    TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV full x 8 = false ∧ TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV full x 9 = true := by
  refine ⟨?_, ?_⟩
  · show TopDown.Floor.NandLoop.norV (x 9) (x 7) = false
    rw [h9]; cases x 7 <;> rfl
  · show (!(x 8)) = true
    rw [h8]; rfl

theorem nor_pin_forever (x : Fin 10 → Bool) (h8 : x 8 = false) (h9 : x 9 = true) (n : ℕ) :
    ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[n] x) 8 = false ∧ ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[n] x) 9 = true := by
  induction n generalizing x with
  | zero => exact ⟨h8, h9⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (nor_pin_stays true x h8 h9).1 (nor_pin_stays true x h8 h9).2

/-- **The NOR valve's pin freezes the floor.** Its output `l1 = 1` is the ACTIVE value of the floor's
NOR entry: `a0 = NOR(a2, 1) = 0` every tick, and from the third tick on the floor stands at `a = 010`
for good. -/
theorem nor_pin_freezes_floor (x : Fin 10 → Bool) (h8 : x 8 = false) (h9 : x 9 = true) (n : ℕ) :
    ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[n + 3] x) 0 = false ∧
      ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[n + 3] x) 1 = true ∧
      ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[n + 3] x) 2 = false := by
  have a0 : ∀ k, ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[k + 1] x) 0 = false := by
    intro k
    rw [Function.iterate_succ_apply']
    show TopDown.Floor.RegionBehindHorizon.norB _ (((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[k] x) 9) = false
    rw [(nor_pin_forever x h8 h9 k).2]; cases ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[k] x) 2 <;> rfl
  have a1 : ∀ k, ((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[k + 2] x) 1 = true := by
    intro k
    rw [Function.iterate_succ_apply']
    show (!(((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[k + 1] x) 0)) = true
    rw [a0 k]; rfl
  refine ⟨a0 (n + 2), a1 (n + 1), ?_⟩
  rw [Function.iterate_succ_apply']
  show (!(((TopDown.Floor.NandLoop.netStep TopDown.Floor.NandLoop.norV true)^[n + 2] x) 1)) = false
  rw [a1 n]; rfl

/-! ## 4. The return-wire rule: a loop closed through one erase entry fed by the clock of six -/

/-- The generation clock's stream at one gate: three ones, three zeros, at phase `s`. -/
def six (s t : ℕ) : Bool := decide ((t + s) % 6 < 3)

lemma six_period (s t : ℕ) (N : ℕ) (h : 6 ∣ N) : six s (t + N) = six s t := by
  obtain ⟨c, rfl⟩ := h
  unfold six; congr 1
  have : (t + 6 * c + s) % 6 = (t + s) % 6 := by omega
  rw [this]

/-- Within three laps every slot of an even loop whose length is not a multiple of 6 meets a 1. -/
lemma six_meets_one (s u N : ℕ) (he : Even N) (h6 : ¬ 6 ∣ N) :
    six s u = true ∨ six s (u + N) = true ∨ six s (u + 2 * N) = true := by
  rcases he with ⟨r, hr⟩
  have hN : N % 6 = 2 ∨ N % 6 = 4 := by omega
  unfold six; simp only [decide_eq_true_eq]
  have h1 : (u + N + s) % 6 = ((u + s) % 6 + N % 6) % 6 := by omega
  have h2 : (u + 2 * N + s) % 6 = ((u + s) % 6 + 2 * (N % 6)) % 6 := by omega
  rw [h1, h2]
  have : (u + s) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rcases hN with h | h <;> rw [h] <;> interval_cases ((u + s) % 6) <;> simp

/-- **Even and not a multiple of 6: the loop freezes.** From tick `3N` on gate 0 is 0. -/
theorem return_even_gate_zero (he : Even (m + 1)) (h6 : ¬ 6 ∣ (m + 1)) (s : ℕ) (x : Fin (m + 1) → Bool)
    (t : ℕ) : fedRun (six s) x (t + 3 * (m + 1)) 0 = false := by
  have lap := fed_lap he (six s) x
  have stays := fed_erased_stays he (six s) x
  rcases six_meets_one s (t + m) (m + 1) he h6 with h | h | h
  · have z : fedRun (six s) x (t + (m + 1)) 0 = false := by rw [lap, h]; simp
    have := stays _ z 2
    rwa [show t + (m + 1) + 2 * (m + 1) = t + 3 * (m + 1) by ring] at this
  · have z : fedRun (six s) x (t + (m + 1) + (m + 1)) 0 = false := by
      rw [lap, show t + (m + 1) + m = t + m + (m + 1) by ring, h]; simp
    have := stays _ z 1
    rwa [show t + (m + 1) + (m + 1) + 1 * (m + 1) = t + 3 * (m + 1) by ring] at this
  · have z : fedRun (six s) x (t + 2 * (m + 1) + (m + 1)) 0 = false := by
      rw [lap, show t + 2 * (m + 1) + m = t + m + 2 * (m + 1) by ring, h]; simp
    rwa [show t + 2 * (m + 1) + (m + 1) = t + 3 * (m + 1) by ring] at z

/-- **...and stands still**: from tick `4N` on, every gate holds the alternating value. -/
theorem return_even_freezes (he : Even (m + 1)) (h6 : ¬ 6 ∣ (m + 1)) (s : ℕ) (x : Fin (m + 1) → Bool)
    (t : ℕ) : fedRun (six s) x (t + 4 * (m + 1)) = fun i => odd? i.val := by
  funext i
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  have e : t + 4 * (m + 1) = (t + (m + 1 - i.val) + 3 * (m + 1)) + i.val := by omega
  have hc : ((i.val : ℕ) : Fin (m + 1)) = i := Fin.cast_val_eq_self i
  have t1 := fed_travel (six s) x (t + (m + 1 - i.val) + 3 * (m + 1)) i.val hi
  rw [hc] at t1
  rw [e, t1, return_even_gate_zero he h6]
  simp

/-- **A multiple of 6: the loop runs in step.** Gate 0 repeats with period `N` from tick `N` on. -/
theorem return_six_steady (he : Even (m + 1)) (h6 : 6 ∣ (m + 1)) (s : ℕ) (x : Fin (m + 1) → Bool)
    (t : ℕ) : fedRun (six s) x (t + 2 * (m + 1)) 0 = fedRun (six s) x (t + (m + 1)) 0 := by
  have h1 := fed_lap he (six s) x (t + (m + 1))
  have h2 := fed_lap he (six s) x t
  rw [show t + 2 * (m + 1) = t + (m + 1) + (m + 1) by ring, h1, h2,
    show t + (m + 1) + m = t + m + (m + 1) by ring, six_period s _ _ h6]
  cases fedRun (six s) x t 0 <;> cases six s (t + m) <;> rfl

/-- The loop of 6 fed at phase 0 from the all-zero start ticks: it is not standing still at tick 12. -/
theorem return_six_ticks :
    fedRun (six 0) (fun _ : Fin 6 => false) 13 ≠ fedRun (six 0) (fun _ : Fin 6 => false) 12 := by
  decide

/-- **Odd: the loop never stands still across a quiet tick** (the stream is 0 three ticks in six). -/
theorem return_odd_never_still (ho : Odd (m + 1)) (f : ℕ → Bool) (x : Fin (m + 1) → Bool) (t : ℕ)
    (hq : f t = false) : fedRun f x (t + 1) ≠ fedRun f x t := by
  have e : fedRun f x (t + 1) = ringStep (fedRun f x t) := by
    show fedStep (f t) (fedRun f x t) = _
    rw [hq]; funext i; unfold fedStep ringStep
    split_ifs <;> simp [TopDown.Floor.RingClocks.nor]
  rw [e]; exact oddRing_no_fixed ho _

lemma six_quiet (s t : ℕ) : ∃ k < 6, six s (t + k) = false := by
  refine ⟨(9 - (t + s) % 6) % 6, by omega, ?_⟩
  unfold six; simp only [decide_eq_false_iff_not, not_lt]; omega

end TopDown.Floor.RingLinks
