import TopDown.Floor.RegionBehindHorizon

/-!
# The loop back in Lean (complement boolean map valve) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including agree_spec, iterate_agree, orbit_agree, cls_agree, classes_agree, fastStep_agrees.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NandLoop
open TopDown.Floor.RegionBehindHorizon

/-! ## 1. The network -/

/-- The two valves. -/
def norV (x y : Bool) : Bool := norB x y
def nandV (x y : Bool) : Bool := !(x && y)

/-- **Goal 1.** One synchronous tick of the 10-node network. Node order: `a0 a1 a2 b0 b1 b2 b3 b4 l0 l1`. -/
def netStep (valve : Bool → Bool → Bool) (full : Bool) (x : Fin 10 → Bool) : Fin 10 → Bool :=
  fun i =>
    match i with
    | 0 => if full then norB (x 2) (x 9) else !(x 2)   -- a0: latch talks back (full loop)
    | 1 => !(x 0)                                      -- a1
    | 2 => !(x 1)                                      -- a2
    | 3 => norB (x 7) (x 2)                            -- b0 reads the ring and the triangle
    | 4 => !(x 3)
    | 5 => !(x 4)
    | 6 => !(x 5)
    | 7 => !(x 6)                                      -- b4, the roof
    | 8 => valve (x 9) (x 7)                           -- l0: the valve, roof b4 writes the latch
    | 9 => !(x 8)                                      -- l1: latch partner

/-- Bit `i` of `n`. -/
def bitN (n i : ℕ) : Bool := n / 2 ^ i % 2 == 1

/-- A list of bits as a number (head = bit 0). -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBits bs

def decode (n : ℕ) : Fin 10 → Bool := fun i => bitN n i

def encode (x : Fin 10 → Bool) : ℕ := ofBits [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9]

/-- The network on encoded states. -/
def loopStep (valve : Bool → Bool → Bool) (full : Bool) (n : ℕ) : ℕ :=
  encode (netStep valve full (decode n))

/-! ## 2. Classification of every start -/

/-- After 32 ticks every start is on its attractor (the longest transient is 29 ticks, in the 13-node clocked
network; checked by `onCycle` below). -/
def attractor (f : ℕ → ℕ) (s : ℕ) : ℕ := f^[32] s

/-- `n` ticks of `f` from `c`, listed: `[c, f c, …, f^[n-1] c]`. Each state is computed once. -/
def orbit (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, c => c :: orbit f n (f c)

/-- The least `p ≤ 12` with `f^[p] c = c`; `13` if there is none. -/
def periodOf (f : ℕ → ℕ) (c : ℕ) : ℕ := (orbit f 12 (f c)).idxOf c + 1

/-- The least period of a cyclic sequence `gs` (its length if no shorter rotation fixes it). -/
def seqPeriod (gs : List ℕ) : ℕ :=
  match (List.range gs.length).find? (fun q => gs.rotate (q + 1) == gs) with
  | some q => q + 1
  | none => 0

/-- The triangle `(a0, a1, a2)` and the latch `(l0, l1)` as numbers. -/
def colourOf (n : ℕ) : ℕ := n % 8
def latchOf (n : ℕ) : ℕ := n / 256 % 4

/-- The class of a cycle (listed once round): (period, colour period, latch period, pinned). **Pinned**:
`latchOf = 1`, i.e. `l0 = 1, l1 = 0`, at every tick of the cycle. -/
def clsCyc (cyc : List ℕ) : ℕ × ℕ × ℕ × Bool :=
  (cyc.length, seqPeriod (cyc.map colourOf), seqPeriod (cyc.map latchOf), cyc.all (fun n => latchOf n == 1))

/-- The class of a start: the class of its attractor. -/
def cls (f : ℕ → ℕ) (s : ℕ) : ℕ × ℕ × ℕ × Bool :=
  clsCyc (orbit f (periodOf f (attractor f s)) (attractor f s))

/-- The classes of all `N` starts, in order. -/
def classes (f : ℕ → ℕ) (N : ℕ) : List (ℕ × ℕ × ℕ × Bool) := (List.range N).map (cls f)

/-- How many of the first `N` starts fall in each class of `keys`. -/
def counts (f : ℕ → ℕ) (N : ℕ) (keys : List (ℕ × ℕ × ℕ × Bool)) : List ℕ :=
  keys.map (fun k => (classes f N).count k)

/-- 32 ticks suffice: for every start, `f^[32] s` lies on a cycle of length at most 12 (`periodOf` is 13 when
it finds none). -/
def onCycle (f : ℕ → ℕ) (N : ℕ) : Bool := (classes f N).all (fun c => c.1 ≤ 12)

/-! ### Fast arithmetic form of the map (for the kernel)

The kernel computes `+ - * / % ^ &&& |||` on numerals natively, so the classification runs on `fastStep`, the
same network written in bit arithmetic on `{0, 1}`: NOT `x` = `1 - x`, NOR = `1 - (x ||| y)`,
NAND = `1 - (x &&& y)`. `fastStep_agrees_*` checks it equals `loopStep` on every state, and `classes_agree`
transfers every class. -/

/-- Bit `i` of `n`, as `0` or `1`. -/
def bit (n i : ℕ) : ℕ := n / 2 ^ i % 2

def norN (x y : ℕ) : ℕ := 1 - (x ||| y)
def nandN (x y : ℕ) : ℕ := 1 - (x &&& y)

/-- `netStep` in bit arithmetic. -/
def fastStep (valve : ℕ → ℕ → ℕ) (full : Bool) (n : ℕ) : ℕ :=
  (if full then norN (bit n 2) (bit n 9) else 1 - bit n 2) + 2 * (1 - bit n 0) + 4 * (1 - bit n 1) +
    8 * norN (bit n 7) (bit n 2) + 16 * (1 - bit n 3) + 32 * (1 - bit n 4) + 64 * (1 - bit n 5) +
    128 * (1 - bit n 6) + 256 * valve (bit n 9) (bit n 7) + 512 * (1 - bit n 8)

/-- `f` and `g` agree on the first `N` states and `g` stays among them. -/
def agree (f g : ℕ → ℕ) (N : ℕ) : Bool := (List.range N).all (fun n => f n == g n && decide (g n < N))

theorem agree_spec {f g : ℕ → ℕ} {N : ℕ} (h : agree f g N = true) : ∀ n < N, f n = g n ∧ g n < N := by
  intro n hn
  simp only [agree, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h n hn

section Agree
variable {f g : ℕ → ℕ} {N : ℕ} (h : ∀ n < N, f n = g n ∧ g n < N)
include h

theorem iterate_agree (k : ℕ) : ∀ s < N, f^[k] s = g^[k] s ∧ g^[k] s < N := by
  induction k with
  | zero => intro s hs; exact ⟨rfl, hs⟩
  | succ k ih =>
    intro s hs
    obtain ⟨h1, h2⟩ := h s hs
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1]
    exact ih _ h2

theorem orbit_agree (n : ℕ) : ∀ c < N, orbit f n c = orbit g n c := by
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hc
    show c :: orbit f n (f c) = c :: orbit g n (g c)
    rw [(h c hc).1, ih _ (h c hc).2]

theorem cls_agree {s : ℕ} (hs : s < N) : cls f s = cls g s := by
  obtain ⟨e, lt⟩ := iterate_agree h 32 s hs
  have hp : periodOf f (g^[32] s) = periodOf g (g^[32] s) := by
    unfold periodOf
    rw [(h _ lt).1, orbit_agree h _ _ (h _ lt).2]
  show clsCyc (orbit f (periodOf f (f^[32] s)) (f^[32] s)) =
    clsCyc (orbit g (periodOf g (g^[32] s)) (g^[32] s))
  rw [e, hp, orbit_agree h _ _ lt]

/-- **Transfer.** Maps that agree on the state space give every start the same class. -/
theorem classes_agree : classes f N = classes g N := by
  unfold classes
  apply List.map_congr_left
  intro s hs
  exact cls_agree h (List.mem_range.mp hs)

end Agree

/-- The fast form is the network, on all 1024 states, for both valves, one-way and full loop. -/
theorem fastStep_agrees :
    agree (loopStep nandV true) (fastStep nandN true) 1024 = true ∧
    agree (loopStep nandV false) (fastStep nandN false) 1024 = true ∧
    agree (loopStep norV true) (fastStep norN true) 1024 = true ∧
    agree (loopStep norV false) (fastStep norN false) 1024 = true := by
  decide +kernel

/-- Colour period of the attractor of start `s`. -/
def colourPeriod (f : ℕ → ℕ) (s : ℕ) : ℕ := (cls f s).2.1

/-! The classification theorems (goals 2 and 3) are in `Physics.NandValve` and `Physics.NorValve`, the clocked
stretch in `Physics.NandLoopClocked`: each is a large kernel computation. -/

/-! ## 4. The mechanism -/

/-- **NOR with a silent input is NOT** (the floor hears silence). *Textbook.* -/
theorem nor_zero (a : Bool) : norB a false = !a := by cases a <;> rfl

/-- **The NAND valve holds `l0` at 1 while `l1 = 0`**, whatever the roof says. *Textbook.* -/
theorem nand_pins (b : Bool) : nandV false b = true := by cases b <;> rfl

/-- **Once pinned, the latch stays pinned** under the NAND valve (one-way or full loop): `l1 = 0` makes
`l0 = NAND(0, b4) = 1`, and `l0 = 1` makes `l1 = NOR(1) = 0`. *Known, our reading.* -/
theorem pinned_stays (full : Bool) (x : Fin 10 → Bool) (h8 : x 8 = true) (h9 : x 9 = false) :
    netStep nandV full x 8 = true ∧ netStep nandV full x 9 = false := by
  constructor
  · show nandV (x 9) (x 7) = true
    rw [h9]; exact nand_pins _
  · show (!(x 8)) = false
    rw [h8]; rfl

/-- **The floor hears silence.** When the latch's output to the triangle is `l1 = 0`, the full loop does
exactly what the one-way network does: `a0 = NOR(a2, 0) = NOT a2`. Holds for either valve. -/
theorem pinned_floor_hears_silence (valve : Bool → Bool → Bool) (x : Fin 10 → Bool)
    (h9 : x 9 = false) : netStep valve true x = netStep valve false x := by
  funext i
  fin_cases i <;> simp [netStep, h9, nor_zero]

/-- **Goal 4 (new to us).** With the NAND valve, a pinned latch stays pinned forever and the full loop runs
tick for tick like the one-way network, so the triangle runs as if the latch were not there. -/
theorem pinned_forever (x : Fin 10 → Bool) (h8 : x 8 = true) (h9 : x 9 = false) (n : ℕ) :
    ((netStep nandV true)^[n] x) 8 = true ∧ ((netStep nandV true)^[n] x) 9 = false ∧
      (netStep nandV true)^[n] x = (netStep nandV false)^[n] x := by
  induction n generalizing x with
  | zero => exact ⟨h8, h9, rfl⟩
  | succ n ih =>
    have hs := pinned_stays true x h8 h9
    have e : netStep nandV true x = netStep nandV false x := pinned_floor_hears_silence _ x h9
    obtain ⟨h1, h2, h3⟩ := ih (netStep nandV true x) hs.1 hs.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]; exact h1
    · rw [Function.iterate_succ_apply]; exact h2
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h3, e]

/-- **Why the NOR valve fails.** With `l1 = 0` the NOR valve copies the inverted roof into the latch,
`l0 = NOR(0, b4) = NOT b4`: the roof keeps writing the floor. *Known, our reading.* -/
theorem nor_valve_follows_roof (full : Bool) (x : Fin 10 → Bool) (h9 : x 9 = false) :
    netStep norV full x 8 = !(x 7) := by
  show norB (x 9) (x 7) = !(x 7)
  rw [h9]; cases x 7 <;> rfl

/-! ## 5. Stretch: the NAND valve from NOR gates -/

/-- The NAND valve computed by the 4-gate NOR circuit of run 914 (`nandCirc`), within one tick. -/
def norBuiltV (x y : Bool) : Bool := (nandCirc.out [5] [x, y]).headD false

theorem norBuiltV_eq (x y : Bool) : norBuiltV x y = nandV x y := by
  unfold norBuiltV
  rw [nandCirc_correct]; rfl

/-- **Goal 5 (combinational reading).** Built from four NORs evaluated within the tick, the valve gives
exactly the same network map, so every cycle and every class count above carries over: the loop is NOR all the
way down. -/
theorem norBuilt_valve_same_map (full : Bool) : netStep norBuiltV full = netStep nandV full := by
  funext x i
  fin_cases i <;> simp [netStep, norBuiltV_eq]

/-- The clocked reading: the four NORs are network nodes, one tick each.
`n1 = NOR(l1, l1)`, `n2 = NOR(b4, b4)`, `n3 = NOR(n1, n2)`, and `l0 = NOR(n3, n3)`, which is
`NAND(l1, b4)` three ticks late. Nodes 10, 11, 12 are `n1, n2, n3`. -/
def netStep13 (full : Bool) (x : Fin 13 → Bool) : Fin 13 → Bool :=
  fun i =>
    match i with
    | 0 => if full then norB (x 2) (x 9) else !(x 2)
    | 1 => !(x 0)
    | 2 => !(x 1)
    | 3 => norB (x 7) (x 2)
    | 4 => !(x 3)
    | 5 => !(x 4)
    | 6 => !(x 5)
    | 7 => !(x 6)
    | 8 => norB (x 12) (x 12)
    | 9 => !(x 8)
    | 10 => norB (x 9) (x 9)
    | 11 => norB (x 7) (x 7)
    | 12 => norB (x 10) (x 11)

def encode13 (x : Fin 13 → Bool) : ℕ :=
  ofBits [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12]

def loopStep13 (full : Bool) (n : ℕ) : ℕ := encode13 (netStep13 full (fun i => bitN n i))

/-- `netStep13` in bit arithmetic. -/
def fastStep13 (full : Bool) (n : ℕ) : ℕ :=
  (if full then norN (bit n 2) (bit n 9) else 1 - bit n 2) + 2 * (1 - bit n 0) + 4 * (1 - bit n 1) +
    8 * norN (bit n 7) (bit n 2) + 16 * (1 - bit n 3) + 32 * (1 - bit n 4) + 64 * (1 - bit n 5) +
    128 * (1 - bit n 6) + 256 * (1 - bit n 12) + 512 * (1 - bit n 8) + 1024 * (1 - bit n 9) +
    2048 * (1 - bit n 7) + 4096 * norN (bit n 10) (bit n 11)

end TopDown.Floor.NandLoop
