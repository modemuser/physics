import Mixed.E8.Triangle
import Physics.E8.Roof
import Physics.Stack.Nine
import TopDown.Floor.Twist
import TopDown.Floor.SelfFedNor

/-!
# The ground: time, one straight and a coil around it

**Records:** CRY-004
**Shows:**
- The straight. `straight_up`, `straight_never_back`: the count only goes up. `no_finite_straight`: no finite machine holds it (any run of any step on finitely many states comes back to a state): a restatement of BOT-116's first step. So the straight is given, not built by a finite net.
- The smallest net with a coil (exhaustive over wirings; a closed net of boolean nodes, one tick a node, `step Net`, which is `Twist.netStep` with boolean map data). `one node flips`: the 1 wiring of one node only flips.
- The complex number is forced, up to a unit, a zero of the angle and a hand. `multiplier_forced`, `readout_forced` (any field): if a reader reads the ring's six ticking states as numbers, one to one, and a tick multiplies the reading by one fixed number `c`, then `c ^ 2 - c + 1 = 0`.
- Complex time. `helix_succ`, `helix_iterate`: the tick walks the helix. `helix_injective`, `tick_never_returns`: the pair never repeats. `coil_back_iff`: the coil alone is back exactly after a multiple of six ticks.
- The storeys. `coil_on_level0`: the coil stays on the unit circle (`level0`, put in). `coil_on_colour`: `n` ticks of time's coil are `n` times minus the triangle's turn on colour's six roots (from `Triangle.ring_tick_is_minus_triangle`). `one_tick_two_readouts`: one state, two readings.
**Does not show:**
- That a reader reads a net's state as a number and a tick as multiplying by a fixed number (`readout_forced`'s premises; BOT-190: the readout is the reader's). `level0` (the E8 construction: "In this model: complex is Level 0"; "Level 0, U(1) of size 1"; our reading). `colourNodes` of `Triangle` (the model's reading).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Stack.Time

open Physics.E8.Storeys Physics.E8.Ground Mixed.E8.Triangle TopDown.Floor.RingClocks
  TopDown.Floor.RotorSixth

noncomputable section

/-! ## 1. The straight -/

/-- **Given.** The straight: the count of ticks, a whole number. -/
abbrev Straight := ℕ

/-- The count goes up on a tick. -/
theorem straight_up (n : ℕ) : n < n + 1 := Nat.lt_succ_self n

/-- The count never comes back. -/
theorem straight_never_back (n k : ℕ) (hk : 0 < k) : n + k ≠ n := by omega

/-- **No finite machine holds the straight.** Any step on finitely many states, from any start,
comes back to a state it has been in. (BOT-116's first step, restated.) -/
theorem no_finite_straight {S : Type*} [Finite S] (f : S → S) (s : S) :
    ∃ m n : ℕ, m ≠ n ∧ f^[m] s = f^[n] s :=
  Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] s)

/-! ## 2. The smallest net with a coil -/

/-- A closed net of `n` NOR gates, one tick a gate: gate `i` is the NOR of gates `a i` and `b i`
(`Twist.netStep` with NOR data). -/
abbrev norNet {n : ℕ} (a b : Fin n → Fin n) : (Fin n → Bool) → (Fin n → Bool) :=
  TopDown.Floor.Twist.netStep (TopDown.Floor.Twist.norData a b)

/-- One gate (1 wiring, 2 starts): it never stands still and two ticks undo it. A flip. -/
theorem one_gate_flips : ∀ (a b : Fin 1 → Fin 1) (x : Fin 1 → Bool),
    norNet a b x ≠ x ∧ (norNet a b)^[2] x = x := by
  decide +kernel

/-- Two gates (16 wirings, 4 starts each): after two ticks every run has period one or two. No
coil: a flip at most. -/
theorem two_gates_no_coil : ∀ (a b : Fin 2 → Fin 2) (x : Fin 2 → Bool),
    (norNet a b)^[4] x = (norNet a b)^[2] x := by
  decide +kernel

/-- The ring of three NOTs of `RingClocks` is one of the wirings of three gates. -/
theorem ring_is_norNet : ∀ x : Fin 3 → Bool,
    norNet (fun i : Fin 3 => i - 1) (fun i : Fin 3 => i - 1) x = ringStep x := by
  decide +kernel

/-- The three wires of a net of three gates as a triple of bits. -/
abbrev Wires3 := Bool × Bool × Bool

/-- Wire `i` of a triple. -/
def wire (x : Wires3) (i : Fin 3) : Bool := match i with | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2

/-- A state of three gates as its triple. -/
def toT (x : Fin 3 → Bool) : Wires3 := (x 0, x 1, x 2)

/-- One tick of a net of three NOR gates, on triples. -/
def step3 (a b : Fin 3 → Fin 3) (x : Wires3) : Wires3 :=
  (nor (wire x (a 0)) (wire x (b 0)), nor (wire x (a 1)) (wire x (b 1)),
    nor (wire x (a 2)) (wire x (b 2)))

theorem wire_toT (x : Fin 3 → Bool) (j : Fin 3) : wire (toT x) j = x j := by
  fin_cases j <;> rfl

theorem step3_is_net (a b : Fin 3 → Fin 3) (x : Fin 3 → Bool) (i : Fin 3) :
    norNet a b x i = nor (wire (toT x) (a i)) (wire (toT x) (b i)) := by
  have hn : ∀ p q : Bool, TopDown.Floor.Twist.andForm true true false p q = nor p q := by decide
  rw [wire_toT, wire_toT, ← hn]
  rfl

/-- `step3` is the net `norNet` written on triples (every wiring, every state). -/
theorem step3_conj (a b : Fin 3 → Fin 3) (x : Fin 3 → Bool) :
    toT (norNet a b x) = step3 a b (toT x) :=
  Prod.ext (step3_is_net a b x 0) (Prod.ext (step3_is_net a b x 1) (step3_is_net a b x 2))

/-- **Three gates (729 wirings, 8 starts each): a cycle of six only in the ring of three NOTs, in
its two directions.** -/
theorem three_gates_six : ∀ (a b : Fin 3 → Fin 3),
    (∃ x : Wires3, (step3 a b)^[6] x = x ∧ (step3 a b)^[2] x ≠ x ∧ (step3 a b)^[3] x ≠ x) ↔
      (a = b ∧ (a = (fun i => i - 1) ∨ a = (fun i => i + 1))) := by
  decide +kernel

/-- **Three gates: forgetting nothing and not undone by two ticks is the ring of three NOTs.** -/
theorem three_gates_keep : ∀ (a b : Fin 3 → Fin 3),
    (∀ x y : Wires3, step3 a b x = step3 a b y → x = y) →
    (∃ x : Wires3, (step3 a b)^[2] x ≠ x) →
      (a = b ∧ (a = (fun i => i - 1) ∨ a = (fun i => i + 1))) := by
  decide +kernel

/-! ## 3. The complex number is forced, up to a unit, a zero of the angle and a hand -/

/-- If multiplying by `c` six times gives a number back and fewer times does not, then
`c ^ 2 - c + 1 = 0`. Any field. -/
theorem multiplier_forced {K : Type*} [Field K] (c f0 : K) (h6 : c ^ 6 * f0 = f0)
    (hne : ∀ k : ℕ, 0 < k → k < 6 → c ^ k * f0 ≠ f0) : c ^ 2 - c + 1 = 0 := by
  have hf : f0 ≠ 0 := by
    intro h
    exact hne 1 (by norm_num) (by norm_num) (by rw [h, mul_zero])
  have hk : ∀ k : ℕ, 0 < k → k < 6 → c ^ k ≠ 1 :=
    fun k h0 hk6 h => hne k h0 hk6 (by rw [h, one_mul])
  have h6' : c ^ 6 = 1 := by
    have h : c ^ 6 * f0 = 1 * f0 := by rw [h6, one_mul]
    exact mul_right_cancel₀ hf h
  have h3 : c ^ 3 - 1 ≠ 0 := sub_ne_zero.2 (hk 3 (by norm_num) (by norm_num))
  have h1 : c + 1 ≠ 0 := by
    intro h
    apply hk 2 (by norm_num) (by norm_num)
    linear_combination (c - 1) * h
  have hprod : (c ^ 3 - 1) * ((c + 1) * (c ^ 2 - c + 1)) = 0 := by linear_combination h6'
  rcases mul_eq_zero.1 hprod with h | h
  · exact absurd h h3
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h h1
    · exact h

/-- No real number is a sixth of a turn. -/
theorem no_real_sixth (c : ℝ) : c ^ 2 - c + 1 ≠ 0 := by
  intro h
  nlinarith [sq_nonneg (2 * c - 1)]

/-- The square root of three as a complex number. -/
def s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem s3_sq : s3 ^ 2 = 3 := by
  unfold s3
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- A sixth of a turn, one hand: `(1 - i √3) / 2` (the hand of `RotorSixth`'s readout). -/
def sixth : ℂ := (1 - Complex.I * s3) / 2

/-- A sixth of a turn, the other hand: `(1 + i √3) / 2`. -/
def sixthBack : ℂ := (1 + Complex.I * s3) / 2

theorem sixth_quad : sixth ^ 2 - sixth + 1 = 0 := by
  unfold sixth
  linear_combination (s3 ^ 2 / 4) * Complex.I_sq - (1 / 4) * s3_sq

theorem sixthBack_quad : sixthBack ^ 2 - sixthBack + 1 = 0 := by
  unfold sixthBack
  linear_combination (s3 ^ 2 / 4) * Complex.I_sq - (1 / 4) * s3_sq

/-- The two hands undo each other. -/
theorem sixth_mul_back : sixth * sixthBack = 1 := by
  unfold sixth sixthBack
  linear_combination (-s3 ^ 2 / 4) * Complex.I_sq + (1 / 4) * s3_sq

/-- **Exactly two.** The complex numbers with `c ^ 2 - c + 1 = 0` are the two hands. -/
theorem quad_iff (c : ℂ) : c ^ 2 - c + 1 = 0 ↔ c = sixth ∨ c = sixthBack := by
  have key : (c - sixth) * (c - sixthBack) = c ^ 2 - c + 1 := by
    unfold sixth sixthBack
    linear_combination (-s3 ^ 2 / 4) * Complex.I_sq + (1 / 4) * s3_sq
  constructor
  · intro h
    rw [← key] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  · rintro (rfl | rfl)
    · exact sixth_quad
    · exact sixthBack_quad

/-- The two hands are not the same number. -/
theorem sixth_ne_back : sixth ≠ sixthBack := by
  intro h
  have h0 : Complex.I * s3 = 0 := by
    unfold sixth sixthBack at h
    linear_combination (-1 : ℂ) * h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact Complex.I_ne_zero h1
  · have h2 := s3_sq
    rw [h1] at h2
    norm_num at h2

/-- Three ticks are a half turn. -/
theorem three_ticks_half {c : ℂ} (h : c ^ 2 - c + 1 = 0) : c ^ 3 = -1 := by
  linear_combination (c + 1) * h

/-- Two ticks are a third of a turn. -/
theorem two_ticks_third {c : ℂ} (h : c ^ 2 - c + 1 = 0) : (c ^ 2) ^ 2 + c ^ 2 + 1 = 0 := by
  linear_combination (c ^ 2 + c + 1) * h

/-- `c` is a sixth of a turn: its sixth power is one and no lower power is. -/
theorem primitive_of_quad {c : ℂ} (h : c ^ 2 - c + 1 = 0) : IsPrimitiveRoot c 6 := by
  have h3 : c ^ 3 = -1 := three_ticks_half h
  refine IsPrimitiveRoot.mk_of_lt c (by norm_num)
    (by linear_combination (c ^ 3 - 1) * (c + 1) * h) ?_
  intro l hl0 hl6 hl
  interval_cases l
  · have hc : c = 1 := by simpa using hl
    rw [hc] at h
    norm_num at h
  · have hc : c = 2 := by linear_combination hl - h
    rw [hc] at hl
    norm_num at hl
  · rw [h3] at hl
    norm_num at hl
  · have hc : c = -1 := by linear_combination -hl + c * h3
    rw [hc] at h
    norm_num at h
  · have hc : c = 0 := by linear_combination -h - hl + c ^ 2 * h3
    rw [hc] at h
    norm_num at h

/-- A ticking start of the ring of three: one wire on. -/
def start : Fin 3 → Bool := fun i => decide (i = 0)

theorem start_ticking : ticking start := by decide

/-- A reading that a tick multiplies by `c`, after `n` ticks. -/
theorem readout_iterate {K : Type*} [Field K] (r : (Fin 3 → Bool) → K) (c : K)
    (hstep : ∀ x, ticking x → r (ringStep x) = c * r x) (x : Fin 3 → Bool) (hx : ticking x)
    (n : ℕ) : r (ringStep^[n] x) = c ^ n * r x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hstep _ (iter_ticking x hx n), ih]
    ring

/-- **The reading is forced.** Read the six ticking states of the ring of three as numbers of any
field, one to one, with a tick multiplying the reading by one fixed number `c`. Then
`c ^ 2 - c + 1 = 0`. -/
theorem readout_forced {K : Type*} [Field K] (r : (Fin 3 → Bool) → K) (c : K)
    (hstep : ∀ x, ticking x → r (ringStep x) = c * r x)
    (hinj : ∀ x y, ticking x → ticking y → r x = r y → x = y) : c ^ 2 - c + 1 = 0 := by
  obtain ⟨h6, hk⟩ := ring_cycles.1 start start_ticking
  refine multiplier_forced c (r start) ?_ ?_
  · rw [← readout_iterate r c hstep start start_ticking 6, h6]
  · intro k h0 hk6 h
    rw [← readout_iterate r c hstep start start_ticking k] at h
    exact hk k h0 hk6 (hinj _ _ (iter_ticking start start_ticking k) start_ticking h)

/-- **No reading on a line.** No real reading of the ring of three is one to one with the tick a
fixed multiplier. -/
theorem no_real_readout : ¬ ∃ (r : (Fin 3 → Bool) → ℝ) (c : ℝ),
    (∀ x, ticking x → r (ringStep x) = c * r x) ∧
    (∀ x y, ticking x → ticking y → r x = r y → x = y) :=
  fun ⟨r, c, h1, h2⟩ => no_real_sixth c (readout_forced r c h1 h2)

/-- **In the complex numbers the multiplier is one of the two hands.** -/
theorem complex_readout_forced (r : (Fin 3 → Bool) → ℂ) (c : ℂ)
    (hstep : ∀ x, ticking x → r (ringStep x) = c * r x)
    (hinj : ∀ x y, ticking x → ticking y → r x = r y → x = y) : c = sixth ∨ c = sixthBack :=
  (quad_iff c).1 (readout_forced r c hstep hinj)

/-- The readout of `RotorSixth` as a complex number: `z = (u + i √3 v) / 2`. -/
def zC (x : Fin 3 → Bool) : ℂ := (((u x : ℤ) : ℂ) + Complex.I * s3 * ((v x : ℤ) : ℂ)) / 2

/-- Its mirror image: `(u - i √3 v) / 2`. -/
def zBack (x : Fin 3 → Bool) : ℂ := (((u x : ℤ) : ℂ) - Complex.I * s3 * ((v x : ℤ) : ℂ)) / 2

/-- One tick of the ring of three multiplies the readout by `sixth` (every start). -/
theorem zC_tick (x : Fin 3 → Bool) : zC (ringStep x) = sixth * zC x := by
  have hu : (2 : ℂ) * ((u (ringStep x) : ℤ) : ℂ) = ((u x : ℤ) : ℂ) + 3 * ((v x : ℤ) : ℂ) := by
    exact_mod_cast tick_u x
  have hv : (2 : ℂ) * ((v (ringStep x) : ℤ) : ℂ) = ((v x : ℤ) : ℂ) - ((u x : ℤ) : ℂ) := by
    exact_mod_cast tick_v x
  unfold zC sixth
  linear_combination (1 / 4) * hu + (Complex.I * s3 / 4) * hv
    + (((v x : ℤ) : ℂ) * s3 ^ 2 / 4) * Complex.I_sq - (((v x : ℤ) : ℂ) / 4) * s3_sq

/-- The mirror readout is multiplied by the other hand. -/
theorem zBack_tick (x : Fin 3 → Bool) : zBack (ringStep x) = sixthBack * zBack x := by
  have hu : (2 : ℂ) * ((u (ringStep x) : ℤ) : ℂ) = ((u x : ℤ) : ℂ) + 3 * ((v x : ℤ) : ℂ) := by
    exact_mod_cast tick_u x
  have hv : (2 : ℂ) * ((v (ringStep x) : ℤ) : ℂ) = ((v x : ℤ) : ℂ) - ((u x : ℤ) : ℂ) := by
    exact_mod_cast tick_v x
  unfold zBack sixthBack
  linear_combination (1 / 4) * hu - (Complex.I * s3 / 4) * hv
    + (((v x : ℤ) : ℂ) * s3 ^ 2 / 4) * Complex.I_sq - (((v x : ℤ) : ℂ) / 4) * s3_sq

/-- The readout is one to one on the six ticking states. -/
theorem zC_injective (x y : Fin 3 → Bool) (hx : ticking x) (hy : ticking y) (h : zC x = zC y) :
    x = y := by
  have key : ∀ x y : Fin 3 → Bool, ticking x → ticking y → u x = u y → v x = v y → x = y := by
    decide +kernel
  have hc : (((u x - u y) ^ 2 + 3 * (v x - v y) ^ 2 : ℤ) : ℂ) = 0 := by
    unfold zC at h
    push_cast
    linear_combination
      (2 * ((((u x : ℤ) : ℂ) - ((u y : ℤ) : ℂ))
        - Complex.I * s3 * (((v x : ℤ) : ℂ) - ((v y : ℤ) : ℂ)))) * h
      + ((((v x : ℤ) : ℂ) - ((v y : ℤ) : ℂ)) ^ 2 * s3 ^ 2) * Complex.I_sq
      - (((v x : ℤ) : ℂ) - ((v y : ℤ) : ℂ)) ^ 2 * s3_sq
  have hz : (u x - u y) ^ 2 + 3 * (v x - v y) ^ 2 = 0 := by exact_mod_cast hc
  have h1 : (u x - u y) ^ 2 = 0 := by
    nlinarith [sq_nonneg (u x - u y), sq_nonneg (v x - v y)]
  have h2 : (v x - v y) ^ 2 = 0 := by
    nlinarith [sq_nonneg (u x - u y), sq_nonneg (v x - v y)]
  exact key x y hx hy (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1))
    (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))

/-- Every ticking state is reached from `start` within six ticks. -/
theorem all_on_the_cycle : ∀ x : Fin 3 → Bool, ticking x →
    ∃ k : Fin 6, ringStep^[k.val] start = x := by
  decide +kernel

/-- **Two readings with the same multiplier differ by one fixed factor** (a unit and a zero of the
angle). -/
theorem readout_unique {K : Type*} [Field K] (r r' : (Fin 3 → Bool) → K) (c : K)
    (h : ∀ x, ticking x → r (ringStep x) = c * r x)
    (h' : ∀ x, ticking x → r' (ringStep x) = c * r' x) (h0 : r' start ≠ 0)
    (x : Fin 3 → Bool) (hx : ticking x) : r x = (r start / r' start) * r' x := by
  obtain ⟨k, rfl⟩ := all_on_the_cycle x hx
  rw [readout_iterate r c h start start_ticking k, readout_iterate r' c h' start start_ticking k,
    div_mul_eq_mul_div, eq_div_iff h0]
  ring

/-! ## 4. Complex time: the straight and the coil as one pair -/

/-- Complex time: the count of ticks and the coil's number at that count. -/
abbrev ComplexTime := ℕ × ℂ

/-- One tick: the count goes up by one and the coil is multiplied by `c`. -/
def tick (c : ℂ) (p : ComplexTime) : ComplexTime := (p.1 + 1, c * p.2)

/-- The helix: at count `n` the coil is `c ^ n * z0`. -/
def helix (c z0 : ℂ) (n : ℕ) : ComplexTime := (n, c ^ n * z0)

theorem helix_succ (c z0 : ℂ) (n : ℕ) : helix c z0 (n + 1) = tick c (helix c z0 n) := by
  refine Prod.ext rfl ?_
  show c ^ (n + 1) * z0 = c * (c ^ n * z0)
  ring

/-- The tick walks the helix. -/
theorem helix_iterate (c z0 : ℂ) (n : ℕ) : (tick c)^[n] (0, z0) = helix c z0 n := by
  induction n with
  | zero => simp [helix]
  | succ n ih => rw [Function.iterate_succ_apply', ih, helix_succ]

theorem tick_count (c : ℂ) (p : ComplexTime) (k : ℕ) : ((tick c)^[k] p).1 = p.1 + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show ((tick c)^[k] p).1 + 1 = p.1 + (k + 1)
    rw [ih]
    omega

/-- **Complex time never repeats**, whatever the coil does. -/
theorem tick_never_returns (c : ℂ) (p : ComplexTime) (k : ℕ) (hk : 0 < k) :
    (tick c)^[k] p ≠ p := by
  intro h
  have h1 := tick_count c p k
  rw [h] at h1
  omega

/-- Different counts are different points of the helix. -/
theorem helix_injective (c z0 : ℂ) : Function.Injective (helix c z0) :=
  fun _ _ h => congrArg Prod.fst h

/-- **The coil alone comes back exactly after a multiple of six ticks.** -/
theorem coil_back_iff {c z0 : ℂ} (hc : c ^ 2 - c + 1 = 0) (hz : z0 ≠ 0) (n k : ℕ) :
    (helix c z0 (n + k)).2 = (helix c z0 n).2 ↔ 6 ∣ k := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  show c ^ (n + k) * z0 = c ^ n * z0 ↔ 6 ∣ k
  rw [← (primitive_of_quad hc).pow_eq_one_iff_dvd, pow_add]
  constructor
  · intro h
    have h1 : c ^ n * z0 * c ^ k = c ^ n * z0 * 1 := by
      rw [mul_one]
      linear_combination h
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hc0) hz) h1
  · intro h
    rw [h, mul_one]

/-- **The straight is what tells laps apart.** Two different counts with the same coil are at
least six ticks apart. -/
theorem straight_tells_laps {c z0 : ℂ} (hc : c ^ 2 - c + 1 = 0) (hz : z0 ≠ 0) (m n : ℕ)
    (hne : m ≠ n) (h : (helix c z0 m).2 = (helix c z0 n).2) : m + 6 ≤ n ∨ n + 6 ≤ m := by
  rcases le_total m n with hmn | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hd : 6 ∣ k := (coil_back_iff hc hz m k).1 h.symm
    have hk : 0 < k := by omega
    have := Nat.le_of_dvd hk hd
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hd : 6 ∣ k := (coil_back_iff hc hz n k).1 h
    have hk : 0 < k := by omega
    have := Nat.le_of_dvd hk hd
    omega

/-- The coil sees only the count mod six. -/
theorem coil_mod {c : ℂ} (hc : c ^ 2 - c + 1 = 0) (n : ℕ) : c ^ n = c ^ (n % 6) := by
  have h6 : c ^ 6 = 1 := (primitive_of_quad hc).pow_eq_one
  conv_lhs => rw [← Nat.div_add_mod n 6]
  rw [pow_add, pow_mul, h6, one_pow, one_mul]

/-- With one whole turn a tick the coil shows nothing in whole ticks. -/
theorem whole_turn_unseen (z0 : ℂ) (n : ℕ) : helix 1 z0 n = (n, z0) := by
  simp [helix]

/-- **The ring of three with the count beside it is the helix** (every ticking start). -/
theorem ring_helix (x : Fin 3 → Bool) (hx : ticking x) (n : ℕ) :
    ((n, zC (ringStep^[n] x)) : ComplexTime) = helix sixth (zC x) n := by
  show ((n, zC (ringStep^[n] x)) : ComplexTime) = (n, sixth ^ n * zC x)
  rw [readout_iterate zC sixth (fun y _ => zC_tick y) x hx n]

/-- **The ring alone forgets the lap**: it cannot tell tick `n` from tick `n + 6`. -/
theorem ring_forgets_laps (x : Fin 3 → Bool) (n : ℕ) : ringStep^[n + 6] x = ringStep^[n] x := by
  have h6 : ∀ y : Fin 3 → Bool, ringStep^[6] y = y := by decide +kernel
  rw [Function.iterate_add_apply, h6]

/-! ## 5. The storeys -/

/-- **Put in.** Level 0 of the tower as the unit circle. The tower: "In this tower: complex is
Level 0"; "Level 0, U(1) of size 1 (α, ω, the clock)". Status in the tower: our reading. -/
def level0 : Set ℂ := {z | ‖z‖ = 1}

/-- The coil stays on Level 0's circle. -/
theorem coil_on_level0 {c z0 : ℂ} (hc : c ^ 2 - c + 1 = 0) (hz : z0 ∈ level0) (n : ℕ) :
    (helix c z0 n).2 ∈ level0 := by
  have h6 : c ^ 6 = 1 := (primitive_of_quad hc).pow_eq_one
  have hz' : ‖z0‖ = 1 := hz
  show ‖c ^ n * z0‖ = 1
  rw [norm_mul, norm_pow, Complex.norm_eq_one_of_pow_eq_one h6 (by norm_num), one_pow, one_mul, hz']

/-- **`n` ticks of time's coil are `n` times minus the triangle's turn on colour's roots.** -/
theorem coil_on_colour (x : Fin 3 → Bool) (hx : ticking x) (n : ℕ) :
    ((fun w => -triangleTurn w)^[n]) (rootOf x) = rootOf (ringStep^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (ring_tick_is_minus_triangle _ (iter_ticking x hx n)).symm

/-- **One state, two readings.** One tick multiplies the complex reading by a sixth of a turn and
sends the reading on colour's roots to minus the triangle's turn. -/
theorem one_tick_two_readouts (x : Fin 3 → Bool) (hx : ticking x) :
    zC (ringStep x) = sixth * zC x ∧ rootOf (ringStep x) = -triangleTurn (rootOf x) :=
  ⟨zC_tick x, ring_tick_is_minus_triangle x hx⟩

/-- `Triangle.rootOf` at any two nodes `i`, `j` in place of nodes 1 and 3. -/
def rootAt (i j : Fin 8) (x : Fin 3 → Bool) : Fin 8 → ℤ :=
  fun k => if k = i then (u x + v x) / 4 else if k = j then v x / 2 else 0

theorem rootAt_colour (x : Fin 3 → Bool) : rootAt 0 2 x = rootOf x := rfl

/-- Two nodes of E8 are joined: their entry of the Cartan matrix is -1. -/
def joined (i j : Fin 8) : Bool := decide (E8 i j = -1)

/-- **Not colour's alone.** At every ordered pair of joined nodes of E8 the tick of the ring of
three is minus the product of the two mirrors, under the same reading. -/
theorem coil_on_any_joined_pair : ∀ i j : Fin 8, joined i j = true → ∀ x : Fin 3 → Bool, ticking x →
    rootAt i j (ringStep x) = -(refl E8 i (refl E8 j (rootAt i j x))) := by
  decide +kernel

/-- E8 has 14 ordered pairs of joined nodes: seven pairs. -/
theorem joined_pairs :
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 => E8 p.1 p.2 = -1)).card = 14 := by
  decide +kernel

/-- Going up the storeys the first joined pair is nodes 1 and 3: nodes 1 and 2 (storey 2) are not
joined, nodes 1 and 3 (storey 3) are. -/
theorem first_joined : E8 0 1 = 0 ∧ E8 1 0 = 0 ∧ E8 0 2 = -1 := by
  decide +kernel

/-! ## 6. The adopted angle (BOT-126) on shares that are fractions -/

/-- **Put in (BOT-126, adopted, not derived).** The step of the observer's angle a tick at a place
with tick share `a` and bit share `1 - a`: the product of the two shares. -/
def angleStep (a : ℚ) : ℚ := a * (1 - a)

/-- The angle after `n` ticks at fixed shares. -/
def angle (a : ℚ) (n : ℕ) : ℚ := n * angleStep a

theorem angle_succ (a : ℚ) (n : ℕ) : angle a (n + 1) = angle a n + angleStep a := by
  unfold angle
  push_cast
  ring

/-- The step is free of which share is called tick and which bit. -/
theorem angleStep_swap (a : ℚ) : angleStep (1 - a) = angleStep a := by
  unfold angleStep
  ring

/-- Two wires have the same step exactly when they have the same or the swapped shares
(BOT-385, restated). -/
theorem angleStep_eq_iff (a b : ℚ) : angleStep a = angleStep b ↔ b = a ∨ b = 1 - a := by
  constructor
  · intro h
    have h0 : (b - a) * (b - (1 - a)) = 0 := by
      unfold angleStep at h
      linear_combination h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h1)
  · rintro (rfl | rfl)
    · rfl
    · exact (angleStep_swap a).symm

/-- Every quantity of one wire's shares that is free of the names is a function of the step
(BOT-385, restated). -/
theorem name_free_is_product {X : Type*} (f : ℚ → X) (hf : ∀ a, f (1 - a) = f a) (a b : ℚ)
    (h : angleStep a = angleStep b) : f a = f b := by
  rcases (angleStep_eq_iff a b).1 h with rfl | rfl
  · rfl
  · exact (hf a).symm

/-- At shares a third and two thirds the step is 2/9. -/
theorem angleStep_third : angleStep (1 / 3) = 2 / 9 := by
  norm_num [angleStep]

/-- Nothing at all ticks or all bits, and never above a quarter. -/
theorem angleStep_range (a : ℚ) : angleStep 0 = 0 ∧ angleStep 1 = 0 ∧ angleStep a ≤ 1 / 4 := by
  refine ⟨by norm_num [angleStep], by norm_num [angleStep], ?_⟩
  unfold angleStep
  nlinarith [sq_nonneg (2 * a - 1)]

/-- **The pitch from a gate** (re-export of `SelfFedNor`): a share fixed by "on exactly when it and
a fair bit were both off" is a third, the count of such runs is within `2 / (3 * 2 ^ k)` of a third,
and at a third the step is 2/9. -/
theorem pitch_from_a_gate :
    (∀ m : ℚ, m = (1 - m) / 2 ↔ m = 1 / 3) ∧
    (∀ (k : ℕ) (x0 : Bool), |(TopDown.Floor.SelfFedNor.J k x0 : ℚ) / 2 ^ k - 1 / 3| ≤ 2 / (3 * 2 ^ k)) ∧
    angleStep (1 / 3) = 2 / 9 :=
  ⟨TopDown.Floor.SelfFedNor.fixed_point, TopDown.Floor.SelfFedNor.share_close, angleStep_third⟩

/-- **As a share of a whole turn, 2/9 a tick closes after nine ticks and not before**: nine ticks
are two whole turns, and a whole number of turns needs a multiple of nine ticks. -/
theorem ninths_close : (9 : ℚ) * angleStep (1 / 3) = 2 ∧
    ∀ (n : ℕ) (m : ℤ), (n : ℚ) * angleStep (1 / 3) = m → 9 ∣ n := by
  refine ⟨by norm_num [angleStep], fun n m h => ?_⟩
  rw [angleStep_third] at h
  have h2 : (2 : ℚ) * (n : ℚ) = 9 * (m : ℚ) := by linarith
  have hz : (2 : ℤ) * (n : ℤ) = 9 * m := by exact_mod_cast h2
  omega

/-- **As an arc on a circle of radius one, no step that is a fraction ever closes**: `n` steps of
a fraction `q ≠ 0` are never a whole number of turns of 2π. This is where a number that is not a
fraction enters (BOT-115): through the radius one and the whole turn, both put in. -/
theorem radians_never_close (q : ℚ) (hq : q ≠ 0) (n : ℕ) (hn : 0 < n) (m : ℤ) :
    (n : ℝ) * (q : ℝ) ≠ (m : ℝ) * (2 * Real.pi) := by
  intro h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  by_cases hm : m = 0
  · rw [hm] at h
    simp only [Int.cast_zero, zero_mul] at h
    exact mul_ne_zero hn' hq' h
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    refine irrational_pi ⟨(n : ℚ) * q / (2 * m), ?_⟩
    push_cast
    rw [div_eq_iff (mul_ne_zero two_ne_zero hm')]
    linear_combination h

/-! ## 7. Can whole numbers be complex? (28 Nov)

-/

/-- **You cannot count to `i` along the line**: no whole number squares to minus one. -/
theorem no_whole_i (n : ℤ) : n * n ≠ -1 := by
  intro h
  nlinarith [mul_self_nonneg n]

/-- A whole pair: two whole counts, one on each of two wires (the Gaussian integers). -/
abbrev WholePair := ℤ × ℤ

/-- The product of whole pairs (that of the Gaussian integers; whole numbers only). -/
def pmul (p q : WholePair) : WholePair := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- `i` as a whole pair: nought on the first wire, one on the second. -/
def iPair : WholePair := (0, 1)

/-- The quarter turn of a whole pair: swap the two counts and turn one sign round. -/
def quarter (p : WholePair) : WholePair := (-p.2, p.1)

/-- **`i` is a whole number of a pair**: its square is minus one. -/
theorem i_squared : pmul iPair iPair = (-1, 0) := by decide

/-- Multiplying by `i` is the quarter turn. -/
theorem quarter_is_times_i (p : WholePair) : quarter p = pmul iPair p := by
  ext <;> simp [quarter, pmul, iPair]

/-- The quarter turn done twice is a minus; done four times it is back. -/
theorem quarter_twice (p : WholePair) :
    quarter (quarter p) = -p ∧ quarter (quarter (quarter (quarter p))) = p := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp [quarter]

/-- A wire read as a sign: a nought is `+1`, a one is `-1` (a reading put in; that of BOT-254). -/
def wsg (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

/-- Two wires read as a whole pair. -/
def wirePair (w : Fin 2 → ZMod 2) : WholePair := (wsg (w 0), wsg (w 1))

/-- **Multiplying by `i` is a gate move**: `Twist`'s ring of two wires with one NOT (the second
wire hands on, the first hands on through a NOT) is the quarter turn of the pair read off the two
wires. All 4 states. (BOT-254 restated with whole numbers: forbidden import `Floor/GateTurn`.) -/
theorem i_is_a_gate_move : ∀ w : Fin 2 → ZMod 2,
    wirePair (TopDown.Floor.Twist.twistStep (m := 1) ![1, 0] w) = quarter (wirePair w) := by
  decide +kernel

/-- The mirror image (conjugation) is a NOT on the second wire alone. All 4 states. -/
theorem conj_is_a_not : ∀ w : Fin 2 → ZMod 2,
    wirePair ![w 0, w 1 + 1] = ((wirePair w).1, -(wirePair w).2) := by
  decide +kernel

/-- The sixth of a turn of a whole pair (the Eisenstein integers; whole numbers only). -/
def sixthTurn (p : WholePair) : WholePair := (p.2, p.2 - p.1)

/-- It obeys the same equation as `sixth`: twice, minus once, plus the pair, is nought; three times
is a minus. -/
theorem sixthTurn_quad (p : WholePair) :
    sixthTurn (sixthTurn p) - sixthTurn p + p = 0 ∧ sixthTurn (sixthTurn (sixthTurn p)) = -p := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp [sixthTurn] <;> ring

/-- **The ring of three's tick is the whole sixth turn**: on the two whole coefficients of
`Triangle.rootOf` (nodes 1 and 3), for the six ticking states. No root of three anywhere. -/
theorem ring_tick_whole : ∀ x : Fin 3 → Bool, ticking x →
    (rootOf (ringStep x) 0, rootOf (ringStep x) 2) = sixthTurn (rootOf x 0, rootOf x 2) := by
  decide +kernel

/-- **Which turns can be exact on two wires** (through Niven's theorem of Mathlib): if a turn by a
fraction of a whole turn has a whole trace `2 cos θ`, then `cos θ` is -1, -1/2, 0, 1/2 or 1: a
half, a third, a quarter, a sixth of a turn, or none. (That a whole table on two wires acting as a
turn by `θ` has trace `2 cos θ` is textbook and not proven here.) -/
theorem exact_turns_on_two_wires (θ : ℝ) (hθ : ∃ r : ℚ, θ = r * Real.pi)
    (ht : ∃ t : ℤ, 2 * Real.cos θ = t) :
    Real.cos θ ∈ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ) := by
  obtain ⟨t, ht⟩ := ht
  refine niven hθ ⟨(t : ℚ) / 2, ?_⟩
  push_cast
  linarith

/-- **On eight wires a thirtieth of a turn is exact**: E8's Coxeter element is a whole table on
eight coordinates whose 15th power is minus one (re-export of `RootsAsPieces.cox8_int`) and whose
30th power is one. That no lower power is one (order exactly 30) is textbook, not proven here. A
fact of E8: no gate loop is tied to it. -/
theorem thirtieth_on_eight :
    Physics.E8.RootsAsPieces.coxeter E8 Physics.E8.RootsAsPieces.colA8 Physics.E8.RootsAsPieces.colB8 ^ 15 = -1 ∧
    Physics.E8.RootsAsPieces.coxeter E8 Physics.E8.RootsAsPieces.colA8 Physics.E8.RootsAsPieces.colB8 ^ 30 = 1 := by
  have h15 := Physics.E8.RootsAsPieces.cox8_int
  refine ⟨h15, ?_⟩
  rw [show (30 : ℕ) = 15 * 2 from rfl, pow_mul, h15, neg_one_sq]

/-- **A third is a limit, never reached**: the self-fed NOR's share of ones over all words of `k`
outside bits is never exactly a third at any finite `k`, and is within `2 / (3 * 2 ^ k)` of it. -/
theorem third_is_a_limit (k : ℕ) (x0 : Bool) :
    (TopDown.Floor.SelfFedNor.J k x0 : ℚ) / 2 ^ k ≠ 1 / 3 ∧
      |(TopDown.Floor.SelfFedNor.J k x0 : ℚ) / 2 ^ k - 1 / 3| ≤ 2 / (3 * 2 ^ k) := by
  refine ⟨fun h => ?_, TopDown.Floor.SelfFedNor.share_close k x0⟩
  have hp : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [div_eq_iff hp] at h
  have h2 : (3 : ℚ) * (TopDown.Floor.SelfFedNor.J k x0 : ℚ) = 2 ^ k := by linarith
  have h3 : 3 * TopDown.Floor.SelfFedNor.J k x0 = 2 ^ k := by exact_mod_cast h2
  have hd : 3 ∣ 2 ^ k := ⟨_, h3.symm⟩
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
  omega

/-! ## 8. Two counts: the day (a frame) and the tick within a day (28 Nov)

"The stack of E8 frames is the straight line, and the coils around it are the days ticking in the
tower." The straight is the count of days (one rendered frame a day; it only goes up: the arrow);
the coil is the tick within a day (it comes back each day). For any day length `d`. Which number
is the day is open: the tower's settings give a floor clock of 6 and a day of 24 (gate facts, of
rings of NOTs: `RingClocks.day_three_eight`); E8's own turn is 30 (`thirtieth_on_eight`, a fact of
the diagram). -/

/-- The day count and the tick within the day, for a day of `d` machine ticks. -/
def dayAndTick (d t : ℕ) : ℕ × ℕ := (t / d, t % d)

/-- Different machine ticks are different pairs. -/
theorem dayAndTick_injective (d : ℕ) : Function.Injective (dayAndTick d) := by
  intro s t h
  have h1 : s / d = t / d := congrArg Prod.fst h
  have h2 : s % d = t % d := congrArg Prod.snd h
  rw [← Nat.div_add_mod s d, ← Nat.div_add_mod t d, h1, h2]

/-- Every pair of a day `q` and a tick `r < d` within it is one machine tick. With
`dayAndTick_injective` and `tick_in_day_lt`: the machine's ticks are exactly the pairs. -/
theorem dayAndTick_onto (d q r : ℕ) (hr : r < d) : dayAndTick d (d * q + r) = (q, r) := by
  have hd : 0 < d := by omega
  unfold dayAndTick
  rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    Nat.add_zero]

theorem tick_in_day_lt (d t : ℕ) (hd : 0 < d) : (dayAndTick d t).2 < d := Nat.mod_lt t hd

/-- **The arrow is in the day count.** The day never goes down, and after `d` machine ticks it
has gone up by exactly one while the tick within the day is back where it was. -/
theorem day_arrow (d : ℕ) (hd : 0 < d) (s t : ℕ) (hst : s ≤ t) :
    (dayAndTick d s).1 ≤ (dayAndTick d t).1 ∧
      dayAndTick d (t + d) = ((dayAndTick d t).1 + 1, (dayAndTick d t).2) := by
  refine ⟨Nat.div_le_div_right hst, ?_⟩
  unfold dayAndTick
  rw [Nat.add_div_right t hd, Nat.add_mod_right]

/-- **The coil sees only the tick within the day.** For `c` a `d`-th part of a whole turn (a
primitive `d`-th root of one), the coil at machine tick `t` is `c` to the tick within the day. -/
theorem day_coil (d : ℕ) {c : ℂ} (hc : IsPrimitiveRoot c d) (t : ℕ) :
    c ^ t = c ^ (dayAndTick d t).2 := by
  show c ^ t = c ^ (t % d)
  conv_lhs => rw [← Nat.div_add_mod t d]
  rw [pow_add, pow_mul, hc.pow_eq_one, one_pow, one_mul]

/-- **The coil is back exactly after whole days.** -/
theorem day_coil_back (d : ℕ) (hd : 0 < d) {c : ℂ} (hc : IsPrimitiveRoot c d) (t k : ℕ) :
    c ^ (t + k) = c ^ t ↔ d ∣ k := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := hc.pow_eq_one
    rw [zero_pow hd.ne'] at h
    exact zero_ne_one h
  rw [← hc.pow_eq_one_iff_dvd, pow_add]
  constructor
  · intro h
    have h1 : c ^ t * c ^ k = c ^ t * 1 := by rw [mul_one]; exact h
    exact mul_left_cancel₀ (pow_ne_zero t hc0) h1
  · intro h
    rw [h, mul_one]

/-- **Complex time as the day count and the coil: it never repeats, and it is the machine's tick
count, no more and no less.** The pair (day, coil) fixes the machine tick. -/
theorem day_and_coil_fix_tick (d : ℕ) (hd : 0 < d) {c : ℂ} (hc : IsPrimitiveRoot c d) (s t : ℕ)
    (hday : s / d = t / d) (hcoil : c ^ s = c ^ t) : s = t := by
  rw [day_coil d hc s, day_coil d hc t] at hcoil
  have h2 : s % d = t % d := hc.pow_inj (Nat.mod_lt s hd) (Nat.mod_lt t hd) hcoil
  exact dayAndTick_injective d (Prod.ext hday h2)

/-- For every day length there is such a coil in the complex numbers: a tick is a turn by one
`d`-th of a whole turn (the whole turn 2π is the model's unit). -/
theorem day_coil_exists (d : ℕ) (hd : 0 < d) : ∃ c : ℂ, IsPrimitiveRoot c d :=
  ⟨_, Complex.isPrimitiveRoot_exp d hd.ne'⟩

/-- The ring of three is a day of six: its coil is a sixth of a turn. -/
theorem ring_day_six : IsPrimitiveRoot sixth 6 := primitive_of_quad sixth_quad

/-- **Within a day there is no arrow**: the ring of three wired the other way round is the same
ring run backwards (all 8 states; BOT-367 on the smallest ring). -/
theorem ring_backwards : ∀ x : Fin 3 → Bool,
    norNet (fun i : Fin 3 => i + 1) (fun i : Fin 3 => i + 1) (ringStep x) = x ∧
      ringStep (norNet (fun i : Fin 3 => i + 1) (fun i : Fin 3 => i + 1) x) = x := by
  decide +kernel

/-- **Days are frames** (`Storeys/Nine`): `k` days of `Nine.aDay` raise the frame number by `k`
and keep the root of the frame. That a day of the machine is `aDay` is put in there. -/
theorem days_are_frames (k : ℕ) (w : Fin 9 → ℤ) :
    Physics.Stack.Nine.frameOf (Physics.Stack.Nine.aDay^[k] w) = Physics.Stack.Nine.frameOf w + (k : ℤ) ∧
      Physics.Stack.Nine.wOf (Physics.Stack.Nine.aDay^[k] w) = Physics.Stack.Nine.wOf w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := Physics.Stack.Nine.aDay_frame (Physics.Stack.Nine.aDay^[k] w)
    refine ⟨?_, ?_⟩
    · rw [h2, ih.1]
      push_cast
      ring
    · rw [h1, ih.2]

/-- **Complex time on the stack of frames**: at machine tick `t`, with a day of `d` ticks, the
frame number is the start's plus the day count `t / d`; the tick within the day does not show in
the frame. The arrow is the frame number. -/
theorem frame_at_tick (d t : ℕ) (w : Fin 9 → ℤ) :
    Physics.Stack.Nine.frameOf (Physics.Stack.Nine.aDay^[(dayAndTick d t).1] w) = Physics.Stack.Nine.frameOf w + ((t / d : ℕ) : ℤ) :=
  (days_are_frames (t / d) w).1

end

end Mixed.Stack.Time
