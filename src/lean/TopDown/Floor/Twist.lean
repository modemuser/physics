import Mathlib
import TopDown.Floor.RingClocks
import TopDown.Floor.GateOfThree

/-!
# The horizon as a twist: what relabelling can and cannot move (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-218, BOT-219, BOT-220, BOT-221
**Shows:**
- Formalises top-down statements including relabel_step, sum_shift, parity_moved, same_parity_relabel, twist_iterate, one_lap.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.Twist

open Fin.CommRing Function

/-! ## Part A. A ring of one-wire gates -/

section RingA

variable {m : ℕ}

/-- One tick of a ring of one-wire gates: gate `i` reads gate `i − 1` and adds its flip `f i`. -/
def twistStep (f : Fin (m + 1) → ZMod 2) (x : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  fun i => x (i - 1) + f i

/-- Relabelling by `g`: one and nought swapped where `g` is one. -/
def relabel (g x : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 := fun i => x i + g i

/-- The flips after relabelling by `g`. -/
def moved (f g : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 := fun i => f i + g i - g (i - 1)

/-- The number of flips round the ring, mod 2. -/
def parity (f : Fin (m + 1) → ZMod 2) : ZMod 2 := ∑ i, f i

/-- **Relabelling moves flips.** -/
theorem relabel_step (f g x : Fin (m + 1) → ZMod 2) :
    relabel g (twistStep f x) = twistStep (moved f g) (relabel g x) := by
  funext i; simp only [relabel, twistStep, moved]; ring

lemma sum_shift (g : Fin (m + 1) → ZMod 2) : ∑ i, g (i - 1) = ∑ i, g i :=
  Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun _ => rfl)

/-- **The parity is kept.** -/
theorem parity_moved (f g : Fin (m + 1) → ZMod 2) : parity (moved f g) = parity f := by
  simp only [parity, moved, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_shift]; ring

/-- **Equal parity, one machine.** Any two flip patterns of equal parity are related by a
relabelling. -/
theorem same_parity_relabel (f f' : Fin (m + 1) → ZMod 2) (h : parity f = parity f') :
    ∃ g, moved f g = f' := by
  set d : Fin (m + 1) → ZMod 2 := fun i => f' i - f i with hd
  have hsum : ∑ i, d i = 0 := by
    simp only [hd, Finset.sum_sub_distrib]; rw [← parity, ← parity, h]; ring
  refine ⟨fun i => ∑ j ∈ Finset.range i.val, d ((j + 1 : ℕ) : Fin (m + 1)), ?_⟩
  funext i
  simp only [moved]
  rw [Fin.coe_sub_one]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, Fin.val_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    have h1 := Fin.sum_univ_eq_sum_range (fun j => d (j : Fin (m + 1))) (m + 1)
    simp only [Fin.cast_val_eq_self] at h1
    rw [hsum, Finset.sum_range_succ'] at h1
    simp only [Nat.cast_zero] at h1
    have : d 0 = f' 0 - f 0 := rfl
    linear_combination h1 + this
  · simp only [hi, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by
      have : i.val ≠ 0 := fun h0 => hi (Fin.ext h0); omega⟩
    rw [hk, Nat.add_sub_cancel, Finset.sum_range_succ]
    have hi' : ((k + 1 : ℕ) : Fin (m + 1)) = i := by
      apply Fin.ext; rw [Fin.val_natCast, ← hk]; exact Nat.mod_eq_of_lt i.isLt
    rw [hi']
    simp only [hd]; ring

/-- **`k` ticks.** A shift by `k` places and the flips met on the way. -/
theorem twist_iterate (f : Fin (m + 1) → ZMod 2) (k : ℕ) (x : Fin (m + 1) → ZMod 2)
    (i : Fin (m + 1)) :
    ((twistStep f)^[k] x) i =
      x (i - (k : Fin (m + 1))) + ∑ j ∈ Finset.range k, f (i - (j : Fin (m + 1))) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', twistStep, ih, Finset.sum_range_succ']
    have e1 : i - 1 - (k : Fin (m + 1)) = i - ((k + 1 : ℕ) : Fin (m + 1)) := by push_cast; ring
    rw [e1]
    have e2 : ∀ j : ℕ, i - 1 - (j : Fin (m + 1)) = i - ((j + 1 : ℕ) : Fin (m + 1)) := by
      intro j; push_cast; ring
    simp only [e2, Nat.cast_zero, sub_zero]; ring

/-- **One lap adds the parity at every gate.** -/
theorem one_lap (f x : Fin (m + 1) → ZMod 2) (i : Fin (m + 1)) :
    ((twistStep f)^[m + 1] x) i = x i + parity f := by
  rw [twist_iterate, Fin.natCast_self, sub_zero]
  congr 1
  have h1 := Fin.sum_univ_eq_sum_range (fun j => f (i - (j : Fin (m + 1)))) (m + 1)
  simp only [Fin.cast_val_eq_self] at h1
  rw [← h1, parity]
  exact Fintype.sum_equiv (Equiv.subLeft i) _ _ (fun _ => rfl)

/-- **An odd ring comes back swapped after one lap.** -/
theorem odd_lap_complement (f : Fin (m + 1) → ZMod 2) (h : parity f = 1) (x : Fin (m + 1) → ZMod 2) :
    (twistStep f)^[m + 1] x = fun i => x i + 1 := by
  funext i; rw [one_lap, h]

/-- **An even ring comes back after one lap.** -/
theorem even_lap_back (f : Fin (m + 1) → ZMod 2) (h : parity f = 0) (x : Fin (m + 1) → ZMod 2) :
    (twistStep f)^[m + 1] x = x := by
  funext i; rw [one_lap, h, add_zero]

/-- **Every ring comes back after two laps.** -/
theorem two_laps_back (f x : Fin (m + 1) → ZMod 2) : (twistStep f)^[2 * (m + 1)] x = x := by
  rw [two_mul, Function.iterate_add_apply]
  funext i
  rw [one_lap, one_lap, add_assoc]
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [this, add_zero]

/-- **An odd ring has no still state.** -/
theorem odd_no_still (f : Fin (m + 1) → ZMod 2) (h : parity f = 1) (x : Fin (m + 1) → ZMod 2) :
    twistStep f x ≠ x := by
  intro hx
  have hs : ∑ i, x i = ∑ i, (x (i - 1) + f i) := by
    conv_lhs => rw [← hx]
    rfl
  rw [Finset.sum_add_distrib, sum_shift] at hs
  have hf : ∑ i, f i = 0 := by linear_combination -hs
  have : (1 : ZMod 2) = 0 := by rw [← h, parity, hf]
  exact absurd this (by decide)

/-- **Swapping every wire moves no flip.** -/
theorem relabel_all_keeps (f : Fin (m + 1) → ZMod 2) : moved f (fun _ => 1) = f := by
  funext i; simp [moved]

/-- **Swapping every wire commutes with the tick.** -/
theorem complement_commutes (f x : Fin (m + 1) → ZMod 2) :
    twistStep f (fun i => x i + 1) = fun i => twistStep f x i + 1 := by
  funext i; simp only [twistStep]; ring

/-- **An even ring has a still state, and its still states are exactly it and its complement.** -/
theorem even_still_two (f : Fin (m + 1) → ZMod 2) (h : parity f = 0) :
    ∃ x₀ : Fin (m + 1) → ZMod 2, x₀ ≠ (fun i => x₀ i + 1) ∧
      ∀ y, twistStep f y = y ↔ (y = x₀ ∨ y = fun i => x₀ i + 1) := by
  have hp : parity f = parity (fun _ : Fin (m + 1) => (0 : ZMod 2)) := by rw [h]; simp [parity]
  obtain ⟨g, hg⟩ := same_parity_relabel f _ hp
  refine ⟨fun i => -g i, ?_, ?_⟩
  · intro hc; have := congrFun hc 0
    have h01 : ∀ a : ZMod 2, a ≠ a + 1 := by decide
    exact h01 _ this
  -- a still state of `twistStep f` is `−g` plus a constant
  have hgi : ∀ i, f i = g (i - 1) - g i := by
    intro i; have := congrFun hg i; simp only [moved] at this; linear_combination this
  intro y
  constructor
  · intro hy
    set d : Fin (m + 1) → ZMod 2 := fun i => y i + g i with hd
    have hd1 : ∀ i, d i = d (i - 1) := by
      intro i
      have := congrFun hy i
      simp only [twistStep, hgi] at this
      simp only [hd]; linear_combination -this
    have hconst : ∀ i, d i = d 0 := by
      have hk : ∀ k : ℕ, ∀ i, d i = d (i - (k : Fin (m + 1))) := by
        intro k; induction k with
        | zero => intro i; simp
        | succ k ih =>
          intro i; rw [ih i, hd1 (i - (k : Fin (m + 1)))]; congr 1; push_cast; ring
      intro i; rw [hk i.val i, Fin.cast_val_eq_self, sub_self]
    have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h2 (d 0) with h0 | h0
    · left; funext i; have := hconst i; rw [h0] at this; simp only [hd] at this
      linear_combination this
    · right; funext i; have := hconst i; rw [h0] at this; simp only [hd] at this
      linear_combination this
  · rintro (rfl | rfl)
    · funext i; simp only [twistStep, hgi]; ring
    · funext i; simp only [twistStep, hgi]; ring

/-- Ones and noughts as `ZMod 2`. -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

/-- **The tower's ring of NOT gates is the ring with a flip at every gate.** -/
theorem ringStep_is_twist (x : Fin (m + 1) → Bool) :
    (fun i => toZ (TopDown.Floor.RingClocks.ringStep x i)) =
      twistStep (fun _ => 1) (fun i => toZ (x i)) := by
  funext i
  simp only [TopDown.Floor.RingClocks.ringStep, TopDown.Floor.RingClocks.nor, twistStep]
  cases x (i - 1) <;> decide

/-- The ring of NOT gates has parity `N` mod 2. -/
theorem notRing_parity : parity (fun _ : Fin (m + 1) => (1 : ZMod 2)) = ((m + 1 : ℕ) : ZMod 2) := by
  simp [parity]

end RingA

/-! ## Part B. Nets of two-input gates -/

section NetB

/-- An and-form gate: `((a xor p) and (b xor q)) xor r`. -/
def andForm (p q r a b : Bool) : Bool := ((a ^^ p) && (b ^^ q)) ^^ r

/-- NOR and NAND are and-form gates. -/
theorem nor_is_andForm (a b : Bool) : andForm true true false a b = TopDown.Floor.GateOfThree.nor a b := by
  cases a <;> cases b <;> rfl

theorem nand_is_andForm (a b : Bool) :
    andForm false false true a b = TopDown.Floor.GateOfThree.nand a b := by
  cases a <;> cases b <;> rfl

/-- **The polarities are fixed by the table.** -/
theorem andForm_injective : ∀ p q r p' q' r' : Bool,
    (∀ a b, andForm p q r a b = andForm p' q' r' a b) → p = p' ∧ q = q' ∧ r = r' := by
  decide

/-- **A gate that reads one wire twice is a one-wire gate.** -/
theorem repeated_input (p r a : Bool) :
    andForm p p r a a = (a ^^ p ^^ r) ∧ andForm p (!p) r a a = r := by
  cases p <;> cases r <;> cases a <;> decide

/-- A net of two-input and-form gates: gate `v` reads wires `in1 v` and `in2 v`. -/
structure TwoNet (V : Type*) where
  in1 : V → V
  in2 : V → V
  p1 : V → Bool
  p2 : V → Bool
  r : V → Bool

variable {V : Type*}

/-- One tick of the net. -/
def netStep (N : TwoNet V) (x : V → Bool) : V → Bool :=
  fun v => andForm (N.p1 v) (N.p2 v) (N.r v) (x (N.in1 v)) (x (N.in2 v))

/-- The net after relabelling by `s`. -/
def relabelNet (s : V → Bool) (N : TwoNet V) : TwoNet V where
  in1 := N.in1
  in2 := N.in2
  p1 := fun v => N.p1 v ^^ s (N.in1 v)
  p2 := fun v => N.p2 v ^^ s (N.in2 v)
  r := fun v => N.r v ^^ s v

/-- **Relabelling a net.** -/
theorem net_relabel (s : V → Bool) (N : TwoNet V) (x : V → Bool) :
    (fun v => netStep N x v ^^ s v) = netStep (relabelNet s N) (fun v => x v ^^ s v) := by
  funext v
  have key : ∀ a b sa sb sv p q r : Bool,
      (andForm p q r a b ^^ sv) = andForm (p ^^ sa) (q ^^ sb) (r ^^ sv) (a ^^ sa) (b ^^ sb) := by
    decide
  exact key _ _ _ _ _ _ _ _

/-- The sign of the first and of the second wire into gate `v`. -/
def sign1 (N : TwoNet V) (v : V) : Bool := N.p1 v ^^ N.r (N.in1 v)
def sign2 (N : TwoNet V) (v : V) : Bool := N.p2 v ^^ N.r (N.in2 v)

/-- **Every wire's sign is kept by every relabelling.** -/
theorem wireSign_kept (s : V → Bool) (N : TwoNet V) (v : V) :
    sign1 (relabelNet s N) v = sign1 N v ∧ sign2 (relabelNet s N) v = sign2 N v := by
  simp only [sign1, sign2, relabelNet]
  constructor <;> cases N.p1 v <;> cases N.p2 v <;> cases N.r (N.in1 v) <;> cases N.r (N.in2 v) <;>
    cases s (N.in1 v) <;> cases s (N.in2 v) <;> rfl

/-- **Two nets on one wiring are one machine under a relabelling exactly when every wire has the
same sign.** -/
theorem relabel_iff_signs (N N' : TwoNet V) (h1 : N'.in1 = N.in1) (h2 : N'.in2 = N.in2) :
    (∃ s : V → Bool, ∀ v, (relabelNet s N).p1 v = N'.p1 v ∧ (relabelNet s N).p2 v = N'.p2 v ∧
        (relabelNet s N).r v = N'.r v) ↔
      ∀ v, sign1 N v = sign1 N' v ∧ sign2 N v = sign2 N' v := by
  constructor
  · rintro ⟨s, hs⟩ v
    have k := wireSign_kept s N v
    have e1 : sign1 (relabelNet s N) v = sign1 N' v := by
      show ((relabelNet s N).p1 v ^^ (relabelNet s N).r (N.in1 v)) = (N'.p1 v ^^ N'.r (N'.in1 v))
      rw [(hs v).1, (hs (N.in1 v)).2.2, h1]
    have e2 : sign2 (relabelNet s N) v = sign2 N' v := by
      show ((relabelNet s N).p2 v ^^ (relabelNet s N).r (N.in2 v)) = (N'.p2 v ^^ N'.r (N'.in2 v))
      rw [(hs v).2.1, (hs (N.in2 v)).2.2, h2]
    exact ⟨k.1.symm.trans e1, k.2.symm.trans e2⟩
  · intro hsg
    refine ⟨fun v => N.r v ^^ N'.r v, fun v => ⟨?_, ?_, ?_⟩⟩
    · have := (hsg v).1; simp only [sign1] at this; simp only [relabelNet]; rw [h1] at this
      revert this; cases N.p1 v <;> cases N'.p1 v <;> cases N.r (N.in1 v) <;>
        cases N'.r (N.in1 v) <;> decide
    · have := (hsg v).2; simp only [sign2] at this; simp only [relabelNet]; rw [h2] at this
      revert this; cases N.p2 v <;> cases N'.p2 v <;> cases N.r (N.in2 v) <;>
        cases N'.r (N.in2 v) <;> decide
    · simp only [relabelNet]; cases N.r v <;> cases N'.r v <;> rfl

/-- The NOR net on a wiring. -/
def norData (in1 in2 : V → V) : TwoNet V := ⟨in1, in2, fun _ => true, fun _ => true, fun _ => false⟩

/-- The NAND net on a wiring. -/
def nandData (in1 in2 : V → V) : TwoNet V := ⟨in1, in2, fun _ => false, fun _ => false, fun _ => true⟩

/-- **In a NOR net every wire has sign one** (and in a NAND net too). -/
theorem nor_signs (in1 in2 : V → V) (v : V) :
    sign1 (norData in1 in2) v = true ∧ sign2 (norData in1 in2) v = true ∧
      sign1 (nandData in1 in2) v = true ∧ sign2 (nandData in1 in2) v = true := by
  simp [sign1, sign2, norData, nandData]

/-- **Swapping every wire turns the NOR net into the NAND net.** -/
theorem all_swap_nand (in1 in2 : V → V) :
    relabelNet (fun _ => true) (norData in1 in2) = nandData in1 in2 := by
  simp [relabelNet, norData, nandData]

/-- **The seam.** Relabelling the set `S` makes gate `v` a NAND exactly when `v` and both its inputs
are in `S`, and a NOR exactly when none of them is. -/
theorem seam_gate (S : V → Bool) (in1 in2 : V → V) (v : V) :
    (((relabelNet S (norData in1 in2)).p1 v = false ∧ (relabelNet S (norData in1 in2)).p2 v = false ∧
        (relabelNet S (norData in1 in2)).r v = true) ↔
      (S v = true ∧ S (in1 v) = true ∧ S (in2 v) = true)) ∧
    (((relabelNet S (norData in1 in2)).p1 v = true ∧ (relabelNet S (norData in1 in2)).p2 v = true ∧
        (relabelNet S (norData in1 in2)).r v = false) ↔
      (S v = false ∧ S (in1 v) = false ∧ S (in2 v) = false)) := by
  simp only [relabelNet, norData]
  cases S v <;> cases S (in1 v) <;> cases S (in2 v) <;> decide

end NetB

/-! ## Part C. The shares behind a horizon -/

section SharesC

/-- The share of ticks in the field `u`. -/
noncomputable def α (u : ℝ) : ℝ := (1 - u) / 2
/-- The share of bits in the field `u`. -/
noncomputable def ω (u : ℝ) : ℝ := (1 + u) / 2

/-- **Behind the horizon** (as `Horizon/Membrane.inside_is_mirror`). -/
theorem mirror_shares (u : ℝ) (hu : u ≠ 0) : α (1 / u) = -α u / u ∧ ω (1 / u) = ω u / u := by
  unfold α ω; constructor <;> field_simp <;> ring

/-- **Swapping ticks and bits is `u ↦ −u`.** -/
theorem swap_is_negation (u : ℝ) : α (-u) = ω u ∧ ω (-u) = α u := by
  unfold α ω; constructor <;> ring

/-- **The swap turns the clock into its reciprocal.** -/
theorem swap_clock (u : ℝ) : α (-u) / ω (-u) = 1 / (α u / ω u) := by
  unfold α ω
  rw [show (1 - -u) = 1 + u by ring, show (1 + -u) = 1 - u by ring, one_div_div]

/-- **`u ↦ 1/u` is not the swap, not even up to a common factor.** -/
theorem mirror_not_swap (u : ℝ) (hu : u ≠ 0) :
    ¬ ∃ c : ℝ, α (1 / u) = c * ω u ∧ ω (1 / u) = c * α u := by
  rintro ⟨c, h1, h2⟩
  unfold α ω at h1 h2
  have e1 : u - 1 = c * u * (1 + u) := by field_simp at h1; linarith
  have e2 : u + 1 = c * u * (1 - u) := by field_simp at h2; linarith
  have : (u - 1) * (1 - u) = (u + 1) * (1 + u) := by rw [e1, e2]; ring
  nlinarith [sq_nonneg u]

end SharesC

/-! ## Part D. The map's lossless gate -/

section GateD

open TopDown.Floor.GateOfThree

/-- Complement every wire of a place. -/
def compl3 (w : Fin 3 → Bool) : Fin 3 → Bool := fun k => !w k

/-- `r ← r xor (p and q)`. -/
def gateAnd (w : Fin 3 → Bool) : Fin 3 → Bool :=
  fun k => if k = 2 then xor (w 2) (w 0 && w 1) else w k

/-- `r ← r xor NAND(p, q)`. -/
def gateNand (w : Fin 3 → Bool) : Fin 3 → Bool :=
  fun k => if k = 2 then xor (w 2) (nand (w 0) (w 1)) else w k

/-- **Complementing all three wires turns the map's gate into `r ← r xor (p and q)`.** -/
theorem complement_gate (w : Fin 3 → Bool) : compl3 (gate (compl3 w)) = gateAnd w := by
  funext k
  fin_cases k <;> simp [compl3, gate, gateAnd, nor]

/-- The map's machine with any gate at the places. -/
def stepWith {G : Type*} [AddCommGroup G] (g : (Fin 3 → Bool) → (Fin 3 → Bool))
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G) (x : G → Fin 3 → Bool) : G → Fin 3 → Bool :=
  fun i j => g (x (i - s j)) (π j)

theorem stepWith_gate {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G)
    (x : G → Fin 3 → Bool) : stepWith gate π s x = step π s x := rfl

/-- **Complementing a run of the map's gate gives a run of the `gateAnd` machine**, for any group of
places, any turn and any shifts. -/
theorem complement_step {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin 3)) (s : Fin 3 → G)
    (x : G → Fin 3 → Bool) :
    (fun i j => !(step π s (fun i' j' => !x i' j') i j)) = stepWith gateAnd π s x := by
  funext i j
  simp only [step, stepWith]
  exact congrFun (complement_gate (x (i - s j))) (π j)

/-- **No relabelling of a place's three wires turns the map's gate into `r ← r xor NAND(p, q)`.** -/
theorem no_relabel_nand (s : Fin 3 → Bool) :
    (fun w => fun k => (gate (fun k' => w k' ^^ s k') k ^^ s k)) ≠ gateNand := by
  intro h
  have key : ∀ s0 s1 : Bool, ∃ a b : Bool, nor (a ^^ s0) (b ^^ s1) ≠ nand a b := by decide
  obtain ⟨a, b, hab⟩ := key (s 0) (s 1)
  have := congrFun (congrFun h ![a, b, false]) 2
  simp only [gate, gateNand, ↓reduceIte] at this
  apply hab
  revert this
  simp
  cases s 2 <;> cases nor (a ^^ s 0) (b ^^ s 1) <;> cases nand a b <;> simp

end GateD

end TopDown.Floor.Twist
