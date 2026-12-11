import Mathlib
import TopDown.Bridge.SignedCounts

/-!
# The parity lemma with inputs entering at any tick: a layer holds a difference exactly across an odd lag, and never both the sum and the difference (BOT-318) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-327
**Shows:**
- `Net.mono`: a wire of layer `L` is monotone in the inputs that entered an even number of ticks before it and antitone in those that entered an odd number of ticks before it.
- `count_mono`: so is the count of ones of any bundle of one layer (the signed count the other way round).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.DifferenceParity

open TopDown.Floor.MeetingCount (sgn)
open TopDown.Bridge.SignedCounts (sc sc_cons sc_nil)

/-- A net of NORs, one a tick; input `i` enters at layer `e i`; constants may be fed anywhere. -/
inductive Net {ι : Type} (e : ι → ℕ) : ℕ → Type
  | inp (i : ι) : Net e (e i)
  | const (b : Bool) (L : ℕ) : Net e L
  | nor {L : ℕ} (c d : Net e L) : Net e (L + 1)

/-- The value of a wire for a setting of the inputs. -/
def Net.eval {ι : Type} {e : ι → ℕ} : {L : ℕ} → Net e L → (ι → Bool) → Bool
  | _, .inp i, x => x i
  | _, .const b _, _ => b
  | _, .nor c d, x => !(c.eval x || d.eval x)

/-- The order seen from layer `L`: inputs an even lag back count as they are, an odd lag back
upside down. -/
def Tw {ι : Type} (e : ι → ℕ) (L : ℕ) (x y : ι → Bool) : Prop :=
  ∀ i, ((e i + L) % 2 = 0 → x i ≤ y i) ∧ ((e i + L) % 2 = 1 → y i ≤ x i)

lemma Tw.swap {ι : Type} {e : ι → ℕ} {L : ℕ} {x y : ι → Bool} (h : Tw e (L + 1) x y) :
    Tw e L y x := fun i =>
  ⟨fun hp => (h i).2 (by omega), fun hp => (h i).1 (by omega)⟩

/-- **The parity lemma with entry ticks.** -/
theorem Net.mono {ι : Type} {e : ι → ℕ} : ∀ {L : ℕ} (c : Net e L) (x y : ι → Bool),
    Tw e L x y → c.eval x ≤ c.eval y := by
  intro L c
  induction c with
  | inp i => intro x y h; exact (h i).1 (by omega)
  | const b L => intro x y _; exact le_refl _
  | @nor L c d ihc ihd =>
    intro x y h
    have a1 := ihc y x h.swap
    have a2 := ihd y x h.swap
    simp only [Net.eval]
    revert a1 a2
    cases c.eval x <;> cases c.eval y <;> cases d.eval x <;> cases d.eval y <;> decide

lemma sgn_anti {a b : Bool} (h : a ≤ b) : sgn b ≤ sgn a := by
  revert h; cases a <;> cases b <;> decide

/-- The signed count of a bundle of one layer goes down when the ones go up. -/
theorem count_mono {ι : Type} {e : ι → ℕ} {L : ℕ} (ws : List (Net e L)) (x y : ι → Bool)
    (h : Tw e L x y) :
    sc (ws.map (fun w => w.eval y)) ≤ sc (ws.map (fun w => w.eval x)) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, sc_cons]
    exact add_le_add (sgn_anti (w.mono x y h)) ih

/-- Turning one input on, seen from a layer an odd lag after its entry: allowed "downwards". -/
lemma tw_update_odd {ι : Type} [DecidableEq ι] {e : ι → ℕ} {L : ℕ} (x : ι → Bool) (j : ι)
    (hj : (e j + L) % 2 = 1) (hx : x j = false) :
    Tw e L (Function.update x j true) x := by
  intro k
  by_cases hk : k = j
  · subst hk
    refine ⟨fun h => by omega, fun _ => ?_⟩
    simp [hx]
  · simp [Function.update_of_ne hk]

/-- Turning one input on, seen from a layer an even lag after its entry: allowed "upwards". -/
lemma tw_update_even {ι : Type} [DecidableEq ι] {e : ι → ℕ} {L : ℕ} (x : ι → Bool) (j : ι)
    (hj : (e j + L) % 2 = 0) (hx : x j = false) :
    Tw e L x (Function.update x j true) := by
  intro k
  by_cases hk : k = j
  · subst hk
    refine ⟨fun _ => ?_, fun h => by omega⟩
    simp [hx]
  · simp [Function.update_of_ne hk]

/-- **No sum across an odd lag.** -/
theorem no_sum_odd_lag {ι : Type} [DecidableEq ι] {e : ι → ℕ} (i j : ι)
    (hlag : (e i + e j) % 2 = 1) :
    ¬ ∃ (L : ℕ) (ws : List (Net e L)),
        ∀ x : ι → Bool, sc (ws.map (fun w => w.eval x)) = sgn (x i) + sgn (x j) := by
  rintro ⟨L, ws, h⟩
  have hij : i ≠ j := by rintro rfl; omega
  set x : ι → Bool := fun _ => false with hx
  rcases Nat.mod_two_eq_zero_or_one (e j + L) with hj | hj
  · -- then `i` is an odd lag back
    have hi : (e i + L) % 2 = 1 := by omega
    have m := count_mono ws _ _ (tw_update_odd x i hi rfl)
    rw [h, h] at m
    simp [hx, Function.update_of_ne hij.symm, sgn] at m
  · have m := count_mono ws _ _ (tw_update_odd x j hj rfl)
    rw [h, h] at m
    simp [hx, Function.update_of_ne hij, sgn] at m

/-- **No difference across an even lag** (two different inputs). -/
theorem no_diff_even_lag {ι : Type} [DecidableEq ι] {e : ι → ℕ} (i j : ι) (hij : i ≠ j)
    (hlag : (e i + e j) % 2 = 0) :
    ¬ ∃ (L : ℕ) (ws : List (Net e L)),
        ∀ x : ι → Bool, sc (ws.map (fun w => w.eval x)) = sgn (x i) - sgn (x j) := by
  rintro ⟨L, ws, h⟩
  set x : ι → Bool := fun _ => false with hx
  rcases Nat.mod_two_eq_zero_or_one (e j + L) with hj | hj
  · have m := count_mono ws _ _ (tw_update_even x j hj rfl)
    rw [h, h] at m
    simp [hx, Function.update_of_ne hij, sgn] at m
  · have hi : (e i + L) % 2 = 1 := by omega
    have m := count_mono ws _ _ (tw_update_odd x i hi rfl)
    rw [h, h] at m
    simp [hx, Function.update_of_ne hij.symm, sgn] at m

/-- **No event of two between layers.** For two different inputs, whenever they enter: there are
not two bundles, each within one layer, one counting the sum and one the difference. -/
theorem no_event_between_layers {ι : Type} [DecidableEq ι] {e : ι → ℕ} (i j : ι) (hij : i ≠ j) :
    ¬ ((∃ (L : ℕ) (ws : List (Net e L)),
          ∀ x : ι → Bool, sc (ws.map (fun w => w.eval x)) = sgn (x i) + sgn (x j)) ∧
       (∃ (L : ℕ) (ws : List (Net e L)),
          ∀ x : ι → Bool, sc (ws.map (fun w => w.eval x)) = sgn (x i) - sgn (x j))) := by
  rintro ⟨hs, hd⟩
  rcases Nat.mod_two_eq_zero_or_one (e i + e j) with h | h
  · exact no_diff_even_lag i j hij h hd
  · exact no_sum_odd_lag i j h hs

/-! ## The difference does exist across a lag of one tick -/

/-- Entry ticks of the example: `false` enters at layer 0, `true` at layer 1. -/
def lag : Bool → ℕ := fun b => if b then 1 else 0

/-- The first input passed through two NOTs: a wire of layer 2. -/
def keptWire : Net lag 2 :=
  .nor (.nor (.inp false : Net lag 0) (.inp false)) (.nor (.inp false : Net lag 0) (.inp false))

/-- The second input (entered one tick later) through one NOT: a wire of layer 2. -/
def flippedWire : Net lag 2 :=
  .nor (.inp true : Net lag 1) (.inp true)

/-- **A difference inside one layer, across a lag of one tick.** -/
theorem diff_at_odd_lag (x : Bool → Bool) :
    sc ([keptWire, flippedWire].map (fun w => w.eval x)) = sgn (x false) - sgn (x true) := by
  cases h0 : x false <;> cases h1 : x true <;>
    simp [keptWire, flippedWire, Net.eval, sc, sgn, h0, h1]

end TopDown.Bridge.DifferenceParity
