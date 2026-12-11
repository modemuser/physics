import Mathlib
import TopDown.Rule.RuleForms

/-!
# Bits in, waves out: a record that only grows sends out a wave (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-130
**Shows:**
- Formalises top-down statements including place_sub, record_sends_wave, source_is_two_growths, record_nonneg, record_only_grows_here, source_nonneg.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Rule.RecordSendsWave

open Finset TopDown.Charge.LightStreams TopDown.Rule.RuleInTime TopDown.Rule.RestFromScatter

set_option linter.unusedSectionVars false

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
variable (N : Net V L)

/-- The record `r` held at the place `x`: `r` at `x`, nothing at every other cell. -/
def placeRecord (x : V) (r : ℝ) : V → ℝ := fun u => if u = x then r else 0

/-- The record `R` of the place `x`, shown every tick on the links leaving it, as the parents'
rule says: bits gain `pour S`, ticks lose it. -/
def Pours (q : ℕ) (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) : Prop :=
  ∀ t, a (t + 1) = scatter N q (a t) + pour N q (-(placeRecord x (R t))) ∧
       b (t + 1) = scatter N q (b t) + pour N q (placeRecord x (R t))

/-- The field around, at tick `t`: bits less ticks, each the in-between. -/
noncomputable def fieldAt (q : ℕ) (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) (t : ℕ) : V → ℝ :=
  field N q (a t) (b t) (placeRecord x (R t))

/-- The source: the record's growth over the two ticks the rule spans, at `x`, nothing elsewhere. -/
def source (x : V) (R : ℕ → ℝ) (t : ℕ) (v : V) : ℝ :=
  if v = x then R (t + 2) - R t else 0

/-- The rule's leftover read from the field: `F(t+2) + F(t) − 2 · mean F(t+1)` at `v`. -/
noncomputable def leftover (q : ℕ) (F : ℕ → V → ℝ) (t : ℕ) (v : V) : ℝ :=
  F (t + 2) v + F t v - 2 * N.mean q (F (t + 1)) v

lemma place_sub (x : V) (r s : ℝ) (v : V) :
    placeRecord x r v - placeRecord x s v = if v = x then r - s else 0 := by
  unfold placeRecord
  split_ifs <;> simp

/-! ## (1) The field obeys the rule in time with a source at the place -/

/-- BOTTOM. (1) If the place `x` shows its record `R` every tick on its leaving links, the field
around obeys the rule in time with source `source x R t`: the record's growth `R(t+2) − R(t)` at
`x`, nothing at any other cell. -/
theorem record_sends_wave (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) (hp : Pours N q x R a b) (t : ℕ) (v : V) :
    fieldAt N q x R a b (t + 2) v + fieldAt N q x R a b t v =
      2 * N.mean q (fieldAt N q x R a b (t + 1)) v + source x R t v := by
  have h := field_rule N q hq hdeg (a t) (a (t + 1)) (a (t + 2)) (b t) (b (t + 1)) (b (t + 2))
    (placeRecord x (R t)) (placeRecord x (R (t + 1))) (placeRecord x (R (t + 2)))
    (hp t).1 (hp (t + 1)).1 (hp t).2 (hp (t + 1)).2 v
  have hs := place_sub x (R (t + 2)) (R t) v
  unfold fieldAt source
  rw [← hs]
  exact h

/-- BOTTOM. The source is the two single growths added: `(R(t+1) − R(t)) + (R(t+2) − R(t+1))`.
So it is two ticks' growth, not one; with equal growth `w` it is `2w`. -/
theorem source_is_two_growths (x : V) (R : ℕ → ℝ) (t : ℕ) (v : V) :
    source x R t v =
      if v = x then (R (t + 1) - R t) + (R (t + 2) - R (t + 1)) else 0 := by
  unfold source
  split_ifs <;> ring

/-! ## (2) Nothing is taken back -/

/-- BOTTOM. A record not below nothing at the start, that never falls, is never below nothing. -/
theorem record_nonneg (R : ℕ → ℝ) (h0 : 0 ≤ R 0) (hgrow : ∀ t, R t ≤ R (t + 1)) (t : ℕ) :
    0 ≤ R t := by
  have hmono : Monotone R := monotone_nat_of_le_succ hgrow
  exact le_trans h0 (hmono (Nat.zero_le t))
/-- BOTTOM. The record only grows: at a later tick it is not less than at an earlier one. This is
`RuleForms.record_only_grows` for the record at `x`, with what is written each tick
`R(t+1) − R(t)`. -/
theorem record_only_grows_here (R : ℕ → ℝ) (hgrow : ∀ t, R t ≤ R (t + 1)) {t t' : ℕ}
    (htt : t ≤ t') : R t ≤ R t' := by
  have h := TopDown.Rule.RuleForms.record_only_grows (V := Unit) (fun s _ => R s)
    (fun s _ => R (s + 1) - R s) () (fun s => by linarith [hgrow s])
    (fun s => by ring) htt
  exact h

/-- BOTTOM. (2) The source is not below nothing at any tick and any cell. -/
theorem source_nonneg (x : V) (R : ℕ → ℝ) (hgrow : ∀ t, R t ≤ R (t + 1)) (t : ℕ) (v : V) :
    0 ≤ source x R t v := by
  unfold source
  split_ifs
  · have := record_only_grows_here R hgrow (show t ≤ t + 2 by omega)
    linarith
  · exact le_refl _

/-! ## (3) The wave carries the record -/

/-- BOTTOM. (3) The rule's leftover, read from the field alone, is the source. -/
theorem leftover_is_source (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) (hp : Pours N q x R a b) (t : ℕ) (v : V) :
    leftover N q (fieldAt N q x R a b) t v = source x R t v := by
  unfold leftover
  have := record_sends_wave N q hq hdeg x R a b hp t v
  linarith

/-- BOTTOM. The leftover is nothing at every cell but the place: the wave tells where the record
is. -/
theorem leftover_off_place (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) (hp : Pours N q x R a b) (t : ℕ) (v : V) (hv : v ≠ x) :
    leftover N q (fieldAt N q x R a b) t v = 0 := by
  rw [leftover_is_source N q hq hdeg x R a b hp t v]
  simp [source, hv]

/-- BOTTOM. At the place, the leftover read from the field is the record's two-tick growth, so
`R(t+2) = R(t) + leftover`. -/
theorem record_step_from_wave (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) (hp : Pours N q x R a b) (t : ℕ) :
    R (t + 2) = R t + leftover N q (fieldAt N q x R a b) t x := by
  rw [leftover_is_source N q hq hdeg x R a b hp t x]
  simp [source]

/-- BOTTOM. (3) Two records of the same place that lay down the same field, and have the same
first two values, are the same record: the wave carries the bits. -/
theorem record_from_wave (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (x : V) (R R' : ℕ → ℝ) (a b a' b' : ℕ → L → ℝ)
    (hp : Pours N q x R a b) (hp' : Pours N q x R' a' b')
    (hF : fieldAt N q x R a b = fieldAt N q x R' a' b')
    (h0 : R 0 = R' 0) (h1 : R 1 = R' 1) (t : ℕ) : R t = R' t := by
  have key : ∀ n, R n = R' n ∧ R (n + 1) = R' (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := record_step_from_wave N q hq hdeg x R a b hp n
      have e' := record_step_from_wave N q hq hdeg x R' a' b' hp' n
      rw [hF] at e
      rw [ih.1] at e
      rw [← e'] at e
      exact e
  exact (key t).1

/-- BOTTOM. What the leftover cannot see: a part of the record that goes `+c, −c, +c, ...` from
tick to tick. Two records that differ by it have the same two-tick growth at every tick, so the
same source. (Both can only-grow when the growth is at least `2|c|` a tick; not used.) Whether the
field itself, and not only the leftover, sees it is not shown. -/
theorem wave_blind_to_alternation (R : ℕ → ℝ) (c : ℝ) (t : ℕ) :
    (R (t + 2) + c * (-1) ^ (t + 2)) - (R t + c * (-1) ^ t) = R (t + 2) - R t := by
  ring

/-! ## (4) A record that stops -/

/-- BOTTOM. (4) Once the record stops growing (from tick `T` on), the source is nothing there and
the field obeys the rule in time with no source. -/
theorem stopped_sourceless (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) (hp : Pours N q x R a b) (T : ℕ)
    (hstop : ∀ t, T ≤ t → R (t + 1) = R t) (t : ℕ) (ht : T ≤ t) (v : V) :
    fieldAt N q x R a b (t + 2) v + fieldAt N q x R a b t v =
      2 * N.mean q (fieldAt N q x R a b (t + 1)) v := by
  have h := record_sends_wave N q hq hdeg x R a b hp t v
  have h1 := hstop t ht
  have h2 := hstop (t + 1) (by omega)
  have : source x R t v = 0 := by
    unfold source; split_ifs
    · linarith
    · rfl
  linarith

/-- BOTTOM. If the field stands still over three ticks (`G`), it sits `σ/2` above its neighbours'
mean: `G = mean G + σ/2`. So a field at rest that is not its neighbours' mean at some cell needs
the record to keep growing there. -/
theorem standing_field_needs_growth (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) (hp : Pours N q x R a b) (t : ℕ) (G : V → ℝ)
    (h0 : fieldAt N q x R a b t = G) (h1 : fieldAt N q x R a b (t + 1) = G)
    (h2 : fieldAt N q x R a b (t + 2) = G) (v : V) :
    G v = N.mean q G v + source x R t v / 2 := by
  have h := record_sends_wave N q hq hdeg x R a b hp t v
  rw [h0, h1, h2] at h
  linarith

/-- BOTTOM. (4) With the record stopped, a field that stands still over three ticks is the same at
every cell, on a finite, regular, connected net. -/
theorem stopped_standing_const (q : ℕ) (hq : 1 ≤ q)
    (hdeg : ∀ v, (univ.filter (fun e => N.dst e = v)).card = q)
    (hconn : ∀ S : Finset V, S.Nonempty → (∀ e, N.dst e ∈ S → N.src e ∈ S) → S = Finset.univ)
    (x : V) (R : ℕ → ℝ) (a b : ℕ → L → ℝ) (hp : Pours N q x R a b) (T : ℕ)
    (hstop : ∀ t, T ≤ t → R (t + 1) = R t) (t : ℕ) (ht : T ≤ t) (G : V → ℝ)
    (h0 : fieldAt N q x R a b t = G) (h1 : fieldAt N q x R a b (t + 1) = G)
    (h2 : fieldAt N q x R a b (t + 2) = G) (u v : V) : G u = G v := by
  have hs : ∀ w, source x R t w = 0 := by
    intro w
    have e1 := hstop t ht
    have e2 := hstop (t + 1) (by omega)
    unfold source; split_ifs
    · linarith
    · rfl
  refine TopDown.Rule.RuleForms.harmonic_const N q hq hdeg hconn G (fun w => ?_) u v
  have := standing_field_needs_growth N q hq hdeg x R a b hp t G h0 h1 h2 w
  rw [hs w] at this
  linarith

end TopDown.Rule.RecordSendsWave
