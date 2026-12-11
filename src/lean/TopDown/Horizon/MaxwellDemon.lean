import TopDown.Horizon.SecondLawWithHorizon
import TopDown.Floor.RingWithWall

/-!
# A sorter that sees each bit pays for its record (the named gap "Maxwell's demon") (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-211
**Shows:**
- `sorter_record_bound`: for any one-to-one sorter, `|A| ≤ (ways of the gas after) · (values the record takes)`.
- `record_takes_k`: if the sorter lowers the ways of the gas by a factor `k` (`k · after ≤ |A|`), the record takes at least `k` values; with a record of `b` bits, `k ≤ 2^b` (`record_bits`), so `log2 k` bits are written.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.MaxwellDemon

open TopDown.Horizon.WallTape TopDown.Horizon.SecondLawWithHorizon Function

set_option linter.unusedSectionVars false

variable {G R E : Type*} [DecidableEq G] [DecidableEq R]

/-- The starts: any gas in `A`, the record blank. -/
def start (A : Finset G) (r0 : R) : Finset (G × R) := A ×ˢ {r0}

/-- The ways of the gas after the sorter. -/
def gasWays (sort : G × R → G × R) (A : Finset G) (r0 : R) : ℕ :=
  (((start A r0).image sort).image Prod.fst).card

/-- The values the record takes after the sorter. -/
def recValues (sort : G × R → G × R) (A : Finset G) (r0 : R) : ℕ :=
  (((start A r0).image sort).image Prod.snd).card

theorem card_start (A : Finset G) (r0 : R) : (start A r0).card = A.card := by
  simp [start]

/-- **1. A sorter that loses nothing**: the starts fit in (gas ways) times (record values). -/
theorem sorter_record_bound (sort : G × R → G × R) (hs : Injective sort) (A : Finset G) (r0 : R) :
    A.card ≤ gasWays sort A r0 * recValues sort A r0 := by
  have h1 : A.card = ((start A r0).image sort).card := by
    rw [Finset.card_image_of_injective _ hs, card_start]
  rw [h1, gasWays, recValues, ← Finset.card_product]
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩

/-- **2. A gain of `k` in the gas is paid in the record**: the record takes at least `k` values. -/
theorem record_takes_k (sort : G × R → G × R) (hs : Injective sort) (A : Finset G) (r0 : R)
    (hA : A.Nonempty) (k : ℕ) (hk : k * gasWays sort A r0 ≤ A.card) :
    k ≤ recValues sort A r0 := by
  have hpos : 0 < gasWays sort A r0 := by
    rw [gasWays, Finset.card_pos]
    exact ((Finset.Nonempty.image ((hA.product (Finset.singleton_nonempty r0)) : (start A r0).Nonempty)
      sort).image _)
  have := sorter_record_bound sort hs A r0
  rw [mul_comm] at hk
  exact Nat.le_of_mul_le_mul_left (hk.trans this) hpos

/-- With a record of `b` bits, `k ≤ 2^b`: at least `log2 k` bits are written. -/
theorem record_bits [Fintype R] (sort : G × R → G × R) (A : Finset G) (r0 : R) :
    recValues sort A r0 ≤ Fintype.card R := by
  unfold recValues
  exact (Finset.card_le_univ _)

/-- A record of `b` bits: `k ≤ 2^b`. -/
theorem record_bits_b {b : ℕ} (sort : G × (Fin b → Bool) → G × (Fin b → Bool))
    (hs : Injective sort) (A : Finset G) (r0 : Fin b → Bool) (hA : A.Nonempty) (k : ℕ)
    (hk : k * gasWays sort A r0 ≤ A.card) : k ≤ 2 ^ b := by
  have h := (record_takes_k sort hs A r0 hA k hk).trans (record_bits sort A r0)
  simpa using h

/-! ## 3. Wiping the record writes as many entries -/

/-- A wipe: one-to-one with its entry, gas untouched, record returned to blank. -/
def IsWipe (wipe : G × R → (G × R) × E) (r0 : R) : Prop :=
  Injective wipe ∧ ∀ s, (wipe s).1 = (s.1, r0)

/-- **3. Erasing what the sorter gained writes at least `k` entries.** -/
theorem wipe_writes_k [Fintype E] [DecidableEq E] (sort : G × R → G × R) (hs : Injective sort)
    (wipe : G × R → (G × R) × E) (r0 : R) (hw : IsWipe wipe r0) (A : Finset G) (hA : A.Nonempty)
    (k : ℕ) (hk : k * gasWays sort A r0 ≤ A.card) : k ≤ Fintype.card E := by
  set B := (start A r0).image sort with hB
  have h1 := one_tick_count wipe hw.1 B
  have hsub : B.image (inner wipe) ⊆ (B.image Prod.fst).image (fun g => (g, r0)) := by
    intro x hx
    obtain ⟨s, hsB, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨s.1, Finset.mem_image_of_mem _ hsB, (hw.2 s).symm⟩
  have h2 : (B.image (inner wipe)).card ≤ gasWays sort A r0 :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have h3 : A.card ≤ gasWays sort A r0 * Fintype.card E := by
    calc A.card = B.card := by
          rw [hB, Finset.card_image_of_injective _ hs, card_start]
      _ ≤ _ := h1
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  have hpos : 0 < gasWays sort A r0 := by
    rw [gasWays, Finset.card_pos]
    exact ((Finset.Nonempty.image ((hA.product (Finset.singleton_nonempty r0)) : (start A r0).Nonempty)
      sort).image _)
  rw [mul_comm] at hk
  exact Nat.le_of_mul_le_mul_left (hk.trans h3) hpos

/-- A wipe that works for every record value (the whole record is thrown to a tape `t`, the
state `(g, r)` going to `(g, r0)`) needs at least as many tape entries as the record has values:
`RingWithWall.tape_bound`. -/
theorem wipe_all_records [Fintype G] [Fintype R] {T : Type*} [Fintype T] (r0 : R) (g : G)
    (t : G × R → T) (hinj : Injective fun s : G × R => ((s.1, r0), t s)) :
    Fintype.card R ≤ Fintype.card T := by
  have h := TopDown.Floor.RingWithWall.tape_bound (fun s : G × R => (s.1, r0)) t hinj (g, r0)
  have hsub : (Finset.univ.image fun r : R => (g, r)) ⊆
      Finset.univ.filter fun s : G × R => (s.1, r0) = (g, r0) := by
    intro x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    simp
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_univ] at this
  exact this.trans h

/-! ## 4. The full cycle -/

/-- The cycle: sort, then wipe, as one step into the tape. -/
def cycle (sort : G × R → G × R) (wipe : G × R → (G × R) × E) : G × R → (G × R) × E :=
  fun s => wipe (sort s)

theorem cycle_injective (sort : G × R → G × R) (wipe : G × R → (G × R) × E)
    (hs : Injective sort) (hw : Injective wipe) : Injective (cycle sort wipe) :=
  hw.comp hs

/-- **4. Over the full cycle, (ways) times (the tape's room) never goes down**: the ways of the
(gas, blank record) pairs after the cycle times the entries are at least the ways before. -/
theorem cycle_second_law [Fintype E] [DecidableEq E] (sort : G × R → G × R)
    (wipe : G × R → (G × R) × E) (hs : Injective sort) (hw : Injective wipe) (A : Finset G)
    (r0 : R) :
    (start A r0).card * Fintype.card E ^ 0 ≤
      ((start A r0).image (inner (cycle sort wipe))^[1]).card * Fintype.card E ^ 1 := by
  have h := second_law_counted (cycle sort wipe) (cycle_injective sort wipe hs hw) (start A r0) 0 1
  simpa using h

/-- **The sorter's gain is paid at the wipe, over the cycle**: `k ≤ |E|`, and the cycle leaves the
record blank. -/
theorem cycle_pays [Fintype E] [DecidableEq E] (sort : G × R → G × R)
    (wipe : G × R → (G × R) × E) (r0 : R) (hs : Injective sort) (hw : IsWipe wipe r0)
    (A : Finset G) (hA : A.Nonempty) (k : ℕ) (hk : k * gasWays sort A r0 ≤ A.card) :
    k ≤ Fintype.card E ∧ ∀ s, (inner (cycle sort wipe) s).2 = r0 := by
  refine ⟨wipe_writes_k sort hs wipe r0 hw A hA k hk, fun s => ?_⟩
  simp [TopDown.Horizon.WallTape.inner, cycle, hw.2]

/-! ## 5. The smallest example: two bits of gas, one bit of record, by `decide` -/

/-- The sorter swaps the gas's second bit with the record: a permutation, so one-to-one. -/
def exSort : (Bool × Bool) × Bool → (Bool × Bool) × Bool := fun s => ((s.1.1, s.2), s.1.2)

/-- The wipe: the record goes to the tape, the record is blank again. -/
def exWipe : (Bool × Bool) × Bool → ((Bool × Bool) × Bool) × Bool := fun s => ((s.1, false), s.2)

theorem example_one_to_one : Injective exSort ∧ Injective exWipe := by
  constructor <;> decide

theorem example_is_wipe : IsWipe exWipe false :=
  ⟨by decide, by decide⟩

/-- Four gases fall to two ways; the record takes two values. -/
theorem example_counts :
    (Finset.univ : Finset (Bool × Bool)).card = 4 ∧
    gasWays exSort Finset.univ false = 2 ∧ recValues exSort Finset.univ false = 2 := by
  decide

/-- The cycle on the same starts: 4 ways before, 2 after, 2 tape entries: `4 ≤ 2 · 2`. -/
theorem example_cycle :
    ((start (Finset.univ : Finset (Bool × Bool)) false).image
        (inner (cycle exSort exWipe))^[1]).card = 2 ∧
    (start (Finset.univ : Finset (Bool × Bool)) false).card = 4 ∧
    Fintype.card Bool = 2 ∧ 4 ≤ 2 * Fintype.card Bool := by
  decide

end TopDown.Horizon.MaxwellDemon
