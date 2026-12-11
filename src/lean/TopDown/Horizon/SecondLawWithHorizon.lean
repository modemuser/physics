import TopDown.Horizon.WallTape
import TopDown.Horizon.BekensteinBound

/-!
# A second law with a horizon, at the level of nodes (WAL-200) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-204, WAL-205, WAL-208
**Shows:**
- All of 1 to 4 is textbook counting (Landauer's bookkeeping; BOT-269 iterated in time). The tape is written every tick, so its room grows with ticks, not with what is lost.
- nodes side by side (`layer`). A layer of nodes, node `i` taking `X i` to a kept part `Y i` and a thrown part `Z i`, the kept parts wired to the next inputs by `wire`. `layer_injective`: if every node's kept-plus-thrown output fixes its input, and the wiring is one-to-one, the layer with its thrown parts is one-to-one.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.SecondLawWithHorizon

open TopDown.Horizon.WallTape Function

/-! ## 1. Gates side by side -/

section Gates

variable {ι : Type*} {X Y Z : ι → Type*}

/-- A layer of gates side by side: gate `i` takes its input to (kept, thrown); the kept parts are
wired to the next inputs. A WallTape step, the entry being all the thrown parts. -/
def layer (g : ∀ i, X i → Y i × Z i) (wire : (∀ i, Y i) → (∀ i, X i)) (s : ∀ i, X i) :
    (∀ i, X i) × (∀ i, Z i) :=
  (wire (fun i => (g i (s i)).1), fun i => (g i (s i)).2)

/-- **The layer loses nothing** if every gate's kept-plus-thrown output fixes its input and the
wiring is one-to-one. -/
theorem layer_injective (g : ∀ i, X i → Y i × Z i) (wire : (∀ i, Y i) → (∀ i, X i))
    (hg : ∀ i, Injective (g i)) (hw : Injective wire) : Injective (layer g wire) := by
  intro s t h
  simp only [layer, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := hw h1
  funext i
  exact hg i (Prod.ext (congrFun h1' i) (congrFun h2 i))

/-- **Conversely**, if the layer loses nothing, no gate does (every input set not empty). -/
theorem gate_injective_of_layer [DecidableEq ι] [∀ i, Nonempty (X i)]
    (g : ∀ i, X i → Y i × Z i) (wire : (∀ i, Y i) → (∀ i, X i))
    (h : Injective (layer g wire)) (i : ι) : Injective (g i) := by
  intro a b hab
  let base : ∀ j, X j := fun j => Classical.arbitrary (X j)
  have key : ∀ j, g j (Function.update base i a j) = g j (Function.update base i b j) := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simpa only [Function.update_self] using hab
    · simp only [Function.update_of_ne hj]
  have := @h (Function.update base i a) (Function.update base i b)
    (Prod.ext (congrArg wire (funext fun j => congrArg Prod.fst (key j)))
      (funext fun j => congrArg Prod.snd (key j)))
  simpa only [Function.update_self] using congrFun this i

end Gates

/-- Two steps in one tick, their entries paired. -/
def andThen {S E F : Type*} (f : S → S × E) (g : S → S × F) (s : S) : S × (E × F) :=
  ((g (f s).1).1, ((f s).2, (g (f s).1).2))

theorem andThen_injective {S E F : Type*} (f : S → S × E) (g : S → S × F)
    (hf : Injective f) (hg : Injective g) : Injective (andThen f g) := by
  intro s t h
  simp only [andThen, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact hf (Prod.ext (hg (Prod.ext h1 h3)) h2)

/-! ## 2. The net alone forgets -/

variable {S E : Type*}

/-- **The ways outside never go up**, for any step. -/
theorem outside_never_up [DecidableEq S] (step : S → S × E) (A : Finset S) (n : ℕ) :
    (A.image (inner step)^[n + 1]).card ≤ (A.image (inner step)^[n]).card := by
  rw [Function.iterate_succ', ← Finset.image_image]
  exact Finset.card_image_le

/-! ## 3. Ways outside times the tape's room never go down -/

/-- One tick: the ways before are at most the ways after times the entries. -/
theorem one_tick_count [DecidableEq S] [DecidableEq E] [Fintype E] (step : S → S × E)
    (hinj : Injective step) (B : Finset S) :
    B.card ≤ (B.image (inner step)).card * Fintype.card E := by
  calc B.card = (B.image step).card := (Finset.card_image_of_injective B hinj).symm
    _ ≤ ((B.image (inner step)) ×ˢ (Finset.univ : Finset E)).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem (inner step) hs, Finset.mem_univ _⟩
    _ = _ := by rw [Finset.card_product, Finset.card_univ]

/-- **The ways lost outside fit in the tape's room**: `|A| ≤ (ways after m ticks) · |E|^m`. -/
theorem ways_lost_le_room [DecidableEq S] [DecidableEq E] [Fintype E] (step : S → S × E)
    (hinj : Injective step) (A : Finset S) (m : ℕ) :
    A.card ≤ (A.image (inner step)^[m]).card * Fintype.card E ^ m := by
  induction m with
  | zero => rw [Function.iterate_zero, Finset.image_id, pow_zero, mul_one]
  | succ m ih =>
    have h1 := one_tick_count step hinj (A.image (inner step)^[m])
    rw [Finset.image_image, ← Function.iterate_succ'] at h1
    calc A.card ≤ (A.image (inner step)^[m]).card * Fintype.card E ^ m := ih
      _ ≤ ((A.image (inner step)^[m + 1]).card * Fintype.card E) * Fintype.card E ^ m :=
          Nat.mul_le_mul_right _ h1
      _ = _ := by ring

/-- **A second law with the tape**: (ways outside) times (the tape's room) never goes down. -/
theorem second_law_counted [DecidableEq S] [DecidableEq E] [Fintype E] (step : S → S × E)
    (hinj : Injective step) (A : Finset S) (n m : ℕ) :
    (A.image (inner step)^[n]).card * Fintype.card E ^ n ≤
      (A.image (inner step)^[n + m]).card * Fintype.card E ^ (n + m) := by
  have h := ways_lost_le_room step hinj (A.image (inner step)^[n]) m
  rw [Finset.image_image, ← Function.iterate_add, Nat.add_comm m n] at h
  calc (A.image (inner step)^[n]).card * Fintype.card E ^ n
      ≤ ((A.image (inner step)^[n + m]).card * Fintype.card E ^ m) * Fintype.card E ^ n :=
        Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-! ## 4. Not the tapes that occur; and the amounts keep their directions -/

/-- The example: four states, two entries; `0 ↦ (2, 0)`, `1 ↦ (3, 1)`, `2 ↦ (0, 0)`, `3 ↦ (0, 1)`. -/
def ex : Fin 4 → Fin 4 × Fin 2 := ![(2, 0), (3, 1), (0, 0), (0, 1)]

/-- **With the tapes that occur, the product can fall**: from the starts `{0, 1}` of the one-to-one
step `ex`, (ways outside) · (different tapes written) is 4 after one tick and 2 after two. -/
theorem written_ways_can_fall :
    Injective ex ∧
      (({0, 1} : Finset (Fin 4)).image (inner ex)^[1]).card *
        (({0, 1} : Finset (Fin 4)).image (fun s => written ex s 1)).card = 4 ∧
      (({0, 1} : Finset (Fin 4)).image (inner ex)^[2]).card *
        (({0, 1} : Finset (Fin 4)).image (fun s => written ex s 2)).card = 2 := by
  decide

/-- **A one-to-one linear tick keeps the number of free directions** of any set of fillings. -/
theorem free_directions_kept {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (hf : Injective f) (U : Submodule K V) :
    Module.finrank K (U.map f) = Module.finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

/-! ## 5. Bekenstein's hypothesis from the tape, given the bridge -/

open Real in
/-- **Bekenstein from the tape.** GIVEN a step one-to-one with its entry, the box's starts `A`
(not empty), `m` ticks while it falls in, and the bridge `m · ln |E| = 4π(M + EN)² − 4πM²` (the
tape's room added is the gain of the area over four; put in), the box's ways lost outside are at
most `2πEℓ + 4π(EN)²`. -/
theorem bekenstein_from_tape [DecidableEq S] [DecidableEq E] [Fintype E] (step : S → S × E)
    (hinj : Injective step) (A : Finset S) (hA : A.Nonempty) (m : ℕ) (M r En : ℝ)
    (hM : 0 < M) (hr : M / 2 ≤ r) (hE : 0 ≤ En)
    (bridge : (m : ℝ) * Real.log (Fintype.card E) =
      4 * π * (M + En * ((2 * r - M) / (2 * r + M))) ^ 2 - 4 * π * M ^ 2) :
    Real.log A.card - Real.log (A.image (inner step)^[m]).card ≤
      2 * π * En * BekensteinBound.ell M r + 4 * π * (En * ((2 * r - M) / (2 * r + M))) ^ 2 := by
  apply BekensteinBound.bekenstein_exact M r En _ hM hr hE
  obtain ⟨a, ha⟩ := hA
  have hEpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨(step a).2⟩
  have hIpos : 0 < (A.image (inner step)^[m]).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ ha⟩
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hc := ways_lost_le_room step hinj A m
  have hcR : (A.card : ℝ) ≤ ((A.image (inner step)^[m]).card : ℝ) * (Fintype.card E : ℝ) ^ m := by
    exact_mod_cast hc
  have hlog := Real.log_le_log (by exact_mod_cast hApos) hcR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  linarith

end TopDown.Horizon.SecondLawWithHorizon
