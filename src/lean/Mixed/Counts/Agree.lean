import Physics.E8.Ground
import Physics.Counts.Chi
import Mixed.E8.Latch
import Mixed.E8.Triangle
import Physics.E8.Roof
import Physics.E8.Hub
import Mixed.Particles.Four
import Physics.Particles.Sixteen
import Physics.E8.FirstFiveStoreys
import Physics.E8.TwoNodeStorey
import Physics.Stack.Nine
import Physics.Billiard.Ten

/-!
# Where the files' duplicate definitions agree, and where they differ

**Records:** CRY-044
**Shows:**
- `storey_agree`: Space's `Storey` and Ground's are the same set (rfl).
- `pair_agree`: the diagram's form has eight definitions (Roof, Latch, Four, Space, SpaceTwo, Sixteen's `pr`, Chi's table form, Ten's literal `q8`); all are the one `v ⬝ E8 w`.
- `storey_one_agree`, `colour_agree`: storey 1 is the same two roots in Chi and Latch; colour is nodes 1 and 3 in Triangle, Roof and Four.
- Hypercharge (`hyper_diff`, `hyper_counts`): reading A (Roof's `hyperY`) and reading B (Hub's five slots) differ by minus six times the ceiling of step 4; equal on storey 4 and on 32 of the 240.
- Electric charge (`electric_diff`, `electric_counts`, `electric_sixteen`): Sixteen's `q3` (reading A) is three times Hub's charge plus three times the ceiling of step 4. Equal on storey 4 and on 32 of the 240 roots; different on 208 of the 240 and on 15 of the sixteen.
**Does not show:**
- `Wires`, `frameCount`, `rootShift`, `dayAlongStraight` are abbreviations for objects already in the files, so later files use one set of words.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Counts.Agree

open Physics.E8.Storeys Matrix

/-! ## The vocabulary: named abbreviations, nothing new -/

/-- The wires of a place: Space's frame of `n` orthogonal wires in storey `n` (`Space.IsFrame`). -/
abbrev Wires (n : ℕ) (u : Fin n → Fin 8 → ℤ) : Prop := Physics.E8.FirstFiveStoreys.IsFrame n u

/-- The frame count: the count along the straight, the coefficient on the closing node (Nine's
`frameOf`). The "one rendered frame" is the E8 at one frame count. -/
abbrev frameCount (v : Fin 9 → ℤ) : ℤ := Physics.Stack.Nine.frameOf v

/-- The shift by a root `r` of E8 (the step SpaceTwo's `NextFrame` allows): add `r`. -/
def rootShift (r v : Fin 8 → ℤ) : Fin 8 → ℤ := v + r

/-- One step along the straight: Nine's `aDay`, the frame count up by one, the E8 part kept. -/
abbrev dayAlongStraight (v : Fin 9 → ℤ) : Fin 9 → ℤ := Physics.Stack.Nine.aDay v

theorem nextFrame_iff_rootShift (v w : Fin 8 → ℤ) :
    Physics.E8.TwoNodeStorey.NextFrame v w ↔ ∃ r, IsRoot E8 r ∧ w = rootShift r v := by
  constructor
  · intro h
    exact ⟨w - v, h, by simp [rootShift]⟩
  · rintro ⟨r, hr, rfl⟩
    show IsRoot E8 (rootShift r v - v)
    simpa [rootShift] using hr

/-! ## 1. Storey n, the form, storey 1, colour -/

theorem storey_agree (n : ℕ) : Physics.E8.FirstFiveStoreys.Storey n = Physics.E8.Ground.Storey n := rfl

/-- The diagram's form: all eight definitions are `v ⬝ E8 w`. -/
theorem pair_agree :
    (∀ v w, Physics.E8.Roof.pair v w = Physics.E8.FirstFiveStoreys.pair v w) ∧
    (∀ v w, Mixed.E8.Latch.pair v w = Physics.E8.FirstFiveStoreys.pair v w) ∧
    (∀ v w, Mixed.Particles.Four.pair v w = Physics.E8.FirstFiveStoreys.pair v w) ∧
    (∀ v w, Physics.E8.TwoNodeStorey.pair v w = Physics.E8.FirstFiveStoreys.pair v w) ∧
    (∀ v w, Physics.Particles.Sixteen.pr v w = Physics.E8.FirstFiveStoreys.pair v w) ∧
    (∀ v w, Physics.Counts.Chi.pair v w = Physics.E8.FirstFiveStoreys.pair v w) ∧
    (∀ x, Physics.Billiard.Ten.q8 x = Physics.E8.FirstFiveStoreys.pair x x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun v w => Physics.Counts.Chi.pair_eq_matrix v w, fun x => Physics.Billiard.Ten.q8_eq_E8 x⟩

theorem storey_one_agree :
    Physics.Counts.Chi.chiRoot = Mixed.E8.Latch.alpha1 ∧
      Physics.E8.Ground.Storey 1 = {Physics.Counts.Chi.chiRoot, -Physics.Counts.Chi.chiRoot} ∧
      Physics.E8.Ground.Storey 1 = {Mixed.E8.Latch.alpha1, -Mixed.E8.Latch.alpha1} :=
  ⟨rfl, Physics.Counts.Chi.storey_one, Mixed.E8.Latch.storey_one⟩

/-- Colour is nodes 1 and 3 (indices 0 and 2) in Triangle's predicate and Roof's list; Four's
`pairSimple` is the pairing with a node's root, so Four's `ColourBlind` is blindness to exactly
those two nodes. -/
theorem colour_agree :
    (∀ j : Fin 8, Mixed.E8.Triangle.colourNodes j ↔ j ∈ Physics.E8.Roof.colourNodes) ∧
    (∀ i v, Mixed.Particles.Four.pairSimple i v =
        Physics.E8.Roof.pair (Physics.E8.Roof.node i) v) ∧
    (∀ v, Mixed.Particles.Four.ColourBlind v ↔
        ∀ j ∈ Physics.E8.Roof.colourNodes,
          Physics.E8.Roof.pair (Physics.E8.Roof.node j) v = 0) := by
  have h2 : ∀ i v, Mixed.Particles.Four.pairSimple i v =
      Physics.E8.Roof.pair (Physics.E8.Roof.node i) v := by
    intro i v
    simp [Mixed.Particles.Four.pairSimple, Physics.E8.Roof.pair, Physics.E8.Roof.node,
      single_dotProduct]
  refine ⟨?_, h2, ?_⟩
  · intro j
    simp [Mixed.E8.Triangle.colourNodes, Physics.E8.Roof.colourNodes]
  · intro v
    simp [Mixed.Particles.Four.ColourBlind, Physics.E8.Roof.colourNodes, h2]

/-! ## 2. Counts of the 240 roots by one coefficient -/

/-- The roots with the coefficient of node 5 (ceiling of step 4) not nought: 208; nought: 32. -/
theorem count_ceiling4 :
    {v | IsRoot E8 v ∧ Physics.E8.Ground.ceiling 4 v ≠ 0}.ncard = 208 ∧
    {v | IsRoot E8 v ∧ Physics.E8.Ground.ceiling 4 v = 0}.ncard = 32 := by
  unfold Physics.E8.Ground.ceiling
  rw [cert8.ncard_filter, cert8.ncard_filter]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- The roots with the coefficient of node 4 (the hub, ceiling of step 3) not nought: 212;
nought: 28. -/
theorem count_ceiling3 :
    {v | IsRoot E8 v ∧ Physics.E8.Ground.ceiling 3 v ≠ 0}.ncard = 212 ∧
    {v | IsRoot E8 v ∧ Physics.E8.Ground.ceiling 3 v = 0}.ncard = 28 := by
  unfold Physics.E8.Ground.ceiling
  rw [cert8.ncard_filter, cert8.ncard_filter]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## 3. Hypercharge: reading A (Roof) against reading B (Hub) -/

/-- The two differ by minus six times the ceiling of step 4, on every vector. -/
theorem hyper_diff (v : Fin 8 → ℤ) :
    (Physics.E8.Roof.pair v Physics.E8.Roof.hyperY : ℚ) +
        Physics.E8.Hub.chargeOf Physics.E8.Hub.hyper v =
      -6 * (Physics.E8.Ground.ceiling 4 v : ℚ) := by
  have h := Physics.E8.Hub.pair_hyperY v
  have h2 := Physics.E8.Hub.hyper_charge_all v
  rw [h2, h]
  push_cast
  ring

/-- Counts (Hub's `readings_differ`, cited): equal on 32 of the 240, different on 208; equal
exactly where the ceiling of step 4 is nought, so on all of storey 4. -/
theorem hyper_counts :
    {v | IsRoot E8 v ∧ Physics.E8.Roof.pair v Physics.E8.Roof.hyperY ≠
        5 * Physics.E8.Ground.ceiling 3 v}.ncard = 208 ∧
    {v | IsRoot E8 v ∧ Physics.E8.Roof.pair v Physics.E8.Roof.hyperY =
        5 * Physics.E8.Ground.ceiling 3 v}.ncard = 32 ∧
    (∀ v, Physics.E8.Roof.pair v Physics.E8.Roof.hyperY ≠
        5 * Physics.E8.Ground.ceiling 3 v ↔ Physics.E8.Ground.ceiling 4 v ≠ 0) :=
  Physics.E8.Hub.readings_differ

/-! ## 4. Electric charge: Hub (reading B) against Sixteen's `q3` (reading A) -/

/-- `q3` is three times Hub's electric charge plus three times the ceiling of step 4. -/
theorem electric_diff (v : Fin 8 → ℤ) :
    (Physics.Particles.Sixteen.q3 v : ℚ) =
      3 * Physics.E8.Hub.chargeOf Physics.E8.Hub.Qs v +
        3 * (Physics.E8.Ground.ceiling 4 v : ℚ) := by
  rw [(Physics.E8.Hub.charges_as_ceilings v).2.2]
  unfold Physics.Particles.Sixteen.q3
  push_cast
  ring

/-- Equal on storey 4 (there the ceiling of step 4 is nought). -/
theorem electric_equal_storey4 {v : Fin 8 → ℤ} (hv : v ∈ Physics.E8.Ground.Storey 4) :
    (Physics.Particles.Sixteen.q3 v : ℚ) = 3 * Physics.E8.Hub.chargeOf Physics.E8.Hub.Qs v := by
  have h4 := Physics.E8.Ground.ceiling_below 4 hv
  rw [electric_diff, h4]
  simp

theorem electric_ne_iff (v : Fin 8 → ℤ) :
    (Physics.Particles.Sixteen.q3 v : ℚ) ≠ 3 * Physics.E8.Hub.chargeOf Physics.E8.Hub.Qs v ↔
      Physics.E8.Ground.ceiling 4 v ≠ 0 := by
  have h := electric_diff v
  constructor
  · intro hne hc
    apply hne
    have : ((Physics.E8.Ground.ceiling 4 v : ℤ) : ℚ) = 0 := by exact_mod_cast hc
    rw [h, this]; ring
  · intro hc heq
    apply hc
    have : ((Physics.E8.Ground.ceiling 4 v : ℤ) : ℚ) = 0 := by linarith
    exact_mod_cast this

/-- On how many roots they differ: 208 of the 240 (equal on 32). -/
theorem electric_counts :
    {v | IsRoot E8 v ∧ (Physics.Particles.Sixteen.q3 v : ℚ) ≠
        3 * Physics.E8.Hub.chargeOf Physics.E8.Hub.Qs v}.ncard = 208 ∧
    {v | IsRoot E8 v ∧ (Physics.Particles.Sixteen.q3 v : ℚ) =
        3 * Physics.E8.Hub.chargeOf Physics.E8.Hub.Qs v}.ncard = 32 := by
  have e1 : {v | IsRoot E8 v ∧ (Physics.Particles.Sixteen.q3 v : ℚ) ≠
        3 * Physics.E8.Hub.chargeOf Physics.E8.Hub.Qs v} =
      {v | IsRoot E8 v ∧ Physics.E8.Ground.ceiling 4 v ≠ 0} := by
    ext v; simp only [Set.mem_setOf_eq, electric_ne_iff]
  have e2 : {v | IsRoot E8 v ∧ (Physics.Particles.Sixteen.q3 v : ℚ) =
        3 * Physics.E8.Hub.chargeOf Physics.E8.Hub.Qs v} =
      {v | IsRoot E8 v ∧ Physics.E8.Ground.ceiling 4 v = 0} := by
    ext v
    simp only [Set.mem_setOf_eq]
    have := electric_ne_iff v
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by by_contra hc; exact this.2 hc b⟩
    · rintro ⟨a, b⟩; exact ⟨a, by by_contra hc; exact (this.1 hc) b⟩
  rw [e1, e2]
  exact count_ceiling4

/-- On the sixteen (slab 6 going up, `Sixteen.Up`): they differ on 15 of the 16. (Finite check.) -/
theorem electric_sixteen :
    {v | v ∈ Physics.Particles.Sixteen.Up ∧ Physics.E8.Ground.ceiling 4 v ≠ 0}.ncard = 15 ∧
    Physics.Particles.Sixteen.Up.ncard = 16 := by
  refine ⟨?_, ?_⟩
  · have : {v | v ∈ Physics.Particles.Sixteen.Up ∧ Physics.E8.Ground.ceiling 4 v ≠ 0} =
        {v | IsRoot E8 v ∧ (((∀ j : Fin 8, ((5 : Fin 8) : ℕ) + 1 ≤ (j : ℕ) → v j = 0) ∧
          v 5 = 1) ∧ v 4 ≠ 0)} := by
      ext v
      simp only [Physics.Particles.Sixteen.Up, Physics.E8.Ground.SlabAt,
        Physics.E8.Ground.ceiling, Set.mem_setOf_eq]
      tauto
    rw [this, cert8.ncard_filter]
    decide +kernel
  · have := (Physics.E8.Ground.slab_up_card 5).1
    simpa [Physics.Particles.Sixteen.Up] using this

/-! ## 5. Weak charge: Latch's `weakIsospin` against Hub's `T3` -/

/-- Latch's weak charge less Hub's `T3` is half the hub's ceiling (the ceiling of step 3). -/
theorem weak_diff (v : Fin 8 → ℤ) :
    (Mixed.E8.Latch.weakIsospin v : ℚ) - Physics.E8.Hub.chargeOf Physics.E8.Hub.T3s v =
      (1 / 2) * (Physics.E8.Ground.ceiling 3 v : ℚ) := by
  rw [(Physics.E8.Hub.charges_as_ceilings v).1]
  unfold Mixed.E8.Latch.weakIsospin
  ring

theorem weak_ne_iff (v : Fin 8 → ℤ) :
    (Mixed.E8.Latch.weakIsospin v : ℚ) ≠ Physics.E8.Hub.chargeOf Physics.E8.Hub.T3s v ↔
      Physics.E8.Ground.ceiling 3 v ≠ 0 := by
  have h := weak_diff v
  constructor
  · intro hne hc
    apply hne
    have : ((Physics.E8.Ground.ceiling 3 v : ℤ) : ℚ) = 0 := by exact_mod_cast hc
    rw [this] at h; linarith
  · intro hc heq
    apply hc
    have : ((Physics.E8.Ground.ceiling 3 v : ℤ) : ℚ) = 0 := by linarith
    exact_mod_cast this

/-- They differ on 212 of the 240 roots and agree on 28 (the roots not using node 4: storeys 2 and
3 and the rest of the A1 x A2 x A4 that is E8 with the hub removed). -/
theorem weak_counts :
    {v | IsRoot E8 v ∧ (Mixed.E8.Latch.weakIsospin v : ℚ) ≠
        Physics.E8.Hub.chargeOf Physics.E8.Hub.T3s v}.ncard = 212 ∧
    {v | IsRoot E8 v ∧ (Mixed.E8.Latch.weakIsospin v : ℚ) =
        Physics.E8.Hub.chargeOf Physics.E8.Hub.T3s v}.ncard = 28 := by
  have e1 : {v | IsRoot E8 v ∧ (Mixed.E8.Latch.weakIsospin v : ℚ) ≠
        Physics.E8.Hub.chargeOf Physics.E8.Hub.T3s v} =
      {v | IsRoot E8 v ∧ Physics.E8.Ground.ceiling 3 v ≠ 0} := by
    ext v; simp only [Set.mem_setOf_eq, weak_ne_iff]
  have e2 : {v | IsRoot E8 v ∧ (Mixed.E8.Latch.weakIsospin v : ℚ) =
        Physics.E8.Hub.chargeOf Physics.E8.Hub.T3s v} =
      {v | IsRoot E8 v ∧ Physics.E8.Ground.ceiling 3 v = 0} := by
    ext v
    simp only [Set.mem_setOf_eq]
    have := weak_ne_iff v
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by by_contra hc; exact this.2 hc b⟩
    · rintro ⟨a, b⟩; exact ⟨a, by by_contra hc; exact (this.1 hc) b⟩
  rw [e1, e2]
  exact count_ceiling3

/-! ## 6. The five slots -/

/-- The weights are equal; the slot maps differ exactly as stated. -/
theorem slots_agree :
    (Physics.E8.Hub.Q3 = Physics.Particles.Sixteen.Q3 ∧ Physics.E8.Hub.Y6 = Physics.Particles.Sixteen.Y6 ∧
      Physics.E8.Hub.T2 = Physics.Particles.Sixteen.T2 ∧ Physics.E8.Hub.w5 = Physics.Particles.Sixteen.w5) ∧
    (∀ v, Mixed.Particles.Four.wires v = Physics.E8.Hub.slot v +
        Physics.E8.Ground.ceiling 4 v • ![0, 0, 0, 1, 1]) ∧
    (∀ v, Physics.Particles.Sixteen.sg v = (2 : ℤ) • Mixed.Particles.Four.wires v - v 5 • (fun _ => 1)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro v
    funext a
    fin_cases a <;> simp [Mixed.Particles.Four.wires, Physics.E8.Hub.slot,
      Physics.E8.Ground.ceiling] <;> ring
  · intro v
    funext a
    fin_cases a <;> simp [Mixed.Particles.Four.wires, Physics.Particles.Sixteen.sg] <;> ring

/-! ## 7. E9 and E10 -/

/-- The first nine coordinates of a ten-vector. -/
def restrict9 (v : Fin 10 → ℤ) : Fin 9 → ℤ := fun i => v (Fin.castLE (by norm_num) i)

theorem C_agree :
    Physics.Billiard.Ten.C10 = Physics.Stack.Nine.C10 ∧ Physics.Billiard.Ten.C9 = Physics.Stack.Nine.C9 := by
  constructor <;> decide +kernel

theorem delta_agree :
    Physics.Billiard.Ten.delta9 = Physics.Stack.Nine.delta ∧
      restrict9 Physics.Billiard.Ten.deltaV = Physics.Stack.Nine.delta ∧
      Physics.Billiard.Ten.deltaV 9 = 0 := by
  refine ⟨by decide, ?_, by decide⟩
  funext i
  fin_cases i <;> rfl

/-- The E8 part of a ten-vector is Nine's E8 part of its first nine coordinates. -/
theorem xpart_agree (v : Fin 10 → ℤ) :
    Physics.Billiard.Ten.xpart v = Physics.Stack.Nine.wOf (restrict9 v) := by
  funext k
  fin_cases k <;> simp [Physics.Billiard.Ten.xpart, Physics.Stack.Nine.wOf, restrict9] <;> ring

/-- **Ten's frame is Nine's frame count less the level.** So they are equal at level nought and
differ by exactly the level otherwise. -/
theorem frame_ten_vs_nine (v : Fin 10 → ℤ) :
    Physics.Billiard.Ten.frame v = frameCount (restrict9 v) - Physics.Billiard.Ten.level v := by
  rfl

theorem frame_agree_level_zero {v : Fin 10 → ℤ} (h : Physics.Billiard.Ten.level v = 0) :
    Physics.Billiard.Ten.frame v = frameCount (restrict9 v) := by
  rw [frame_ten_vs_nine, h]; ring

/-- At level nought the two lengths are equal too. -/
theorem nrm_agree_level_zero {v : Fin 10 → ℤ} (h : Physics.Billiard.Ten.level v = 0) :
    Physics.Billiard.Ten.nrm v = Physics.Stack.Nine.form9 (restrict9 v) := by
  rw [Physics.Billiard.Ten.level_zero_nrm h, Physics.Stack.Nine.form9_eq,
    Physics.Billiard.Ten.q8_eq_E8, xpart_agree]
  rfl

/-! ## 8. The closing node -/

/-- Roof's `closing = -θ` is the E8 part of Nine's closing-node root; SpaceTwo's affine mirror is
the E8 part of Nine's mirror in the closing node plus `θ`, at any frame count; and Nine's mirror
moves the frame count by the eighth coefficient `α 7`, the pairing with `θ`. -/
theorem closing_agree (α : Fin 8 → ℤ) (n : ℤ) :
    Physics.E8.Roof.closing = Physics.Stack.Nine.wOf (Pi.single 8 1) ∧
    Physics.E8.TwoNodeStorey.closingMirror α =
      Physics.Stack.Nine.wOf (Physics.Stack.Nine.mirror9 8 (Physics.Stack.Nine.ofPair α n)) + θ ∧
    frameCount (Physics.Stack.Nine.mirror9 8 (Physics.Stack.Nine.ofPair α n)) = n + α 7 := by
  have h := Physics.Stack.Nine.closing_mirror_root α n
  refine ⟨?_, ?_, ?_⟩
  · rw [Physics.Stack.Nine.wOf_single_eight]; rfl
  · rw [h, Physics.Stack.Nine.wOf_ofPair, Physics.E8.TwoNodeStorey.closingMirror_eq]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [h]; exact Physics.Stack.Nine.frameOf_ofPair _ _

/-! ## 9. The two candidate days -/

/-- **A shift by a root `r`, seen in E9, keeps the E8 part and changes the frame count by the
pairing of the E8 part with `r`.** For every nine-vector and every `r`; for a root `α` at frame
count `n` the pairing is that of `α` with `r`. (Nine's `shiftBy`; `Nine.shift_in_group` says the
shift is a word in the mirrors for every root `r`.) -/
theorem frameCount_shift (r : Fin 8 → ℤ) (v : Fin 9 → ℤ) :
    Physics.Stack.Nine.wOf (Physics.Stack.Nine.shiftBy r v) = Physics.Stack.Nine.wOf v ∧
    frameCount (Physics.Stack.Nine.shiftBy r v) =
      frameCount v + Physics.E8.Roof.pair (Physics.Stack.Nine.wOf v) r := by
  unfold Physics.Stack.Nine.shiftBy
  rw [Physics.Stack.Nine.wOf_add, Physics.Stack.Nine.wOf_smul, Physics.Stack.Nine.wOf_delta,
    smul_zero, add_zero]
  refine ⟨rfl, ?_⟩
  show Physics.Stack.Nine.frameOf (v + _ • Physics.Stack.Nine.delta) = _
  rw [Physics.Stack.Nine.frameOf_add, Physics.Stack.Nine.frameOf_smul,
    Physics.Stack.Nine.frameOf_delta]
  ring

/-- For a root `α` at frame count `n`: the frame count of the shifted root. -/
theorem frameCount_shift_root (r α : Fin 8 → ℤ) (n : ℤ) :
    frameCount (Physics.Stack.Nine.shiftBy r (Physics.Stack.Nine.ofPair α n)) =
      n + Physics.E8.Roof.pair α r := by
  rw [Physics.Stack.Nine.shiftBy_ofPair]
  exact Physics.Stack.Nine.frameOf_ofPair _ _

/-- **The two days meet only where the pairing is one.** Nine's day (frame count up by one) is the
shift by `r` on a root `α` exactly when the pairing of `α` with `r` is one. -/
theorem day_is_shift_iff (r α : Fin 8 → ℤ) (n : ℤ) :
    dayAlongStraight (Physics.Stack.Nine.ofPair α n) =
        Physics.Stack.Nine.shiftBy r (Physics.Stack.Nine.ofPair α n) ↔
      Physics.E8.Roof.pair α r = 1 := by
  have hd : dayAlongStraight (Physics.Stack.Nine.ofPair α n) =
      Physics.Stack.Nine.ofPair α (n + 1) := by
    apply Physics.Stack.Nine.ext9
    · rw [(Physics.Stack.Nine.aDay_frame _).1, Physics.Stack.Nine.wOf_ofPair,
        Physics.Stack.Nine.wOf_ofPair]
    · rw [(Physics.Stack.Nine.aDay_frame _).2, Physics.Stack.Nine.frameOf_ofPair,
        Physics.Stack.Nine.frameOf_ofPair]
  rw [hd, Physics.Stack.Nine.shiftBy_ofPair]
  constructor
  · intro h
    have := (Physics.Stack.Nine.ofPair_inj h).2
    omega
  · intro h
    rw [h]

end Mixed.Counts.Agree
