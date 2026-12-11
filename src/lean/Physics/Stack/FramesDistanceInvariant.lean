import Physics.Tick.HopAndDay
import Physics.Counts.Chi

/-!
# Every frame holds the same 240 with the same inner products

**Records:** CRY-881
**Shows:**
- Shown (exact integer algebra over `ℤ` plus transport of `Chi.pair_check` / `Chi.pair_counts`; no `sorry`, no axiom, no `native_decide`).**
- §1 **Frame-shift invariance of `pair9` and `q9`**:
- `pair9_eq_pair`, `pair9_ofPair_eq`, `pair9_shift_frames`: `pair9 (ofPair α m) (ofPair β n) = pair α β` for all `α, β : Fin 8 → ℤ` and `m, n : ℤ`.
- `pair9_add_delta_left`, `pair9_add_delta_right`, `q9_add_delta`: `delta` is in the radical of both `pair9` and `q9`.
- `q9_ofPair_sub`, `q9_ofPair_sub_shift`, `q9_ofPair_sub_eq_zero_iff`: `q9 (ofPair α m - ofPair β n) = pair (α - β) (α - β)`, independent of `m, n : ℤ`, and vanishes iff `α = β`.
**Does not show:**
- E8 in Bourbaki node order (`E8Storeys.E8`) and its affine extension `C9 = CartanMatrix.E 9`.
- `frame n := {v | IsRoot9 v ∧ frameOf v = n}` (`Nine.frame`): the 240 roots of E9 at frame count `n`, obtained from `roots E8` via `ofPair α n = α + n • delta`.
- The rest of `CRY-263` (mirror-step distances `29`/`31`, 3-step meeting diameter, endless straight rows, tilted rows of length 3, subgroup closures, and 30-tick turn drift rates).
- Any dynamical or physical reading of frames or distances between frames.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.FramesDistanceInvariant

open Matrix
open Physics.E8.Storeys
open Physics.E8.Ground
open Physics.E8.Roof (pair)
open Physics.Stack.Nine
open Physics.Tick.HopAndDay

/-- The `240` certified roots of E8 as a list (`E8Storeys.rootList P8`). -/
abbrev rl : List (Fin 8 → ℤ) := rootList (k := 8) P8

/-- The bilinear form of E9 (`C9 = CartanMatrix.E 9`) on nine-vectors. -/
def pair9 (u v : Fin 9 → ℤ) : ℤ := u ⬝ᵥ (C9 *ᵥ v)

/-- The quadratic form of E9 on nine-vectors (`Nine.form9`). -/
abbrev q9 (v : Fin 9 → ℤ) : ℤ := form9 v

/-- The list of `240` inner products `pair9 (ofPair α m) (ofPair β n)` as `β` runs over `rl`. -/
def pairFormList (α : Fin 8 → ℤ) (m n : ℤ) : List ℤ :=
  rl.map fun β => pair9 (ofPair α m) (ofPair β n)

/-- The list of `240` squared-difference values `q9 (ofPair α m - ofPair β n)` as `β` runs over
`rl`. -/
def diffFormList (α : Fin 8 → ℤ) (m n : ℤ) : List ℤ :=
  rl.map fun β => q9 (ofPair α m - ofPair β n)

theorem mem_rl {v : Fin 8 → ℤ} : IsRoot E8 v ↔ v ∈ rl := cert8.mem_rootList

theorem rl_nodup : rl.Nodup := cert8.nodup_rootList

theorem rl_length : rl.length = 240 := by
  have h1 : (roots E8).ncard = 2 * P8.length := cert8.ncard_roots
  have h2 : (roots E8).ncard = 240 := E8_roots_card
  simp only [rl, rootList, List.length_append, List.length_map]
  omega

/-- `Physics.Storeys.Chi.pair` agrees with `Physics.Storeys.Roof.pair` everywhere. -/
theorem chi_pair_eq (v w : Fin 8 → ℤ) : Physics.Counts.Chi.pair v w = pair v w :=
  Physics.Counts.Chi.pair_eq_matrix v w

/-! ## §1 Frame-shift invariance of `pair9` and `q9` -/

theorem pair9_eq_pair (u v : Fin 9 → ℤ) : pair9 u v = pair (wOf u) (wOf v) :=
  form_polar u v

theorem pair9_ofPair_eq (α β : Fin 8 → ℤ) (m n : ℤ) :
    pair9 (ofPair α m) (ofPair β n) = pair α β :=
  pair9_ofPair α β m n

theorem pair9_shift_frames (α β : Fin 8 → ℤ) (m₁ n₁ m₂ n₂ : ℤ) :
    pair9 (ofPair α m₁) (ofPair β n₁) = pair9 (ofPair α m₂) (ofPair β n₂) := by
  rw [pair9_ofPair_eq, pair9_ofPair_eq]

theorem pair9_add_delta_left (u v : Fin 9 → ℤ) (k : ℤ) :
    pair9 (u + k • delta) v = pair9 u v := by
  rw [pair9_eq_pair, pair9_eq_pair, wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]

theorem pair9_add_delta_right (u v : Fin 9 → ℤ) (k : ℤ) :
    pair9 u (v + k • delta) = pair9 u v := by
  rw [pair9_eq_pair, pair9_eq_pair, wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]

theorem q9_eq_pair (v : Fin 9 → ℤ) : q9 v = pair (wOf v) (wOf v) :=
  form9_eq v

theorem q9_eq_pair9 (v : Fin 9 → ℤ) : q9 v = pair9 v v := rfl

theorem q9_add_delta (v : Fin 9 → ℤ) (k : ℤ) : q9 (v + k • delta) = q9 v := by
  rw [q9_eq_pair, q9_eq_pair, wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]

/-- The quadratic form on the difference `ofPair α m - ofPair β n` equals `pair (α - β) (α - β)`
and does not see the frame indices `m, n : ℤ`. -/
theorem q9_ofPair_sub (α β : Fin 8 → ℤ) (m n : ℤ) :
    q9 (ofPair α m - ofPair β n) = pair (α - β) (α - β) := by
  rw [q9_eq_pair, wOf_sub, wOf_ofPair, wOf_ofPair]

theorem q9_ofPair_sub_shift (α β : Fin 8 → ℤ) (m₁ n₁ m₂ n₂ : ℤ) :
    q9 (ofPair α m₁ - ofPair β n₁) = q9 (ofPair α m₂ - ofPair β n₂) := by
  rw [q9_ofPair_sub, q9_ofPair_sub]

/-- Two stack vectors have difference norm zero exactly when they share the same E8 part. -/
theorem q9_ofPair_sub_eq_zero_iff (α β : Fin 8 → ℤ) (m n : ℤ) :
    q9 (ofPair α m - ofPair β n) = 0 ↔ α = β := by
  rw [q9_ofPair_sub, pair_eq_zero_iff, sub_eq_zero]

theorem pair_sub_self (α β : Fin 8 → ℤ) :
    pair (α - β) (α - β) = pair α α - 2 * pair α β + pair β β := by
  rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_comm β α]
  ring

/-- For E8 roots `α, β`, `q9 (ofPair α m - ofPair β n) = 4 - 2 * pair α β` at every pair of
frames `m, n : ℤ`. -/
theorem q9_ofPair_sub_root {α β : Fin 8 → ℤ} (hα : IsRoot E8 α) (hβ : IsRoot E8 β) (m n : ℤ) :
    q9 (ofPair α m - ofPair β n) = 4 - 2 * pair α β := by
  rw [q9_ofPair_sub, pair_sub_self, root_norm_two α hα, root_norm_two β hβ]
  ring

/-! ## §2 Every frame holds the same 240 roots with the same inner products -/

/-- For any frame `n : ℤ`, `wOf` maps `frame n` bijectively onto `roots E8`. -/
theorem frame_bijOn_roots (n : ℤ) : Set.BijOn wOf (frame n) (roots E8) := by
  refine ⟨fun v hv => (root9_iff v).1 hv.1, ?_, ?_⟩
  · intro u hu v hv hw
    exact ext9 hw (hu.2.trans hv.2.symm)
  · intro α hα
    refine ⟨ofPair α n, ⟨(root9_iff _).2 (by rw [wOf_ofPair]; exact hα), frameOf_ofPair α n⟩,
      wOf_ofPair α n⟩

/-- Conversely, `fun α => ofPair α n` maps `roots E8` bijectively onto `frame n`. -/
theorem ofPair_bijOn_frame (n : ℤ) : Set.BijOn (fun α => ofPair α n) (roots E8) (frame n) := by
  refine ⟨fun α hα => ⟨(root9_iff _).2 (by rw [wOf_ofPair]; exact hα), frameOf_ofPair α n⟩, ?_, ?_⟩
  · intro α _ β _ h
    exact (ofPair_inj h).1
  · intro v hv
    refine ⟨wOf v, (root9_iff v).1 hv.1, ?_⟩
    calc ofPair (wOf v) n = ofPair (wOf v) (frameOf v) := by rw [hv.2]
      _ = v := ofPair_wOf v

/-- Every frame has `240` roots, and `ofPair · m` / `ofPair · n` preserves `pair9` and `q9`
for arbitrary frames `m, n : ℤ`. -/
theorem every_frame_240_same_inner_products (m n : ℤ) :
    (frame m).ncard = 240 ∧ (frame n).ncard = 240 ∧
    (∀ α β : Fin 8 → ℤ, pair9 (ofPair α m) (ofPair β n) = pair α β) ∧
    (∀ α β : Fin 8 → ℤ, q9 (ofPair α m - ofPair β n) = pair (α - β) (α - β)) :=
  ⟨frame_card m, frame_card n, fun α β => pair9_ofPair_eq α β m n,
    fun α β => q9_ofPair_sub α β m n⟩

/-! ## §3 Counts over `rl = rootList (k := 8) P8` -/

private theorem count_map_iff {α : Type} (l : List α) (f g : α → ℤ) (a b : ℤ)
    (h : ∀ x ∈ l, f x = a ↔ g x = b) :
    (l.map f).count a = (l.map g).count b := by
  rw [← Physics.Counts.Chi.filter_len, ← Physics.Counts.Chi.filter_len]
  congr 1
  refine List.filter_congr fun x hx => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact h x hx

/-- For every `α ∈ rl` and arbitrary `m, n : ℤ`, the `240` inner products
`pair9 (ofPair α m) (ofPair β n)` over `β ∈ rl` lie in `{-2, -1, 0, 1, 2}` with counts
`(2 : 1, 1 : 56, 0 : 126, -1 : 56, -2 : 1)`. -/
theorem pairFormList_counts {α : Fin 8 → ℤ} (hα : α ∈ rl) (m n : ℤ) :
    (∀ x ∈ pairFormList α m n, -2 ≤ x ∧ x ≤ 2) ∧
    (pairFormList α m n).count 2 = 1 ∧
    (pairFormList α m n).count 1 = 56 ∧
    (pairFormList α m n).count 0 = 126 ∧
    (pairFormList α m n).count (-1) = 56 ∧
    (pairFormList α m n).count (-2) = 1 := by
  obtain ⟨hr, h2, h1, h0, hm1, hm2⟩ := Physics.Counts.Chi.pair_check α hα
  have hiff : ∀ c : ℤ, ∀ β ∈ rl, pair9 (ofPair α m) (ofPair β n) = c ↔
      Physics.Counts.Chi.pair α β = c := by
    intro c β _
    rw [pair9_ofPair_eq, chi_pair_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [pairFormList, List.mem_map] at hx
    obtain ⟨β, hβ, rfl⟩ := hx
    rw [pair9_ofPair_eq, ← chi_pair_eq]
    exact hr _ (List.mem_map.2 ⟨β, hβ, rfl⟩)
  · exact (count_map_iff rl _ _ 2 2 (hiff 2)).trans h2
  · exact (count_map_iff rl _ _ 1 1 (hiff 1)).trans h1
  · exact (count_map_iff rl _ _ 0 0 (hiff 0)).trans h0
  · exact (count_map_iff rl _ _ (-1) (-1) (hiff (-1))).trans hm1
  · exact (count_map_iff rl _ _ (-2) (-2) (hiff (-2))).trans hm2

/-- For every `α ∈ rl` and arbitrary `m, n : ℤ`, the `240` quadratic-form values
`q9 (ofPair α m - ofPair β n)` over `β ∈ rl` lie in `{0, 2, 4, 6, 8}` with counts
`(0 : 1, 2 : 56, 4 : 126, 6 : 56, 8 : 1)`. -/
theorem diffFormList_counts {α : Fin 8 → ℤ} (hα : α ∈ rl) (m n : ℤ) :
    (∀ x ∈ diffFormList α m n, x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8) ∧
    (diffFormList α m n).count 0 = 1 ∧
    (diffFormList α m n).count 2 = 56 ∧
    (diffFormList α m n).count 4 = 126 ∧
    (diffFormList α m n).count 6 = 56 ∧
    (diffFormList α m n).count 8 = 1 := by
  have hαr : IsRoot E8 α := mem_rl.2 hα
  obtain ⟨hr, h2, h1, h0, hm1, hm2⟩ := Physics.Counts.Chi.pair_check α hα
  have hrel : ∀ β ∈ rl, q9 (ofPair α m - ofPair β n) = 4 - 2 * Physics.Counts.Chi.pair α β := by
    intro β hβ
    rw [q9_ofPair_sub_root hαr (mem_rl.2 hβ) m n, chi_pair_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [diffFormList, List.mem_map] at hx
    obtain ⟨β, hβ, rfl⟩ := hx
    have hbd := hr _ (List.mem_map.2 ⟨β, hβ, rfl⟩)
    rw [hrel β hβ]
    omega
  · exact (count_map_iff rl _ _ 0 2 fun β hβ => by rw [hrel β hβ]; omega).trans h2
  · exact (count_map_iff rl _ _ 2 1 fun β hβ => by rw [hrel β hβ]; omega).trans h1
  · exact (count_map_iff rl _ _ 4 0 fun β hβ => by rw [hrel β hβ]; omega).trans h0
  · exact (count_map_iff rl _ _ 6 (-1) fun β hβ => by rw [hrel β hβ]; omega).trans hm1
  · exact (count_map_iff rl _ _ 8 (-2) fun β hβ => by rw [hrel β hβ]; omega).trans hm2

/-! ## §4 Set counts on `frame n` and `HL-13.3` summary -/

private theorem frame_filter_ncard_eq (n : ℤ) (P : (Fin 9 → ℤ) → Prop) (Q : (Fin 8 → ℤ) → Prop)
    (hPQ : ∀ β, IsRoot E8 β → (P (ofPair β n) ↔ Q β)) :
    {v | v ∈ frame n ∧ P v}.ncard = {β | IsRoot E8 β ∧ Q β}.ncard := by
  have hset : {v | v ∈ frame n ∧ P v} = (fun β => ofPair β n) '' {β | IsRoot E8 β ∧ Q β} := by
    ext v
    rw [frame_eq_image]
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, hP⟩
      exact ⟨β, ⟨hβ, (hPQ β hβ).1 hP⟩, rfl⟩
    · rintro ⟨β, ⟨hβ, hQ⟩, rfl⟩
      exact ⟨⟨β, hβ, rfl⟩, (hPQ β hβ).2 hQ⟩
  rw [hset, Set.ncard_image_of_injective _ (fun a b h => (ofPair_inj h).1)]

/-- For any `u ∈ frame m` and any target frame `n : ℤ`, `pair9 u v` over `v ∈ frame n` has
counts `(2 : 1, 1 : 56, 0 : 126, -1 : 56, -2 : 1)`. -/
theorem frame_pair9_counts {m n : ℤ} {u : Fin 9 → ℤ} (hu : u ∈ frame m) :
    (∀ v ∈ frame n, -2 ≤ pair9 u v ∧ pair9 u v ≤ 2) ∧
    {v | v ∈ frame n ∧ pair9 u v = 2}.ncard = 1 ∧
    {v | v ∈ frame n ∧ pair9 u v = 1}.ncard = 56 ∧
    {v | v ∈ frame n ∧ pair9 u v = 0}.ncard = 126 ∧
    {v | v ∈ frame n ∧ pair9 u v = -1}.ncard = 56 ∧
    {v | v ∈ frame n ∧ pair9 u v = -2}.ncard = 1 := by
  have hwu : IsRoot E8 (wOf u) := (root9_iff u).1 hu.1
  obtain ⟨hr, h2, h1, h0, hm1, hm2⟩ := Physics.Counts.Chi.pair_counts hwu
  have hu_eq : u = ofPair (wOf u) m := by
    calc u = ofPair (wOf u) (frameOf u) := (ofPair_wOf u).symm
      _ = ofPair (wOf u) m := by rw [hu.2]
  have hiff : ∀ c : ℤ, ∀ β, IsRoot E8 β →
      (pair9 u (ofPair β n) = c ↔ Physics.Counts.Chi.pair (wOf u) β = c) := by
    intro c β _
    conv_lhs => rw [hu_eq]
    rw [pair9_ofPair_eq, chi_pair_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [frame_eq_image] at hv
    obtain ⟨β, hβ, rfl⟩ := hv
    rw [hu_eq, pair9_ofPair_eq, ← chi_pair_eq]
    exact hr β hβ
  · rw [frame_filter_ncard_eq n _ _ (hiff 2)]; exact h2
  · rw [frame_filter_ncard_eq n _ _ (hiff 1)]; exact h1
  · rw [frame_filter_ncard_eq n _ _ (hiff 0)]; exact h0
  · rw [frame_filter_ncard_eq n _ _ (hiff (-1))]; exact hm1
  · rw [frame_filter_ncard_eq n _ _ (hiff (-2))]; exact hm2

/-- For any `u ∈ frame m` and any target frame `n : ℤ`, `q9 (u - v)` over `v ∈ frame n` takes
values in `{0, 2, 4, 6, 8}` with counts `(0 : 1, 2 : 56, 4 : 126, 6 : 56, 8 : 1)`. -/
theorem frame_diff_q9_counts {m n : ℤ} {u : Fin 9 → ℤ} (hu : u ∈ frame m) :
    (∀ v ∈ frame n, q9 (u - v) = 0 ∨ q9 (u - v) = 2 ∨ q9 (u - v) = 4 ∨ q9 (u - v) = 6 ∨
      q9 (u - v) = 8) ∧
    {v | v ∈ frame n ∧ q9 (u - v) = 0}.ncard = 1 ∧
    {v | v ∈ frame n ∧ q9 (u - v) = 2}.ncard = 56 ∧
    {v | v ∈ frame n ∧ q9 (u - v) = 4}.ncard = 126 ∧
    {v | v ∈ frame n ∧ q9 (u - v) = 6}.ncard = 56 ∧
    {v | v ∈ frame n ∧ q9 (u - v) = 8}.ncard = 1 := by
  have hwu : IsRoot E8 (wOf u) := (root9_iff u).1 hu.1
  obtain ⟨hr, h2, h1, h0, hm1, hm2⟩ := Physics.Counts.Chi.pair_counts hwu
  have hu_eq : u = ofPair (wOf u) m := by
    calc u = ofPair (wOf u) (frameOf u) := (ofPair_wOf u).symm
      _ = ofPair (wOf u) m := by rw [hu.2]
  have hrel : ∀ β, IsRoot E8 β →
      q9 (u - ofPair β n) = 4 - 2 * Physics.Counts.Chi.pair (wOf u) β := by
    intro β hβ
    conv_lhs => rw [hu_eq]
    rw [q9_ofPair_sub_root hwu hβ m n, chi_pair_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [frame_eq_image] at hv
    obtain ⟨β, hβ, rfl⟩ := hv
    have hbd := hr β hβ
    rw [hrel β hβ]
    omega
  · rw [frame_filter_ncard_eq n _ (fun β => Physics.Counts.Chi.pair (wOf u) β = 2)
      (fun β hβ => by rw [hrel β hβ]; omega)]; exact h2
  · rw [frame_filter_ncard_eq n _ (fun β => Physics.Counts.Chi.pair (wOf u) β = 1)
      (fun β hβ => by rw [hrel β hβ]; omega)]; exact h1
  · rw [frame_filter_ncard_eq n _ (fun β => Physics.Counts.Chi.pair (wOf u) β = 0)
      (fun β hβ => by rw [hrel β hβ]; omega)]; exact h0
  · rw [frame_filter_ncard_eq n _ (fun β => Physics.Counts.Chi.pair (wOf u) β = -1)
      (fun β hβ => by rw [hrel β hβ]; omega)]; exact hm1
  · rw [frame_filter_ncard_eq n _ (fun β => Physics.Counts.Chi.pair (wOf u) β = -2)
      (fun β hβ => by rw [hrel β hβ]; omega)]; exact hm2

/-- Combined statement of `HL-13.3` (`CRY-263` delta): every frame holds `240` roots in
bijection with `roots E8`, with frame-independent inner products `pair9` and difference-form
counts `(0 : 1, 2 : 56, 4 : 126, 6 : 56, 8 : 1)` at arbitrary frames `m, n : ℤ`. -/
theorem hl13_3_frames_distance_invariant :
    (∀ n : ℤ, (frame n).ncard = 240 ∧ Set.BijOn (fun α => ofPair α n) (roots E8) (frame n)) ∧
    (∀ α β : Fin 8 → ℤ, ∀ m n : ℤ,
      pair9 (ofPair α m) (ofPair β n) = pair α β ∧
      q9 (ofPair α m - ofPair β n) = pair (α - β) (α - β)) ∧
    (∀ α ∈ rl, ∀ m n : ℤ,
      (diffFormList α m n).count 0 = 1 ∧
      (diffFormList α m n).count 2 = 56 ∧
      (diffFormList α m n).count 4 = 126 ∧
      (diffFormList α m n).count 6 = 56 ∧
      (diffFormList α m n).count 8 = 1) :=
  ⟨fun n => ⟨frame_card n, ofPair_bijOn_frame n⟩,
    fun α β m n => ⟨pair9_ofPair_eq α β m n, q9_ofPair_sub α β m n⟩,
    fun _ hα m n => (diffFormList_counts hα m n).2⟩

end Physics.Stack.FramesDistanceInvariant
