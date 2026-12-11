import Mathlib

/-!
# The bubble of a node in a layered node graph (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** COS-031
**Shows:**
- Formalises top-down statements including reach_le, slice_sound, reach_mem_slice, mem_slice_iff, slice_eq_empty, card_slice_le_pow.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.BubbleBound

/-- The gates: layer `s` and a place in it. -/
abbrev Gate (N : ℕ → ℕ) := Σ s : ℕ, Fin (N s)

/-- A layered gate graph: each gate reads at most two gates, each of an earlier layer. -/
structure Layered (N : ℕ → ℕ) where
  par : Gate N → Finset (Gate N)
  card_le : ∀ v, (par v).card ≤ 2
  lt : ∀ v, ∀ p ∈ par v, p.1 < v.1

variable {N : ℕ → ℕ}

/-- `v` reaches `w` by reading back (zero or more reads). -/
abbrev Reach (G : Layered N) (v w : Gate N) : Prop :=
  Relation.ReflTransGen (fun a b => b ∈ G.par a) v w

/-- The gates of layer `t` reached from `v` within `k` reads. -/
def slice (G : Layered N) : ℕ → ℕ → Gate N → Finset (Gate N)
  | 0, t, v => if v.1 = t then {v} else ∅
  | k + 1, t, v => if v.1 = t then {v} else (G.par v).biUnion (fun p => slice G k t p)

theorem reach_le (G : Layered N) {v w : Gate N} (h : Reach G v w) : w.1 ≤ v.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans (le_of_lt (G.lt _ _ hbc)) ih

theorem slice_sound (G : Layered N) (k t : ℕ) :
    ∀ v w : Gate N, w ∈ slice G k t v → w.1 = t ∧ Reach G v w := by
  induction k with
  | zero =>
    intro v w hw
    unfold slice at hw
    split_ifs at hw with h
    · simp at hw; subst hw; exact ⟨h, Relation.ReflTransGen.refl⟩
    · simp at hw
  | succ k ih =>
    intro v w hw
    unfold slice at hw
    split_ifs at hw with h
    · simp at hw; subst hw; exact ⟨h, Relation.ReflTransGen.refl⟩
    · rw [Finset.mem_biUnion] at hw
      obtain ⟨p, hp, hwp⟩ := hw
      obtain ⟨h1, h2⟩ := ih p w hwp
      exact ⟨h1, Relation.ReflTransGen.head hp h2⟩

theorem reach_mem_slice (G : Layered N) {t : ℕ} {w : Gate N} (hw : w.1 = t) {v : Gate N}
    (h : Reach G v w) : ∀ k, v.1 ≤ k + t → w ∈ slice G k t v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro k _
    cases k <;> simp [slice, hw]
  | head hvp hpw ih =>
    rename_i a c
    intro k hk
    have h1 : w.1 ≤ c.1 := reach_le G hpw
    have h2 : c.1 < a.1 := G.lt a c hvp
    have hne : a.1 ≠ t := by omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold slice
    simp only [hne, ↓reduceIte, Finset.mem_biUnion]
    exact ⟨c, hvp, ih k' (by omega)⟩

/-- The slice is exactly the gates of layer `t` that `v` reaches, once the fuel is enough. -/
theorem mem_slice_iff (G : Layered N) {k t : ℕ} {v : Gate N} (hk : v.1 ≤ k + t) (w : Gate N) :
    w ∈ slice G k t v ↔ w.1 = t ∧ Reach G v w :=
  ⟨slice_sound G k t v w, fun h => reach_mem_slice G h.1 h.2 k hk⟩

theorem slice_eq_empty (G : Layered N) {k t : ℕ} {v : Gate N} (h : v.1 < t) :
    slice G k t v = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨h1, h2⟩ := slice_sound G k t v w hw
  have := reach_le G h2
  omega

/-- (1) At distance `d` the cone has at most `2^d` gates, for any layered graph. -/
theorem card_slice_le_pow (G : Layered N) (k t : ℕ) :
    ∀ v : Gate N, (slice G k t v).card ≤ 2 ^ (v.1 - t) := by
  induction k with
  | zero =>
    intro v
    unfold slice
    split_ifs with h
    · simp [h]
    · simp
  | succ k ih =>
    intro v
    by_cases h : v.1 = t
    · unfold slice; simp [h]
    · by_cases hlt : v.1 < t
      · rw [slice_eq_empty G hlt]; simp
      · have hgt : t < v.1 := by omega
        unfold slice
        simp only [h, ↓reduceIte]
        calc ((G.par v).biUnion (fun p => slice G k t p)).card
            ≤ ∑ p ∈ G.par v, (slice G k t p).card := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ G.par v, 2 ^ (v.1 - 1 - t) := by
              apply Finset.sum_le_sum
              intro p hp
              have hp1 := G.lt v p hp
              calc (slice G k t p).card ≤ 2 ^ (p.1 - t) := ih p
                _ ≤ 2 ^ (v.1 - 1 - t) :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (G.par v).card * 2 ^ (v.1 - 1 - t) := by simp
          _ ≤ 2 * 2 ^ (v.1 - 1 - t) := Nat.mul_le_mul_right _ (G.card_le v)
          _ = 2 ^ (v.1 - t) := by
              rw [← pow_succ']; congr 1; omega

/-- (1) A layer has `N t` gates, so the cone meets it in at most that many. -/
theorem card_slice_le_N (G : Layered N) (k t : ℕ) (v : Gate N) :
    (slice G k t v).card ≤ N t := by
  have hsub : slice G k t v ⊆ (Finset.univ : Finset (Fin (N t))).image (Sigma.mk t) := by
    intro w hw
    obtain ⟨h1, _⟩ := slice_sound G k t v w hw
    obtain ⟨a, x⟩ := w
    simp only at h1
    subst h1
    simp
  calc (slice G k t v).card ≤ ((Finset.univ : Finset (Fin (N t))).image (Sigma.mk t)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (N t))).card := Finset.card_image_le
    _ = N t := by simp

/-- (1) In at most `min (N (T-d)) (2^d)` gates: the cone of a gate `v` at layer `T = v.1`
meets layer `t` in at most `min (N t) (2^(T - t))` gates. -/
theorem card_slice_le_min (G : Layered N) (k t : ℕ) (v : Gate N) :
    (slice G k t v).card ≤ min (N t) (2 ^ (v.1 - t)) :=
  le_min (card_slice_le_N G k t v) (card_slice_le_pow G k t v)

/-- The bubble's total: the number of gates in the cone, counted layer by layer from layer `0`
up to the gate's own layer (the layers are apart, so this is the size of the cone). -/
def bubbleSize (G : Layered N) (v : Gate N) : ℕ :=
  ∑ t ∈ Finset.range (v.1 + 1), (slice G v.1 t v).card

/-- (2) The total is at most the sum over layers of `min (N t) (2^(T-t))`. -/
theorem bubble_le_sum (G : Layered N) (v : Gate N) :
    bubbleSize G v ≤ ∑ t ∈ Finset.range (v.1 + 1), min (N t) (2 ^ (v.1 - t)) :=
  Finset.sum_le_sum fun t _ => card_slice_le_min G v.1 t v

/-- (2) The same, with the distance `d = T - t` as the index. -/
theorem bubble_le_sum_d (G : Layered N) (v : Gate N) :
    bubbleSize G v ≤ ∑ d ∈ Finset.range (v.1 + 1), min (N (v.1 - d)) (2 ^ d) := by
  refine le_trans (bubble_le_sum G v) (le_of_eq ?_)
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have : v.1 + 1 - 1 - j = v.1 - j := by omega
  rw [this]
  have h2 : v.1 - (v.1 - j) = j := by omega
  rw [h2]

/-- (3) If every gate above layer 0 reads something in the layer just before, every gate
reaches some gate of layer 0. -/
theorem reach_layer_zero (G : Layered N)
    (hread : ∀ v : Gate N, 0 < v.1 → ∃ p ∈ G.par v, p.1 + 1 = v.1) :
    ∀ n : ℕ, ∀ v : Gate N, v.1 = n → ∃ y : Fin (N 0), Reach G v ⟨0, y⟩ := by
  intro n
  induction n with
  | zero =>
    intro v hv
    obtain ⟨a, x⟩ := v
    simp only at hv
    subst hv
    exact ⟨x, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    intro v hv
    obtain ⟨p, hp, hp1⟩ := hread v (by omega)
    obtain ⟨y, hy⟩ := ih p (by omega)
    exact ⟨y, Relation.ReflTransGen.head hp hy⟩

/-- (3) With one gate in layer 0 and every gate reading the layer before, the first gate is in
every gate's cone. -/
theorem first_gate_mem_cone (G : Layered N)
    (hread : ∀ v : Gate N, 0 < v.1 → ∃ p ∈ G.par v, p.1 + 1 = v.1)
    (h0 : N 0 = 1) (v : Gate N) (x : Fin (N 0)) : (⟨0, x⟩ : Gate N) ∈ slice G v.1 0 v := by
  obtain ⟨y, hy⟩ := reach_layer_zero G hread v.1 v rfl
  have hxy : y = x := by
    apply Fin.ext
    have := y.2
    have := x.2
    omega
  subst hxy
  exact reach_mem_slice G rfl hy v.1 (by omega)

/-- (3) The first gate is the whole of layer 0 in the cone: exactly one gate there. -/
theorem card_slice_zero (G : Layered N)
    (hread : ∀ v : Gate N, 0 < v.1 → ∃ p ∈ G.par v, p.1 + 1 = v.1)
    (h0 : N 0 = 1) (v : Gate N) : (slice G v.1 0 v).card = 1 := by
  apply le_antisymm
  · have := card_slice_le_N G v.1 0 v
    omega
  · have := first_gate_mem_cone G hread h0 v ⟨0, by omega⟩
    exact Finset.card_pos.mpr ⟨_, this⟩

/-! ### The plain wiring: every gate of layer `s+1` reads exactly two gates of layer `s` -/

/-- Plain wiring: two maps from layer `s+1` to layer `s` (they may coincide). -/
structure Plain (N : ℕ → ℕ) where
  a : (s : ℕ) → Fin (N (s + 1)) → Fin (N s)
  b : (s : ℕ) → Fin (N (s + 1)) → Fin (N s)

/-- A plain wiring is a layered graph. -/
def Plain.toLayered (P : Plain N) : Layered N where
  par := fun v => match v with
    | ⟨0, _⟩ => ∅
    | ⟨s + 1, j⟩ => {⟨s, P.a s j⟩, ⟨s, P.b s j⟩}
  card_le := by
    rintro ⟨_ | s, j⟩
    · simp
    · exact Finset.card_le_two
  lt := by
    rintro ⟨_ | s, j⟩ p hp
    · simp at hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp

/-- Every gate above layer 0 of a plain wiring reads the layer just before. -/
theorem Plain.hread (P : Plain N) :
    ∀ v : Gate N, 0 < v.1 → ∃ p ∈ P.toLayered.par v, p.1 + 1 = v.1 := by
  rintro ⟨_ | s, j⟩ hv
  · simp at hv
  · exact ⟨⟨s, P.a s j⟩, by simp [Plain.toLayered], rfl⟩

/-- (4) Directed paths from a gate back to layer 0, the two reads counted as distinct. -/
def Plain.paths (P : Plain N) : (s : ℕ) → Fin (N s) → ℕ
  | 0, _ => 1
  | s + 1, j => P.paths s (P.a s j) + P.paths s (P.b s j)

/-- (4) Exactly `2^T` directed paths from any gate of layer `T` back to layer 0. -/
theorem Plain.paths_eq (P : Plain N) (T : ℕ) : ∀ j : Fin (N T), P.paths T j = 2 ^ T := by
  induction T with
  | zero => intro j; simp [Plain.paths]
  | succ s ih =>
    intro j
    simp only [Plain.paths, ih]
    ring

/-- The bound for the plain wiring: nothing to assume. -/
theorem Plain.card_slice_le (P : Plain N) (k t : ℕ) (v : Gate N) :
    (slice P.toLayered k t v).card ≤ min (N t) (2 ^ (v.1 - t)) :=
  card_slice_le_min P.toLayered k t v

/-- The first gate is in every gate's cone for a plain wiring with one gate in layer 0. -/
theorem Plain.first_gate_mem_cone (P : Plain N) (h0 : N 0 = 1) (v : Gate N) (x : Fin (N 0)) :
    (⟨0, x⟩ : Gate N) ∈ slice P.toLayered v.1 0 v :=
  TopDown.Cosmos.BubbleBound.first_gate_mem_cone P.toLayered P.hread h0 v x

end TopDown.Cosmos.BubbleBound
