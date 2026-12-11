import Mathlib
import Physics.SpaceTime.RowOfSeven
import Physics.SpaceTime.TetrahedronCarried
import Physics.SpaceTime.SeatsAndRho

/-!
# The 35 cuts are conjugate under `S₇`, with stabiliser `S₃ × S₄`

**Records:** CRY-984
**Shows:**
- **Row generators `s_7..s_12`:** each `Smat ⟨6 + a, _⟩` (`a : Fin 6`, i.e., Bourbaki nodes `7..12`) acts on `E_1..E_7` as the adjacent swap `Equiv.swap a (a + 1)`, fixes `rho` (`nu`), and fixes `u = (1/2) (∑ E_b + nu)`.
- **Every one of the 35 cuts is conjugate to `{3, 4, 5, 6}` by a word in `s_7..s_12`:** explicit word `cutWord6 S` maps `{nLinkQ 0..3}` onto `{linkVec S a | a ∈ S}`, while fixing `nu` and `u`.
- **Stabiliser of `E8` is `S_3 × S_4` (order `144`, index `35` in `S_7`):** a permutation `σ : Equiv.Perm (Fin 7)` preserves the standard 4-set `{3, 4, 5, 6}` iff it belongs to `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)` (card `144`, `5040 = 35 * 144`); and a word in `s_7..s_12` preserves `span_ℚ(α_1..α_8)` (`inE8`) iff.
- **Unique generator leaving `E8`:** among `s_7..s_12`, `s_9` (node 9, `Smat 8`) is the unique one that does not preserve `E8`.
**Does not show:**
- E12 Cartan matrix and Bourbaki node order (`RowOfSeven.G12`, `TetrahedronCarried.Smat`).
- Root intersections (`240, 126, 72, 40`) across pairs of cuts (computed in Python, runs 1805/1809).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.CutsAreConjugate

open Matrix
open Physics.SpaceTime.FourCopiesAndFourLinks (u)
open Physics.SpaceTime.RowOfSeven
open Physics.SpaceTime.TetrahedronCarried
  (Smat wordMat wordMat_append wordMat_preserves_G12 matQ matQ_preserves_pairQ12B
   Smat_fixes_nu wordMat_A6_fixes_nu)
open Physics.SpaceTime.SeatsAndRho

/-! ## §1 Action of `s_7..s_12` on `E`, `nu`, and `u` -/

/-- Adjacent transposition `a ↔ a + 1` on `Fin 7` for `a : Fin 6`. -/
def adjSwap (a : Fin 6) : Equiv.Perm (Fin 7) :=
  Equiv.swap ⟨a.val, by omega⟩ ⟨a.val + 1, by omega⟩

/-- Permutation of `Fin 7` induced by a word of 0-based `Fin 6` steps (offset `+6` in `Fin 12`). -/
def permOfWord : List (Fin 6) → Equiv.Perm (Fin 7)
  | [] => 1
  | a :: ws => adjSwap a * permOfWord ws

/-- Embed a `List (Fin 6)` word into `s_7..s_12` (`Fin 12` indices `6..11`). -/
def liftWord (ws : List (Fin 6)) : List (Fin 12) :=
  ws.map fun a => ⟨6 + a.val, by omega⟩

theorem liftWord_ge6 (ws : List (Fin 6)) : ∀ k ∈ liftWord ws, 6 ≤ k.val := by
  intro k hk
  simp only [liftWord, List.mem_map] at hk
  rcases hk with ⟨a, _, rfl⟩
  simp

theorem Smat_on_E (a : Fin 6) (b : Fin 7) :
    matQ (Smat ⟨6 + a.val, by omega⟩) *ᵥ E b = E (adjSwap a b) := by
  revert a b; decide +kernel

theorem wordMat_on_E (ws : List (Fin 6)) (b : Fin 7) :
    matQ (wordMat (liftWord ws)) *ᵥ E b = E (permOfWord ws b) := by
  induction ws with
  | nil => simp [liftWord, wordMat, matQ, permOfWord]
  | cons a ws ih =>
    have hmul : matQ (wordMat (liftWord (a :: ws))) =
        matQ (Smat ⟨6 + a.val, by omega⟩) * matQ (wordMat (liftWord ws)) := by
      unfold liftWord matQ
      rw [List.map_cons, wordMat, Matrix.map_mul]
    rw [hmul, ← Matrix.mulVec_mulVec, ih, Smat_on_E]
    rfl

theorem Smat_A6_fixes_nu (a : Fin 6) :
    matQ (Smat ⟨6 + a.val, by omega⟩) *ᵥ nu = nu :=
  Smat_fixes_nu ⟨6 + a.val, by omega⟩ (by simp)

theorem wordMat_lift_fixes_nu (ws : List (Fin 6)) :
    matQ (wordMat (liftWord ws)) *ᵥ nu = nu :=
  wordMat_A6_fixes_nu (liftWord ws) (liftWord_ge6 ws)

theorem wordMat_A6_fixes_u (ws : List (Fin 12)) (hws : ∀ k ∈ ws, 6 ≤ k.val) :
    matQ (wordMat ws) *ᵥ embed8 u = embed8 u := by
  rw [u_eq_half_sum_E_add_nu, Matrix.mulVec_smul]
  congr 1
  induction ws with
  | nil => simp [wordMat, matQ]
  | cons k ks ih =>
    have hk : 6 ≤ k.val := hws k (by simp)
    have hks : ∀ m ∈ ks, 6 ≤ m.val := fun m hm => hws m (by simp [hm])
    have hmul : matQ (wordMat (k :: ks)) = matQ (Smat k) * matQ (wordMat ks) := by
      unfold matQ; rw [wordMat, Matrix.map_mul]
    rw [hmul, ← Matrix.mulVec_mulVec, ih hks]
    fin_cases k <;> simp at hk <;> decide +kernel

/-! ## §2 Generating all 35 cuts from `{3, 4, 5, 6}` by words in `s_7..s_12` -/

/-- Increasing chain `[t, t+1, ..., s-1]` whose product applies `s-1` first, sliding `s` down to `t`. -/
def downChain (t : ℕ) : ℕ → List (Fin 6)
  | 0 => []
  | s + 1 =>
      if t ≤ s then
        if h6 : s < 6 then downChain t s ++ [⟨s, h6⟩] else downChain t s
      else []

/-- Extract the sorted elements of `S ⊆ Fin 7` computably using `List.finRange 7`. -/
def sortedElements (S : Finset (Fin 7)) : List (Fin 7) :=
  (List.finRange 7).filter (fun i => decide (i ∈ S))

/-- Explicit word in `s_7..s_12` (as `List (Fin 6)`) sending `{3, 4, 5, 6}` onto `S`. -/
def cutWord6 (S : Finset (Fin 7)) : List (Fin 6) :=
  match sortedElements S with
  | [a0, a1, a2, a3] =>
      downChain a3.val 6 ++ downChain a2.val 5 ++ downChain a1.val 4 ++ downChain a0.val 3
  | _ => []

/-- The standard four link-seat indices `{3, 4, 5, 6}`. -/
def stdSet : Finset (Fin 7) := {3, 4, 5, 6}

/-- Kernel-decidable check on all 35 increasing quadruples `a0 < a1 < a2 < a3` in `Fin 7`. -/
theorem cutWordList_maps (a0 a1 a2 a3 : Fin 7)
    (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) :
    let ws := downChain a3.val 6 ++ downChain a2.val 5 ++ downChain a1.val 4 ++ downChain a0.val 3
    permOfWord ws 3 = a0 ∧ permOfWord ws 4 = a1 ∧ permOfWord ws 5 = a2 ∧ permOfWord ws 6 = a3 := by
  revert a0 a1 a2 a3 h01 h12 h23
  decide +kernel

theorem cutWord6_image_eq (S : Finset (Fin 7)) (hS : S.card = 4) :
    Finset.image (permOfWord (cutWord6 S)) stdSet = S := by
  have hlen : (sortedElements S).length = 4 := by
    unfold sortedElements
    have hnd : ((List.finRange 7).filter (fun i => decide (i ∈ S))).Nodup :=
      (List.nodup_finRange 7).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hfs : ((List.finRange 7).filter (fun i => decide (i ∈ S))).toFinset = S := by
      ext x; simp
    rw [hfs, hS]
  have hsorted : (sortedElements S).Pairwise (· < ·) := by
    unfold sortedElements
    exact List.Pairwise.filter _ (by decide : (List.finRange 7).Pairwise (· < ·))
  match hse : sortedElements S with
  | [a0, a1, a2, a3] =>
    rw [hse] at hsorted
    have h01 : a0 < a1 := by
      rcases List.pairwise_cons.mp hsorted with ⟨h, _⟩; exact h a1 (by simp)
    have h12 : a1 < a2 := by
      rcases List.pairwise_cons.mp hsorted with ⟨_, hrest⟩
      rcases List.pairwise_cons.mp hrest with ⟨h, _⟩; exact h a2 (by simp)
    have h23 : a2 < a3 := by
      rcases List.pairwise_cons.mp hsorted with ⟨_, hrest⟩
      rcases List.pairwise_cons.mp hrest with ⟨_, hrest2⟩
      rcases List.pairwise_cons.mp hrest2 with ⟨h, _⟩; exact h a3 (by simp)
    obtain ⟨p3, p4, p5, p6⟩ := cutWordList_maps a0 a1 a2 a3 h01 h12 h23
    have hcw : cutWord6 S =
        downChain a3.val 6 ++ downChain a2.val 5 ++ downChain a1.val 4 ++ downChain a0.val 3 := by
      unfold cutWord6; rw [hse]
    have himg : Finset.image (permOfWord (cutWord6 S)) stdSet = {a0, a1, a2, a3} := by
      rw [hcw]; simp only [stdSet, Finset.image_insert, Finset.image_singleton, p3, p4, p5, p6]
    rw [himg]
    ext x
    have hxmem : x ∈ sortedElements S ↔ x ∈ S := by
      unfold sortedElements; simp
    rw [← hxmem, hse]
    simp
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hse] at hlen; simp at hlen

/-- For each of the 35 cuts `S`, the word `liftWord (cutWord6 S)` in `s_7..s_12` fixes `nu` and `u`
and maps each `nLinkQ j` onto `linkVec S (permOfWord (cutWord6 S) ⟨3 + j.val, _⟩)`. -/
theorem cutWord_carries_links (S : Finset (Fin 7)) (hS : S.card = 4) (j : Fin 4) :
    let ws := cutWord6 S
    matQ (wordMat (liftWord ws)) *ᵥ nu = nu ∧
    matQ (wordMat (liftWord ws)) *ᵥ embed8 u = embed8 u ∧
    matQ (wordMat (liftWord ws)) *ᵥ nLinkQ j =
      linkVec S (permOfWord ws ⟨3 + j.val, by omega⟩) := by
  intro ws
  refine ⟨wordMat_lift_fixes_nu ws, wordMat_A6_fixes_u (liftWord ws) (liftWord_ge6 ws), ?_⟩
  have himg : Finset.image (permOfWord ws) stdSet = S := cutWord6_image_eq S hS
  have hn : nLinkQ j = (∑ b ∈ stdSet, E b) + nu - E ⟨3 + j.val, by omega⟩ := by
    rw [nLink_eq_E4_7_sub_add_nu j]
    have hsum : ∑ b ∈ stdSet, E b = E 3 + E 4 + E 5 + E 6 := by decide +kernel
    rw [hsum]; abel
  rw [hn, Matrix.mulVec_sub, Matrix.mulVec_add, wordMat_lift_fixes_nu ws, wordMat_on_E ws]
  have hsum_map : matQ (wordMat (liftWord ws)) *ᵥ ∑ b ∈ stdSet, E b = ∑ b ∈ S, E b := by
    rw [Matrix.mulVec_sum]
    have hcongr : ∑ b ∈ stdSet, matQ (wordMat (liftWord ws)) *ᵥ E b =
        ∑ b ∈ stdSet, E (permOfWord ws b) :=
      Finset.sum_congr rfl fun b _ => wordMat_on_E ws b
    rw [hcongr, ← himg, Finset.sum_image]
    intro x _ y _ hxy
    exact (permOfWord ws).injective hxy
  rw [hsum_map]
  rfl

/-! ## §3 Stabiliser of `E8` is `S_3 × S_4` (`144` elements, index `35` in `S_7`) -/

/-- `v : Fin 12 → ℚ` lies in `E8 ⊗ ℚ` (`span(α_1..α_8)`) iff its coordinates `8..11` vanish. -/
def inE8 (v : Fin 12 → ℚ) : Prop := v 8 = 0 ∧ v 9 = 0 ∧ v 10 = 0 ∧ v 11 = 0

/-- Note: for `E 0, E 1, E 2` (`τ_1..τ_3`), all three lie inside `E8`. -/
theorem E012_inE8 (c : Fin 3) : inE8 (E ⟨c.val, by omega⟩) := by
  unfold inE8
  fin_cases c <;> decide +kernel

/-- Among `s_7..s_12` (`Smat k`, `k ∈ 6..11`), node 9 (`k = 8`, i.e., `s_9`) is the unique generator
that does NOT preserve `E8`. -/
theorem only_s9_leaves_E8 :
    (∀ k : Fin 12, 6 ≤ k.val → k ≠ 8 → ∀ m : Fin 8, inE8 (matQ (Smat k) *ᵥ alpha12 ⟨m.val, by omega⟩)) ∧
    ¬ inE8 (matQ (Smat 8) *ᵥ alpha12 7) := by
  constructor
  · intro k hk hne m
    unfold inE8
    fin_cases k <;> simp at hk hne <;> fin_cases m <;> decide +kernel
  · unfold inE8
    decide +kernel

private theorem stdSet_mem_iff (x : Fin 7) : x ∈ stdSet ↔ 3 ≤ x.val := by
  fin_cases x <;> decide

private theorem fin3_lt (x : Fin 7) (h : x ∉ stdSet) : x.val < 3 := by
  rw [stdSet_mem_iff] at h; omega

private theorem fin4_ge (x : Fin 7) (h : x ∈ stdSet) : 3 ≤ x.val :=
  (stdSet_mem_iff x).mp h

/-- Equivalence between `{σ : Equiv.Perm (Fin 7) // Finset.image σ stdSet = stdSet}` and
`Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4)` (`S_3 × S_4`). -/
def stabiliserEquiv :
    { σ : Equiv.Perm (Fin 7) // Finset.image σ stdSet = stdSet } ≃
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 4) where
  toFun σ :=
    ( { toFun := fun i => ⟨(σ.1 ⟨i.val, by omega⟩).val, by
          have hnot : (⟨i.val, by omega⟩ : Fin 7) ∉ stdSet := by
            rw [stdSet_mem_iff]; simp
          have him : σ.1 ⟨i.val, by omega⟩ ∉ stdSet := by
            intro hmem
            have hmem2 : σ.1 ⟨i.val, by omega⟩ ∈ Finset.image σ.1 stdSet := by
              rw [σ.2]; exact hmem
            rcases Finset.mem_image.mp hmem2 with ⟨x, hx, hxq⟩
            exact hnot ((σ.1.injective hxq) ▸ hx)
          exact fin3_lt _ him⟩
        invFun := fun i => ⟨(σ.1.symm ⟨i.val, by omega⟩).val, by
          have hnot : (⟨i.val, by omega⟩ : Fin 7) ∉ stdSet := by
            rw [stdSet_mem_iff]; simp
          have him : σ.1.symm ⟨i.val, by omega⟩ ∉ stdSet := by
            intro hmem
            have : σ.1 (σ.1.symm ⟨i.val, by omega⟩) ∈ Finset.image σ.1 stdSet :=
              Finset.mem_image_of_mem _ hmem
            rw [Equiv.apply_symm_apply, σ.2] at this
            exact hnot this
          exact fin3_lt _ him⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp },
      { toFun := fun j => ⟨(σ.1 ⟨3 + j.val, by omega⟩).val - 3, by
          have hmem : (⟨3 + j.val, by omega⟩ : Fin 7) ∈ stdSet := (stdSet_mem_iff _).mpr (by simp)
          have him : σ.1 ⟨3 + j.val, by omega⟩ ∈ Finset.image σ.1 stdSet :=
            Finset.mem_image_of_mem _ hmem
          rw [σ.2] at him
          have hge := fin4_ge _ him
          omega⟩
        invFun := fun j => ⟨(σ.1.symm ⟨3 + j.val, by omega⟩).val - 3, by
          have hmem : (⟨3 + j.val, by omega⟩ : Fin 7) ∈ stdSet := (stdSet_mem_iff _).mpr (by simp)
          have him : σ.1.symm ⟨3 + j.val, by omega⟩ ∈ stdSet := by
            have hmem2 : (⟨3 + j.val, by omega⟩ : Fin 7) ∈ Finset.image σ.1 stdSet := by
              rw [σ.2]; exact hmem
            rcases Finset.mem_image.mp hmem2 with ⟨x, hx, hxq⟩
            have hxs : σ.1.symm ⟨3 + j.val, by omega⟩ = x := by rw [← hxq, Equiv.symm_apply_apply]
            exact hxs ▸ hx
          have hge := fin4_ge _ him
          omega⟩
        left_inv := fun j => by
          ext
          have hmem : (⟨3 + j.val, by omega⟩ : Fin 7) ∈ stdSet := (stdSet_mem_iff _).mpr (by simp)
          have him : σ.1 ⟨3 + j.val, by omega⟩ ∈ Finset.image σ.1 stdSet :=
            Finset.mem_image_of_mem _ hmem
          rw [σ.2] at him
          have hge := fin4_ge _ him
          simp only [Nat.add_sub_cancel' hge, Fin.eta, Equiv.symm_apply_apply, Nat.add_sub_cancel_left]
        right_inv := fun j => by
          ext
          have hmem : (⟨3 + j.val, by omega⟩ : Fin 7) ∈ stdSet := (stdSet_mem_iff _).mpr (by simp)
          have him : σ.1.symm ⟨3 + j.val, by omega⟩ ∈ stdSet := by
            have hmem2 : (⟨3 + j.val, by omega⟩ : Fin 7) ∈ Finset.image σ.1 stdSet := by
              rw [σ.2]; exact hmem
            rcases Finset.mem_image.mp hmem2 with ⟨x, hx, hxq⟩
            have hxs : σ.1.symm ⟨3 + j.val, by omega⟩ = x := by rw [← hxq, Equiv.symm_apply_apply]
            exact hxs ▸ hx
          have hge := fin4_ge _ him
          simp only [Nat.add_sub_cancel' hge, Fin.eta, Equiv.apply_symm_apply, Nat.add_sub_cancel_left] } )
  invFun p :=
    ⟨ { toFun := fun a =>
          if h : a.val < 3 then ⟨(p.1 ⟨a.val, h⟩).val, by omega⟩
          else ⟨3 + (p.2 ⟨a.val - 3, by omega⟩).val, by omega⟩
        invFun := fun a =>
          if h : a.val < 3 then ⟨(p.1.symm ⟨a.val, h⟩).val, by omega⟩
          else ⟨3 + (p.2.symm ⟨a.val - 3, by omega⟩).val, by omega⟩
        left_inv := fun a => by
          by_cases h : a.val < 3
          · have hp : (p.1 ⟨a.val, h⟩).val < 3 := (p.1 ⟨a.val, h⟩).isLt
            simp [h, hp]
          · have hp : ¬ (3 + (p.2 ⟨a.val - 3, by omega⟩).val < 3) := by omega
            ext; simp [h, hp, Nat.add_sub_cancel_left]; omega
        right_inv := fun a => by
          by_cases h : a.val < 3
          · have hp : (p.1.symm ⟨a.val, h⟩).val < 3 := (p.1.symm ⟨a.val, h⟩).isLt
            simp [h, hp]
          · have hp : ¬ (3 + (p.2.symm ⟨a.val - 3, by omega⟩).val < 3) := by omega
            ext; simp [h, hp, Nat.add_sub_cancel_left]; omega },
      by
        ext a
        simp only [Finset.mem_image, Equiv.coe_fn_mk, stdSet_mem_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx3 : ¬ x.val < 3 := by omega
          simp [hx3]
        · intro ha
          have ha3 : ¬ a.val < 3 := by omega
          refine ⟨⟨3 + (p.2.symm ⟨a.val - 3, by omega⟩).val, by omega⟩, by simp, ?_⟩
          have hlt : ¬ (3 + (p.2.symm ⟨a.val - 3, by omega⟩).val < 3) := by omega
          ext; simp [hlt, Nat.add_sub_cancel_left]; omega ⟩
  left_inv σ := by
    ext a
    by_cases h : a.val < 3
    · simp [h]
    · have hmem : a ∈ stdSet := (stdSet_mem_iff a).mpr (by omega)
      have him : σ.1 a ∈ Finset.image σ.1 stdSet := Finset.mem_image_of_mem _ hmem
      rw [σ.2] at him
      have hge := fin4_ge _ him
      have ha_eq : (⟨3 + (a.val - 3), by omega⟩ : Fin 7) = a := by ext; simp; omega
      simp [h, ha_eq, Nat.add_sub_cancel' hge]
  right_inv p := by
    ext a
    · simp [Fin.isLt]
    · have hlt : ¬ (3 + a.val < 3) := by omega
      simp [hlt, Nat.add_sub_cancel_left]

/-- Order of the stabiliser `S_3 × S_4` is `144` (`5040 / 35`). -/
theorem stabiliser_card :
    Fintype.card { σ : Equiv.Perm (Fin 7) // Finset.image σ stdSet = stdSet } = 144 := by
  rw [Fintype.card_congr stabiliserEquiv, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]
  decide

/-- A `W(A6)` word `ws` preserves `E8` iff `permOfWord ws` fixes `stdSet = {3, 4, 5, 6}`. -/
theorem word_preserves_E8_iff (ws : List (Fin 6)) :
    (∀ v : Fin 12 → ℚ, inE8 v → inE8 (matQ (wordMat (liftWord ws)) *ᵥ v)) ↔
      Finset.image (permOfWord ws) stdSet = stdSet := by
  constructor
  · intro hpres
    by_contra hne
    let S := Finset.image (permOfWord ws) stdSet
    have hcardS : S.card = 4 := by
      rw [Finset.card_image_of_injective _ (permOfWord ws).injective]
      decide
    have hnot_sub : ¬ S ⊆ stdSet := by
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcardS]; decide))
    have hnot_sub012 : ∃ i : Fin 3, (permOfWord ws ⟨i.val, by omega⟩) ∈ stdSet := by
      by_contra hall
      push Not at hall
      have him_sub : S ⊆ stdSet := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        by_contra hy_not
        have hinj : (Finset.image (permOfWord ws) ({0, 1, 2} : Finset (Fin 7))).card = 3 := by
          rw [Finset.card_image_of_injective _ (permOfWord ws).injective]; decide
        have hsub012 : Finset.image (permOfWord ws) ({0, 1, 2} : Finset (Fin 7)) ⊆ {0, 1, 2} := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
          have ht3 : t.val < 3 := by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ht; omega
          have hnt := hall ⟨t.val, ht3⟩
          have hlt := fin3_lt _ hnt
          have heq : (⟨(⟨t.val, ht3⟩ : Fin 3).val, by omega⟩ : Fin 7) = t := by ext; rfl
          rw [heq] at hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have heq012 := Finset.eq_of_subset_of_card_le hsub012 (by rw [hinj]; decide)
        have hx_notin : x ∉ ({0, 1, 2} : Finset (Fin 7)) := by
          have hge := fin4_ge x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hmem_im : permOfWord ws x ∈ ({0, 1, 2} : Finset (Fin 7)) := by
          have hlt := fin3_lt _ hy_not
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [← heq012, Finset.mem_image] at hmem_im
        rcases hmem_im with ⟨t, ht, htx⟩
        exact hx_notin (((permOfWord ws).injective htx) ▸ ht)
      exact hnot_sub him_sub
    rcases hnot_sub012 with ⟨i, hi_std⟩
    have hin : inE8 (matQ (wordMat (liftWord ws)) *ᵥ E ⟨i.val, by omega⟩) :=
      hpres (E ⟨i.val, by omega⟩) (E012_inE8 i)
    rw [wordMat_on_E ws] at hin
    have hnot_in : ¬ inE8 (E (permOfWord ws ⟨i.val, by omega⟩)) := by
      have hge := fin4_ge _ hi_std
      unfold inE8
      generalize permOfWord ws ⟨i.val, by omega⟩ = q at hge ⊢
      fin_cases q <;> simp at hge <;> decide +kernel
    exact hnot_in hin
  · intro him v hv
    have hv_orth : ∀ j : Fin 4, pairQ12B v (nLinkQ j) = 0 := by
      have hv_comb : v = ∑ m : Fin 8, v ⟨m.val, by omega⟩ • alpha12 ⟨m.val, by omega⟩ := by
        funext r
        rcases hv with ⟨h8, h9, h10, h11⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, alpha12]
        by_cases hr : r.val < 8
        · rw [Finset.sum_eq_single ⟨r.val, hr⟩]
          · simp
          · intro b _ hb
            have hne : (⟨b.val, by omega⟩ : Fin 12) ≠ r :=
              fun h => hb (Fin.ext (by simpa using congrArg (Fin.val : Fin 12 → ℕ) h))
            simp [Pi.single_eq_of_ne hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hne : ∀ m : Fin 8, (⟨m.val, by omega⟩ : Fin 12) ≠ r := fun m heq =>
            hr (by rw [← heq]; exact m.isLt)
          simp only [Pi.single_eq_of_ne (hne _).symm, mul_zero, Finset.sum_const_zero]
          fin_cases r <;> simp at hr <;> simp [h8, h9, h10, h11]
      intro j
      rw [hv_comb, pairQ12B_sum_left]
      exact Finset.sum_eq_zero fun m _ => by
        rw [pairQ12B_smul_left]
        have hmo : pairQ12B (alpha12 ⟨m.val, by omega⟩) (nLinkQ j) = 0 := by
          revert m j; decide +kernel
        rw [hmo, mul_zero]
    have hWv_orth : ∀ j : Fin 4, pairQ12B (matQ (wordMat (liftWord ws)) *ᵥ v) (nLinkQ j) = 0 := by
      intro j
      let a : Fin 7 := (permOfWord ws).symm ⟨3 + j.val, by omega⟩
      have ha_std : a ∈ stdSet := by
        have hmem : (⟨3 + j.val, by omega⟩ : Fin 7) ∈ Finset.image (permOfWord ws) stdSet := by
          rw [him, stdSet_mem_iff]; simp
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hxq⟩
        have hax : a = x := by dsimp [a]; rw [← hxq, Equiv.symm_apply_apply]
        exact hax ▸ hx
      have ha_ge3 := fin4_ge a ha_std
      let j' : Fin 4 := ⟨a.val - 3, by omega⟩
      have hW_nj' : matQ (wordMat (liftWord ws)) *ᵥ nLinkQ j' = nLinkQ j := by
        have hsum_std : ∑ b ∈ stdSet, E b = E 3 + E 4 + E 5 + E 6 := by decide +kernel
        have hnj' : nLinkQ j' = (∑ b ∈ stdSet, E b) + nu - E a := by
          have haeq : (⟨3 + j'.val, by omega⟩ : Fin 7) = a := by ext; simp [j']; omega
          rw [nLink_eq_E4_7_sub_add_nu j', hsum_std, haeq]; abel
        have hnj : nLinkQ j = (∑ b ∈ stdSet, E b) + nu - E ⟨3 + j.val, by omega⟩ := by
          rw [nLink_eq_E4_7_sub_add_nu j, hsum_std]; abel
        rw [hnj', Matrix.mulVec_sub, Matrix.mulVec_add, wordMat_lift_fixes_nu ws, wordMat_on_E ws]
        have hpa : permOfWord ws a = ⟨3 + j.val, by omega⟩ := (permOfWord ws).apply_symm_apply _
        rw [hpa]
        have hsum_map : matQ (wordMat (liftWord ws)) *ᵥ ∑ b ∈ stdSet, E b = ∑ b ∈ stdSet, E b := by
          rw [Matrix.mulVec_sum]
          have hcongr : ∑ b ∈ stdSet, matQ (wordMat (liftWord ws)) *ᵥ E b =
              ∑ b ∈ stdSet, E (permOfWord ws b) :=
            Finset.sum_congr rfl fun b _ => wordMat_on_E ws b
          rw [hcongr]
          conv_rhs => rw [← him]
          rw [Finset.sum_image (fun x _ y _ hxy => (permOfWord ws).injective hxy)]
        rw [hsum_map, ← hnj]
      have hp := matQ_preserves_pairQ12B (wordMat_preserves_G12 (liftWord ws)) v (nLinkQ j')
      change pairQ12B (matQ (wordMat (liftWord ws)) *ᵥ v)
          (matQ (wordMat (liftWord ws)) *ᵥ nLinkQ j') = pairQ12B v (nLinkQ j') at hp
      rw [hW_nj', hv_orth j'] at hp
      exact hp
    have hw_eval : ∀ w : Fin 12 → ℚ, (∀ j : Fin 4, pairQ12B w (nLinkQ j) = 0) → inE8 w := by
      intro w hw
      have hc0 : G12.map (Int.castRingHom ℚ) *ᵥ nLinkQ 0 = Pi.single 9 (1 : ℚ) := by
        decide +kernel
      have hc1 : G12.map (Int.castRingHom ℚ) *ᵥ nLinkQ 1 =
          Pi.single 8 (1 : ℚ) - Pi.single 9 1 + Pi.single 10 1 := by decide +kernel
      have hc2 : G12.map (Int.castRingHom ℚ) *ᵥ nLinkQ 2 =
          Pi.single 8 (1 : ℚ) - Pi.single 10 1 + Pi.single 11 1 := by decide +kernel
      have hc3 : G12.map (Int.castRingHom ℚ) *ᵥ nLinkQ 3 =
          Pi.single 8 (1 : ℚ) - Pi.single 11 1 := by decide +kernel
      have h0 : w 9 = 0 := by
        have := hw 0; unfold pairQ12B at this; rw [hc0] at this; simpa using this
      have h1 : w 8 - w 9 + w 10 = 0 := by
        have := hw 1; unfold pairQ12B at this; rw [hc1] at this
        simp only [dotProduct_add, dotProduct_sub, dotProduct_single, mul_one] at this; exact this
      have h2 : w 8 - w 10 + w 11 = 0 := by
        have := hw 2; unfold pairQ12B at this; rw [hc2] at this
        simp only [dotProduct_add, dotProduct_sub, dotProduct_single, mul_one] at this; exact this
      have h3 : w 8 - w 11 = 0 := by
        have := hw 3; unfold pairQ12B at this; rw [hc3] at this
        simp only [dotProduct_sub, dotProduct_single, mul_one] at this; exact this
      exact ⟨by linarith, h0, by linarith, by linarith⟩
    exact hw_eval _ hWv_orth

#print axioms cutWord_carries_links
#print axioms only_s9_leaves_E8
#print axioms stabiliser_card
#print axioms word_preserves_E8_iff

end Physics.SpaceTime.CutsAreConjugate
