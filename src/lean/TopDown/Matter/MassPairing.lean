import TopDown.Matter.AnomalySums

/-!
# The mass pairing of the sixteen kinds: a mirror, then one NOT on the fifth (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** MAT-156
**Shows:**
- `odd_flip_leaves`: flipping an odd number of the five slots turns every one of the sixteen into an odd choice, so out of the sixteen (finite check, all 32 sets).
- `pairs_iff` (a finite check over all 32 sets `m`, with the map's weights): the flips that pair the sixteen with charge nought are exactly `m = {0,1,2,3}`. Colour is not needed: the charge alone decides it.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Matter.MassPairing

open Finset TopDown.Matter.ComplementCharge TopDown.Matter.AnomalySums
open scoped symmDiff

/-- A flip `m` pairs the sixteen with charge nought for the weights `w`: every kind `s` has
its partner `s ∆ m` inside the sixteen, and the pair's summed charge is nought. -/
def Pairs (w : Fin 5 → ℤ) (m : Finset (Fin 5)) : Prop :=
  ∀ s ∈ evens, s ∆ m ∈ evens ∧ ch w s + ch w (s ∆ m) = 0

/-- **Flipping an odd number of slots leaves the sixteen.** -/
theorem odd_flip_leaves : ∀ m ∈ odds, ∀ s ∈ evens, s ∆ m ∈ odds := by decide

/-- The same, as: no odd flip keeps any kind inside the sixteen. -/
theorem odd_flip_not_even : ∀ m ∈ odds, ∀ s ∈ evens, s ∆ m ∉ evens := by decide

theorem ch_five (w : Fin 5 → ℤ) (s : Finset (Fin 5)) :
    ch w s = (if 0 ∈ s then w 0 else 0) + (if 1 ∈ s then w 1 else 0) + (if 2 ∈ s then w 2 else 0)
      + (if 3 ∈ s then w 3 else 0) + (if 4 ∈ s then w 4 else 0) := by
  have h := Finset.sum_ite_mem (Finset.univ : Finset (Fin 5)) s w
  simp only [Finset.univ_inter] at h
  unfold ch
  rw [← h, Fin.sum_univ_five]

theorem card_five (s : Finset (Fin 5)) :
    s.card = (if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 1 else 0) + (if 2 ∈ s then 1 else 0)
      + (if 3 ∈ s then 1 else 0) + (if 4 ∈ s then 1 else 0) := by
  have h := Finset.sum_ite_mem (Finset.univ : Finset (Fin 5)) s (fun _ => 1)
  simp only [Finset.univ_inter] at h
  rw [Finset.card_eq_sum_ones, ← h, Fin.sum_univ_five]

theorem evens_flip (k : Fin 5) : ∀ s ∈ evens, s ∆ (univ \ {k}) ∈ evens := by
  revert k; decide

set_option maxHeartbeats 2000000 in
/-- **The general statement.** For any integer weights adding to nothing, with weight nought
on slot `k` and not nought on every other slot, the flips that pair the sixteen with
charge nought are exactly the flip by everything but `k`. -/
theorem unique_flip (w : Fin 5 → ℤ) (k : Fin 5) (hsum : ∑ a, w a = 0) (hk : w k = 0)
    (hnz : ∀ a, a ≠ k → w a ≠ 0) (m : Finset (Fin 5)) :
    Pairs w m ↔ m = univ \ {k} := by
  have hw : w 0 + w 1 + w 2 + w 3 + w 4 = 0 := by rw [← Fin.sum_univ_five]; exact hsum
  have n0 := hnz 0
  have n1 := hnz 1
  have n2 := hnz 2
  have n3 := hnz 3
  have n4 := hnz 4
  clear hnz hsum
  constructor
  · intro hP
    unfold Pairs at hP
    have p01 := (hP {0, 1} (by decide)).2
    have p02 := (hP {0, 2} (by decide)).2
    have p03 := (hP {0, 3} (by decide)).2
    have p04 := (hP {0, 4} (by decide)).2
    have p12 := (hP {1, 2} (by decide)).2
    have p13 := (hP {1, 3} (by decide)).2
    have p14 := (hP {1, 4} (by decide)).2
    have p23 := (hP {2, 3} (by decide)).2
    have p24 := (hP {2, 4} (by decide)).2
    have p34 := (hP {3, 4} (by decide)).2
    have p0 := (hP ∅ (by decide)).1
    simp only [ch_five, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at p01 p02 p03 p04 p12 p13 p14 p23 p24 p34
    simp at p01 p02 p03 p04 p12 p13 p14 p23 p24 p34
    have e0 : (∅ : Finset (Fin 5)) ∆ m = m := by simp
    rw [e0] at p0
    simp only [evens, Finset.mem_filter, Finset.mem_powerset, card_five] at p0
    clear hP
    have hmem : ∀ i, i ∈ m ↔ i ≠ k := by
      revert hk n0 n1 n2 n3 n4 hw p01 p02 p03 p04 p12 p13 p14 p23 p24 p34 p0
      fin_cases k <;>
      by_cases h0 : 0 ∈ m <;> by_cases h1 : 1 ∈ m <;> by_cases h2 : 2 ∈ m <;>
        by_cases h3 : 3 ∈ m <;> by_cases h4 : 4 ∈ m <;>
        (intro hw n0 n1 n2 n3 n4 hk p01 p02 p03 p04 p12 p13 p14 p23 p24 p34 p0
         simp [h0, h1, h2, h3, h4] at hk n0 n1 n2 n3 n4 p01 p02 p03 p04 p12 p13 p14 p23 p24 p34 p0 <;>
         first
           | (exfalso; omega)
           | (intro i; fin_cases i <;> simp [h0, h1, h2, h3, h4]))
    ext i
    simpa using hmem i
  · rintro rfl
    intro s hs
    refine ⟨evens_flip k s hs, ?_⟩
    rw [ch_five, ch_five]
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
    revert hk n0 n1 n2 n3 n4 hw
    fin_cases k <;>
    by_cases h0 : 0 ∈ s <;> by_cases h1 : 1 ∈ s <;> by_cases h2 : 2 ∈ s <;>
      by_cases h3 : 3 ∈ s <;> by_cases h4 : 4 ∈ s <;>
      simp [h0, h1, h2, h3, h4] <;> intros <;> omega

/-- **For the map's weights `w5`, exactly the flip `{0,1,2,3}` pairs the sixteen with charge
nought.** The charge alone decides it (no colour weight is used). -/
theorem pairs_iff (m : Finset (Fin 5)) :
    Pairs TopDown.Matter.HubCount.w5 m ↔ m = {0, 1, 2, 3} := by
  have h := unique_flip TopDown.Matter.HubCount.w5 4 w5_sum (by decide) (by decide) m
  have e : (univ \ {4} : Finset (Fin 5)) = {0, 1, 2, 3} := by decide
  rw [e] at h
  exact h

/-- **The flip is the mirror, then one NOT on the fifth slot**, for every choice (all 32). -/
theorem flip_is_mirror_then_not (s : Finset (Fin 5)) :
    s ∆ {0, 1, 2, 3} = sᶜ ∆ {4} := by
  revert s
  decide

/-- The same with the NOT written out: the partner of `s` is the complement of `s` with the
fifth slot put back as it was in `s`. -/
theorem partner_fifth (s : Finset (Fin 5)) :
    (s ∆ {0, 1, 2, 3}) = (if 4 ∈ s then insert 4 sᶜ else sᶜ.erase 4) := by
  revert s
  decide

/-- Each kind's partner carries minus its charge (map's weights). -/
theorem partner_charge (s : Finset (Fin 5)) :
    ch TopDown.Matter.HubCount.w5 (s ∆ {0, 1, 2, 3}) = - ch TopDown.Matter.HubCount.w5 s := by
  revert s
  decide

end TopDown.Matter.MassPairing
