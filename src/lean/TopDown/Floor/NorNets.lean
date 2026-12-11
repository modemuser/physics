import Mathlib

/-!
# Boolean map nets: still states are kernels; nets with no directed loop settle (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-206, BOT-207, BOT-209, BOT-210
**Shows:**
- `step Net still iff` (textbook): `step Net adj x = x` exactly when `x` is a kernel (`IsKernel`).
- `step Net compl`, `step Net still iff` (De Morgan, textbook): the complement boolean map net on the complement is the complement of the boolean map net; its still states are exactly the complements of the kernels.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- the E8 construction redone, stage 3. First reader and a hostile second reader (.json). Put in: plain boolean nodes on one common tick; a node of several inputs fires in one tick; the wirings named in each statement.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.NorNets

open Function

variable {V : Type*} [Fintype V]

/-- One tick of a NOR net: gate `v` is 1 exactly when no gate pointing at it is 1. -/
def norNet (adj : V → V → Bool) (x : V → Bool) : V → Bool :=
  fun v => !decide (∃ u, adj u v = true ∧ x u = true)

/-- One tick of a NAND net: gate `v` is 0 exactly when every gate pointing at it is 1. -/
def nandNet (adj : V → V → Bool) (x : V → Bool) : V → Bool :=
  fun v => !decide (∀ u, adj u v = true → x u = true)

/-- A kernel (arrows read into the gate): no arrow joins two ones, and every zero has an arrow from a
one. -/
def IsKernel (adj : V → V → Bool) (x : V → Bool) : Prop :=
  (∀ u v, adj u v = true → x u = true → x v = false) ∧
    (∀ v, x v = false → ∃ u, adj u v = true ∧ x u = true)

/-- **Still states are kernels** (textbook). -/
theorem norNet_still_iff (adj : V → V → Bool) (x : V → Bool) :
    norNet adj x = x ↔ IsKernel adj x := by
  constructor
  · intro h
    have hv : ∀ v, x v = !decide (∃ u, adj u v = true ∧ x u = true) := fun v => (congrFun h v).symm
    refine ⟨fun u v huv hu => ?_, fun v hv0 => ?_⟩
    · rw [hv v]; simp only [Bool.not_eq_false', decide_eq_true_eq]; exact ⟨u, huv, hu⟩
    · rw [hv v] at hv0; simpa using hv0
  · rintro ⟨h1, h2⟩
    funext v
    cases hxv : x v
    · obtain ⟨u, hu, hxu⟩ := h2 v hxv
      simp only [norNet, Bool.not_eq_false', decide_eq_true_eq]; exact ⟨u, hu, hxu⟩
    · simp only [norNet, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
      intro u hu hxu
      have := h1 u v hu hxu; rw [hxv] at this; exact Bool.noConfusion this

/-- The complement of a state. -/
def compl (x : V → Bool) : V → Bool := fun v => !x v

/-- **De Morgan** (textbook): the NAND net on the complement is the complement of the NOR net. -/
theorem nandNet_compl (adj : V → V → Bool) (x : V → Bool) :
    nandNet adj (compl x) = compl (norNet adj x) := by
  funext v
  have key : (∀ u, adj u v = true → (!x u) = true) ↔ ¬ ∃ u, adj u v = true ∧ x u = true := by
    constructor
    · rintro hall ⟨u, hu, hx⟩; have := hall u hu; simp [hx] at this
    · intro h u hu
      cases hx : x u
      · rfl
      · exact absurd ⟨u, hu, hx⟩ h
  simp only [nandNet, compl, norNet, Bool.not_not]
  rw [Bool.eq_iff_iff, Bool.not_eq_true']
  simp only [decide_eq_true_eq]
  exact ⟨fun hA => by_contra fun hE => of_decide_eq_false hA (key.mpr hE),
    fun hE => decide_eq_false fun hA => key.mp hA hE⟩

/-- **NAND still states are the complements of the kernels.** -/
theorem nandNet_still_iff (adj : V → V → Bool) (y : V → Bool) :
    nandNet adj y = y ↔ IsKernel adj (compl y) := by
  rw [← norNet_still_iff]
  have hy : y = compl (compl y) := by funext v; simp [compl]
  constructor
  · intro h
    have := nandNet_compl adj (compl y)
    rw [← hy, h] at this
    funext v; have := congrFun this v; simp only [compl] at this ⊢; rw [this]; simp
  · intro h
    rw [hy, nandNet_compl, h]

/-! ## Nets with no directed loop settle -/

/-- Two runs agree, after `k` ticks, at every gate of grade below `k`. -/
theorem agree_after (adj : V → V → Bool) (r : V → ℕ) (hr : ∀ u v, adj u v = true → r u < r v)
    (k : ℕ) (x y : V → Bool) (v : V) (hv : r v < k) :
    (norNet adj)^[k] x v = (norNet adj)^[k] y v := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    simp only [norNet]
    congr 1
    rw [decide_eq_decide]
    constructor
    · rintro ⟨u, hu, hx⟩; exact ⟨u, hu, by rw [← ih u (by have := hr u v hu; omega)]; exact hx⟩
    · rintro ⟨u, hu, hx⟩; exact ⟨u, hu, by rw [ih u (by have := hr u v hu; omega)]; exact hx⟩

/-- **Settling.** With a grading below `K`, after `K` ticks every start is at the same state. -/
theorem settles_same (adj : V → V → Bool) (r : V → ℕ) (hr : ∀ u v, adj u v = true → r u < r v)
    (K : ℕ) (hK : ∀ v, r v < K) (x y : V → Bool) :
    (norNet adj)^[K] x = (norNet adj)^[K] y :=
  funext fun v => agree_after adj r hr K x y v (hK v)

/-- ... and that state is still. -/
theorem settles (adj : V → V → Bool) (r : V → ℕ) (hr : ∀ u v, adj u v = true → r u < r v)
    (K : ℕ) (hK : ∀ v, r v < K) (x : V → Bool) :
    norNet adj ((norNet adj)^[K] x) = (norNet adj)^[K] x := by
  have h := settles_same adj r hr K hK (norNet adj x) x
  rw [← iterate_succ_apply' (norNet adj) K x, iterate_succ_apply]
  exact h

/-- ... and it is the only still state: such a net has exactly one kernel. -/
theorem one_still (adj : V → V → Bool) (r : V → ℕ) (hr : ∀ u v, adj u v = true → r u < r v)
    (K : ℕ) (hK : ∀ v, r v < K) (x z : V → Bool) (hz : norNet adj z = z) :
    z = (norNet adj)^[K] x := by
  have : (norNet adj)^[K] z = z := iterate_fixed hz K
  rw [← this, settles_same adj r hr K hK z x]

/-! ## Small cases by `decide` -/

/-- Each gate reads all the others. -/
def allRead (n : ℕ) : Fin n → Fin n → Bool := fun u v => decide (u ≠ v)

/-- One-way ring: gate `i` reads gate `i - 1` (W1). -/
def ringAdj (n : ℕ) : Fin n → Fin n → Bool := fun u v => decide (v.val = (u.val + 1) % n)

/-- The latch: two NOTs reading each other. -/
theorem latch_still (x : Fin 2 → Bool) :
    norNet (allRead 2) x = x ↔ (x 0 = true ∧ x 1 = false) ∨ (x 0 = false ∧ x 1 = true) := by
  revert x; decide

/-- The latch loses nothing: its tick is one-to-one. -/
theorem latch_one_to_one : Injective (norNet (allRead 2)) := by
  intro x y h; revert x y; decide

/-- The mutual three: still exactly at the three states with one gate on. -/
theorem mutualThree_still (x : Fin 3 → Bool) :
    norNet (allRead 3) x = x ↔ (Finset.univ.filter (fun v => x v = true)).card = 1 := by
  revert x; decide

/-- The mutual four: still exactly at the four states with one gate on. -/
theorem mutualFour_still (x : Fin 4 → Bool) :
    norNet (allRead 4) x = x ↔ (Finset.univ.filter (fun v => x v = true)).card = 1 := by
  revert x; decide

theorem mutualFour_count :
    (Finset.univ.filter (fun x : Fin 4 → Bool => norNet (allRead 4) x = x)).card = 4 := by decide

/-- A one-way ring of three never stands still. -/
theorem ringThree_no_still (x : Fin 3 → Bool) : norNet (ringAdj 3) x ≠ x := by
  revert x; decide

/-- No NOR net of two gates has a cycle of period three (so no gate on a third of the time). -/
theorem two_gates_no_period_three (adj : Fin 2 → Fin 2 → Bool) (x : Fin 2 → Bool)
    (h : (norNet adj)^[3] x = x) : norNet adj x = x := by
  revert adj x; decide

/-- Three gates, each reading itself and the one before. -/
def thirdAdj : Fin 3 → Fin 3 → Bool := fun u v => decide (u = v ∨ v.val = (u.val + 1) % 3)

def oneHot (i : Fin 3) : Fin 3 → Bool := fun v => decide (v = i)

/-- It runs 100, 001, 010 and back: period 3, each gate on one tick in three. -/
theorem third_net_cycle :
    norNet thirdAdj (oneHot 0) = oneHot 2 ∧ norNet thirdAdj (oneHot 2) = oneHot 1 ∧
      norNet thirdAdj (oneHot 1) = oneHot 0 := by decide

/-- A state of six gates from its bits (gate 0 first). -/
def six (a b c d e f : Bool) : Fin 6 → Bool := ![a, b, c, d, e, f]

/-- A one-way ring of six NOT gates from 110001: period 3 (110001, 000111, 011100); gates 0, 2, 4 are
on one tick of three, gates 1, 3, 5 on two. -/
theorem ringSix_third :
    let T := norNet (ringAdj 6)
    let s := six true true false false false true
    T s = six false false false true true true ∧ T (T s) = six false true true true false false ∧
      T (T (T s)) = s := by decide

/-- The tower's E8 shape as identified in run 1267: a one-way hexagon `i ← i - 1` and one one-way
chord `2 ← 0` (skipping node 1). -/
def hexE8 : Fin 6 → Fin 6 → Bool := fun u v => decide (v.val = (u.val + 1) % 6 ∨ (u.val = 0 ∧ v.val = 2))

/-- Its only still state is 010101 (gates 1, 3, 5 on). -/
theorem hexE8_still (x : Fin 6 → Bool) :
    norNet hexE8 x = x ↔ x = six false true false true false true := by
  revert x; decide

/-- A cycle of period 6 on which every gate is on a third or two thirds of the time (gates 0, 2, 4
on 2 ticks of 6; gates 1, 3, 5 on 4 ticks of 6): the start 000100 of run 1267's main class. -/
theorem hexE8_thirds :
    let T := norNet hexE8
    let s := six false false false true false false
    T^[6] s = s ∧ T s ≠ s ∧ T^[2] s ≠ s ∧ T^[3] s ≠ s ∧
      (∀ v : Fin 6, ((List.range 6).filter (fun k => T^[k] s v)).length =
        if v.val % 2 = 0 then 2 else 4) := by decide

/-- The two squares: the hexagon with the chord straight across, `3 ← 0`. -/
def squares : Fin 6 → Fin 6 → Bool := fun u v => decide (v.val = (u.val + 1) % 6 ∨ (u.val = 0 ∧ v.val = 3))

/-- Exactly two still states, 101010 and 010101. -/
theorem squares_still (x : Fin 6 → Bool) :
    norNet squares x = x ↔
      (x = six true false true false true false ∨ x = six false true false true false true) := by
  revert x; decide

set_option maxRecDepth 100000 in
/-- The two squares' one bit, lopsided 49 : 1: of the 64 starts, 49 are at 101010 after ten ticks and
one at 010101 (the other 14 end on the blink 000000, 111111). -/
theorem squares_basins :
    (Finset.univ.filter (fun x : Fin 6 → Bool =>
        (norNet squares)^[10] x = six true false true false true false)).card = 49 ∧
    (Finset.univ.filter (fun x : Fin 6 → Bool =>
        (norNet squares)^[10] x = six false true false true false true)).card = 1 := by decide

/-- The same hexagon with the chord the other way, `0 ← 2` (gate 0 reads gates 5 and 2). -/
def hexE8rev : Fin 6 → Fin 6 → Bool :=
  fun u v => decide (v.val = (u.val + 1) % 6 ∨ (u.val = 2 ∧ v.val = 0))

/-- After six ticks the start is on a cycle on which every gate is on two or four ticks of six (a
third or two thirds; every cycle of these nets has a period dividing 6, run 1267). -/
def onThirds (adj : Fin 6 → Fin 6 → Bool) (x : Fin 6 → Bool) : Bool :=
  let y := (norNet adj)^[6] x
  decide (∀ v : Fin 6, ((List.range 6).filter (fun k => (norNet adj)^[k] y v)).length = 2 ∨
    ((List.range 6).filter (fun k => (norNet adj)^[k] y v)).length = 4)

set_option maxRecDepth 100000 in
/-- The tower's "largest basin, 55% of starts for one chord direction, 42% for the other" (runs
707-708): 35 of 64 starts and 27 of 64 starts fall onto cycles with every gate on a third or two
thirds. -/
theorem hexE8_thirds_basins :
    (Finset.univ.filter (fun x => onThirds hexE8 x = true)).card = 35 ∧
    (Finset.univ.filter (fun x => onThirds hexE8rev x = true)).card = 27 := by decide

end TopDown.Floor.NorNets
