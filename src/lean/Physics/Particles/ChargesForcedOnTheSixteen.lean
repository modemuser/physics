import Mathlib
import Physics.E8.Hub
import Physics.Particles.Sixteen

/-!
# Electric charges forced on the sixteen

**Records:** CRY-764
**Shows:**
- `blind_decomp`, `hyper_from_blindness`, `weak_from_blindness`: a weight vector `w : Fin 5 → ℚ` with `∑ a, w a = 0` that is blind to the colour nodes (`Hub.chargeOf w (Roof.node 0) = 0` and `Hub.chargeOf w (Roof.node 2) = 0`, i.e.
- `linear_blindness_cannot_fix_w4`: linear blindness on slot sums plus `∑ w = 0` and the single normalisation `w 3 = 1` does NOT force `w 4 = 0` (`![0, 0, 0, 1, -1]` and `![-2/3, -2/3, -2/3, 1, 1]` both satisfy `∑ w = 0`, colour blindness, and `w 3 = 1`).
- `charges_forced_on_the_sixteen`: replacing `w 4 = 0` with structural **charge-conjugation symmetry on `Sixteen.Up`** (`∀ c : ℚ, {v ∈ Sixteen.Up | rootCharge w v = c}.ncard = {v ∈ Sixteen.Up | rootCharge w v = -c}.ncard`) and **non-vanishing on colour** (`w 0 ≠ 0`), together with `∑ a, w a = 0`, colour blindness.
**Does not show:**
- That `w 4 = 0` follows from linear blindness alone (it cannot: `linear_blindness_cannot_fix_w4`).
- That the sixteen roots `Sixteen.Up` carry left-handed Weyl fermions or that `w 3 = 1` is forced without a choice of charge unit; `E8` and its node order (colour = nodes 1, 3; weak = node 2) are taken as given from `Hub` and `Sixteen`.
- `hsum : ∑ a, w a = 0` (tracelessness over the five slots of `Hub` / `Sixteen`).
- `hcol0`, `hcol2` (`Hub.chargeOf w (Roof.node 0) = 0`, `Hub.chargeOf w (Roof.node 2) = 0`: blindness to the colour nodes 1 and 3).
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.ChargesForcedOnTheSixteen

open BigOperators
open Physics.E8 Physics.Particles
open Physics.E8.Roof (node)

/-! ## 1. Explicit charge functions on `Sixteen.evens` and `Sixteen.Up` -/

/-- Rational charge of a slot subset `s : Finset (Fin 5)` under weights `w : Fin 5 → ℚ`. -/
def chQ (w : Fin 5 → ℚ) (s : Finset (Fin 5)) : ℚ := ∑ a ∈ s, w a

/-- Rational charge of a root `v : Fin 8 → ℤ` via its five-slot sign set `Sixteen.plusSet v`. -/
def rootCharge (w : Fin 5 → ℚ) (v : Fin 8 → ℤ) : ℚ := chQ w (Sixteen.plusSet v)

/-- Explicit list of the 16 even subsets of `Fin 5` (matching `Sixteen.evens`). -/
def evensList : List (Finset (Fin 5)) :=
  [∅, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4},
   {2, 3}, {2, 4}, {3, 4}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4},
   {0, 2, 3, 4}, {1, 2, 3, 4}]

theorem evensList_nodup : evensList.Nodup := by
  unfold evensList; decide

theorem mem_evensList_iff (s : Finset (Fin 5)) : s ∈ evensList ↔ s ∈ Sixteen.evens := by
  revert s; unfold evensList Sixteen.evens; decide

theorem sum_evens_eq (f : Finset (Fin 5) → ℚ) :
    ∑ s ∈ Sixteen.evens, f s = (evensList.map f).sum := by
  have hto : evensList.toFinset = Sixteen.evens := by
    ext s; simp [mem_evensList_iff]
  rw [← hto, List.sum_toFinset _ evensList_nodup]

/-! ## 2. Linear blindness cuts the 5D slot space to the 2D `(T3, Y)` plane -/

/-- **Colour blindness + tracelessness gives the 2D `(T3, Y)` plane.** Any weight vector summing to
zero and blind to the two colour nodes `node 0` and `node 2` is a linear combination of
`Hub.T3s` and `Hub.Ys`. -/
theorem blind_decomp (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0)
    (hcol0 : Hub.chargeOf w (node 0) = 0) (hcol2 : Hub.chargeOf w (node 2) = 0) :
    ∀ a : Fin 5, w a = (w 3 - w 4) * Hub.T3s a + (w 3 + w 4) * Hub.Ys a := by
  obtain ⟨c0, c2, _, _⟩ := Hub.charge_node w
  rw [c0] at hcol0
  rw [c2] at hcol2
  simp only [Fin.sum_univ_five] at hsum
  intro a
  fin_cases a <;> simp [Hub.T3s, Hub.Ys] <;> linarith

/-- **Weak blindness selects hypercharge `Hub.Ys`** (re-expressing `Hub.hyper_unique` via `Hub.Ys`). -/
theorem hyper_from_blindness (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0)
    (hcol0 : Hub.chargeOf w (node 0) = 0) (hcol2 : Hub.chargeOf w (node 2) = 0)
    (hweak : Hub.chargeOf w (node 1) = 0) :
    ∀ a : Fin 5, w a = (w 3 + w 4) * Hub.Ys a := by
  obtain ⟨_, _, _, c1⟩ := Hub.charge_node w
  rw [c1] at hweak
  intro a
  rw [blind_decomp w hsum hcol0 hcol2 a]
  have : w 3 - w 4 = 0 := hweak
  rw [this, zero_mul, zero_add]

/-- **Hypercharge blindness selects weak isospin `Hub.T3s`.** -/
theorem weak_from_blindness (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0)
    (hcol0 : Hub.chargeOf w (node 0) = 0) (hcol2 : Hub.chargeOf w (node 2) = 0)
    (hhyp : ∑ a, w a * Hub.Ys a = 0) :
    ∀ a : Fin 5, w a = (w 3 - w 4) * Hub.T3s a := by
  have hd := blind_decomp w hsum hcol0 hcol2
  have hsum_orth : ∑ a, w a * Hub.Ys a = (w 3 + w 4) * (5 / 6) := by
    simp only [Fin.sum_univ_five]
    rw [hd 0, hd 1, hd 2, hd 3, hd 4]
    simp [Hub.T3s, Hub.Ys]
    ring
  rw [hsum_orth] at hhyp
  have h34 : w 3 + w 4 = 0 := by linarith
  intro a
  rw [hd a, h34, zero_mul, add_zero]

/-- **Obstruction lemma:** linear colour blindness + tracelessness + `w 3 = 1` does NOT force
`w 4 = 0`. Both pure weak isospin (scaled) and pure hypercharge (scaled) satisfy all three. -/
theorem linear_blindness_cannot_fix_w4 :
    (let wT : Fin 5 → ℚ := ![0, 0, 0, 1, -1]
     ∑ a, wT a = 0 ∧ Hub.chargeOf wT (node 0) = 0 ∧ Hub.chargeOf wT (node 2) = 0 ∧
       wT 3 = 1 ∧ wT 4 ≠ 0) ∧
    (let wY : Fin 5 → ℚ := ![-2 / 3, -2 / 3, -2 / 3, 1, 1]
     ∑ a, wY a = 0 ∧ Hub.chargeOf wY (node 0) = 0 ∧ Hub.chargeOf wY (node 2) = 0 ∧
       wY 3 = 1 ∧ wY 4 ≠ 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [Fin.sum_univ_five]
  · rw [(Hub.charge_node _).1]; simp
  · rw [(Hub.charge_node _).2.1]; simp
  · simp
  · simp
  · simp [Fin.sum_univ_five]; norm_num
  · rw [(Hub.charge_node _).1]; simp
  · rw [(Hub.charge_node _).2.1]; simp
  · simp
  · simp

/-! ## 3. Charge counts on `Sixteen.Up` (`SlabAt 5 1`) and the fifth-power identity -/

theorem count_eq_rootCharge (w : Fin 5 → ℚ) (c : ℚ) :
    {v : Fin 8 → ℤ | v ∈ Sixteen.Up ∧ rootCharge w v = c}.ncard =
      (Sixteen.evens.filter (fun s => chQ w s = c)).card := by
  have himg : Sixteen.plusSet '' {v : Fin 8 → ℤ | v ∈ Sixteen.Up ∧ rootCharge w v = c} =
      ↑(Sixteen.evens.filter (fun s => chQ w s = c)) := by
    ext s
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter]
    constructor
    · rintro ⟨v, ⟨hv, hq⟩, rfl⟩
      exact ⟨(Sixteen.up_even_charge hv).2.1, hq⟩
    · rintro ⟨hs, hc⟩
      obtain ⟨v, hv, hp⟩ := Sixteen.up_surj s hs
      refine ⟨v, ⟨hv, ?_⟩, hp⟩
      unfold rootCharge
      rw [hp]
      exact hc
  have hinj : Set.InjOn Sixteen.plusSet {v : Fin 8 → ℤ | v ∈ Sixteen.Up ∧ rootCharge w v = c} :=
    fun v hv u hu h => Sixteen.plusSet_inj_up hv.1 hu.1 h
  rw [← hinj.ncard_image, himg, Set.ncard_coe_finset]

/-- Symmetry of the charge counts under `c ↦ -c` implies vanishing of the fifth-power sum. -/
theorem symm_implies_sum_fifth_zero (w : Fin 5 → ℚ)
    (hsymm : ∀ c : ℚ, {v ∈ Sixteen.Up | rootCharge w v = c}.ncard =
      {v ∈ Sixteen.Up | rootCharge w v = -c}.ncard) :
    ∑ s ∈ Sixteen.evens, (chQ w s) ^ 5 = 0 := by
  have hcnt : ∀ c : ℚ, (Sixteen.evens.filter (fun s => chQ w s = c)).card =
      (Sixteen.evens.filter (fun s => chQ w s = -c)).card := by
    intro c
    rw [← count_eq_rootCharge, ← count_eq_rootCharge]
    exact hsymm c
  let T : Finset ℚ := Sixteen.evens.image (chQ w) ∪ Sixteen.evens.image (fun s => -chQ w s)
  have hsum : ∑ s ∈ Sixteen.evens, (chQ w s) ^ 5 =
      ∑ c ∈ T, ((Sixteen.evens.filter (fun s => chQ w s = c)).card : ℚ) * c ^ 5 := by
    have hm : ∀ s ∈ Sixteen.evens, chQ w s ∈ T := fun s hs =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    rw [← Finset.sum_fiberwise_of_maps_to hm (fun s => (chQ w s) ^ 5)]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc ∑ s ∈ Sixteen.evens.filter (fun s => chQ w s = c), (chQ w s) ^ 5
        = ∑ _s ∈ Sixteen.evens.filter (fun s => chQ w s = c), c ^ 5 :=
            Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2]
      _ = ((Sixteen.evens.filter (fun s => chQ w s = c)).card : ℚ) * c ^ 5 := by
            simp [nsmul_eq_mul]
  have hneg : ∑ c ∈ T, ((Sixteen.evens.filter (fun s => chQ w s = c)).card : ℚ) * c ^ 5 =
      - ∑ c ∈ T, ((Sixteen.evens.filter (fun s => chQ w s = c)).card : ℚ) * c ^ 5 := by
    have hinv : ∀ c ∈ T, -c ∈ T := by
      intro c hc
      rcases Finset.mem_union.1 hc with h1 | h2
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h1
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
      · obtain ⟨s, hs, hsc⟩ := Finset.mem_image.1 h2
        have hsc' : -c = chQ w s := by linarith
        rw [hsc']
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    calc ∑ c ∈ T, ((Sixteen.evens.filter (fun s => chQ w s = c)).card : ℚ) * c ^ 5
        = ∑ c ∈ T, ((Sixteen.evens.filter (fun s => chQ w s = -c)).card : ℚ) * (-c) ^ 5 := by
            refine (Finset.sum_bij (fun c _ => -c) hinv (fun _ _ _ _ h => neg_inj.1 h)
              (fun c hc => ⟨-c, hinv c hc, neg_neg c⟩) (fun _ _ => rfl)).symm
      _ = - ∑ c ∈ T, ((Sixteen.evens.filter (fun s => chQ w s = c)).card : ℚ) * c ^ 5 := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← hcnt c]
            ring
  linarith

/-- Explicit fifth-power polynomial over the 16 states of `Sixteen.evens` under colour blindness,
tracelessness, and `w 3 = 1`. -/
theorem sum_fifth_formula (w : Fin 5 → ℚ) (hsum : ∑ a, w a = 0)
    (hcol0 : Hub.chargeOf w (node 0) = 0) (hcol2 : Hub.chargeOf w (node 2) = 0)
    (hnorm : w 3 = 1) :
    ∑ s ∈ Sixteen.evens, (chQ w s) ^ 5 = 60 * (w 0) ^ 3 * (3 * w 0 + 1) := by
  obtain ⟨c0, c2, _, _⟩ := Hub.charge_node w
  rw [c0] at hcol0
  rw [c2] at hcol2
  simp only [Fin.sum_univ_five] at hsum
  have hw1 : w 1 = w 0 := by linarith
  have hw2 : w 2 = w 0 := by linarith
  have hw4 : w 4 = -1 - 3 * w 0 := by linarith
  rw [sum_evens_eq]
  simp only [evensList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chQ]
  simp only [Finset.sum_empty, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2), Finset.sum_pair (by decide : (0 : Fin 5) ≠ 3),
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 4), Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3), Finset.sum_pair (by decide : (1 : Fin 5) ≠ 4),
    Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3), Finset.sum_pair (by decide : (2 : Fin 5) ≠ 4),
    Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
  have h3_0123 : ∑ a ∈ ({0, 1, 2, 3} : Finset (Fin 5)), w a = w 0 + w 1 + w 2 + w 3 := by
    simp [Finset.mem_insert, Finset.mem_singleton]; ring
  have h3_0124 : ∑ a ∈ ({0, 1, 2, 4} : Finset (Fin 5)), w a = w 0 + w 1 + w 2 + w 4 := by
    simp [Finset.mem_insert, Finset.mem_singleton]; ring
  have h3_0134 : ∑ a ∈ ({0, 1, 3, 4} : Finset (Fin 5)), w a = w 0 + w 1 + w 3 + w 4 := by
    simp [Finset.mem_insert, Finset.mem_singleton]; ring
  have h3_0234 : ∑ a ∈ ({0, 2, 3, 4} : Finset (Fin 5)), w a = w 0 + w 2 + w 3 + w 4 := by
    simp [Finset.mem_insert, Finset.mem_singleton]; ring
  have h3_1234 : ∑ a ∈ ({1, 2, 3, 4} : Finset (Fin 5)), w a = w 1 + w 2 + w 3 + w 4 := by
    simp [Finset.mem_insert, Finset.mem_singleton]; ring
  rw [h3_0123, h3_0124, h3_0134, h3_0234, h3_1234, hw1, hw2, hnorm, hw4]
  ring

/-! ## 4. Ties between `Hub.Qs`, `Sixteen.w5`, `Sixteen.q3`, and `Sixteen.charge_counts` -/

theorem Qs_eq_three_w5 (a : Fin 5) : 3 * Hub.Qs a = (Sixteen.w5 a : ℚ) := by
  rw [← Sixteen.Q3_is_w5]
  exact (Hub.whole_forms a).2.2.1

theorem chQ_Qs_eq_charge (s : Finset (Fin 5)) : 3 * chQ Hub.Qs s = (Sixteen.charge s : ℚ) := by
  unfold chQ Sixteen.charge Sixteen.ch
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun a _ => Qs_eq_three_w5 a

theorem rootCharge_Qs_eq_q3 {v : Fin 8 → ℤ} (hv : v ∈ Sixteen.Up) :
    3 * rootCharge Hub.Qs v = (Sixteen.q3 v : ℚ) := by
  unfold rootCharge
  rw [chQ_Qs_eq_charge, (Sixteen.up_even_charge hv).2.2]

theorem Qs_charge_counts :
    {v ∈ Sixteen.Up | rootCharge Hub.Qs v = 0}.ncard = 2 ∧
    {v ∈ Sixteen.Up | rootCharge Hub.Qs v = -2 / 3}.ncard = 3 ∧
    {v ∈ Sixteen.Up | rootCharge Hub.Qs v = 2 / 3}.ncard = 3 ∧
    {v ∈ Sixteen.Up | rootCharge Hub.Qs v = -1 / 3}.ncard = 3 ∧
    {v ∈ Sixteen.Up | rootCharge Hub.Qs v = 1 / 3}.ncard = 3 ∧
    {v ∈ Sixteen.Up | rootCharge Hub.Qs v = 1}.ncard = 1 ∧
    {v ∈ Sixteen.Up | rootCharge Hub.Qs v = -1}.ncard = 1 := by
  have heq : ∀ (c : ℚ) (z : ℤ), 3 * c = (z : ℚ) →
      {v ∈ Sixteen.Up | rootCharge Hub.Qs v = c}.ncard =
        (Sixteen.evens.filter (fun s => Sixteen.charge s = z)).card := by
    intro c z hcz
    rw [count_eq_rootCharge]
    congr 1
    ext s
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    have hc := chQ_Qs_eq_charge s
    constructor
    · intro h
      have : (Sixteen.charge s : ℚ) = (z : ℚ) := by linarith
      exact_mod_cast this
    · intro h
      have : (Sixteen.charge s : ℚ) = (z : ℚ) := by exact_mod_cast h
      linarith
  obtain ⟨c0, cm2, cp2, cm1, cp1, cp3, cm3⟩ := Sixteen.charge_counts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq 0 0 (by norm_num), c0]
  · rw [heq (-2 / 3) (-2) (by norm_num), cm2]
  · rw [heq (2 / 3) 2 (by norm_num), cp2]
  · rw [heq (-1 / 3) (-1) (by norm_num), cm1]
  · rw [heq (1 / 3) 1 (by norm_num), cp1]
  · rw [heq 1 3 (by norm_num), cp3]
  · rw [heq (-1) (-3) (by norm_num), cm3]

/-! ## 5. Collecting theorem -/

/-- **Electric charges forced on the sixteen (`CRY-013`).**
Without assuming `w 4 = 0`, any weight vector `w : Fin 5 → ℚ` that adds to zero (`hsum`), is
blind to the two colour nodes (`hcol0`, `hcol2`), is not blind to colour-vs-vacuum (`hcol_nz`),
gives a charge-conjugation symmetric spectrum on the sixteen roots `Sixteen.Up` (`hsymm`), and has
unit normalisation `w 3 = 1` (`hnorm`), necessarily has `w 4 = 0`, equals `Hub.Qs = Hub.T3s + Hub.Ys`
(with `3 * w = Sixteen.w5`), reproduces `Sixteen.q3 / 3` on every root of `Sixteen.Up`, and yields
the exact generation charge multiset `{0^2, ±(2/3)^3, ±(1/3)^3, ±1^1}`. -/
theorem charges_forced_on_the_sixteen (w : Fin 5 → ℚ)
    (hsum : ∑ a, w a = 0)
    (hcol0 : Hub.chargeOf w (node 0) = 0)
    (hcol2 : Hub.chargeOf w (node 2) = 0)
    (hcol_nz : w 0 ≠ 0)
    (hsymm : ∀ c : ℚ, {v ∈ Sixteen.Up | rootCharge w v = c}.ncard =
      {v ∈ Sixteen.Up | rootCharge w v = -c}.ncard)
    (hnorm : w 3 = 1) :
    w 4 = 0 ∧
    w = Hub.Qs ∧
    (∀ a, w a = Hub.T3s a + Hub.Ys a) ∧
    (∀ a, 3 * w a = (Sixteen.w5 a : ℚ)) ∧
    (∀ v ∈ Sixteen.Up, 3 * rootCharge w v = (Sixteen.q3 v : ℚ)) ∧
    ({v ∈ Sixteen.Up | rootCharge w v = 0}.ncard = 2 ∧
     {v ∈ Sixteen.Up | rootCharge w v = -2 / 3}.ncard = 3 ∧
     {v ∈ Sixteen.Up | rootCharge w v = 2 / 3}.ncard = 3 ∧
     {v ∈ Sixteen.Up | rootCharge w v = -1 / 3}.ncard = 3 ∧
     {v ∈ Sixteen.Up | rootCharge w v = 1 / 3}.ncard = 3 ∧
     {v ∈ Sixteen.Up | rootCharge w v = 1}.ncard = 1 ∧
     {v ∈ Sixteen.Up | rootCharge w v = -1}.ncard = 1) := by
  have h5_zero := symm_implies_sum_fifth_zero w hsymm
  rw [sum_fifth_formula w hsum hcol0 hcol2 hnorm] at h5_zero
  have hprod : w 0 ^ 3 * (3 * w 0 + 1) = 0 := by linarith
  have hw0_eq : w 0 = -1 / 3 := by
    rcases mul_eq_zero.1 hprod with hpow | hlin
    · exact absurd (by simpa using hpow) hcol_nz
    · linarith
  obtain ⟨c0, c2, _, _⟩ := Hub.charge_node w
  rw [c0] at hcol0
  rw [c2] at hcol2
  simp only [Fin.sum_univ_five] at hsum
  have hw4 : w 4 = 0 := by linarith
  have hw_eq : w = Hub.Qs := by
    funext a
    fin_cases a <;> simp [Hub.Qs] <;> linarith
  refine ⟨hw4, hw_eq, fun a => ?_, fun a => ?_, fun v hv => ?_, ?_⟩
  · rw [hw_eq]
    exact Hub.electric_is_sum.1 a
  · rw [hw_eq]
    exact Qs_eq_three_w5 a
  · rw [hw_eq]
    exact rootCharge_Qs_eq_q3 hv
  · rw [hw_eq]
    exact Qs_charge_counts

end Physics.Particles.ChargesForcedOnTheSixteen

#print axioms Physics.Particles.ChargesForcedOnTheSixteen.charges_forced_on_the_sixteen
