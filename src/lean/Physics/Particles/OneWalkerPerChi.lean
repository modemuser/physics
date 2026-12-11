import Mathlib
import Physics.Particles.Census
import Physics.Matter.MassKeepsCharge

/-!
# One walker per chi: the matter roots are two gauge orbits, and a mass joins across a (10,6) root

**Records:** CRY-838
**Shows:**
- `matter_roots_two_classes`: `Matter = Mplus ∪ Mminus`, disjoint, with 64 + 64 = 128 roots; `Mminus` is exactly the roots whose opposite lies in `Mplus`.
- `gauge_reflections_keep_the_classes`: every reflection in a root of `Gauge` maps `Mplus` to `Mplus` and `Mminus` to `Mminus`; the group they generate is transitive on `Mplus` (every `e` is reached from `e0`, in at most three reflection steps: `reach_three`, a breadth-first computation over the 64 roots) and on.
- `one_of_each_pair_and_gauge_closed`: a set `S` of matter roots that holds exactly one of `e`, `-e` for every matter root and is closed under those reflections is `Mplus` or `Mminus`.
- `mass_partner_is_a_higgs_root`: for `e1, e2 ∈ Mplus`: `e1 + e2 ≠ 0`; `e1 + e2` is a root iff `e1, e2` lie in different copies and `pr e1 e2 = -1`; a root sum lies in `Census.tens` (even node-6 coefficient, the (10,6)), so never a matter root; there are 960 ordered (480 unordered) pairs with a root sum.
**Does not show:**
- That a chi is a root with its opposite and carries ONE walker is the framework's definition (CRY-036, the naming of 28 Nov), not proven here; it is what makes "exactly one of `e`, `-e`" the hypothesis of 3.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.OneWalkerPerChi

open Matrix Physics.E8.Storeys Physics.E8.Ground Physics.Particles.Sixteen
open Physics.Particles.Families (Trip trip eight)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.Census (tens ones)
open Physics.Matter.MassKeepsCharge (qx H3q H8q)

abbrev V := Fin 8 → ℤ

/-! ## Definitions -/

def plusTrips : List Trip := [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]

theorem plusTrips_eq_lab : plusTrips = List.ofFn Physics.Particles.Families.lab := by decide

def gaugeTrips : List Trip := (0, 0, 0) :: ones

def plusL : List V := rl.filter fun v => decide (trip v ∈ plusTrips)
def gaugeL : List V := rl.filter fun v => decide (trip v ∈ gaugeTrips)

def Mplus : Set V := {v | IsRoot E8 v ∧ trip v ∈ plusTrips}
def Mminus : Set V := (fun v => -v) '' Mplus
def Matter : Set V := {v | IsRoot E8 v ∧ v 5 % 2 = 1}
def Gauge : Set V := {v | IsRoot E8 v ∧ trip v ∈ gaugeTrips}

def e0 : V := ![0, 0, 0, 0, 0, 1, 0, 0]

/-- The reflection of `v` in a root of the gauge subsystem. -/
def Step (v w : V) : Prop := ∃ r ∈ Gauge, w = refR r v
def Reaches : V → V → Prop := Relation.ReflTransGen Step

def pair5 (w : Fin 5 → ℤ) (v : V) : ℤ :=
  w 0 * sg v 0 + w 1 * sg v 1 + w 2 * sg v 2 + w 3 * sg v 3 + w 4 * sg v 4

theorem mem_rl {v : V} : IsRoot E8 v ↔ v ∈ rl := Physics.Particles.Families.mem_rl

theorem mem_plusL {v : V} : v ∈ plusL ↔ v ∈ Mplus := by
  simp [plusL, Mplus, List.mem_filter, mem_rl]

theorem mem_gaugeL {v : V} : v ∈ gaugeL ↔ v ∈ Gauge := by
  simp [gaugeL, Gauge, List.mem_filter, mem_rl]

theorem mem_Mminus {v : V} : v ∈ Mminus ↔ -v ∈ Mplus := by
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨-v, h, neg_neg v⟩

theorem neg_root {v : V} (h : IsRoot E8 v) : IsRoot E8 (-v) := h.neg cert8.diag

/-! ## 1. Two classes -/

theorem classes_check : ∀ v ∈ rl, (trip v ∈ eight ↔ (trip v ∈ plusTrips ∨ trip (-v) ∈ plusTrips)) ∧
    ¬ (trip v ∈ plusTrips ∧ trip (-v) ∈ plusTrips) := by decide +kernel

theorem matter_check : ∀ v ∈ rl, (v 5 % 2 = 1 ↔ trip v ∈ eight) := by decide +kernel

theorem matter_iff_eight {v : V} (h : IsRoot E8 v) : v 5 % 2 = 1 ↔ trip v ∈ eight :=
  matter_check v (mem_rl.1 h)

theorem plus_length : plusL.length = 64 := by decide +kernel
theorem matter_length : (rl.filter fun v => decide (v 5 % 2 = 1)).length = 128 := by decide +kernel

theorem Mplus_ncard : Mplus.ncard = 64 := by
  have := cert8.ncard_filter (fun v => trip v ∈ plusTrips)
  rw [plus_length.symm] at *
  exact this

theorem Matter_ncard : Matter.ncard = 128 := by
  have := cert8.ncard_filter (fun v => v 5 % 2 = 1)
  rw [matter_length] at this
  exact this

theorem Mminus_ncard : Mminus.ncard = 64 := by
  rw [Mminus, Set.ncard_image_of_injective _ neg_injective, Mplus_ncard]

/-- **(1) The 128 matter roots are two classes of 64: `Mplus` (the four copies) and its opposites.** -/
theorem matter_roots_two_classes :
    Matter = Mplus ∪ Mminus ∧ Disjoint Mplus Mminus ∧
    Mplus.ncard = 64 ∧ Mminus.ncard = 64 ∧ Matter.ncard = 128 := by
  refine ⟨?_, ?_, Mplus_ncard, Mminus_ncard, Matter_ncard⟩
  · ext v
    simp only [Matter, Set.mem_union, Set.mem_ofPred_eq, mem_Mminus, Mplus]
    constructor
    · rintro ⟨hr, h⟩
      have := (classes_check v (mem_rl.1 hr)).1.1 ((matter_iff_eight hr).1 h)
      rcases this with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨neg_root hr, h⟩
    · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
      · exact ⟨hr, (matter_iff_eight hr).2 ((classes_check v (mem_rl.1 hr)).1.2 (Or.inl h))⟩
      · have hr' : IsRoot E8 v := by simpa using neg_root hr
        exact ⟨hr', (matter_iff_eight hr').2 ((classes_check v (mem_rl.1 hr')).1.2 (Or.inr h))⟩
  · rw [Set.disjoint_left]
    intro v hv hv'
    rw [mem_Mminus] at hv'
    exact (classes_check v (mem_rl.1 hv.1)).2 ⟨hv.2, hv'.2⟩

/-! ## 2. The gauge reflections -/

theorem gauge_card : gaugeL.length = 52 := by decide +kernel

theorem Gauge_ncard : Gauge.ncard = 52 := by
  have := cert8.ncard_filter (fun v => trip v ∈ gaugeTrips)
  rw [show (rl.filter fun v => decide (trip v ∈ gaugeTrips)).length = 52 from gauge_card] at this
  exact this

/-- The gauge roots are exactly the roots with even node-6 coefficient outside the (10,6). -/
theorem gauge_is_even_not_ten : ∀ v ∈ rl, (trip v ∈ gaugeTrips ↔ (v 5 % 2 = 0 ∧ trip v ∉ tens)) := by
  decide +kernel

theorem refR_neg (r v : V) : refR r (-v) = -refR r v := by
  simp only [refR, pr, neg_dotProduct, neg_smul]; abel

theorem refR_invol : ∀ r ∈ gaugeL, ∀ v ∈ rl, refR r (refR r v) = v := by decide +kernel

theorem gauge_keeps_plus_check : ∀ r ∈ gaugeL, ∀ v ∈ plusL, refR r v ∈ plusL := by decide +kernel

theorem gauge_keeps_Mplus {r v : V} (hr : r ∈ Gauge) (hv : v ∈ Mplus) : refR r v ∈ Mplus :=
  mem_plusL.1 (gauge_keeps_plus_check r (mem_gaugeL.2 hr) v (mem_plusL.2 hv))

theorem gauge_keeps_Mminus {r v : V} (hr : r ∈ Gauge) (hv : v ∈ Mminus) : refR r v ∈ Mminus := by
  rw [mem_Mminus] at hv ⊢
  have := gauge_keeps_Mplus hr hv
  rw [refR_neg] at this
  exact this

def stepR (S : List V) : List V :=
  plusL.filter fun w => decide (w ∈ S) || gaugeL.any fun r => decide (refR r w ∈ S)

def reachR : ℕ → List V
  | 0 => [e0]
  | n + 1 => stepR (reachR n)

theorem reach_three : reachR 3 = plusL := by decide +kernel

theorem reachR_sound (n : ℕ) : ∀ w ∈ reachR n, Reaches e0 w := by
  induction n with
  | zero => intro w hw; simp [reachR] at hw; subst hw; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro w hw
    simp only [reachR, stepR, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true] at hw
    obtain ⟨hwp, h | ⟨r, hr, h⟩⟩ := hw
    · exact ih w h
    · have hw' : w ∈ rl := mem_rl.1 (mem_plusL.1 hwp).1
      have := refR_invol r hr w hw'
      refine Relation.ReflTransGen.tail (ih _ h) ⟨r, mem_gaugeL.1 hr, ?_⟩
      exact this.symm

theorem e0_mem : e0 ∈ Mplus := by
  rw [← mem_plusL, ← reach_three]
  decide +kernel

/-- Every member of `Mplus` is reached from `e0` by reflections in roots of `Gauge`. -/
theorem transitive_from_e0 : ∀ e ∈ Mplus, Reaches e0 e := by
  intro e he
  exact reachR_sound 3 e (by rw [reach_three]; exact mem_plusL.2 he)

theorem back_to_start {v w : V} (hv : v ∈ Mplus) (h : Reaches v w) : w ∈ Mplus ∧ Reaches w v := by
  induction h with
  | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
  | tail _ hs ih =>
    obtain ⟨hb, hback⟩ := ih
    obtain ⟨r, hr, rfl⟩ := hs
    refine ⟨gauge_keeps_Mplus hr hb, Relation.ReflTransGen.head ⟨r, hr, ?_⟩ hback⟩
    exact (refR_invol r (mem_gaugeL.2 hr) _ (mem_rl.1 hb.1)).symm

theorem transitive_Mplus : ∀ e ∈ Mplus, ∀ e' ∈ Mplus, Reaches e e' := by
  intro e he e' he'
  have h1 := (back_to_start e0_mem (transitive_from_e0 e he)).2
  exact h1.trans (transitive_from_e0 e' he')

theorem reaches_neg {v w : V} (h : Reaches v w) : Reaches (-v) (-w) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨r, hr, rfl⟩ := hs
    exact ih.tail ⟨r, hr, (refR_neg r _).symm⟩

theorem transitive_Mminus : ∀ e ∈ Mminus, ∀ e' ∈ Mminus, Reaches e e' := by
  intro e he e' he'
  rw [mem_Mminus] at he he'
  simpa using reaches_neg (transitive_Mplus _ he _ he')

/-- **(2) The reflections in the roots of D5 and A3 keep the two classes, and the group they generate
is transitive on each.** -/
theorem gauge_reflections_keep_the_classes :
    (∀ r ∈ Gauge, ∀ v ∈ Mplus, refR r v ∈ Mplus) ∧
    (∀ r ∈ Gauge, ∀ v ∈ Mminus, refR r v ∈ Mminus) ∧
    (∀ e ∈ Mplus, Reaches e0 e) ∧
    (∀ e ∈ Mplus, ∀ e' ∈ Mplus, Reaches e e') ∧
    (∀ e ∈ Mminus, ∀ e' ∈ Mminus, Reaches e e') :=
  ⟨fun _ hr _ hv => gauge_keeps_Mplus hr hv, fun _ hr _ hv => gauge_keeps_Mminus hr hv,
    transitive_from_e0, transitive_Mplus, transitive_Mminus⟩

/-! ## 3. One of each pair, closed under the gauge group -/

theorem reaches_closed {S : Set V} (hS : ∀ r ∈ Gauge, ∀ v ∈ S, refR r v ∈ S) {v w : V}
    (hv : v ∈ S) (h : Reaches v w) : w ∈ S := by
  induction h with
  | refl => exact hv
  | tail _ hs ih => obtain ⟨r, hr, rfl⟩ := hs; exact hS r hr _ ih

theorem one_of_each_pair_and_gauge_closed (S : Set V) (hsub : S ⊆ Matter)
    (hone : ∀ e ∈ Matter, (e ∈ S ∨ -e ∈ S) ∧ ¬ (e ∈ S ∧ -e ∈ S))
    (hclosed : ∀ r ∈ Gauge, ∀ v ∈ S, refR r v ∈ S) : S = Mplus ∨ S = Mminus := by
  have hM := matter_roots_two_classes.1
  have e0M : e0 ∈ Matter := by rw [hM]; exact Or.inl e0_mem
  by_cases h0 : e0 ∈ S
  · left
    have hP : Mplus ⊆ S := fun e he => reaches_closed hclosed h0 (transitive_from_e0 e he)
    refine Set.Subset.antisymm (fun v hv => ?_) hP
    have := hsub hv
    rw [hM] at this
    rcases this with h | h
    · exact h
    · exfalso
      have hn : -v ∈ Mplus := mem_Mminus.1 h
      exact (hone v (hsub hv)).2 ⟨hv, hP hn⟩
  · right
    have hn0 : -e0 ∈ S := ((hone e0 e0M).1).resolve_left h0
    have hm0 : -e0 ∈ Mminus := ⟨e0, e0_mem, rfl⟩
    have hP : Mminus ⊆ S := fun e he =>
      reaches_closed hclosed hn0 (transitive_Mminus _ hm0 e he)
    refine Set.Subset.antisymm (fun v hv => ?_) hP
    have := hsub hv
    rw [hM] at this
    rcases this with h | h
    · exfalso
      have hn : -v ∈ Mminus := ⟨v, h, rfl⟩
      exact (hone v (hsub hv)).2 ⟨hv, hP hn⟩
    · exact h

/-! ## 4. The mass partner is a Higgs-shaped root -/

/-- A vector as a list of its eight coordinates (cheap equality for the kernel). -/
def key (v : V) : List ℤ := List.ofFn v

/-- The sixty roots of the (10,6), as keys. -/
def tenK : List (List ℤ) := (rl.filter fun v => decide (trip v ∈ tens)).map key

theorem key_tenK {v : V} : key v ∈ tenK ↔ IsRoot E8 v ∧ trip v ∈ tens := by
  simp only [tenK, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_rl]
  constructor
  · rintro ⟨u, ⟨hu, ht⟩, h⟩
    have : u = v := List.ofFn_injective h
    subst this; exact ⟨hu, ht⟩
  · rintro ⟨hv, ht⟩; exact ⟨v, ⟨hv, ht⟩, rfl⟩

theorem pair_check : ∀ a ∈ plusL, ∀ b ∈ plusL, a + b ≠ 0 ∧
    ((trip a ≠ trip b ∧ pr a b = -1 ∧ key (a + b) ∈ tenK) ∨
     (¬ (trip a ≠ trip b ∧ pr a b = -1) ∧ pr (a + b) (a + b) ≠ 2)) := by decide +kernel

theorem root_norm : ∀ v ∈ rl, pr v v = 2 := by decide +kernel

theorem tens_even : ∀ t ∈ tens, t.1 % 2 = 0 := by decide
theorem tens_not_eight : ∀ t ∈ tens, t ∉ eight := by decide

/-- 960 ordered pairs, that is 480 unordered pairs, have a root sum. -/
theorem pairs_960 :
    ((plusL.product plusL).filter fun p => decide (trip p.1 ≠ trip p.2 ∧ pr p.1 p.2 = -1)).length
      = 960 := by decide +kernel

theorem sum_root_iff {a b : V} (ha : a ∈ Mplus) (hb : b ∈ Mplus) :
    IsRoot E8 (a + b) ↔ (trip a ≠ trip b ∧ pr a b = -1) := by
  obtain ⟨-, h | ⟨h1, h2⟩⟩ := pair_check a (mem_plusL.2 ha) b (mem_plusL.2 hb)
  · exact ⟨fun _ => ⟨h.1, h.2.1⟩, fun _ => (key_tenK.1 h.2.2).1⟩
  · constructor
    · intro hr; exact absurd (root_norm _ (mem_rl.1 hr)) h2
    · intro h; exact absurd h h1

theorem sum_root_in_tens {a b : V} (ha : a ∈ Mplus) (hb : b ∈ Mplus) (hr : IsRoot E8 (a + b)) :
    trip (a + b) ∈ tens ∧ (a + b) 5 % 2 = 0 := by
  obtain ⟨-, h | ⟨h1, h2⟩⟩ := pair_check a (mem_plusL.2 ha) b (mem_plusL.2 hb)
  · have := (key_tenK.1 h.2.2).2
    exact ⟨this, tens_even _ this⟩
  · exact absurd (root_norm _ (mem_rl.1 hr)) h2

theorem qx_H3 (v : V) : qx H3q v = (pair5 H3 v : ℚ) / 2 := by
  simp [qx, H3q, pair5, H3, Fin.sum_univ_five]; ring
theorem qx_H8 (v : V) : qx H8q v = (pair5 H8 v : ℚ) / 2 := by
  simp [qx, H8q, pair5, H8, Fin.sum_univ_five]; ring
theorem qx_Qs (v : V) : qx Physics.E8.Hub.Qs v = (pair5 Q3 v : ℚ) / 6 := by
  simp [qx, Physics.E8.Hub.Qs, pair5, Q3, Fin.sum_univ_five]; ring

/-- The conditions on the second member: in copy `t`, a root sum, colourless and neutral. -/
def Partner (e1 : V) (t : Trip) (e2 : V) : Prop :=
  IsRoot E8 e2 ∧ trip e2 = t ∧ IsRoot E8 (e1 + e2) ∧
    qx H3q (e1 + e2) = 0 ∧ qx H8q (e1 + e2) = 0 ∧ qx Physics.E8.Hub.Qs (e1 + e2) = 0

def partnerB (e1 : V) (t : Trip) (e2 : V) : Bool :=
  decide (trip e2 = t) && decide (pair5 H3 (e1 + e2) = 0) && decide (pair5 H8 (e1 + e2) = 0) &&
    decide (pair5 Q3 (e1 + e2) = 0) && decide (key (e1 + e2) ∈ tenK)

theorem partner_check : ∀ e1 ∈ plusL, ∀ t ∈ plusTrips, t ≠ trip e1 →
    (rl.filter (partnerB e1 t)).length = 1 ∧
    ∀ e2 ∈ rl, partnerB e1 t e2 = true → sg e2 = sg (massPair e1) := by decide +kernel

theorem partner_iff {e1 : V} (he1 : e1 ∈ Mplus) {t : Trip} (ht : t ∈ plusTrips) {e2 : V} :
    Partner e1 t e2 ↔ (e2 ∈ rl ∧ partnerB e1 t e2 = true) := by
  simp only [Partner, partnerB, mem_rl, qx_H3, qx_H8, qx_Qs, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have h2m : e2 ∈ Mplus := ⟨mem_rl.2 h1, by rw [h2]; exact ht⟩
    have hsum : IsRoot E8 (e1 + e2) := mem_rl.2 h3
    have htens := (sum_root_in_tens he1 h2m hsum).1
    refine ⟨h1, ⟨⟨⟨⟨h2, ?_⟩, ?_⟩, ?_⟩, key_tenK.2 ⟨hsum, htens⟩⟩⟩
    · have := h4; field_simp at this; exact_mod_cast this
    · have := h5; field_simp at this; exact_mod_cast this
    · have := h6; field_simp at this; exact_mod_cast this
  · rintro ⟨h1, ⟨⟨⟨⟨h2, h4⟩, h5⟩, h6⟩, h7⟩⟩
    refine ⟨h1, h2, (key_tenK.1 h7).1 |> mem_rl.1, ?_, ?_, ?_⟩ <;> simp [h4, h5, h6]

/-- **(4) The mass partner.** -/
theorem mass_partner_is_a_higgs_root :
    (∀ e1 ∈ Mplus, ∀ e2 ∈ Mplus, e1 + e2 ≠ 0 ∧
      (IsRoot E8 (e1 + e2) ↔ (trip e1 ≠ trip e2 ∧ pr e1 e2 = -1)) ∧
      (IsRoot E8 (e1 + e2) → trip (e1 + e2) ∈ tens ∧ (e1 + e2) 5 % 2 = 0 ∧
        ¬ (IsRoot E8 (e1 + e2) ∧ (e1 + e2) 5 % 2 = 1))) ∧
    ((plusL.product plusL).filter fun p => decide (trip p.1 ≠ trip p.2 ∧ pr p.1 p.2 = -1)).length
      = 960 ∧
    (∀ e1 ∈ Mplus, ∀ t ∈ plusTrips, t ≠ trip e1 →
      (∃! e2, Partner e1 t e2) ∧ ∀ e2, Partner e1 t e2 → sg e2 = sg (massPair e1)) := by
  refine ⟨fun e1 h1 e2 h2 => ⟨?_, sum_root_iff h1 h2, fun hr => ?_⟩, pairs_960, ?_⟩
  · exact (pair_check e1 (mem_plusL.2 h1) e2 (mem_plusL.2 h2)).1
  · obtain ⟨ht, he⟩ := sum_root_in_tens h1 h2 hr
    exact ⟨ht, he, fun ⟨_, h'⟩ => by omega⟩
  · intro e1 h1 t ht hne
    obtain ⟨hlen, hsg⟩ := partner_check e1 (mem_plusL.2 h1) t ht hne
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
    have hmem : ∀ x, x ∈ rl.filter (partnerB e1 t) ↔ x = a := by
      intro x; rw [ha]; simp
    refine ⟨⟨a, (partner_iff h1 ht).2 ?_, fun y hy => ?_⟩, fun e2 hp => ?_⟩
    · have := (hmem a).2 rfl
      simpa [List.mem_filter] using this
    · have := (partner_iff h1 ht).1 hy
      exact (hmem y).1 (by simpa [List.mem_filter] using this)
    · have := (partner_iff h1 ht).1 hp
      exact hsg e2 this.1 this.2

/-! ## Collected -/

theorem one_walker_per_chi_is_chiral :
    -- (1)
    (Matter = Mplus ∪ Mminus ∧ Disjoint Mplus Mminus ∧
      Mplus.ncard = 64 ∧ Mminus.ncard = 64 ∧ Matter.ncard = 128) ∧
    -- (2)
    ((∀ r ∈ Gauge, ∀ v ∈ Mplus, refR r v ∈ Mplus) ∧
      (∀ r ∈ Gauge, ∀ v ∈ Mminus, refR r v ∈ Mminus) ∧
      (∀ e ∈ Mplus, Reaches e0 e) ∧
      (∀ e ∈ Mplus, ∀ e' ∈ Mplus, Reaches e e') ∧
      (∀ e ∈ Mminus, ∀ e' ∈ Mminus, Reaches e e')) ∧
    -- (3)
    (∀ S : Set V, S ⊆ Matter → (∀ e ∈ Matter, (e ∈ S ∨ -e ∈ S) ∧ ¬ (e ∈ S ∧ -e ∈ S)) →
      (∀ r ∈ Gauge, ∀ v ∈ S, refR r v ∈ S) → S = Mplus ∨ S = Mminus) ∧
    -- (4)
    (∀ e1 ∈ Mplus, ∀ e2 ∈ Mplus, e1 + e2 ≠ 0 ∧
      (IsRoot E8 (e1 + e2) ↔ (trip e1 ≠ trip e2 ∧ pr e1 e2 = -1)) ∧
      (IsRoot E8 (e1 + e2) → trip (e1 + e2) ∈ tens ∧ (e1 + e2) 5 % 2 = 0 ∧
        ¬ (IsRoot E8 (e1 + e2) ∧ (e1 + e2) 5 % 2 = 1))) ∧
    (∀ e1 ∈ Mplus, ∀ t ∈ plusTrips, t ≠ trip e1 →
      (∃! e2, Partner e1 t e2) ∧ ∀ e2, Partner e1 t e2 → sg e2 = sg (massPair e1)) :=
  ⟨matter_roots_two_classes, gauge_reflections_keep_the_classes,
    fun S h1 h2 h3 => one_of_each_pair_and_gauge_closed S h1 h2 h3,
    mass_partner_is_a_higgs_root.1, mass_partner_is_a_higgs_root.2.2⟩

#print axioms one_walker_per_chi_is_chiral

end Physics.Particles.OneWalkerPerChi
