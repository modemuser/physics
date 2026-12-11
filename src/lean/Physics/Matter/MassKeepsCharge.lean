import Mathlib
import Physics.Particles.Sixteen
import Physics.E8.Hub
import Physics.Particles.ChargesForcedOnTheSixteen

/-!
# What a mass keeps: the pairing of the sixteen keeps colour and electric charge, not hypercharge

**Records:** CRY-827
**Shows:**
- `massPair_flips_first_four`: for `v ∈ Up`, `sg (massPair v) = (-s0, -s1, -s2, -s3, s4)`, hence `sg v + sg (massPair v) = (0, 0, 0, 0, 2 s4)` (`sg_sum_massPair`).
- `mass_keeps_iff`: for every `w : Fin 5 → ℚ`: `(∀ v ∈ Up, qx w v + qx w (massPair v) = 0) ↔ w 4 = 0`; more exactly `qx w v + qx w (massPair v) = w 4 * sg v 4` (`qx_pair`).
- `named_charges`: colour (`H3`, `H8`), electric charge `Qs` and `BL` are kept; hypercharge `Ys` and weak `T3s` are not (the sum is `±1/2` on every member of the sixteen).
- `mass_pairing_unique`: for `v ∈ Up`, `massPair v` is the one `u ∈ Up` with colour opposite (`H3`, `H8` negated), electric charge opposite (`Qs` negated) and the hand flipped (`sg3 * sg4` negated); `massPair_unique_map`: any map of `Up` that does this at every point is `massPair` on `Up` (bijectivity is not even.
- `higgs_weight`: `qx w v + qx w (massPair v)` for `w` colour, `Qs` is 0, for `T3s` it is `+1/2` if `v` is up-type and `-1/2` if down-type (for `Ys`: `-1/2`, `+1/2`). All in `what_a_mass_keeps`.
**Does not show:**
- No Higgs field, no vev, no scalar, no dynamics; no walk (the join with the walk is run 1773 section D, numeric); the CONJUGATE READING is a put-in (CRY-013's convention: the sixteen is all left-handed Weyl fields, right-handed ones are conjugates, so "kept" means the two charges ADD to nothing; under the naive.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.MassKeepsCharge

open Matrix Physics.E8.Storeys Physics.E8.Ground Physics.Particles.Sixteen

/-! ## Definitions -/

/-- The linear charge of weight `w` on the five slot values `sg / 2 = ±1/2`. -/
def qx (w : Fin 5 → ℚ) (v : Fin 8 → ℤ) : ℚ := (1 / 2) * ∑ a, w a * (sg v a : ℚ)

/-- Baryon minus lepton number as a weight (read off run 1773, table A). -/
def BL : Fin 5 → ℚ := ![-2 / 3, -2 / 3, -2 / 3, 0, 0]

/-- Up-type members: no plus on slot 4 (`u_L, u^c, nu_L, nu^c`). -/
def upType (v : Fin 8 → ℤ) : Prop := sg v 4 = -1

/-- The integer colour weights as rational weights. -/
def H3q : Fin 5 → ℚ := fun a => (H3 a : ℚ)
def H8q : Fin 5 → ℚ := fun a => (H8 a : ℚ)

/-! ## 1. The five signs of the mass pairing -/

theorem massPair_flips_first_four {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    sg (massPair v) 0 = - sg v 0 ∧ sg (massPair v) 1 = - sg v 1 ∧
    sg (massPair v) 2 = - sg v 2 ∧ sg (massPair v) 3 = - sg v 3 ∧
    sg (massPair v) 4 = sg v 4 := by
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  have key : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 → w 6 = 0 → w 7 = 0 →
      sg (massPair w) 0 = - sg w 0 ∧ sg (massPair w) 1 = - sg w 1 ∧
      sg (massPair w) 2 = - sg w 2 ∧ sg (massPair w) 3 = - sg w 3 ∧
      sg (massPair w) 4 = sg w 4 := by decide +kernel
  exact key v (cert8.mem_rootList.1 hr) h5 h6 h7

theorem sg_sum_massPair {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    sg v 0 + sg (massPair v) 0 = 0 ∧ sg v 1 + sg (massPair v) 1 = 0 ∧
    sg v 2 + sg (massPair v) 2 = 0 ∧ sg v 3 + sg (massPair v) 3 = 0 ∧
    sg v 4 + sg (massPair v) 4 = 2 * sg v 4 := by
  obtain ⟨a, b, c, d, e⟩ := massPair_flips_first_four hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 2. Which linear charges are kept -/

theorem qx_pair (w : Fin 5 → ℚ) {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    qx w v + qx w (massPair v) = w 4 * (sg v 4 : ℚ) := by
  obtain ⟨a, b, c, d, e⟩ := massPair_flips_first_four hv
  simp only [qx, Fin.sum_univ_five, a, b, c, d, e]
  push_cast
  ring

theorem up_nonempty : ∃ v, v ∈ Up := by
  obtain ⟨v, hv, _⟩ := up_surj ∅ (by decide)
  exact ⟨v, hv⟩

theorem sg4_ne_zero {v : Fin 8 → ℤ} (hv : v ∈ Up) : (sg v 4 : ℚ) ≠ 0 := by
  rcases (up_even_charge hv).1 4 with h | h <;> simp [h]

/-- **A mass keeps exactly the charges with nothing on slot 4.** -/
theorem mass_keeps_iff (w : Fin 5 → ℚ) :
    (∀ v ∈ Up, qx w v + qx w (massPair v) = 0) ↔ w 4 = 0 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := up_nonempty
    have := h v hv
    rw [qx_pair w hv] at this
    exact (mul_eq_zero.1 this).resolve_right (sg4_ne_zero hv)
  · intro h v hv
    rw [qx_pair w hv, h, zero_mul]

/-! ## 3. The tower's charges -/

theorem BL_values {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    qx BL v = 1 ∨ qx BL v = 1 / 3 ∨ qx BL v = -1 / 3 ∨ qx BL v = -1 := by
  have hs := (up_even_charge hv).1
  simp only [qx, BL, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons]
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
    simp [h0, h1, h2] <;> norm_num

theorem rootCharge_eq_qx (w : Fin 5 → ℚ) {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    Physics.Particles.ChargesForcedOnTheSixteen.rootCharge w v = qx w v + (∑ a, w a) / 2 := by
  have hs := (up_even_charge hv).1
  simp only [Physics.Particles.ChargesForcedOnTheSixteen.rootCharge,
    Physics.Particles.ChargesForcedOnTheSixteen.chQ, plusSet, Finset.sum_filter, qx,
    Fin.sum_univ_five]
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
    rcases hs 3 with h3 | h3 <;> rcases hs 4 with h4 | h4 <;> simp [h0, h1, h2, h3, h4] <;> ring

theorem named_charges :
    -- kept
    (∀ v ∈ Up, qx H3q v + qx H3q (massPair v) = 0) ∧
    (∀ v ∈ Up, qx H8q v + qx H8q (massPair v) = 0) ∧
    (∀ v ∈ Up, qx Physics.E8.Hub.Qs v + qx Physics.E8.Hub.Qs (massPair v) = 0) ∧
    (∀ v ∈ Up, qx BL v + qx BL (massPair v) = 0) ∧
    -- not kept: the sum is +-1/2 on every member
    (∀ v ∈ Up, qx Physics.E8.Hub.Ys v + qx Physics.E8.Hub.Ys (massPair v) = (1 / 2) * (sg v 4 : ℚ)) ∧
    (∀ v ∈ Up, qx Physics.E8.Hub.T3s v + qx Physics.E8.Hub.T3s (massPair v) = -(1 / 2) * (sg v 4 : ℚ)) ∧
    ¬ (∀ v ∈ Up, qx Physics.E8.Hub.Ys v + qx Physics.E8.Hub.Ys (massPair v) = 0) ∧
    ¬ (∀ v ∈ Up, qx Physics.E8.Hub.T3s v + qx Physics.E8.Hub.T3s (massPair v) = 0) := by
  refine ⟨(mass_keeps_iff _).2 (by simp [H3q, H3]),
    (mass_keeps_iff _).2 (by simp [H8q, H8]),
    (mass_keeps_iff _).2 (by simp [Physics.E8.Hub.Qs]),
    (mass_keeps_iff _).2 (by simp [BL]),
    fun v hv => by rw [qx_pair _ hv]; simp [Physics.E8.Hub.Ys],
    fun v hv => by rw [qx_pair _ hv]; simp [Physics.E8.Hub.T3s]; ring,
    fun h => ?_, fun h => ?_⟩
  · have := (mass_keeps_iff Physics.E8.Hub.Ys).1 h
    simp [Physics.E8.Hub.Ys] at this
  · have := (mass_keeps_iff Physics.E8.Hub.T3s).1 h
    simp [Physics.E8.Hub.T3s] at this

/-! ## 4. Uniqueness of the pairing -/

/-- The conditions: colour opposite (`H3`, `H8` negated), electric charge negated, hand flipped. -/
def Pairing (v u : Fin 8 → ℤ) : Prop :=
  qx H3q u = - qx H3q v ∧ qx H8q u = - qx H8q v ∧ qx Physics.E8.Hub.Qs u = - qx Physics.E8.Hub.Qs v ∧
    sg u 3 * sg u 4 = - (sg v 3 * sg v 4)

theorem massPair_pairing {v : Fin 8 → ℤ} (hv : v ∈ Up) : Pairing v (massPair v) := by
  obtain ⟨a, b, c, d, e⟩ := massPair_flips_first_four hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [qx, H3q, H3, Fin.sum_univ_five, a, b, c, d, e]; simp; push_cast; ring
  · simp only [qx, H8q, H8, Fin.sum_univ_five, a, b, c, d, e]; simp; push_cast; ring
  · simp only [qx, Physics.E8.Hub.Qs, Fin.sum_univ_five, a, b, c, d, e]; simp; push_cast; ring
  · rw [d, e]; ring

theorem pairing_int :
    ∀ v ∈ rootList (k := 8) P8, v 5 = 1 → v 6 = 0 → v 7 = 0 →
    ∀ u ∈ rootList (k := 8) P8, u 5 = 1 → u 6 = 0 → u 7 = 0 →
    sg u 0 - sg u 1 = -(sg v 0 - sg v 1) →
    sg u 0 + sg u 1 - 2 * sg u 2 = -(sg v 0 + sg v 1 - 2 * sg v 2) →
    -(sg u 0 + sg u 1 + sg u 2) + 3 * sg u 3 = -(-(sg v 0 + sg v 1 + sg v 2) + 3 * sg v 3) →
    sg u 3 * sg u 4 = -(sg v 3 * sg v 4) → u = massPair v := by
  decide +kernel

/-- **Unique pairing.** For `v ∈ Up` the partner with colour opposite, electric charge opposite and
the hand flipped is `massPair v`, and only it. -/
theorem mass_pairing_unique {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    massPair v ∈ Up ∧ Pairing v (massPair v) ∧ ∀ u ∈ Up, Pairing v u → u = massPair v := by
  refine ⟨(massPair_on_up hv).1, massPair_pairing hv, ?_⟩
  intro u hu ⟨h1, h2, h3, h4⟩
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  obtain ⟨hr', h5', h6', h7'⟩ := mem_Up.1 hu
  simp only [qx, H3q, H3, H8q, H8, Physics.E8.Hub.Qs, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons] at h1 h2 h3
  apply pairing_int v (cert8.mem_rootList.1 hr) h5 h6 h7 u (cert8.mem_rootList.1 hr') h5' h6' h7'
  · have : ((sg u 0 - sg u 1 : ℤ) : ℚ) = ((-(sg v 0 - sg v 1) : ℤ) : ℚ) := by
      push_cast; simp at h1; linarith
    exact_mod_cast this
  · have : ((sg u 0 + sg u 1 - 2 * sg u 2 : ℤ) : ℚ) =
        ((-(sg v 0 + sg v 1 - 2 * sg v 2) : ℤ) : ℚ) := by
      push_cast; simp at h2; linarith
    exact_mod_cast this
  · have : ((-(sg u 0 + sg u 1 + sg u 2) + 3 * sg u 3 : ℤ) : ℚ) =
        ((-(-(sg v 0 + sg v 1 + sg v 2) + 3 * sg v 3) : ℤ) : ℚ) := by
      push_cast; simp at h3; linarith
    exact_mod_cast this
  · exact h4

/-- Any map that, at every point of `Up`, lands in `Up` with `Pairing` is `massPair` on `Up`. -/
theorem massPair_unique_map (P : (Fin 8 → ℤ) → (Fin 8 → ℤ))
    (hP : ∀ v ∈ Up, P v ∈ Up ∧ Pairing v (P v)) : ∀ v ∈ Up, P v = massPair v :=
  fun v hv => (mass_pairing_unique hv).2.2 _ (hP v hv).1 (hP v hv).2

/-! ## 5. The weight of the mass term -/

theorem higgs_weight {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    (∀ a, sg v a + sg (massPair v) a = if a = 4 then 2 * sg v 4 else 0) ∧
    qx H3q v + qx H3q (massPair v) = 0 ∧ qx H8q v + qx H8q (massPair v) = 0 ∧
    qx Physics.E8.Hub.Qs v + qx Physics.E8.Hub.Qs (massPair v) = 0 ∧
    (upType v → qx Physics.E8.Hub.T3s v + qx Physics.E8.Hub.T3s (massPair v) = 1 / 2) ∧
    (¬ upType v → qx Physics.E8.Hub.T3s v + qx Physics.E8.Hub.T3s (massPair v) = -1 / 2) ∧
    (upType v → qx Physics.E8.Hub.Ys v + qx Physics.E8.Hub.Ys (massPair v) = -1 / 2) ∧
    (¬ upType v → qx Physics.E8.Hub.Ys v + qx Physics.E8.Hub.Ys (massPair v) = 1 / 2) := by
  have hs : sg v 4 = 1 ∨ sg v 4 = -1 := (up_even_charge hv).1 4
  obtain ⟨s0, s1, s2, s3, s4⟩ := sg_sum_massPair hv
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases a <;> simp <;> omega
  · rw [qx_pair _ hv]; simp [H3q, H3]
  · rw [qx_pair _ hv]; simp [H8q, H8]
  · rw [qx_pair _ hv]; simp [Physics.E8.Hub.Qs]
  · intro h; rw [qx_pair _ hv]; simp only [upType] at h; simp [Physics.E8.Hub.T3s, h]; norm_num
  · intro h; rw [qx_pair _ hv]; simp only [upType] at h
    have : sg v 4 = 1 := by omega
    simp [Physics.E8.Hub.T3s, this]
  · intro h; rw [qx_pair _ hv]; simp only [upType] at h; simp [Physics.E8.Hub.Ys, h]; norm_num
  · intro h; rw [qx_pair _ hv]; simp only [upType] at h
    have : sg v 4 = 1 := by omega
    simp [Physics.E8.Hub.Ys, this]

/-! ## Collected -/

theorem what_a_mass_keeps :
    -- (1)
    (∀ v ∈ Up, sg (massPair v) 0 = - sg v 0 ∧ sg (massPair v) 1 = - sg v 1 ∧
      sg (massPair v) 2 = - sg v 2 ∧ sg (massPair v) 3 = - sg v 3 ∧
      sg (massPair v) 4 = sg v 4) ∧
    -- (2)
    (∀ w : Fin 5 → ℚ, (∀ v ∈ Up, qx w v + qx w (massPair v) = 0) ↔ w 4 = 0) ∧
    -- (3)
    (∀ v ∈ Up, qx H3q v + qx H3q (massPair v) = 0) ∧
    (∀ v ∈ Up, qx Physics.E8.Hub.Qs v + qx Physics.E8.Hub.Qs (massPair v) = 0) ∧
    (∀ v ∈ Up, qx BL v + qx BL (massPair v) = 0) ∧
    ¬ (∀ v ∈ Up, qx Physics.E8.Hub.Ys v + qx Physics.E8.Hub.Ys (massPair v) = 0) ∧
    ¬ (∀ v ∈ Up, qx Physics.E8.Hub.T3s v + qx Physics.E8.Hub.T3s (massPair v) = 0) ∧
    -- (4)
    (∀ v ∈ Up, massPair v ∈ Up ∧ Pairing v (massPair v) ∧
      ∀ u ∈ Up, Pairing v u → u = massPair v) ∧
    -- (5)
    (∀ v ∈ Up, (upType v → qx Physics.E8.Hub.T3s v + qx Physics.E8.Hub.T3s (massPair v) = 1 / 2) ∧
      (¬ upType v → qx Physics.E8.Hub.T3s v + qx Physics.E8.Hub.T3s (massPair v) = -1 / 2)) :=
  ⟨fun _ hv => massPair_flips_first_four hv, mass_keeps_iff,
    named_charges.1, named_charges.2.2.1, named_charges.2.2.2.1,
    named_charges.2.2.2.2.2.2.1, named_charges.2.2.2.2.2.2.2,
    fun _ hv => mass_pairing_unique hv,
    fun _ hv => ⟨(higgs_weight hv).2.2.2.2.1, (higgs_weight hv).2.2.2.2.2.1⟩⟩

#print axioms what_a_mass_keeps

end Physics.Matter.MassKeepsCharge
