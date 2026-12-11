import Physics.E8.Ground

/-!
# Step E5 to E6: slab 6 as one generation, the anomaly sums, the mass pairing

**Records:** CRY-013, CRY-014, CRY-109, CRY-150, CRY-625, CRY-628, CRY-629
**Shows:**
- Shown (all by finite checks, `decide +kernel` over the 240 certified roots, or `decide` over the 32 choices among five unless said).**
- `up_bijOn`: `plusSet` is a bijection from `Up` (16 roots) onto `evens` (the 16 even choices among five); every `sg v i` is ±1 on `Up`; the charge `q3` (a sum of ceilings, put in) is the sum of the weights `w5` over the choice (`up_even_charge`, `up_surj`, `plusSet_inj_up`).
- `down_is_odd`: for a root in `Up` the negative root has plus set the complement.
- `sixteen_sums`, `five_alone`: the anomaly sums vanish over the sixteen, and the cubic and mixed ones do not over the five single slots (restated from `AnomalySums`; weights put in).
- `unique_flip`, `pairs_iff`, `flip_is_mirror_then_not`, `partner_charge`: the mass pairing of `MassPairing`, restated: with weights adding to nothing and charge nought on slot `k` only, the one flip that pairs the sixteen with charge nought is "everything but `k`"; for the map's weights it is the flip of slots 0, 1, 2,.
**Does not show:**
- That `q3` (weights 3, -4, 3 on the ceilings of nodes 2, 4, 5) is electric charge or anything physical; that the five slots, three alike and two apart, are colour and weak (put in: nodes 1 and 3 colour, node 2 weak, the model's reading); a mass term, a scalar or a Higgs bit on slot 4 (the model's own open: "still set.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.Sixteen

open Matrix Physics.E8.Storeys Physics.E8.Ground
open scoped symmDiff

/-! ## §1 The five slots (duplicates `ComplementCharge`, `HubCount`, `AnomalySums`) -/

/-- The even choices among five slots. -/
def evens : Finset (Finset (Fin 5)) :=
  (Finset.univ : Finset (Fin 5)).powerset.filter (fun s => s.card % 2 = 0)

/-- Three times the charge of each slot. Put in (MAT-055). -/
def w5 : Fin 5 → ℤ := ![-1, -1, -1, 3, 0]

/-- The charge of a choice under a weight `f`. -/
def ch (f : Fin 5 → ℤ) (s : Finset (Fin 5)) : ℤ := ∑ a ∈ s, f a

/-- The charge in thirds of a choice. -/
def charge (s : Finset (Fin 5)) : ℤ := ch w5 s

theorem evens_card : evens.card = 16 := by decide

/-! ## §2 The sixteen roots of slab 6 are the even choices among five -/

/-- Five signs: twice the pairing of a root with the five directions of D5 (nodes 1 to 5), written
as differences of five signs. They use the coefficients of nodes 1 to 6 only. (Duplicates
`FamiliesCount.sg`.) -/
def sg (v : Fin 8 → ℤ) : Fin 5 → ℤ :=
  ![2 * v 0 - v 5, -2 * v 0 + 2 * v 2 - v 5, -2 * v 2 + 2 * v 3 - v 5,
    2 * v 1 - 2 * v 3 + 2 * v 4 - v 5, -2 * v 1 + 2 * v 4 - v 5]

/-- The slots whose sign is plus. -/
def plusSet (v : Fin 8 → ℤ) : Finset (Fin 5) := Finset.univ.filter fun i => sg v i = 1

/-- The charge in thirds as a sum of ceilings: 3 on step 1 (node 2), -4 on step 3 (node 4), 3 on
step 4 (node 5). PUT IN, as `FamiliesCount.q3` (there as the same linear form of the
coefficients). -/
def q3 (v : Fin 8 → ℤ) : ℤ := 3 * ceiling 1 v - 4 * ceiling 3 v + 3 * ceiling 4 v

/-- The half of slab 6 that goes up (ceiling of step 5 equal to +1): the sixteen. -/
def Up : Set (Fin 8 → ℤ) := SlabAt 5 1

/-- The half going down. -/
def Down : Set (Fin 8 → ℤ) := SlabAt 5 (-1)

theorem mem_Up {v : Fin 8 → ℤ} :
    v ∈ Up ↔ IsRoot E8 v ∧ v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0 := by
  rw [Up, mem_slabAt]
  constructor
  · rintro ⟨⟨hv, hs⟩, hc⟩
    exact ⟨hv, hc, hs 6 (by decide), hs 7 (by decide)⟩
  · rintro ⟨hv, h5, h6, h7⟩
    refine ⟨⟨hv, fun j hj => ?_⟩, h5⟩
    have hj' : 6 ≤ (j : ℕ) := by simpa using hj
    fin_cases j <;> simp_all

theorem mem_Down {v : Fin 8 → ℤ} :
    v ∈ Down ↔ IsRoot E8 v ∧ v 5 = -1 ∧ v 6 = 0 ∧ v 7 = 0 := by
  rw [Down, mem_slabAt]
  constructor
  · rintro ⟨⟨hv, hs⟩, hc⟩
    exact ⟨hv, hc, hs 6 (by decide), hs 7 (by decide)⟩
  · rintro ⟨hv, h5, h6, h7⟩
    refine ⟨⟨hv, fun j hj => ?_⟩, h5⟩
    have hj' : 6 ≤ (j : ℕ) := by simpa using hj
    fin_cases j <;> simp_all

/-- **The sixteen are the even choices among five, with the charge read off the root.** On `Up`
every sign is ±1, the plus signs are even in number, and `q3` is the sum of the weights over them. -/
theorem up_even_charge {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    (∀ i, sg v i = 1 ∨ sg v i = -1) ∧ plusSet v ∈ evens ∧ q3 v = charge (plusSet v) := by
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  have key : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 → w 6 = 0 → w 7 = 0 →
      (∀ i, sg w i = 1 ∨ sg w i = -1) ∧ plusSet w ∈ evens ∧ q3 w = charge (plusSet w) := by
    decide +kernel
  exact key v (cert8.mem_rootList.1 hr) h5 h6 h7

/-- Different roots of `Up` have different plus sets. -/
theorem plusSet_inj_up {v w : Fin 8 → ℤ} (hv : v ∈ Up) (hw : w ∈ Up)
    (h : plusSet v = plusSet w) : v = w := by
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  obtain ⟨hr', h5', h6', h7'⟩ := mem_Up.1 hw
  have key : ∀ a ∈ rootList (k := 8) P8, ∀ b ∈ rootList (k := 8) P8,
      a 5 = 1 → a 6 = 0 → a 7 = 0 → b 5 = 1 → b 6 = 0 → b 7 = 0 →
      plusSet a = plusSet b → a = b := by
    decide +kernel
  exact key v (cert8.mem_rootList.1 hr) w (cert8.mem_rootList.1 hr') h5 h6 h7 h5' h6' h7' h

/-- Every even choice among five is the plus set of a root of `Up`. -/
theorem up_surj : ∀ s ∈ evens, ∃ v ∈ Up, plusSet v = s := by
  have key : ∀ s ∈ evens, ∃ w ∈ rootList (k := 8) P8,
      w 5 = 1 ∧ w 6 = 0 ∧ w 7 = 0 ∧ plusSet w = s := by
    decide +kernel
  intro s hs
  obtain ⟨w, hw, h5, h6, h7, hp⟩ := key s hs
  exact ⟨w, mem_Up.2 ⟨cert8.mem_rootList.2 hw, h5, h6, h7⟩, hp⟩

/-- **The bijection.** `plusSet` carries the sixteen roots of `Up` one to one onto the sixteen
even choices among five. -/
theorem up_bijOn : Set.BijOn plusSet Up (↑evens : Set (Finset (Fin 5))) := by
  refine ⟨fun v hv => ?_, fun v hv w hw h => plusSet_inj_up hv hw h, fun s hs => ?_⟩
  · exact (up_even_charge hv).2.1
  · obtain ⟨v, hv, hp⟩ := up_surj s hs
    exact ⟨v, hv, hp⟩

/-- **The half going down is the odd choices**: the negative of a root of `Up` has the complement
as its plus set (the mirror slab is the sixteen turned round). -/
theorem down_is_odd {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    -v ∈ Down ∧ plusSet (-v) = (plusSet v)ᶜ ∧ (plusSet (-v)).card % 2 = 1 := by
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  have key : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 → w 6 = 0 → w 7 = 0 →
      -w ∈ rootList (k := 8) P8 ∧ plusSet (-w) = (plusSet w)ᶜ ∧
        (plusSet (-w)).card % 2 = 1 := by
    decide +kernel
  obtain ⟨k1, k2, k3⟩ := key v (cert8.mem_rootList.1 hr) h5 h6 h7
  exact ⟨mem_Down.2 ⟨cert8.mem_rootList.2 k1, by simp [h5], by simp [h6], by simp [h7]⟩, k2, k3⟩

/-- Twice the charge in thirds of the sixteen: the table of the sixteen charges, as the multiset
over the roots of `Up` (counted: 1, 3, 3, 3, 3, 1, 1, 1 of the charges 0, -2, 2, -1, ... see
`charge_counts`). -/
theorem charge_counts :
    (evens.filter (fun s => charge s = 0)).card = 2 ∧ (evens.filter (fun s => charge s = -2)).card = 3 ∧
    (evens.filter (fun s => charge s = 2)).card = 3 ∧ (evens.filter (fun s => charge s = -1)).card = 3 ∧
    (evens.filter (fun s => charge s = 1)).card = 3 ∧ (evens.filter (fun s => charge s = 3)).card = 1 ∧
    (evens.filter (fun s => charge s = -3)).card = 1 := by
  decide

/-! ## §3 The anomaly sums over the sixteen (restated from `AnomalySums`) -/

/-- Scaled charges: `3Q`, `6Y`, `2 T₃`, and two colour weights, on the five slots. Put in. -/
def Q3 : Fin 5 → ℤ := ![-1, -1, -1, 3, 0]
def Y6 : Fin 5 → ℤ := ![-2, -2, -2, 3, 3]
def T2 : Fin 5 → ℤ := ![0, 0, 0, 1, -1]
def H3 : Fin 5 → ℤ := ![1, -1, 0, 0, 0]
def H8 : Fin 5 → ℤ := ![1, 1, -2, 0, 0]

/-- `Q3` is the weight `w5` of the charge. -/
theorem Q3_is_w5 : Q3 = w5 := rfl

/-- `Q = T₃ + Y` in these units. -/
theorem two_Q3 : ∀ a, 2 * Q3 a = 3 * T2 a + Y6 a := by
  intro a; fin_cases a <;> simp [Q3, T2, Y6]

/-- **The sums over the sixteen.** Electric charge, hypercharge, weak isospin, colour, and their
mixed sums: every one vanishes. -/
theorem sixteen_sums :
    ∑ s ∈ evens, ch Q3 s = 0 ∧ ∑ s ∈ evens, ch Q3 s ^ 3 = 0 ∧
    ∑ s ∈ evens, ch Y6 s = 0 ∧ ∑ s ∈ evens, ch Y6 s ^ 3 = 0 ∧
    ∑ s ∈ evens, ch T2 s = 0 ∧ ∑ s ∈ evens, ch T2 s ^ 3 = 0 ∧
    ∑ s ∈ evens, ch T2 s ^ 2 * ch Y6 s = 0 ∧ ∑ s ∈ evens, ch T2 s * ch Y6 s ^ 2 = 0 ∧
    ∑ s ∈ evens, ch H3 s = 0 ∧ ∑ s ∈ evens, ch H8 s = 0 ∧
    ∑ s ∈ evens, ch H3 s * ch Y6 s ^ 2 = 0 ∧ ∑ s ∈ evens, ch H8 s * ch Y6 s ^ 2 = 0 ∧
    ∑ s ∈ evens, ch H3 s * ch T2 s ^ 2 = 0 ∧ ∑ s ∈ evens, ch H8 s * ch T2 s ^ 2 = 0 ∧
    ∑ s ∈ evens, ch H3 s * ch T2 s * ch Y6 s = 0 ∧ ∑ s ∈ evens, ch H8 s * ch T2 s * ch Y6 s = 0 ∧
    ∑ s ∈ evens, ch H3 s ^ 2 * ch Y6 s = 0 ∧ ∑ s ∈ evens, ch H3 s * ch H8 s * ch Y6 s = 0 ∧
    ∑ s ∈ evens, ch H8 s ^ 2 * ch Y6 s = 0 ∧
    ∑ s ∈ evens, ch H3 s ^ 3 = 0 ∧ ∑ s ∈ evens, ch H3 s ^ 2 * ch H8 s = 0 ∧
    ∑ s ∈ evens, ch H3 s * ch H8 s ^ 2 = 0 ∧ ∑ s ∈ evens, ch H8 s ^ 3 = 0 := by
  decide

/-- **The five alone** (every single slot, not the choices): charge and hypercharge add to
nothing, the cubes and the mixed colour and weak sums do not. -/
theorem five_alone :
    ∑ a, Q3 a = 0 ∧ ∑ a, Y6 a = 0 ∧
    ∑ a, Q3 a ^ 3 = 24 ∧ ∑ a, Y6 a ^ 3 = 30 ∧ ∑ a, T2 a ^ 2 * Y6 a = 6 ∧
    ∑ a, H3 a ^ 2 * Y6 a = -4 := by
  decide

/-! ## §4 The mass pairing on the five slots (restated from `MassPairing`) -/

/-- A flip `m` pairs the sixteen with charge nought for the weights `w`: every kind `s` has its
partner `s ∆ m` inside the sixteen and the pair's summed charge is nought. -/
def Pairs (w : Fin 5 → ℤ) (m : Finset (Fin 5)) : Prop :=
  ∀ s ∈ evens, s ∆ m ∈ evens ∧ ch w s + ch w (s ∆ m) = 0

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

theorem evens_flip (k : Fin 5) : ∀ s ∈ evens, s ∆ (Finset.univ \ {k}) ∈ evens := by
  revert k; decide

set_option maxHeartbeats 2000000 in
/-- **The general statement.** For any integer weights adding to nothing, with weight nought on
slot `k` and not nought on every other slot, the flips that pair the sixteen with charge nought are
exactly the flip by everything but `k`. -/
theorem unique_flip (w : Fin 5 → ℤ) (k : Fin 5) (hsum : ∑ a, w a = 0) (hk : w k = 0)
    (hnz : ∀ a, a ≠ k → w a ≠ 0) (m : Finset (Fin 5)) :
    Pairs w m ↔ m = Finset.univ \ {k} := by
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

theorem w5_sum : ∑ a, w5 a = 0 := by decide

/-- **For the map's weights, exactly the flip `{0,1,2,3}` pairs the sixteen with charge nought.** -/
theorem pairs_iff (m : Finset (Fin 5)) : Pairs w5 m ↔ m = {0, 1, 2, 3} := by
  have h := unique_flip w5 4 w5_sum (by decide) (by decide) m
  have e : (Finset.univ \ {4} : Finset (Fin 5)) = {0, 1, 2, 3} := by decide
  rw [e] at h
  exact h

/-- **The flip is the mirror, then one NOT on the fifth slot**, for every choice (all 32). -/
theorem flip_is_mirror_then_not (s : Finset (Fin 5)) :
    s ∆ {0, 1, 2, 3} = sᶜ ∆ {4} := by
  revert s
  decide

/-- Each kind's partner carries minus its charge (map's weights). -/
theorem partner_charge (s : Finset (Fin 5)) :
    ch w5 (s ∆ {0, 1, 2, 3}) = - ch w5 s := by
  revert s
  decide

/-! ## §5 The new part: the mass pairing on the roots -/

/-- The pairing of two vectors in simple-root coordinates (the Cartan form of E8). -/
def pr (u v : Fin 8 → ℤ) : ℤ := u ⬝ᵥ (E8 *ᵥ v)

/-- The mirror in a root `r` (squared length 2): `v ↦ v - ⟨v, r⟩ r`. For a simple root it is
`E8Storeys.refl`. -/
def refR (r v : Fin 8 → ℤ) : Fin 8 → ℤ := v - pr v r • r

/-- Four mutually orthogonal roots of storey 5: `ε0 - ε1`, `ε0 + ε1`, `ε2 - ε3`, `ε2 + ε3` in the
five signs of `sg` (they span the D4 of the first four slots). In simple roots:
node 1; nodes 1+2+2·3+2·4+5; node 4; nodes 2+4+5. -/
def a1 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]
def b1 : Fin 8 → ℤ := ![1, 1, 2, 2, 1, 0, 0, 0]
def a2 : Fin 8 → ℤ := ![0, 0, 0, 1, 0, 0, 0, 0]
def b2 : Fin 8 → ℤ := ![0, 1, 0, 1, 1, 0, 0, 0]

/-- **The mass pairing on roots**: the product of the four mirrors. -/
def massPair (v : Fin 8 → ℤ) : Fin 8 → ℤ := refR b2 (refR a2 (refR b1 (refR a1 v)))

/-- The four orthogonal roots of the D4 of nodes 2 to 5 (slots 1 to 4): `ε1 - ε2` (node 3),
`ε1 + ε2`, `ε3 - ε4` (node 2), `ε3 + ε4` (node 5). -/
def c1 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 0, 0, 0]
def d1 : Fin 8 → ℤ := ![0, 1, 1, 2, 1, 0, 0, 0]
def c2 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]
def d2 : Fin 8 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0]

/-- **The turning round of the D4 of nodes 2 to 5** (minus one on that D4, one on what is
orthogonal to it): the product of its four orthogonal mirrors. -/
def turnD4 (v : Fin 8 → ℤ) : Fin 8 → ℤ := refR d2 (refR c2 (refR d1 (refR c1 v)))

/-- The plane of slots 0 and 4: `ε0 - ε4`, `ε0 + ε4`. -/
def e1 : Fin 8 → ℤ := ![1, 1, 1, 1, 0, 0, 0, 0]
def e2 : Fin 8 → ℤ := ![1, 0, 1, 1, 1, 0, 0, 0]

/-- The turning round of that plane. -/
def turnN (v : Fin 8 → ℤ) : Fin 8 → ℤ := refR e2 (refR e1 v)

/-- Each is a root of storey 5, squared length 2. -/
theorem four_roots_storey5 :
    (∀ r ∈ [a1, b1, a2, b2, c1, d1, c2, d2, e1, e2],
      r ∈ rootList (k := 8) P8 ∧ (∀ j : Fin 8, 5 ≤ (j : ℕ) → r j = 0) ∧ pr r r = 2) := by
  decide +kernel

/-- The four of each set are mutually orthogonal. -/
theorem orthogonal :
    (∀ r ∈ [a1, b1, a2, b2], ∀ s ∈ [a1, b1, a2, b2], r ≠ s → pr r s = 0) ∧
    (∀ r ∈ [c1, d1, c2, d2], ∀ s ∈ [c1, d1, c2, d2], r ≠ s → pr r s = 0) ∧
    (pr e1 e2 = 0) := by
  decide +kernel

/-- **The mass pairing is a Weyl element of storey 5, an involution on the 240 roots.** -/
theorem massPair_root {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    IsRoot E8 (massPair v) ∧ massPair (massPair v) = v := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      massPair w ∈ rootList (k := 8) P8 ∧ massPair (massPair w) = w := by decide +kernel
  obtain ⟨k1, k2⟩ := key v (cert8.mem_rootList.1 hv)
  exact ⟨cert8.mem_rootList.2 k1, k2⟩

/-- The same for the turning round of the D4 of nodes 2 to 5. -/
theorem turnD4_root {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    IsRoot E8 (turnD4 v) ∧ turnD4 (turnD4 v) = v := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      turnD4 w ∈ rootList (k := 8) P8 ∧ turnD4 (turnD4 w) = w := by decide +kernel
  obtain ⟨k1, k2⟩ := key v (cert8.mem_rootList.1 hv)
  exact ⟨cert8.mem_rootList.2 k1, k2⟩

/-- **Minus the identity on the D4, the identity on what is orthogonal.** On the roots, the mass
pairing sends a root to its negative exactly when the root is in storey 5 and gives the same
coefficient to nodes 2 and 5 (24 roots: the D4 of the first four slots). -/
theorem massPair_neg_iff {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    massPair v = -v ↔ ((∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 1 = v 4) := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      massPair w = -w ↔ ((∀ j : Fin 8, 5 ≤ (j : ℕ) → w j = 0) ∧ w 1 = w 4) := by
    decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-- Those roots are 24 in number. -/
theorem massD4_card :
    {v : Fin 8 → ℤ | IsRoot E8 v ∧ (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 1 = v 4}.ncard = 24 := by
  have h : {v : Fin 8 → ℤ | IsRoot E8 v ∧ (∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 1 = v 4}
      = {v | IsRoot E8 v ∧ ((∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 1 = v 4)} := rfl
  rw [h, cert8.ncard_filter]
  decide +kernel

/-- A root orthogonal to all four mirrors' roots is left where it is. -/
theorem massPair_fix {v : Fin 8 → ℤ} (hv : IsRoot E8 v)
    (h : pr v a1 = 0 ∧ pr v b1 = 0 ∧ pr v a2 = 0 ∧ pr v b2 = 0) : massPair v = v := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      (pr w a1 = 0 ∧ pr w b1 = 0 ∧ pr w a2 = 0 ∧ pr w b2 = 0) → massPair w = w := by
    decide +kernel
  exact key v (cert8.mem_rootList.1 hv) h

/-- The same two statements for the D4 of nodes 2 to 5: minus the identity on the roots of storey 5
with nought on node 1 (24 of them). -/
theorem turnD4_neg_iff {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    turnD4 v = -v ↔ ((∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 0 = 0) := by
  have key : ∀ w ∈ rootList (k := 8) P8,
      turnD4 w = -w ↔ ((∀ j : Fin 8, 5 ≤ (j : ℕ) → w j = 0) ∧ w 0 = 0) := by
    decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

theorem turnD4_D4_card :
    {v : Fin 8 → ℤ | IsRoot E8 v ∧ ((∀ j : Fin 8, 5 ≤ (j : ℕ) → v j = 0) ∧ v 0 = 0)}.ncard
      = 24 := by
  rw [cert8.ncard_filter]
  decide +kernel

/-- **The mass pairing on the sixteen.** It keeps `Up`; its plus set is the flip by {0,1,2,3}
(so it IS `MassPairing`'s pairing, the unique one by `pairs_iff`); it negates the charge; and it
pairs each root with an orthogonal root: the sum of the two is not a root. -/
theorem massPair_on_up {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    massPair v ∈ Up ∧ plusSet (massPair v) = plusSet v ∆ {0, 1, 2, 3} ∧
      q3 (massPair v) = - q3 v ∧ pr v (massPair v) = 0 := by
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  have key : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 → w 6 = 0 → w 7 = 0 →
      massPair w ∈ rootList (k := 8) P8 ∧ (massPair w) 5 = 1 ∧ (massPair w) 6 = 0 ∧
      (massPair w) 7 = 0 ∧ plusSet (massPair w) = plusSet w ∆ {0, 1, 2, 3} ∧
      q3 (massPair w) = - q3 w ∧ pr w (massPair w) = 0 := by decide +kernel
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key v (cert8.mem_rootList.1 hr) h5 h6 h7
  exact ⟨mem_Up.2 ⟨cert8.mem_rootList.2 k1, k2, k3, k4⟩, k5, k6, k7⟩

/-- **The sum of a root of `Up` and its partner is not a root** (it has ceiling 2 on step 5, and
squared length 4). -/
theorem up_sum_not_root {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    ¬ IsRoot E8 (v + massPair v) := by
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  have key : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 → w 6 = 0 → w 7 = 0 →
      w + massPair w ∉ rootList (k := 8) P8 := by decide +kernel
  intro h
  exact key v (cert8.mem_rootList.1 hr) h5 h6 h7 (cert8.mem_rootList.1 h)

/-- **The mass pairing is the unique flip.** For each root of `Up`, the partner's plus set is the
flip by the one set `m` that pairs the sixteen with charge nought (`pairs_iff`). -/
theorem massPair_is_the_pairing :
    ∀ v ∈ Up, ∃ m, Pairs w5 m ∧ plusSet (massPair v) = plusSet v ∆ m := fun v hv =>
  ⟨{0, 1, 2, 3}, (pairs_iff _).2 rfl, (massPair_on_up hv).2.1⟩

/-! ### Words of simple mirrors -/

/-- A word of simple mirrors, the first letter applied first. -/
def applyWord (l : List (Fin 8)) (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  l.foldl (fun u i => refl E8 i u) v

/-- The mass pairing as 20 mirrors of nodes 1 to 5. -/
def massWord : List (Fin 8) := [0, 1, 2, 0, 3, 1, 2, 0, 3, 2, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1]

/-- The turning round of the D4 of nodes 2 to 5 as 12 mirrors of nodes 2 to 5. -/
def turnWord : List (Fin 8) := [1, 2, 3, 1, 2, 3, 4, 3, 1, 2, 3, 4]

/-- **The mass pairing is a product of mirrors of nodes 1 to 5** (storey 5's mirrors), equal on
all 240 roots to the product of four orthogonal mirrors. -/
theorem massPair_eq_word {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    applyWord massWord v = massPair v ∧ (∀ i ∈ massWord, (i : ℕ) < 5) := by
  have key : ∀ w ∈ rootList (k := 8) P8, applyWord massWord w = massPair w := by decide +kernel
  exact ⟨key v (cert8.mem_rootList.1 hv), by decide⟩

/-- The turning round of the D4 of nodes 2 to 5 is a word in the mirrors of nodes 2 to 5 only. -/
theorem turnD4_eq_word {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    applyWord turnWord v = turnD4 v ∧ (∀ i ∈ turnWord, 1 ≤ (i : ℕ) ∧ (i : ℕ) < 5) := by
  have key : ∀ w ∈ rootList (k := 8) P8, applyWord turnWord w = turnD4 w := by decide +kernel
  exact ⟨key v (cert8.mem_rootList.1 hv), by decide⟩

/-! ### The planned statement is false: not the D4 of nodes 2 to 5 -/

/-- A mirror of a node other than node 1 leaves the coefficient of node 1 alone. -/
theorem refl_coord_zero (i : Fin 8) (hi : i ≠ 0) (v : Fin 8 → ℤ) :
    refl E8 i v 0 = v 0 := by
  unfold Physics.E8.Storeys.refl
  simp [Pi.single_apply, Ne.symm hi]

/-- So does any word of mirrors of nodes other than node 1. -/
theorem applyWord_coord_zero (l : List (Fin 8)) (h : ∀ i ∈ l, i ≠ 0) (v : Fin 8 → ℤ) :
    applyWord l v 0 = v 0 := by
  unfold applyWord
  induction l generalizing v with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (fun i hi => h i (List.mem_cons_of_mem a hi))]
    exact refl_coord_zero a (h a (List.mem_cons_self ..)) v

/-- **No product of mirrors of nodes 2 to 5 is the mass pairing**: every such word leaves the
coefficient of node 1 alone; the mass pairing turns the first simple root round. -/
theorem mass_not_in_D4_nodes_2_to_5 (l : List (Fin 8)) (h : ∀ i ∈ l, i ≠ 0) :
    ∃ v, IsRoot E8 v ∧ applyWord l v ≠ massPair v := by
  refine ⟨a1, cert8.mem_rootList.2 (by decide +kernel), fun he => ?_⟩
  have h1 := applyWord_coord_zero l h a1
  have h2 : massPair a1 = -a1 := by decide +kernel
  rw [he, h2] at h1
  revert h1
  decide

/-- **What the turning round of the D4 of nodes 2 to 5 does to the sixteen.** It keeps `Up` and
flips the slots {1,2,3,4}, a different set from the mass pairing's {0,1,2,3}. -/
theorem turnD4_on_up {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    turnD4 v ∈ Up ∧ plusSet (turnD4 v) = plusSet v ∆ {1, 2, 3, 4} := by
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  have key : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 → w 6 = 0 → w 7 = 0 →
      turnD4 w ∈ rootList (k := 8) P8 ∧ (turnD4 w) 5 = 1 ∧ (turnD4 w) 6 = 0 ∧
      (turnD4 w) 7 = 0 ∧ plusSet (turnD4 w) = plusSet w ∆ {1, 2, 3, 4} := by decide +kernel
  obtain ⟨k1, k2, k3, k4, k5⟩ := key v (cert8.mem_rootList.1 hr) h5 h6 h7
  exact ⟨mem_Up.2 ⟨cert8.mem_rootList.2 k1, k2, k3, k4⟩, k5⟩

/-- **The D4 of nodes 2 to 5 does not make the mass pairing**: on none of the 16 roots of `Up` is
its partner the mass pairing's partner, and on none does it send the charge to minus the charge. -/
theorem turnD4_not_pairing {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    turnD4 v ≠ massPair v ∧ q3 v + q3 (turnD4 v) ≠ 0 := by
  obtain ⟨hr, h5, h6, h7⟩ := mem_Up.1 hv
  have key : ∀ w ∈ rootList (k := 8) P8, w 5 = 1 → w 6 = 0 → w 7 = 0 →
      turnD4 w ≠ massPair w ∧ q3 w + q3 (turnD4 w) ≠ 0 := by decide +kernel
  exact key v (cert8.mem_rootList.1 hr) h5 h6 h7

/-- **The two differ by the turning round of the plane of slots 0 and 4**: on all 240 roots, the
turning round of the D4 of nodes 2 to 5 is the mass pairing followed by `turnN`. -/
theorem turnD4_eq_N_massPair {v : Fin 8 → ℤ} (hv : IsRoot E8 v) :
    turnD4 v = turnN (massPair v) := by
  have key : ∀ w ∈ rootList (k := 8) P8, turnD4 w = turnN (massPair w) := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-- **The charge form is symmetric under the swap of nodes 2 and 5.** `q3` depends on the
coefficients of nodes 2 and 5 only through their sum (and on node 4); the swap of those two
nodes is the diagram's flip of D5, which turns the slot-4 sign round. -/
theorem q3_swap (v : Fin 8 → ℤ) :
    q3 v = q3 (Function.update (Function.update v 1 (v 4)) 4 (v 1)) := by
  unfold q3 ceiling
  simp [Function.update_apply]
  ring

end Physics.Particles.Sixteen
