import Physics.Tick.HopAndDay
import Physics.Stack.Turn

/-!
# The machine's own shifts at a place span rank six, and they do reach the three

**Records:** CRY-190
**Shows:**
- Shown (all proofs; finite checks by `decide +kernel`, the rest by `omega`; sizes: vectors of 8 whole numbers, 6 by 6 coefficient tables).**
- THE RANK. `G` = the lattice spanned by the seven vectors (ρ, four arms, `-2 rOne`, β). `G_eq_bs`: it is exactly the lattice spanned by the six `bs = (arm1, arm2, arm3, arm4, ρ, β)` (`-2 rOne` is the sum of the four arms).
- WHICH DIRECTIONS ARE MISSING. `G_outside`: every `v` in `G` has `3 v0 - 11 v5 + 15 v6 = 0` and `v0 - 2 v5 + 5 v7 = 0` (nodes counted from 0; these are two independent conditions on the four nodes 1, 6, 7, 8 of the model's order only).
- THE INTERSECTION WITH THE THREE IS NOT NOUGHT. The reader's prediction ("only in nought") is false as worded: `two_emb_mem`: `2 rI`, `2 rJ`, `2 rK` and in general `2 (x rI + y rJ + z rK)` lie in `G`; for instance `2 rI = arm1 + arm2 - arm3 - arm4`.
- THE CONJUGATES OF ρ. `orb_closed`, `conj_iff_mem`: the 8 vectors `o0` to `o7` are closed under the four mirrors and all reached from `ρ` by words of at most 6 of them. `orb_rank`: their lattice has rank exactly 5 (five of them are a basis, the other three whole combinations; run 1360 says 5).
**Does not show:**
- That the machine's own shifts at the place are these (the place `rOne` and its four arms are a reading of CRY-123; that two rules or mirrors "a frame apart" are what the machine does, model status: our reading); the node order of the E8 construction; that the conjugates are the node mirrors of the first four (the four.
- arm3 - arm4)/2`, a fact of the pairing. Only names counts: calling these vectors "the machine's own shifts", and the rank (6 = 8 - 2) as a count.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.MachineShiftsRank

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HopAndDay

abbrev V := Fin 8 → ℤ

/-! ## Restated from `StepsFromNeighbours` (same proofs) -/

/-- The place rule's root `ρ`. -/
def rho : Fin 8 → ℤ := ![1, 3, 3, 5, 4, 3, 2, 1]

theorem rho_root : IsRoot E8 rho ∧ pair rho rOne = 1 := by
  have h : pair rho rho = 2 ∧ pair rho rOne = 1 := by unfold rho rOne; decide +kernel
  exact ⟨norm_two_root _ h.1, h.2⟩

theorem rho_shift (v : Fin 9 → ℤ) :
    mirrorR (ofPair rho 1) (mirrorR (ofPair rho 0) v) = shiftBy rho v :=
  shift_two_mirrors rho rho_root.1 v

theorem shift_arms_sum (v : Fin 9 → ℤ) :
    shiftBy arm1 (shiftBy arm2 (shiftBy arm3 (shiftBy arm4 v))) =
      shiftBy ((-2 : ℤ) • rOne) v := by
  rw [← shiftBy_add', ← shiftBy_add', ← shiftBy_add']
  congr 1
  obtain ⟨-, -, -, -, -, hub, -⟩ := hub_instance
  funext i
  have := congrFun hub i
  simp at this ⊢
  omega

/-- The lattice of the first four: whole vectors with nodes 1, 6, 7, 8 nought. -/
def fourLat : AddSubgroup (Fin 8 → ℤ) where
  carrier := {v | v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0}
  add_mem' := by
    rintro a b ⟨a0, a5, a6, a7⟩ ⟨b0, b5, b6, b7⟩
    exact ⟨by simp [a0, b0], by simp [a5, b5], by simp [a6, b6], by simp [a7, b7]⟩
  zero_mem' := ⟨by simp, by simp, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨a0, a5, a6, a7⟩
    exact ⟨by simp [a0], by simp [a5], by simp [a6], by simp [a7]⟩

theorem four_coords (v : Fin 8 → ℤ) (hv : v ∈ fourLat) :
    ∃ a b c d : ℤ, v = ![0, a, b, c, d, 0, 0, 0] := by
  obtain ⟨h0, h5, h6, h7⟩ := hv
  exact ⟨v 1, v 2, v 3, v 4, by funext i; fin_cases i <;> simp [h0, h5, h6, h7]⟩

theorem emb_mem (p : ℤ × ℤ × ℤ) : emb p ∈ fourLat := by
  obtain ⟨x, y, z⟩ := p
  rw [emb_apply]
  exact ⟨by simp, by simp, by simp, by simp⟩

theorem emb_e1 : emb (1, 0, 0) = rI := by
  funext i; fin_cases i <;> simp [Physics.Tick.HopAndDay.emb, rI, rJ, rK]

theorem emb_e2 : emb (0, 1, 0) = rJ := by
  funext i; fin_cases i <;> simp [Physics.Tick.HopAndDay.emb, rI, rJ, rK]

theorem emb_e3 : emb (0, 0, 1) = rK := by
  funext i; fin_cases i <;> simp [Physics.Tick.HopAndDay.emb, rI, rJ, rK]

/-! ## The shifts, each tied to a step of the machine by a proven theorem -/

/-- The place rule's root `ρ` a frame apart is the shift by `ρ`. -/
theorem shift_rho (v : Fin 9 → ℤ) :
    mirrorR (ofPair rho 1) (mirrorR (ofPair rho 0) v) = shiftBy rho v := rho_shift v

/-- An arm's mirror a frame apart is the shift by the arm. -/
theorem shift_arm (a : V) (ha : a = arm1 ∨ a = arm2 ∨ a = arm3 ∨ a = arm4) (v : Fin 9 → ℤ) :
    mirrorR (ofPair a 1) (mirrorR (ofPair a 0) v) = shiftBy a v := by
  obtain ⟨-, r1, r2, r3, r4, -⟩ := hub_instance
  rcases ha with rfl | rfl | rfl | rfl
  · exact shift_two_mirrors _ r1 v
  · exact shift_two_mirrors _ r2 v
  · exact shift_two_mirrors _ r3 v
  · exact shift_two_mirrors _ r4 v

/-- The shifts by the four arms in turn make the shift by `-2 rOne`. -/
theorem shift_arms_two (v : Fin 9 → ℤ) :
    shiftBy arm1 (shiftBy arm2 (shiftBy arm3 (shiftBy arm4 v))) =
      shiftBy ((-2 : ℤ) • rOne) v := shift_arms_sum v

/-- Thirty nine-turns are the shift by `β`. -/
theorem shift_beta (v : Fin 9 → ℤ) :
    Physics.Stack.Turn.step9^[30] v = shiftBy Physics.Stack.Turn.beta v :=
  Physics.Stack.Turn.thirty_is_shift v

/-- A node mirror conjugates the shift by `β'` into the shift by the mirrored vector. -/
theorem shift_conj (j : Fin 8) (b : V) (v : Fin 9 → ℤ) :
    mirror9 j.castSucc (shiftBy b (mirror9 j.castSucc v)) = shiftBy (refl E8 j b) v :=
  conj_shift j b v

/-! ## The vectors, in whole numbers -/

abbrev beta : V := Physics.Stack.Turn.beta

theorem arm1_eq : arm1 = ![0, 0, 1, 1, 0, 0, 0, 0] := by unfold arm1 hlf rOne; decide +kernel
theorem arm2_eq : arm2 = ![0, -1, 0, -1, 0, 0, 0, 0] := by unfold arm2 hlf rOne; decide +kernel
theorem arm3_eq : arm3 = ![0, -1, -1, -1, -1, 0, 0, 0] := by unfold arm3 hlf rOne; decide +kernel
theorem arm4_eq : arm4 = ![0, 0, 0, 1, 1, 0, 0, 0] := by unfold arm4 hlf rOne; decide +kernel
theorem rho_eq : rho = ![1, 3, 3, 5, 4, 3, 2, 1] := rfl
theorem beta_eq : beta = ![-7, -9, -12, -15, -10, -6, -3, -1] := rfl

/-- `-2 rOne`. -/
def m2 : V := (-2 : ℤ) • rOne

/-- The seven shifts of the machine at the place `rOne`. -/
def gens : Set V := {rho, arm1, arm2, arm3, arm4, m2, beta}

/-- The lattice the machine's own shifts span. -/
def G : Submodule ℤ V := Submodule.span ℤ gens

/-- The six: arms, `ρ`, `β`. -/
def bs : Fin 6 → V := ![arm1, arm2, arm3, arm4, rho, beta]

/-- The combination `c0 arm1 + c1 arm2 + c2 arm3 + c3 arm4 + c4 ρ + c5 β`, coordinate by
coordinate. -/
def comb (c : Fin 6 → ℤ) : V :=
  ![c 4 - 7 * c 5,
    -c 1 - c 2 + 3 * c 4 - 9 * c 5,
    c 0 - c 2 + 3 * c 4 - 12 * c 5,
    c 0 - c 1 - c 2 + c 3 + 5 * c 4 - 15 * c 5,
    -c 2 + c 3 + 4 * c 4 - 10 * c 5,
    3 * c 4 - 6 * c 5,
    2 * c 4 - 3 * c 5,
    c 4 - c 5]

theorem sum_bs (c : Fin 6 → ℤ) : ∑ i, c i • bs i = comb c := by
  rw [Fin.sum_univ_six]
  funext k
  fin_cases k <;>
    simp [bs, comb, arm1_eq, arm2_eq, arm3_eq, arm4_eq, rho_eq, beta_eq] <;> ring

theorem mem_span_bs (v : V) : v ∈ Submodule.span ℤ (Set.range bs) ↔ ∃ c, v = comb c := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, by rw [← h, sum_bs]⟩
  · rintro ⟨c, h⟩
    exact ⟨c, by rw [sum_bs, h]⟩

theorem m2_eq : m2 = comb ![1, 1, 1, 1, 0, 0] := by
  unfold m2 rOne comb; decide +kernel

/-- **The seven shifts span the same lattice as the six.** -/
theorem G_eq_bs : G = Submodule.span ℤ (Set.range bs) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    intro v hv
    simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rw [SetLike.mem_coe, mem_span_bs]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0, 0, 0, 0, 1, 0], by rw [rho_eq]; decide +kernel⟩
    · exact ⟨![1, 0, 0, 0, 0, 0], by rw [arm1_eq]; decide +kernel⟩
    · exact ⟨![0, 1, 0, 0, 0, 0], by rw [arm2_eq]; decide +kernel⟩
    · exact ⟨![0, 0, 1, 0, 0, 0], by rw [arm3_eq]; decide +kernel⟩
    · exact ⟨![0, 0, 0, 1, 0, 0], by rw [arm4_eq]; decide +kernel⟩
    · exact ⟨_, m2_eq⟩
    · exact ⟨![0, 0, 0, 0, 0, 1], by rw [beta_eq]; decide +kernel⟩
  · apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    fin_cases i <;> simp [bs, gens]

theorem mem_G (v : V) : v ∈ G ↔ ∃ c, v = comb c := by
  rw [G_eq_bs, mem_span_bs]

/-! ## 1. The rank is exactly 6 -/

theorem bs_indep : LinearIndependent ℤ bs := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  rw [sum_bs] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  simp [comb] at e0 e1 e2 e3 e4 e5 e6 e7
  intro i
  fin_cases i <;> simp <;> omega

/-- **The machine's own shifts span rank exactly 6.** -/
theorem finrank_G : Module.finrank ℤ G = 6 := by
  rw [G_eq_bs, finrank_span_eq_card bs_indep]
  simp

/-! ## 2. Which directions are missing -/

/-- Every vector of `G` obeys two conditions on the nodes 1, 6, 7, 8 (indices 0, 5, 6, 7). -/
theorem G_outside (v : V) (hv : v ∈ G) :
    3 * v 0 - 11 * v 5 + 15 * v 6 = 0 ∧ v 0 - 2 * v 5 + 5 * v 7 = 0 := by
  obtain ⟨c, rfl⟩ := (mem_G v).1 hv
  refine ⟨?_, ?_⟩ <;> simp [comb] <;> ring

/-- The outside parts of `ρ` and `β` are independent (minor `1 * (-6) - 3 * (-7) = 15`). -/
theorem outside_indep : (1 : ℤ) * (-6) - 3 * (-7) = 15 ∧ (15 : ℤ) ≠ 0 := by norm_num

/-- Twice any vector of the first four's lattice is in `G`: all four inside directions are reached. -/
theorem four_twice (v : V) (hv : v ∈ fourLat) : (2 : ℤ) • v ∈ G := by
  obtain ⟨a, b, c, d, rfl⟩ := four_coords v hv
  rw [mem_G]
  refine ⟨![-a + b + c - d, -a + b - c + d, c - a - b - d, -a - b + c + d, 0, 0], ?_⟩
  funext k
  fin_cases k <;> simp [comb] <;> ring

/-! ## 3. The intersection with the three -/

theorem two_emb_mem (p : ℤ × ℤ × ℤ) : (2 : ℤ) • emb p ∈ G :=
  four_twice _ (emb_mem p)

/-- **The whole points of the three that lie in `G`**: `x rI + y rJ + z rK` with `x + y + z` even. -/
theorem inter_iff (v : V) :
    (v ∈ G ∧ v ∈ Set.range emb) ↔ ∃ p : ℤ × ℤ × ℤ, (p.1 + p.2.1 + p.2.2) % 2 = 0 ∧ v = emb p := by
  constructor
  · rintro ⟨hG, ⟨⟨x, y, z⟩, rfl⟩⟩
    obtain ⟨c, hc⟩ := (mem_G _).1 hG
    rw [emb_apply] at hc
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    have e2 := congrFun hc 2
    have e3 := congrFun hc 3
    have e4 := congrFun hc 4
    have e5 := congrFun hc 5
    have e6 := congrFun hc 6
    have e7 := congrFun hc 7
    simp [comb] at e0 e1 e2 e3 e4 e5 e6 e7
    refine ⟨(x, y, z), ?_, rfl⟩
    show (x + y + z) % 2 = 0
    omega
  · rintro ⟨⟨x, y, z⟩, hp, rfl⟩
    have hp' : (x + y + z) % 2 = 0 := hp
    refine ⟨(mem_G _).2 ⟨![(x + y + z) / 2, (x - y - z) / 2, (-x + y - z) / 2,
      (-x - y + z) / 2, 0, 0], ?_⟩, ⟨(x, y, z), rfl⟩⟩
    rw [emb_apply]
    funext k
    fin_cases k <;> simp [comb] <;> omega

theorem rI_not_in_G : rI ∉ G := by
  intro h
  obtain ⟨p, hp, hv⟩ := (inter_iff rI).1 ⟨h, ⟨(1, 0, 0), emb_e1⟩⟩
  have := emb_injective (hv.symm.trans emb_e1.symm)
  subst this
  simp at hp

theorem rJ_not_in_G : rJ ∉ G := by
  intro h
  obtain ⟨p, hp, hv⟩ := (inter_iff rJ).1 ⟨h, ⟨(0, 1, 0), emb_e2⟩⟩
  have := emb_injective (hv.symm.trans emb_e2.symm)
  subst this
  simp at hp

theorem rK_not_in_G : rK ∉ G := by
  intro h
  obtain ⟨p, hp, hv⟩ := (inter_iff rK).1 ⟨h, ⟨(0, 0, 1), emb_e3⟩⟩
  have := emb_injective (hv.symm.trans emb_e3.symm)
  subst this
  simp at hp

/-- None of the eight steps is in `G` (three odd signs add to an odd number). -/
theorem steps_not_in_G (p : ℤ × ℤ × ℤ) (hp : p ∈ stepSet) : emb p ∉ G := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz⟩ := hp
  intro h
  obtain ⟨q, hq, hv⟩ := (inter_iff _).1 ⟨h, ⟨(x, y, z), rfl⟩⟩
  have := emb_injective hv
  subst this
  have hq' : (x + y + z) % 2 = 0 := hq
  omega

/-! ## 4. The conjugates of `ρ`, and everything together -/

def o0 : V := ![1, 1, 2, 3, 3, 3, 2, 1]
def o1 : V := ![1, 2, 2, 3, 3, 3, 2, 1]
def o2 : V := ![1, 2, 2, 4, 3, 3, 2, 1]
def o3 : V := ![1, 2, 2, 4, 4, 3, 2, 1]
def o4 : V := ![1, 2, 3, 4, 3, 3, 2, 1]
def o5 : V := ![1, 2, 3, 4, 4, 3, 2, 1]
def o6 : V := ![1, 2, 3, 5, 4, 3, 2, 1]
def o7 : V := ![1, 3, 3, 5, 4, 3, 2, 1]

theorem o7_eq : o7 = rho := rfl

def orbL : List V := [o0, o1, o2, o3, o4, o5, o6, o7]

/-- Reached from `ρ` by a word in the node mirrors of nodes 2 to 5 (Lean indices 1 to 4), the first
mirror applied first. -/
def Conj (v : V) : Prop :=
  ∃ l : List (Fin 8), (∀ i ∈ l, 1 ≤ i.val ∧ i.val ≤ 4) ∧
    v = l.foldl (fun w i => refl E8 i w) rho

theorem orb_closed :
    ∀ v ∈ orbL, ∀ i ∈ [(1 : Fin 8), 2, 3, 4], refl E8 i v ∈ orbL := by
  decide +kernel

theorem orb_words : ∀ p ∈ ([(o0, [1, 3, 2, 4, 3, 1]), (o1, [1, 3, 2, 4, 3]), (o2, [1, 3, 2, 4]),
    (o3, [1, 3, 2]), (o4, [1, 3, 4]), (o5, [1, 3]), (o6, [1]), (o7, [])] :
      List (V × List (Fin 8))), p.2.foldl (fun w i => refl E8 i w) rho = p.1 := by
  decide +kernel

theorem foldl_mem (l : List (Fin 8)) (hl : ∀ i ∈ l, 1 ≤ i.val ∧ i.val ≤ 4) :
    ∀ w ∈ orbL, l.foldl (fun w i => refl E8 i w) w ∈ orbL := by
  induction l with
  | nil => intro w hw; simpa using hw
  | cons a t ih =>
    intro w hw
    simp only [List.foldl_cons]
    apply ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    have ha := hl a (List.mem_cons_self ..)
    have hd : ∀ a : Fin 8, (1 ≤ a.val ∧ a.val ≤ 4) → a ∈ [(1 : Fin 8), 2, 3, 4] := by decide
    have : a ∈ [(1 : Fin 8), 2, 3, 4] := hd a ha
    exact orb_closed w hw a this

/-- **The conjugates of `ρ` under the node mirrors of the first four are exactly the 8 vectors
`o0` to `o7`.** -/
theorem conj_iff_mem (v : V) : Conj v ↔ v ∈ orbL := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact foldl_mem l hl rho (by simp [orbL, o7_eq])
  · intro h
    simp only [orbL, List.mem_cons, List.not_mem_nil, or_false] at h
    have key : ∀ p ∈ ([(o0, [1, 3, 2, 4, 3, 1]), (o1, [1, 3, 2, 4, 3]), (o2, [1, 3, 2, 4]),
        (o3, [1, 3, 2]), (o4, [1, 3, 4]), (o5, [1, 3]), (o6, [1]), (o7, [])] :
          List (V × List (Fin 8))), Conj p.1 := by
      intro p hp
      refine ⟨p.2, ?_, (orb_words p hp).symm⟩
      have : ∀ p ∈ ([(o0, [1, 3, 2, 4, 3, 1]), (o1, [1, 3, 2, 4, 3]), (o2, [1, 3, 2, 4]),
          (o3, [1, 3, 2]), (o4, [1, 3, 4]), (o5, [1, 3]), (o6, [1]), (o7, [])] :
            List (V × List (Fin 8))), ∀ i ∈ p.2, 1 ≤ i.val ∧ i.val ≤ 4 := by decide +kernel
      exact this p hp
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key (o0, [1, 3, 2, 4, 3, 1]) (by simp)
    · exact key (o1, [1, 3, 2, 4, 3]) (by simp)
    · exact key (o2, [1, 3, 2, 4]) (by simp)
    · exact key (o3, [1, 3, 2]) (by simp)
    · exact key (o4, [1, 3, 4]) (by simp)
    · exact key (o5, [1, 3]) (by simp)
    · exact key (o6, [1]) (by simp)
    · exact key (o7, []) (by simp)

/-- The lattice of the conjugates. -/
def Orb : Submodule ℤ V := Submodule.span ℤ {v | Conj v}

/-- Five of them: a basis. -/
def bo : Fin 5 → V := ![o7, o6, o5, o2, o4]

def combO (c : Fin 5 → ℤ) : V :=
  ![c 0 + c 1 + c 2 + c 3 + c 4,
    3 * c 0 + 2 * c 1 + 2 * c 2 + 2 * c 3 + 2 * c 4,
    3 * c 0 + 3 * c 1 + 3 * c 2 + 2 * c 3 + 3 * c 4,
    5 * c 0 + 5 * c 1 + 4 * c 2 + 4 * c 3 + 4 * c 4,
    4 * c 0 + 4 * c 1 + 4 * c 2 + 3 * c 3 + 3 * c 4,
    3 * (c 0 + c 1 + c 2 + c 3 + c 4),
    2 * (c 0 + c 1 + c 2 + c 3 + c 4),
    c 0 + c 1 + c 2 + c 3 + c 4]

theorem sum_bo (c : Fin 5 → ℤ) : ∑ i, c i • bo i = combO c := by
  rw [Fin.sum_univ_five]
  funext k
  fin_cases k <;> simp [bo, combO, o7, o6, o5, o2, o4] <;> ring

theorem mem_span_bo (v : V) : v ∈ Submodule.span ℤ (Set.range bo) ↔ ∃ c, v = combO c := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, by rw [← h, sum_bo]⟩
  · rintro ⟨c, h⟩
    exact ⟨c, by rw [sum_bo, h]⟩

theorem Orb_eq_bo : Orb = Submodule.span ℤ (Set.range bo) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    intro v hv
    have hv' : v ∈ orbL := (conj_iff_mem v).1 hv
    rw [SetLike.mem_coe, mem_span_bo]
    simp only [orbL, List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![-1, 0, 1, 1, 0], by decide +kernel⟩
    · exact ⟨![0, -1, 1, 1, 0], by decide +kernel⟩
    · exact ⟨![0, 0, 0, 1, 0], by decide +kernel⟩
    · exact ⟨![0, 0, 1, 1, -1], by decide +kernel⟩
    · exact ⟨![0, 0, 0, 0, 1], by decide +kernel⟩
    · exact ⟨![0, 0, 1, 0, 0], by decide +kernel⟩
    · exact ⟨![0, 1, 0, 0, 0], by decide +kernel⟩
    · exact ⟨![1, 0, 0, 0, 0], by decide +kernel⟩
  · apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    show Conj (bo i)
    rw [conj_iff_mem]
    fin_cases i <;> simp [bo, orbL]

theorem bo_indep : LinearIndependent ℤ bo := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  rw [sum_bo] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  simp [combO] at e0 e1 e2 e3 e4
  intro i
  fin_cases i <;> simp <;> omega

/-- **The conjugates of `ρ`'s shift span rank exactly 5.** -/
theorem orb_rank : Module.finrank ℤ Orb = 5 := by
  rw [Orb_eq_bo, finrank_span_eq_card bo_indep]
  simp

/-- Everything together: the seven shifts and the conjugates. -/
def Hlat : Submodule ℤ V := Submodule.span ℤ (gens ∪ {v | Conj v})

/-- The six of `Hlat`: `rOne`, three arms, `ρ`, `β`. -/
def bsH : Fin 6 → V := ![rOne, arm2, arm3, arm4, rho, beta]

def combH (c : Fin 6 → ℤ) : V :=
  ![c 4 - 7 * c 5,
    c 0 - c 1 - c 2 + 3 * c 4 - 9 * c 5,
    -c 2 + 3 * c 4 - 12 * c 5,
    -c 1 - c 2 + c 3 + 5 * c 4 - 15 * c 5,
    -c 2 + c 3 + 4 * c 4 - 10 * c 5,
    3 * c 4 - 6 * c 5,
    2 * c 4 - 3 * c 5,
    c 4 - c 5]

theorem rOne_eq : rOne = ![0, 1, 0, 0, 0, 0, 0, 0] := rfl

theorem sum_bsH (c : Fin 6 → ℤ) : ∑ i, c i • bsH i = combH c := by
  rw [Fin.sum_univ_six]
  funext k
  fin_cases k <;>
    simp [bsH, combH, rOne_eq, arm2_eq, arm3_eq, arm4_eq, rho_eq, beta_eq] <;> ring

theorem mem_span_bsH (v : V) : v ∈ Submodule.span ℤ (Set.range bsH) ↔ ∃ c, v = combH c := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, by rw [← h, sum_bsH]⟩
  · rintro ⟨c, h⟩
    exact ⟨c, by rw [sum_bsH, h]⟩

theorem H_eq_bsH : Hlat = Submodule.span ℤ (Set.range bsH) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    intro v hv
    rw [SetLike.mem_coe, mem_span_bsH]
    rcases hv with hv | hv
    · simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨![0, 0, 0, 0, 1, 0], by rw [rho_eq]; decide +kernel⟩
      · exact ⟨![-2, -1, -1, -1, 0, 0], by rw [arm1_eq]; decide +kernel⟩
      · exact ⟨![0, 1, 0, 0, 0, 0], by rw [arm2_eq]; decide +kernel⟩
      · exact ⟨![0, 0, 1, 0, 0, 0], by rw [arm3_eq]; decide +kernel⟩
      · exact ⟨![0, 0, 0, 1, 0, 0], by rw [arm4_eq]; decide +kernel⟩
      · exact ⟨![-2, 0, 0, 0, 0, 0], by unfold m2 rOne combH; decide +kernel⟩
      · exact ⟨![0, 0, 0, 0, 0, 1], by rw [beta_eq]; decide +kernel⟩
    · have hv' : v ∈ orbL := (conj_iff_mem v).1 hv
      simp only [orbL, List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨![0, 1, 1, 0, 1, 0], by decide +kernel⟩
      · exact ⟨![1, 1, 1, 0, 1, 0], by decide +kernel⟩
      · exact ⟨![0, 0, 1, 0, 1, 0], by decide +kernel⟩
      · exact ⟨![1, 1, 1, 1, 1, 0], by decide +kernel⟩
      · exact ⟨![-1, 0, 0, -1, 1, 0], by decide +kernel⟩
      · exact ⟨![0, 1, 0, 0, 1, 0], by decide +kernel⟩
      · exact ⟨![-1, 0, 0, 0, 1, 0], by decide +kernel⟩
      · exact ⟨![0, 0, 0, 0, 1, 0], by decide +kernel⟩
  · apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    have o6m : o6 ∈ Hlat := Submodule.subset_span (Or.inr ((conj_iff_mem _).2 (by simp [orbL])))
    have o7m : o7 ∈ Hlat := Submodule.subset_span (Or.inr ((conj_iff_mem _).2 (by simp [orbL])))
    fin_cases i
    · have : rOne = o7 - o6 := by unfold o7 o6 rOne; decide +kernel
      show rOne ∈ Hlat
      rw [this]
      exact Submodule.sub_mem _ o7m o6m
    all_goals
      apply Submodule.subset_span
      apply Or.inl
      simp [bsH, gens]

theorem mem_H (v : V) : v ∈ Hlat ↔ ∃ c, v = combH c := by
  rw [H_eq_bsH, mem_span_bsH]

theorem bsH_indep : LinearIndependent ℤ bsH := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  rw [sum_bsH] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  simp [combH] at e0 e1 e2 e3 e4 e5 e6 e7
  intro i
  fin_cases i <;> simp <;> omega

/-- **Everything together, the machine's shifts and the conjugates of `ρ`'s, still has rank 6.** -/
theorem finrank_H : Module.finrank ℤ Hlat = 6 := by
  rw [H_eq_bsH, finrank_span_eq_card bsH_indep]
  simp

/-- The same two conditions on nodes 1, 6, 7, 8 hold for everything together. -/
theorem H_outside (v : V) (hv : v ∈ Hlat) :
    3 * v 0 - 11 * v 5 + 15 * v 6 = 0 ∧ v 0 - 2 * v 5 + 5 * v 7 = 0 := by
  obtain ⟨c, rfl⟩ := (mem_H v).1 hv
  refine ⟨?_, ?_⟩ <;> simp [combH] <;> ring

theorem G_le_H : G ≤ Hlat :=
  Submodule.span_mono (Set.subset_union_left)

theorem rOne_in_H : rOne ∈ Hlat := (mem_H _).2 ⟨![1, 0, 0, 0, 0, 0], by decide +kernel⟩

theorem two_rOne_in_G : (2 : ℤ) • rOne ∈ G := by
  have : (2 : ℤ) • rOne = -m2 := by unfold m2; simp
  rw [this]
  exact Submodule.neg_mem _ (Submodule.subset_span (by simp [gens]))

/-- `rOne` is in `Hlat` but not in `G`: `G` has index 2 in `Hlat`. -/
theorem rOne_not_in_G : rOne ∉ G := by
  intro h
  obtain ⟨c, hc⟩ := (mem_G _).1 h
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have e2 := congrFun hc 2
  have e3 := congrFun hc 3
  have e4 := congrFun hc 4
  have e5 := congrFun hc 5
  have e6 := congrFun hc 6
  have e7 := congrFun hc 7
  simp [comb, rOne_eq] at e0 e1 e2 e3 e4 e5 e6 e7
  omega

/-- **With the conjugates, the whole lattice of the first four is reached.** -/
theorem fourLat_le_H (v : V) (hv : v ∈ fourLat) : v ∈ Hlat := by
  obtain ⟨a, b, c, d, rfl⟩ := four_coords v hv
  rw [mem_H]
  refine ⟨![a + d - c - b, d - c, -b, d - b, 0, 0], ?_⟩
  funext k
  fin_cases k <;> simp [combH] <;> ring

/-- **So with the conjugates every whole point of the three, in particular the eight steps, is in
`Hlat`.** -/
theorem three_le_H (p : ℤ × ℤ × ℤ) : emb p ∈ Hlat :=
  fourLat_le_H _ (emb_mem p)

end Physics.Stack.MachineShiftsRank
