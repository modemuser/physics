import Mixed.Bridge.FourIsAChi

/-!
# The hub is the place: a root of a four, the eight roots that meet it, and the old map's place of four links

**Records:** CRY-118
**Shows:**
- (1) `hub_everywhere`: for EVERY one of the 24 roots `h` of the first four (24 checks): exactly eight roots meet it (`nbrs_card`); four of them give arms `a, b, c, d` at right angles in pairs with `2h + a + b + c + d = 0` (a hub with four arms); the eight are `h + a, h + b, h + c, h + d` and `-a, -b, -c, -d` (a.
- (2) `emb_gram`, `emb_perp`, `emb_injective`: `pair (emb x) (emb y) = 2 (x . y)`, `emb x` is at right angles to `rOne`, and `emb` is one to one.
- (3) The old hypothesis, against the old definitions as `FourAlikeNet` states it. `arm_of_link` (the arm `hopOf l - rOne` is a root, a meeting with `rOne`, with `perp2 = emb (stepOf l)`), `old_hypothesis_met`: for the four links `link4 i` with an even number of minus signs (`par = 1`, `stepOf (link4 i) = four i`): the.
- (4) What is closed and small. `first4_places`: 24 places. `three_eights`: the 24 are, as a list, the three sets `T0` (`+-rOne, +-rI, +-rJ, +-rK`), `T1` (`+-` the four `h + arm`), `T2` (`+-` the four arms), eight roots each; two roots of one set pair to 0 or +-2 (at right angles, the same, or opposite), two roots of.
**Does not show:**
- That a ROOT is a PLACE and that a HOP (the sum of the place with a root that meets it, pairing -1) is a LINK. Nothing is derived from bits and ticks.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.HubIsThePlace

open Physics.E8.Storeys Matrix Physics.E8 Mixed.Bridge.FourAlikeNet Mixed.Bridge.FourIsAChi
  TopDown.Rule.TickAsRounds

abbrev V8 := Fin 8 → ℤ

/-! ## Words -/

/-- The roots of the first four that meet `h` (pair to +1 with it: the sum is again a root). -/
def nbrs (h : V8) : List V8 := Physics.E8.FirstFiveStoreys.first4L.filter fun r => decide (Physics.E8.FirstFiveStoreys.pair r h = 1)

/-- Each neighbour less `h`: a root pairing to -1 with `h`. -/
def arms (h : V8) : List V8 := (nbrs h).map fun n => n - h

/-- Twice the part at right angles to `h`, for a root `n` that meets `h`: `2n - h`. For an arm
`a = n - h` it is `2a + h`. -/
def perp2 (h n : V8) : V8 := (2 : ℤ) • n - h

/-- The hub at a place `h`, with four arms `a b c d`: all pairings by the form. -/
def HubAt (h : V8) : Prop :=
  (nbrs h).length = 8 ∧
  ∃ a ∈ arms h, ∃ b ∈ arms h, Physics.E8.FirstFiveStoreys.pair a b = 0 ∧ ∃ c ∈ arms h, Physics.E8.FirstFiveStoreys.pair a c = 0 ∧
    Physics.E8.FirstFiveStoreys.pair b c = 0 ∧ ∃ d ∈ arms h, Physics.E8.FirstFiveStoreys.pair a d = 0 ∧ Physics.E8.FirstFiveStoreys.pair b d = 0 ∧
    Physics.E8.FirstFiveStoreys.pair c d = 0 ∧
    (2 : ℤ) • h + a + b + c + d = 0 ∧
    (nbrs h).Perm [h + a, h + b, h + c, h + d, -a, -b, -c, -d] ∧
    (∀ i : Fin 4, Physics.E8.FirstFiveStoreys.pair ((2 : ℤ) • (![a, b, c, d] i) + h) h = 0) ∧
    (∀ i j : Fin 4, Physics.E8.FirstFiveStoreys.pair ((2 : ℤ) • (![a, b, c, d] i) + h)
        ((2 : ℤ) • (![a, b, c, d] j) + h) = if i = j then 6 else -2) ∧
    ((2 : ℤ) • a + h) + ((2 : ℤ) • b + h) + ((2 : ℤ) • c + h) + ((2 : ℤ) • d + h) = 0

instance (h : V8) : Decidable (HubAt h) := by unfold HubAt; infer_instance

/-! ## (1) Every root of a four is a hub with four arms -/

/-- **Every one of the 24 roots of the first four is the hub of eight meetings: four arms at right
angles with `2h + a + b + c + d = 0`, the eight roots are `h + arm` and the opposites of the arms,
and at right angles to `h` the arms are four alike adding to nought.** -/
theorem hub_everywhere : ∀ h ∈ Physics.E8.FirstFiveStoreys.first4L, HubAt h := by decide +kernel

theorem nbrs_card : ∀ h ∈ Physics.E8.FirstFiveStoreys.first4L, (nbrs h).length = 8 := by decide +kernel

/-- The doubled part at right angles of the other four neighbours: the opposites. -/
theorem perp2_opposite (h a : V8) : (2 : ℤ) • (-a - h) + h = -((2 : ℤ) • a + h) := by
  funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; ring

/-! ## (2) The eight neighbours of `rOne` and the old eight steps -/

/-- The three directions at right angles to `rOne`: `x0 rI + x1 rJ + x2 rK`. -/
def emb (x : V3) : V8 := x 0 • rI + x 1 • rJ + x 2 • rK

theorem axes_gram :
    Physics.E8.FirstFiveStoreys.pair rOne rOne = 2 ∧ Physics.E8.FirstFiveStoreys.pair rI rI = 2 ∧ Physics.E8.FirstFiveStoreys.pair rJ rJ = 2 ∧ Physics.E8.FirstFiveStoreys.pair rK rK = 2 ∧
    Physics.E8.FirstFiveStoreys.pair rI rJ = 0 ∧ Physics.E8.FirstFiveStoreys.pair rI rK = 0 ∧ Physics.E8.FirstFiveStoreys.pair rJ rK = 0 ∧
    Physics.E8.FirstFiveStoreys.pair rOne rI = 0 ∧ Physics.E8.FirstFiveStoreys.pair rOne rJ = 0 ∧ Physics.E8.FirstFiveStoreys.pair rOne rK = 0 := by
  decide +kernel

/-- **`emb` multiplies the dot product by two.** -/
theorem emb_gram (x y : V3) : Physics.E8.FirstFiveStoreys.pair (emb x) (emb y) = 2 * (x ⬝ᵥ y) := by
  obtain ⟨h11, h22, h33, h44, h23, h24, h34, h12, h13, h14⟩ := axes_gram
  have c23 : Physics.E8.FirstFiveStoreys.pair rJ rI = 0 := by rw [Physics.E8.FirstFiveStoreys.pair_comm]; exact h23
  have c24 : Physics.E8.FirstFiveStoreys.pair rK rI = 0 := by rw [Physics.E8.FirstFiveStoreys.pair_comm]; exact h24
  have c34 : Physics.E8.FirstFiveStoreys.pair rK rJ = 0 := by rw [Physics.E8.FirstFiveStoreys.pair_comm]; exact h34
  simp only [emb, Physics.E8.FirstFiveStoreys.pair_add_left, Physics.E8.FirstFiveStoreys.pair_add_right, Physics.E8.FirstFiveStoreys.pair_smul_left,
    Physics.E8.FirstFiveStoreys.pair_smul_right, h22, h33, h44, h23, h24, h34, c23, c24, c34]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-- `emb x` is at right angles to `rOne`. -/
theorem emb_perp (x : V3) : Physics.E8.FirstFiveStoreys.pair (emb x) rOne = 0 := by
  obtain ⟨_, _, _, _, _, _, _, h12, h13, h14⟩ := axes_gram
  have c2 : Physics.E8.FirstFiveStoreys.pair rI rOne = 0 := by rw [Physics.E8.FirstFiveStoreys.pair_comm]; exact h12
  have c3 : Physics.E8.FirstFiveStoreys.pair rJ rOne = 0 := by rw [Physics.E8.FirstFiveStoreys.pair_comm]; exact h13
  have c4 : Physics.E8.FirstFiveStoreys.pair rK rOne = 0 := by rw [Physics.E8.FirstFiveStoreys.pair_comm]; exact h14
  simp only [emb, Physics.E8.FirstFiveStoreys.pair_add_left, Physics.E8.FirstFiveStoreys.pair_smul_left, c2, c3, c4]
  ring

theorem emb_injective : Function.Injective emb := by
  intro x y h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h4 := congrFun h 4
  simp [emb, rI, rJ, rK] at h1 h2 h4
  funext i
  fin_cases i <;> simp <;> omega

/-- The root of the first four that is half of `rOne + emb (stepOf l)`, in node coordinates:
`rOne + s0 rI + s1 rJ + s2 rK = (0, 1 + s2, s0 + s2, 2 s2, s2 - s1, 0, 0, 0)`. -/
def hopOf (l : Link) : V8 :=
  ![0, (1 + signOf l.2.2) / 2, (signOf l.1 + signOf l.2.2) / 2, signOf l.2.2,
    (signOf l.2.2 - signOf l.2.1) / 2, 0, 0, 0]

/-- Twice the neighbour is `rOne` plus the old step (in `rI, rJ, rK`). -/
theorem hopOf_double : ∀ l : Link, (2 : ℤ) • hopOf l = rOne + emb (stepOf l) := by decide +kernel

/-- It is a root of the first four, and it meets `rOne`. -/
theorem hopOf_meets : ∀ l : Link, hopOf l ∈ Physics.E8.FirstFiveStoreys.first4L ∧ Physics.E8.FirstFiveStoreys.pair (hopOf l) rOne = 1 := by
  decide +kernel

theorem hopOf_injective : ∀ l m : Link, hopOf l = hopOf m → l = m := by decide +kernel

theorem rOne_mem : rOne ∈ Physics.E8.FirstFiveStoreys.first4L := units_in_four.1

/-- **The eight neighbours of `rOne` are exactly the eight `hopOf l`, one for each old step.** -/
theorem nbrs_iff_step : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, (Physics.E8.FirstFiveStoreys.pair r rOne = 1 ↔ ∃ l : Link, hopOf l = r) := by
  decide +kernel

/-- For a root of the first four: it meets `rOne` exactly when twice it is `rOne` plus an old
step. -/
theorem meets_iff_step : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L,
    (Physics.E8.FirstFiveStoreys.pair r rOne = 1 ↔ ∃ l : Link, (2 : ℤ) • r = rOne + emb (stepOf l)) := by
  decide +kernel

/-- **Through the old crystal's own set of steps.** Each step of `GreenFunction.steps` goes with one
neighbour of `rOne`, and each neighbour with one step. -/
theorem step_match :
    (∀ e ∈ TopDown.Statics.Green.GreenFunction.steps, ∃! n, n ∈ nbrs rOne ∧ (2 : ℤ) • n = rOne + emb e) ∧
    (∀ n ∈ nbrs rOne, ∃! e, e ∈ TopDown.Statics.Green.GreenFunction.steps ∧ (2 : ℤ) • n = rOne + emb e) := by
  have hn : ∀ n, n ∈ nbrs rOne ↔ n ∈ Physics.E8.FirstFiveStoreys.first4L ∧ Physics.E8.FirstFiveStoreys.pair n rOne = 1 := by
    intro n; simp [nbrs]
  constructor
  · intro e he
    obtain ⟨l, rfl⟩ := (mem_steps_iff e).1 he
    refine ⟨hopOf l, ⟨(hn _).2 (hopOf_meets l), hopOf_double l⟩, ?_⟩
    rintro n ⟨hn1, hn2⟩
    obtain ⟨hmem, hp⟩ := (hn _).1 hn1
    obtain ⟨m, hm⟩ := (nbrs_iff_step n hmem).1 hp
    have h1 : (2 : ℤ) • hopOf m = rOne + emb (stepOf l) := by rw [← hn2, ← hm]
    have h2 : emb (stepOf m) = emb (stepOf l) := by
      have := hopOf_double m
      rw [this] at h1
      exact add_left_cancel h1
    have h3 := stepOf_injective m l (emb_injective h2)
    rw [← hm, h3]
  · intro n hn1
    obtain ⟨hmem, hp⟩ := (hn _).1 hn1
    obtain ⟨m, hm⟩ := (nbrs_iff_step n hmem).1 hp
    refine ⟨stepOf m, ⟨(mem_steps_iff _).2 ⟨m, rfl⟩, by rw [← hm]; exact hopOf_double m⟩, ?_⟩
    rintro e ⟨he, h2⟩
    obtain ⟨l, rfl⟩ := (mem_steps_iff e).1 he
    have h1 : rOne + emb (stepOf m) = rOne + emb (stepOf l) := by
      rw [← hopOf_double m, hm, h2]
    have h3 := emb_injective (add_left_cancel h1)
    exact h3.symm

/-! ## (3) The old hypothesis, met -/

/-- The four links of the old net with an even number of minus signs: `e1` to `e4`. -/
def link4 : Fin 4 → Link := ![(false, false, false), (false, true, true), (true, false, true),
  (true, true, false)]

/-- Their opposites (every sign turned). -/
def link4' (i : Fin 4) : Link := (!(link4 i).1, !(link4 i).2.1, !(link4 i).2.2)

theorem link4_step : ∀ i, par (link4 i) = 1 ∧ stepOf (link4 i) = four i := by decide +kernel

theorem link4'_step : ∀ i, par (link4' i) = -1 ∧ stepOf (link4' i) = -four i := by decide +kernel

/-- The arm of a link at `rOne`: the neighbour less `rOne`. -/
def armOf (l : Link) : V8 := hopOf l - rOne

/-- **The arm of any link: a root, meeting `rOne`, whose doubled part at right angles is the old
step.** -/
theorem arm_of_link : ∀ l : Link, IsRoot E8 (armOf l) ∧ Physics.E8.FirstFiveStoreys.pair (armOf l) rOne = -1 ∧
    perp2 rOne (hopOf l) = emb (stepOf l) := by
  intro l
  have key : ∀ l : Link, armOf l ∈ Physics.E8.FirstFiveStoreys.first4L ∧ Physics.E8.FirstFiveStoreys.pair (armOf l) rOne = -1 ∧
      perp2 rOne (hopOf l) = emb (stepOf l) := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := key l
  exact ⟨((Physics.E8.FirstFiveStoreys.mem_first4L _).1 h1).1, h2, h3⟩

/-- **The old hypothesis met.** The four links `link4 i` (`par = 1`, steps `four i`): their arms are
at right angles in pairs (a hub); `2 rOne` plus the four arms is nought; at right angles to `rOne`
each arm is `emb (four i)` (doubled), these four have the old table of pairings, twice
(`pair = 2 (four i . four j)`, so length 6 and -2), and add to nought; the other four links
(`par = -1`) have parts `- emb (four i)`. -/
theorem old_hypothesis_met :
    (∀ i j : Fin 4, i ≠ j → Physics.E8.FirstFiveStoreys.pair (armOf (link4 i)) (armOf (link4 j)) = 0) ∧
    (2 : ℤ) • rOne + armOf (link4 0) + armOf (link4 1) + armOf (link4 2) + armOf (link4 3) = 0 ∧
    (∀ i, (2 : ℤ) • armOf (link4 i) + rOne = emb (four i)) ∧
    (∀ i j : Fin 4, Physics.E8.FirstFiveStoreys.pair ((2 : ℤ) • armOf (link4 i) + rOne)
        ((2 : ℤ) • armOf (link4 j) + rOne) = 2 * (four i ⬝ᵥ four j)) ∧
    (∀ i j : Fin 4, Physics.E8.FirstFiveStoreys.pair ((2 : ℤ) • armOf (link4 i) + rOne)
        ((2 : ℤ) • armOf (link4 j) + rOne) = if i = j then 6 else -2) ∧
    emb (four 0) + emb (four 1) + emb (four 2) + emb (four 3) = 0 ∧
    (∀ i, (2 : ℤ) • hopOf (link4' i) - rOne = - emb (four i)) ∧
    (∀ i, (2 : ℤ) • hopOf (link4 i) - rOne = emb (four i)) := by
  have hA : ∀ i, (2 : ℤ) • armOf (link4 i) + rOne = emb (four i) := by
    intro i
    have h := (arm_of_link (link4 i)).2.2
    rw [(link4_step i).2] at h
    rw [← h]; unfold perp2 armOf
    funext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hB : ∀ i, (2 : ℤ) • hopOf (link4 i) - rOne = emb (four i) := by
    intro i
    have h := (arm_of_link (link4 i)).2.2
    rw [(link4_step i).2] at h
    exact h
  refine ⟨?_, ?_, hA, ?_, ?_, ?_, ?_, hB⟩
  · decide +kernel
  · decide +kernel
  · intro i j
    rw [hA i, hA j, emb_gram]
  · intro i j
    rw [hA i, hA j, emb_gram, four_gram]
    split_ifs <;> norm_num
  · have h4 : emb (four 0) + emb (four 1) + emb (four 2) + emb (four 3) = 0 := by decide +kernel
    exact h4
  · intro i
    have h := (arm_of_link (link4' i)).2.2
    rw [(link4'_step i).2] at h
    unfold perp2 at h
    rw [h]
    have : emb (-four i) = - emb (four i) := by
      funext k; simp [emb]; ring
    rw [this]

/-- **For every link the part at right angles is `emb` of a step of the four alike (`par = 1`) or of
its opposite (`par = -1`).** -/
theorem links_alike_and_opposite : ∀ l : Link,
    (par l = 1 ∧ ∃ i, (2 : ℤ) • hopOf l - rOne = emb (four i)) ∨
    (par l = -1 ∧ ∃ i, (2 : ℤ) • hopOf l - rOne = - emb (four i)) := by
  intro l
  have key : ∀ l : Link,
      (par l = 1 ∧ ∃ i, (2 : ℤ) • hopOf l - rOne = emb (four i)) ∨
      (par l = -1 ∧ ∃ i, (2 : ℤ) • hopOf l - rOne = - emb (four i)) := by decide +kernel
  exact key l

/-- **They are not roots**: length 6 (the parts of roots at right angles to `rOne`). -/
theorem not_roots : ∀ i, ¬ IsRoot E8 (emb (four i)) := by
  intro i h
  have h1 := Physics.E8.FirstFiveStoreys.pair_self_root h
  have h2 := emb_gram (four i) (four i)
  rw [four_gram] at h2
  simp at h2
  omega

/-! ## (4) What is closed and small -/

theorem first4_places : Physics.E8.FirstFiveStoreys.first4L.length = 24 := by decide +kernel

/-- The three sets of eight. `T0`: `+- rOne, rI, rJ, rK`. -/
def T0 : List V8 := [rOne, rI, rJ, rK, -rOne, -rI, -rJ, -rK]

/-- `T1`: `+-` the four neighbours `hopOf (link4 i)` (that is `rOne + arm`). -/
def T1 : List V8 :=
  let H := (List.finRange 4).map fun i => hopOf (link4 i)
  H ++ H.map Neg.neg

/-- `T2`: `+-` the four arms. -/
def T2 : List V8 :=
  let A := (List.finRange 4).map fun i => armOf (link4 i)
  A ++ A.map Neg.neg

/-- **The 24 roots of a four are three sets of eight**, each closed under opposites: 12 χ in three
sets of four. -/
theorem three_eights : (T0 ++ T1 ++ T2).Perm Physics.E8.FirstFiveStoreys.first4L ∧
    T0.length = 8 ∧ T1.length = 8 ∧ T2.length = 8 := by
  decide +kernel

/-- Two roots of one set pair to 0 (at right angles), 2 (the same) or -2 (opposite). -/
theorem within_set : (∀ r ∈ T0, ∀ s ∈ T0, Physics.E8.FirstFiveStoreys.pair r s = 0 ∨ Physics.E8.FirstFiveStoreys.pair r s = 2 ∨
      Physics.E8.FirstFiveStoreys.pair r s = -2) ∧
    (∀ r ∈ T1, ∀ s ∈ T1, Physics.E8.FirstFiveStoreys.pair r s = 0 ∨ Physics.E8.FirstFiveStoreys.pair r s = 2 ∨ Physics.E8.FirstFiveStoreys.pair r s = -2) ∧
    (∀ r ∈ T2, ∀ s ∈ T2, Physics.E8.FirstFiveStoreys.pair r s = 0 ∨ Physics.E8.FirstFiveStoreys.pair r s = 2 ∨ Physics.E8.FirstFiveStoreys.pair r s = -2) := by
  decide +kernel

/-- Two roots of different sets pair to +1 or -1: they meet (or their opposites do). -/
theorem across_sets : (∀ r ∈ T0, ∀ s ∈ T1, Physics.E8.FirstFiveStoreys.pair r s = 1 ∨ Physics.E8.FirstFiveStoreys.pair r s = -1) ∧
    (∀ r ∈ T0, ∀ s ∈ T2, Physics.E8.FirstFiveStoreys.pair r s = 1 ∨ Physics.E8.FirstFiveStoreys.pair r s = -1) ∧
    (∀ r ∈ T1, ∀ s ∈ T2, Physics.E8.FirstFiveStoreys.pair r s = 1 ∨ Physics.E8.FirstFiveStoreys.pair r s = -1) := by
  decide +kernel

/-- **Each root pairs to +-1 with exactly 16 of the 24, that is, each χ meets all eight χ outside
its own set (and the 16 are a whole number of χ: 8).** -/
theorem meet_card : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L,
    (Physics.E8.FirstFiveStoreys.first4L.filter fun s => decide (Physics.E8.FirstFiveStoreys.pair r s = 1 ∨ Physics.E8.FirstFiveStoreys.pair r s = -1)).length = 16 := by
  decide +kernel

/-- The eight neighbours of a place add to four times the place. -/
theorem sum_nbrs : ∀ h ∈ Physics.E8.FirstFiveStoreys.first4L, (nbrs h).sum = (4 : ℕ) • h := by decide +kernel

/-- **The net inside one frame is round, not flat.** For any additive map `f` (a linear function of
the root's coordinates), the mean of `f` over the eight neighbours of a place is half the value of `f`
at the place. -/
theorem mean_half (f : (Fin 8 → ℤ) →+ ℚ) (h : V8) (hh : h ∈ Physics.E8.FirstFiveStoreys.first4L) :
    (((nbrs h).map f).sum) / 8 = f h / 2 := by
  rw [← map_list_sum, sum_nbrs h hh, map_nsmul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- Not flat: a flat net would give back `f h`. -/
theorem not_flat (f : (Fin 8 → ℤ) →+ ℚ) (h : V8) (hh : h ∈ Physics.E8.FirstFiveStoreys.first4L) (hf : f h ≠ 0) :
    (((nbrs h).map f).sum) / 8 ≠ f h := by
  rw [mean_half f h hh]
  intro e
  apply hf
  linarith

end Mixed.Bridge.HubIsThePlace
