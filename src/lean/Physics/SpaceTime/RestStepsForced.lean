import Physics.SpaceTime.ArmPairNet
import Physics.Stack.MachineShiftsRank
import Physics.Tick.HopAndDay
import Physics.Stack.Nine
import Physics.E8.FirstFiveStoreys

/-!
# The twelve steps at rest are forced, and every way is alike

**Records:** CRY-209
**Shows:**
- Proves the main results (gram4, arms_rOne, restVec_sq, restVec_rOne, rest_frame, rest_frame_iff, quad_ge_two, qRows_ok) on the module's objects.
**Does not show:**
- That a tick IS such a shortest step (that the step is made of arm shifts at all, and the shortest not-re-timing one); that alike ways are taken alike (a fair share of a twelfth: the symmetry only says no way is told from another, not that a walk takes them in the mean; the order of taking is not shown, CRY-189); the.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.RestStepsForced

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HopAndDay Physics.SpaceTime.ArmPairNet

/-! ## Box 2 -/

/-- The whole combination of the four arm shifts. -/
def restVec (a b c d : ℤ) : V := a • arm1 + b • arm2 + c • arm3 + d • arm4

theorem gram4 :
    pair arm1 arm1 = 2 ∧ pair arm2 arm2 = 2 ∧ pair arm3 arm3 = 2 ∧ pair arm4 arm4 = 2 ∧
    pair arm1 arm2 = 0 ∧ pair arm1 arm3 = 0 ∧ pair arm1 arm4 = 0 ∧ pair arm2 arm1 = 0 ∧
    pair arm2 arm3 = 0 ∧ pair arm2 arm4 = 0 ∧ pair arm3 arm1 = 0 ∧ pair arm3 arm2 = 0 ∧
    pair arm3 arm4 = 0 ∧ pair arm4 arm1 = 0 ∧ pair arm4 arm2 = 0 ∧ pair arm4 arm3 = 0 := by
  unfold arm1 arm2 arm3 arm4 hlf rOne; decide +kernel

theorem arms_rOne :
    pair arm1 rOne = -1 ∧ pair arm2 rOne = -1 ∧ pair arm3 rOne = -1 ∧ pair arm4 rOne = -1 := by
  unfold arm1 arm2 arm3 arm4 hlf rOne; decide +kernel

/-- The square of a combination of the arms. -/
theorem restVec_sq (a b c d : ℤ) :
    pair (restVec a b c d) (restVec a b c d) = 2 * (a * a + b * b + c * c + d * d) := by
  obtain ⟨g1, g2, g3, g4, g12, g13, g14, g21, g23, g24, g31, g32, g34, g41, g42, g43⟩ := gram4
  unfold restVec
  simp only [Physics.Tick.HopAndDay.pair_add_left, Physics.Tick.HopAndDay.pair_add_right, pair_smul_left, pair_smul_right, g1, g2, g3, g4, g12,
    g13, g14, g21, g23, g24, g31, g32, g34, g41, g42, g43]
  ring

/-- The pairing of a combination with the place's own root. -/
theorem restVec_rOne (a b c d : ℤ) : pair (restVec a b c d) rOne = -(a + b + c + d) := by
  obtain ⟨h1, h2, h3, h4⟩ := arms_rOne
  unfold restVec
  simp only [Physics.Tick.HopAndDay.pair_add_left, pair_smul_left, h1, h2, h3, h4]
  ring

/-- **What a combination does to the place's own root:** frame `n` goes to `n - (a+b+c+d)`. -/
theorem rest_frame (a b c d n : ℤ) :
    shiftBy (restVec a b c d) (ofPair rOne n) = ofPair rOne (n - (a + b + c + d)) := by
  rw [shiftBy_ofPair, pair_comm rOne, restVec_rOne]
  congr 1

/-- It leaves the place's own root at its frame number exactly when the coefficients add to
nought. -/
theorem rest_frame_iff (a b c d n : ℤ) :
    shiftBy (restVec a b c d) (ofPair rOne n) = ofPair rOne n ↔ a + b + c + d = 0 := by
  rw [rest_frame]
  constructor
  · intro h
    have := (ofPair_inj h).2
    omega
  · intro h
    rw [show n - (a + b + c + d) = n by omega]

/-- Four whole numbers that add to nought and are not all nought: the squares add to at least 2. -/
theorem quad_ge_two (a b c d : ℤ) (hs : a + b + c + d = 0) (hne : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    2 ≤ a * a + b * b + c * c + d * d := by
  by_contra hlt
  have hle : a * a + b * b + c * c + d * d ≤ 1 := by omega
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg c, mul_self_nonneg d]
  have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg d]
  have hd : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> omega

/-- The twelve coefficient rows (one `+1`, one `-1`), each with the pair of arms it is. -/
def qRows : List ((ℤ × ℤ × ℤ × ℤ) × Fin 4 × Fin 4) :=
  [((1, -1, 0, 0), 0, 1), ((1, 0, -1, 0), 0, 2), ((1, 0, 0, -1), 0, 3), ((0, 1, -1, 0), 1, 2),
   ((0, 1, 0, -1), 1, 3), ((0, 0, 1, -1), 2, 3), ((-1, 1, 0, 0), 1, 0), ((-1, 0, 1, 0), 2, 0),
   ((-1, 0, 0, 1), 3, 0), ((0, -1, 1, 0), 2, 1), ((0, -1, 0, 1), 3, 1), ((0, 0, -1, 1), 3, 2)]

theorem qRows_ok : ∀ r ∈ qRows, r.2.1 ≠ r.2.2 ∧
    restVec r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 = arm r.2.1 - arm r.2.2 := by
  unfold qRows restVec arm arm1 arm2 arm3 arm4 hlf rOne; decide +kernel

/-- Equality: one `+1`, one `-1` (a row of `qRows`). -/
theorem quad_eq_two (a b c d : ℤ) (hs : a + b + c + d = 0)
    (hq : a * a + b * b + c * c + d * d = 2) : ∃ r ∈ qRows, r.1 = (a, b, c, d) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg c, mul_self_nonneg d]
  have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg d]
  have hd : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hd1, hd2⟩ := hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    first
    | (exfalso; omega)
    | decide

theorem restVec_zero : restVec 0 0 0 0 = 0 := by simp [restVec]

/-- Each difference of two distinct arms is one of the twelve. -/
theorem arm_diff_is_step (i j : Fin 4) (hij : i ≠ j) :
    ∃ p, Step12 p ∧ Physics.Tick.HopAndDay.emb p = arm i - arm j := by
  obtain ⟨r, hr, hi, hj⟩ := armRows_pairs i j hij
  have hmem : ∀ r ∈ armRows, r.1 ∈ twelve := by decide
  obtain ⟨-, h⟩ := armRows_ok r hr
  rw [hi, hj] at h
  exact ⟨r.1, (mem_twelve_iff _).1 (hmem r hr), h⟩

/-- **Box 2.** A nonzero combination of the four arm shifts that leaves the place's own root at its
frame number has square at least 4, and square exactly 4 iff it is one of the twelve. -/
theorem rest_steps_forced (a b c d : ℤ) (hv : restVec a b c d ≠ 0) (n : ℤ)
    (hk : shiftBy (restVec a b c d) (ofPair rOne n) = ofPair rOne n) :
    4 ≤ pair (restVec a b c d) (restVec a b c d) ∧
    (pair (restVec a b c d) (restVec a b c d) = 4 ↔
      ∃ p, Step12 p ∧ restVec a b c d = Physics.Tick.HopAndDay.emb p) := by
  have hs := (rest_frame_iff a b c d n).1 hk
  have hne : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hv restVec_zero
  have h2 := quad_ge_two a b c d hs hne
  have hsq := restVec_sq a b c d
  refine ⟨by omega, ?_⟩
  constructor
  · intro h4
    obtain ⟨r, hr, hr1⟩ := quad_eq_two a b c d hs (by omega)
    obtain ⟨hne', he⟩ := qRows_ok r hr
    rw [hr1] at he
    obtain ⟨p, hp, hpe⟩ := arm_diff_is_step r.2.1 r.2.2 hne'
    exact ⟨p, hp, he.trans hpe.symm⟩
  · rintro ⟨⟨x, y, z⟩, hp, heq⟩
    rw [heq, norm_two_coords]
    have := step12_norm (x, y, z) hp
    simp only at this
    omega

/-- Each of the twelve leaves the place's own root at its frame number. -/
theorem twelve_keep_frame (p : ℤ × ℤ × ℤ) (_hp : Step12 p) (n : ℤ) :
    shiftBy (Physics.Tick.HopAndDay.emb p) (ofPair rOne n) = ofPair rOne n := by
  rw [shiftBy_ofPair, pair_comm rOne, pair_emb_rOne]
  simp

/-! ## Box 3: the axis mirrors alone -/

/-- The mirror in `r` on a vector of E8's lattice. -/
def mir (r v : V) : V := v - pair v r • r

/-- A word of mirrors, the first applied last. -/
def act : List V → V → V
  | [], v => v
  | r :: w, v => mir r (act w v)

theorem mir_neg (r v : V) : mir (-r) v = mir r v := by
  unfold mir
  have : pair v (-r) = -pair v r := by
    have := pair_smul_right (-1) v r
    simpa only [neg_smul, one_smul, neg_mul, one_mul] using this
  rw [this]
  simp

theorem mir_sub (r a b : V) : mir r (a - b) = mir r a - mir r b := by
  unfold mir
  rw [pair_sub_left, sub_smul]
  abel

theorem act_sub (w : List V) (a b : V) : act w (a - b) = act w a - act w b := by
  induction w with
  | nil => rfl
  | cons r w ih => simp only [act, ih, mir_sub]

theorem mir_pair (r u v : V) (hr : pair r r = 2) : pair (mir r u) (mir r v) = pair u v := by
  unfold mir
  have c1 := pair_comm r v
  simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right, hr, ← c1]
  have c2 := pair_comm r u
  rw [← c2]
  ring

/-- **A word of mirrors in E8's roots keeps the form.** -/
theorem act_pair (w : List V) (hw : ∀ r ∈ w, pair r r = 2) (u v : V) :
    pair (act w u) (act w v) = pair u v := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    simp only [act]
    rw [mir_pair r _ _ (hw r (by simp)), ih (fun x hx => hw x (by simp [hx]))]

/-- The six roots of the first four at right angles to `rOne`. -/
def sixL : List V := [rI, -rI, rJ, -rJ, rK, -rK]

theorem perp_six : ∀ r ∈ Physics.E8.FirstFiveStoreys.first4L, pair r rOne = 0 → r ∈ sixL := by
  unfold sixL rI rJ rK rOne; decide +kernel

theorem six_perp : ∀ r ∈ sixL, r ∈ Physics.E8.FirstFiveStoreys.first4L ∧ pair r rOne = 0 := by
  unfold sixL rI rJ rK rOne; decide +kernel

theorem pair_emb_rI (x y z : ℤ) : pair (Physics.Tick.HopAndDay.emb (x, y, z)) rI = 2 * x := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := gram3
  show pair (x • rI + y • rJ + z • rK) rI = _
  simp only [Physics.Tick.HopAndDay.pair_add_left, pair_smul_left, a1, a5, a7]; ring
theorem pair_emb_rJ (x y z : ℤ) : pair (Physics.Tick.HopAndDay.emb (x, y, z)) rJ = 2 * y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := gram3
  show pair (x • rI + y • rJ + z • rK) rJ = _
  simp only [Physics.Tick.HopAndDay.pair_add_left, pair_smul_left, a2, a4, a9]; ring
theorem pair_emb_rK (x y z : ℤ) : pair (Physics.Tick.HopAndDay.emb (x, y, z)) rK = 2 * z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := gram3
  show pair (x • rI + y • rJ + z • rK) rK = _
  simp only [Physics.Tick.HopAndDay.pair_add_left, pair_smul_left, a3, a6, a8]; ring

theorem mir_rI (x y z : ℤ) : mir rI (Physics.Tick.HopAndDay.emb (x, y, z)) = Physics.Tick.HopAndDay.emb (-x, y, z) := by
  unfold mir; rw [pair_emb_rI]
  show x • rI + y • rJ + z • rK - (2 * x) • rI = (-x) • rI + y • rJ + z • rK
  module
theorem mir_rJ (x y z : ℤ) : mir rJ (Physics.Tick.HopAndDay.emb (x, y, z)) = Physics.Tick.HopAndDay.emb (x, -y, z) := by
  unfold mir; rw [pair_emb_rJ]
  show x • rI + y • rJ + z • rK - (2 * y) • rJ = x • rI + (-y) • rJ + z • rK
  module
theorem mir_rK (x y z : ℤ) : mir rK (Physics.Tick.HopAndDay.emb (x, y, z)) = Physics.Tick.HopAndDay.emb (x, y, -z) := by
  unfold mir; rw [pair_emb_rK]
  show x • rI + y • rJ + z • rK - (2 * z) • rK = x • rI + y • rJ + (-z) • rK
  module

/-- One axis mirror changes the signs of the coordinates only. -/
theorem mir_six (r : V) (hr : r ∈ sixL) (q : ℤ × ℤ × ℤ) :
    ∃ q', mir r (Physics.Tick.HopAndDay.emb q) = Physics.Tick.HopAndDay.emb q' ∧
      (q'.1 = q.1 ∨ q'.1 = -q.1) ∧ (q'.2.1 = q.2.1 ∨ q'.2.1 = -q.2.1) ∧
      (q'.2.2 = q.2.2 ∨ q'.2.2 = -q.2.2) := by
  obtain ⟨x, y, z⟩ := q
  simp only [sixL, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, mir_rI x y z, by simp⟩
  · rw [mir_neg]; exact ⟨_, mir_rI x y z, by simp⟩
  · exact ⟨_, mir_rJ x y z, by simp⟩
  · rw [mir_neg]; exact ⟨_, mir_rJ x y z, by simp⟩
  · exact ⟨_, mir_rK x y z, by simp⟩
  · rw [mir_neg]; exact ⟨_, mir_rK x y z, by simp⟩

/-- **Every word of the mirrors that fix `rOne` acts on the three by sign changes.** -/
theorem axis_words_signs (w : List V) (hw : ∀ r ∈ w, r ∈ sixL) (p : ℤ × ℤ × ℤ) :
    ∃ q, act w (Physics.Tick.HopAndDay.emb p) = Physics.Tick.HopAndDay.emb q ∧
      (q.1 = p.1 ∨ q.1 = -p.1) ∧ (q.2.1 = p.2.1 ∨ q.2.1 = -p.2.1) ∧
      (q.2.2 = p.2.2 ∨ q.2.2 = -p.2.2) := by
  induction w with
  | nil => exact ⟨p, rfl, by simp⟩
  | cons r w ih =>
    obtain ⟨q, hq, h1, h2, h3⟩ := ih (fun x hx => hw x (by simp [hx]))
    obtain ⟨q', hq', g1, g2, g3⟩ := mir_six r (hw r (by simp)) q
    refine ⟨q', ?_, ?_⟩
    · simp only [act, hq, hq']
    · refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **The axis mirrors do not carry any of the twelve to a step with another zero coordinate**: a
step keeps which of its three coordinates are nought, so `(1,1,0)` never goes to `(1,0,1)`. -/
theorem axis_no_carry (w : List V) (hw : ∀ r ∈ w, r ∈ sixL) (p q : ℤ × ℤ × ℤ)
    (h : act w (Physics.Tick.HopAndDay.emb p) = Physics.Tick.HopAndDay.emb q) :
    (p.1 = 0 ↔ q.1 = 0) ∧ (p.2.1 = 0 ↔ q.2.1 = 0) ∧ (p.2.2 = 0 ↔ q.2.2 = 0) := by
  obtain ⟨q', hq', h1, h2, h3⟩ := axis_words_signs w hw p
  have : q' = q := emb_injective (hq'.symm.trans h)
  subst this
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem axis_no_carry_example (w : List V) (hw : ∀ r ∈ w, r ∈ sixL) :
    act w (Physics.Tick.HopAndDay.emb (1, 1, 0)) ≠ Physics.Tick.HopAndDay.emb (1, 0, 1) := by
  intro h
  have := (axis_no_carry w hw _ _ h).2.1
  simp at this

/-- The three single flips, and the flips are all there is: the group of the six mirrors on the
three is the eight sign changes (each of the three flips is one mirror, they commute). -/
theorem axis_flips (x y z : ℤ) :
    act [rI] (Physics.Tick.HopAndDay.emb (x, y, z)) = Physics.Tick.HopAndDay.emb (-x, y, z) ∧
    act [rJ] (Physics.Tick.HopAndDay.emb (x, y, z)) = Physics.Tick.HopAndDay.emb (x, -y, z) ∧
    act [rK] (Physics.Tick.HopAndDay.emb (x, y, z)) = Physics.Tick.HopAndDay.emb (x, y, -z) :=
  ⟨mir_rI x y z, mir_rJ x y z, mir_rK x y z⟩

/-- **The four arms.** -/
def armsL : List V := [arm1, arm2, arm3, arm4]

/-- One axis mirror breaks the set of the four arms (it sends an arm to an arm of the other
tetrahedron at `rOne`), two of them keep it. -/
theorem mirror_axis_breaks_arms : ¬ ∀ i : Fin 4, mir rI (arm i) ∈ armsL := by
  unfold armsL arm arm1 arm2 arm3 arm4 hlf rOne rI mir; decide +kernel

theorem two_axis_mirrors_keep_arms : ∀ i : Fin 4, mir rI (mir rJ (arm i)) ∈ armsL ∧
    mir rJ (mir rK (arm i)) ∈ armsL ∧ mir rI (mir rK (arm i)) ∈ armsL := by
  unfold armsL arm arm1 arm2 arm3 arm4 hlf rOne rI rJ rK mir; decide +kernel

/-! ## Box 3: the words of E8 mirrors that do it -/

/-- The 24 words: for each permutation of the four arms (the list `[pi 0, pi 1, pi 2, pi 3]`) a
word of at most four mirrors in roots of E8 (found by a search in the exact calculator). -/
def rows : List (List (Fin 4) × List V) := [
  ([0, 1, 2, 3], []),
  ([0, 1, 3, 2], [![0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 1, 2, 2, 1, 0, 0]]),
  ([0, 2, 1, 3], [![1, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 2, 2, 2, 1, 0, 0]]),
  ([0, 2, 3, 1], [![0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 1, 2, 2, 1, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 1, 2, 1, 0, 0, 0]]),
  ([0, 3, 1, 2], [![1, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 2, 2, 2, 1, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 1, 2, 1, 0, 0, 0]]),
  ([0, 3, 2, 1], [![1, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 1, 2, 1, 0, 0, 0]]),
  ([1, 0, 2, 3], [![0, 0, 0, 0, 1, 1, 0, 0], ![0, 1, 1, 2, 1, 1, 0, 0]]),
  ([1, 0, 3, 2], [![0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 1, 2, 1, 0, 0, 0]]),
  ([1, 2, 0, 3], [![1, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 2, 2, 2, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0]]),
  ([1, 2, 3, 0], [![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0]]),
  ([1, 3, 0, 2], [![1, 1, 1, 2, 1, 1, 0, 0], ![1, 1, 2, 2, 2, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 1, 0, 0, 0]]),
  ([1, 3, 2, 0], [![0, 0, 0, 0, 1, 1, 0, 0], ![0, 1, 1, 2, 1, 1, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 1, 2, 1, 0, 0, 0]]),
  ([2, 0, 1, 3], [![0, 0, 0, 0, 1, 1, 0, 0], ![0, 1, 1, 2, 1, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0]]),
  ([2, 0, 3, 1], [![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 1, 0, 0, 0]]),
  ([2, 1, 0, 3], [![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0]]),
  ([2, 1, 3, 0], [![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0]]),
  ([2, 3, 0, 1], [![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 1, 0, 0, 0]]),
  ([2, 3, 1, 0], [![0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 1, 2, 2, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]]),
  ([3, 0, 1, 2], [![0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 1, 2, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0]]),
  ([3, 0, 2, 1], [![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 1, 2, 1, 0, 0, 0]]),
  ([3, 1, 0, 2], [![0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 1, 2, 2, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 2, 1, 0, 0, 0]]),
  ([3, 1, 2, 0], [![1, 1, 1, 2, 2, 1, 0, 0], ![1, 1, 2, 2, 1, 1, 0, 0]]),
  ([3, 2, 0, 1], [![0, 0, 0, 0, 1, 1, 0, 0], ![0, 1, 1, 2, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]]),
  ([3, 2, 1, 0], [![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]])
]

theorem rows_ok : ∀ r ∈ rows, (∀ x ∈ r.2, pair x x = 2) ∧ act r.2 rOne = rOne ∧
    ∀ k : Fin 4, act r.2 (arm k) = arm (r.1.getD k 0) := by
  decide +kernel

theorem rows_four : ∀ r ∈ rows, ∀ v ∈ Physics.E8.FirstFiveStoreys.first4L,
    act r.2 v ∈ Physics.E8.FirstFiveStoreys.first4L := by
  decide +kernel

theorem rows_cover : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
    ∃ r ∈ rows, r.1.getD i 0 = k ∧ r.1.getD j 0 = l := by
  decide +kernel

theorem rows_perms : rows.length = 24 ∧ (rows.map Prod.fst).Nodup ∧
    ∀ r ∈ rows, r.1.Perm [0, 1, 2, 3] := by
  decide +kernel

theorem rows_all : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∃ r ∈ rows, r.1 = [a, b, c, d] := by
  decide +kernel

/-- The words use mirrors in roots outside the first four (the four's own mirrors cannot do it). -/
theorem rows_outside : ∃ r ∈ rows, ∃ x ∈ r.2, x ∉ Physics.E8.FirstFiveStoreys.first4L := by
  decide +kernel

/-- **All 24 permutations of the four arms are reached** (the odd ones too), each by a word of
mirrors in roots of E8 that fixes `rOne` and keeps the form and the first four's 24 roots. -/
theorem all_arm_perms (f : Fin 4 → Fin 4) (hf : Function.Injective f) :
    ∃ w : List V, (∀ x ∈ w, IsRoot E8 x) ∧ (∀ u v, pair (act w u) (act w v) = pair u v) ∧
      act w rOne = rOne ∧ (∀ k, act w (arm k) = arm (f k)) ∧
      (∀ v ∈ Physics.E8.FirstFiveStoreys.first4L, act w v ∈ Physics.E8.FirstFiveStoreys.first4L) := by
  have h01 := hf.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h02 := hf.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h03 := hf.ne (show (0 : Fin 4) ≠ 3 by decide)
  have h12 := hf.ne (show (1 : Fin 4) ≠ 2 by decide)
  have h13 := hf.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h23 := hf.ne (show (2 : Fin 4) ≠ 3 by decide)
  have hnd : [f 0, f 1, f 2, f 3].Nodup :=
    List.nodup_cons.2 ⟨by simp [h01, h02, h03], List.nodup_cons.2 ⟨by simp [h12, h13],
      List.nodup_cons.2 ⟨by simp [h23], List.nodup_singleton _⟩⟩⟩
  obtain ⟨r, hr, hr1⟩ := rows_all _ _ _ _ hnd
  obtain ⟨h1, h2, h3⟩ := rows_ok r hr
  refine ⟨r.2, fun x hx => norm_two_root _ (h1 x hx), act_pair _ h1, h2, ?_, rows_four r hr⟩
  intro k
  rw [h3, hr1]
  fin_cases k <;> rfl

/-- **The heart: the twelve are one orbit.** For any two of the twelve there is a word of mirrors
in roots of E8 that fixes `rOne`, keeps the form, carries the four arms to the four arms (as a
set), keeps the first four's 24 roots, and takes one to the other. -/
theorem twelve_one_orbit (p q : ℤ × ℤ × ℤ) (hp : Step12 p) (hq : Step12 q) :
    ∃ w : List V, (∀ x ∈ w, IsRoot E8 x) ∧ (∀ u v, pair (act w u) (act w v) = pair u v) ∧
      act w rOne = rOne ∧ (∀ k, ∃ k', act w (arm k) = arm k') ∧
      (∀ v ∈ Physics.E8.FirstFiveStoreys.first4L, act w v ∈ Physics.E8.FirstFiveStoreys.first4L) ∧
      act w (Physics.Tick.HopAndDay.emb p) = Physics.Tick.HopAndDay.emb q := by
  obtain ⟨i, j, hij, hpe⟩ := (twelve_are_arm_pairs p).1 hp
  obtain ⟨k, l, hkl, hqe⟩ := (twelve_are_arm_pairs q).1 hq
  obtain ⟨r, hr, hri, hrj⟩ := rows_cover i j k l hij hkl
  obtain ⟨h1, h2, h3⟩ := rows_ok r hr
  refine ⟨r.2, fun x hx => norm_two_root _ (h1 x hx), act_pair _ h1, h2,
    fun k => ⟨r.1.getD k 0, h3 k⟩, rows_four r hr, ?_⟩
  rw [hpe, act_sub, h3, h3, hri, hrj, hqe]

end Physics.SpaceTime.RestStepsForced
