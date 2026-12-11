import Physics.Stack.Nine

/-!
# A hop is a day, two mirrors are a shift, and what the shifts reach

**Records:** CRY-123
**Shows:**
- `form_polar`, `pair9_ofPair`: for nine-vectors the pairing `u ⬝ᵥ (C9 *ᵥ v)` is the E8 pairing of their E8 parts, so it does not see the frame count (`delta` is in the kernel).
- `mirror_ofPair`, `hop`: the mirror of E9 in `ofPair a m` (`mirrorR`: `v - (v ⬝ᵥ (C9 *ᵥ r)) • r`) sends `ofPair h n` to `ofPair (h - pair h a • a) (n - pair h a * m)`; when `pair h a = -1` (a meeting) this is `ofPair (h + a) (n + m)`: one hop, and `m` frames; with `m = 1` one day (`hop_day`).
- `hub_delta`: for any five whole-number vectors with `2h + a1 + a2 + a3 + a4 = 0`, the five `2 • ofPair h 0 + ofPair a1 0 + ofPair a2 0 + ofPair a3 0 + ofPair a4 1` add to exactly `delta`: the hub's one relation is nought in a frame and one day in the stack.
- `shift_two_mirrors`, `shift_two_mirrors_rev`: for a root `a` and every nine-vector `v`, the mirror in `ofPair a 1` after the mirror in `ofPair a 0` is `Nine.shiftBy a` (the frame count moves by `pair (wOf v) a`, the E8 part stays); in the other order it is `shiftBy (-a)`; with `ofPair a m` it is `shiftBy (m • a)`.
- The eight whole steps. On clean objects: `rOne` (node 2's simple root), `rI` (node 3's), `rJ` (minus node 5's), `rK` (the highest root of the first four: nodes 2 to 5), the same roots as the old map's bridge file names them, restated here. `emb (x, y, z) = x rI + y rJ + z rK`.
**Does not show:**
- That a root is a place, a meeting is a link, a shift is a place far away, the frame step is a day: our reading (28 Nov; model status: our reading). The choice of the four roots `rOne, rI, rJ, rK` and of the sign steps: a choice (see item 7).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.HopAndDay

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine

/-! ## Pairing facts -/

theorem pair_add_left (a b c : Fin 8 → ℤ) : pair (a + b) c = pair a c + pair b c := by
  simp [pair, add_dotProduct]

theorem pair_add_right (a b c : Fin 8 → ℤ) : pair a (b + c) = pair a b + pair a c := by
  simp [pair, Matrix.mulVec_add, dotProduct_add]

theorem ofPair_add (a b : Fin 8 → ℤ) (n m : ℤ) :
    ofPair (a + b) (n + m) = ofPair a n + ofPair b m := by
  apply ext9
  · rw [wOf_ofPair, wOf_add, wOf_ofPair, wOf_ofPair]
  · rw [frameOf_ofPair, frameOf_add, frameOf_ofPair, frameOf_ofPair]

/-- The pairing of nine-vectors (`u ⬝ᵥ (C9 *ᵥ v)`) is the E8 pairing of their E8 parts. -/
theorem form_polar (u v : Fin 9 → ℤ) : u ⬝ᵥ (C9 *ᵥ v) = pair (wOf u) (wOf v) := by
  simp [pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, CartanMatrix.E] <;> ring

theorem pair9_ofPair (a b : Fin 8 → ℤ) (n m : ℤ) :
    ofPair a n ⬝ᵥ (C9 *ᵥ ofPair b m) = pair a b := by
  rw [form_polar, wOf_ofPair, wOf_ofPair]

/-! ## The mirror in a nine-vector, and the hop -/

/-- The mirror of E9 in the nine-vector `r`: `v - (v ⬝ᵥ (C9 *ᵥ r)) • r`. -/
def mirrorR (r v : Fin 9 → ℤ) : Fin 9 → ℤ := v - (v ⬝ᵥ (C9 *ᵥ r)) • r

theorem mirror_zero_is_mirrorRoot (a v : Fin 9 → ℤ) :
    mirrorR (ofPair (wOf a) 0) v = mirrorRoot (wOf a) v := by
  unfold mirrorR mirrorRoot
  rw [form_polar, wOf_ofPair]

theorem mirror_ofPair (h a : Fin 8 → ℤ) (n m : ℤ) :
    mirrorR (ofPair a m) (ofPair h n) = ofPair (h - pair h a • a) (n - pair h a * m) := by
  unfold mirrorR
  rw [pair9_ofPair]
  apply ext9
  · rw [wOf_sub, wOf_smul, wOf_ofPair, wOf_ofPair, wOf_ofPair]
  · rw [frameOf_sub, frameOf_smul, frameOf_ofPair, frameOf_ofPair, frameOf_ofPair]

/-- **The hop.** If `h` and `a` pair `-1` (a meeting), the mirror of E9 in `a` taken at frame `m`
sends `h` at frame `n` to `h + a` at frame `n + m`. -/
theorem hop (h a : Fin 8 → ℤ) (n m : ℤ) (hp : pair h a = -1) :
    mirrorR (ofPair a m) (ofPair h n) = ofPair (h + a) (n + m) := by
  rw [mirror_ofPair, hp]
  congr 1
  · simp
  · ring

/-- **One hop, one day** (`m = 1`). -/
theorem hop_day (h a : Fin 8 → ℤ) (n : ℤ) (hp : pair h a = -1) :
    mirrorR (ofPair a 1) (ofPair h n) = ofPair (h + a) (n + 1) := hop h a n 1 hp

/-- The mirror's root is a root of E9 when `a` is a root of E8. -/
theorem mirror_root_is_root9 (a : Fin 8 → ℤ) (m : ℤ) (ha : IsRoot E8 a) :
    IsRoot9 (ofPair a m) := by
  rw [root9_iff, wOf_ofPair]; exact ha

/-! ## The hub with four arms -/

theorem hub_delta (h a1 a2 a3 a4 : Fin 8 → ℤ) (hub : (2 : ℤ) • h + a1 + a2 + a3 + a4 = 0) :
    (2 : ℤ) • ofPair h 0 + ofPair a1 0 + ofPair a2 0 + ofPair a3 0 + ofPair a4 1 = delta := by
  apply ext9
  · simp only [wOf_add, wOf_smul, wOf_ofPair, wOf_delta]
    exact hub
  · simp only [frameOf_add, frameOf_smul, frameOf_ofPair, frameOf_delta]
    norm_num

/-- Four mirrors in turn, each taken one frame up: `h` goes round the four arms to `-h` and four
frames on. Hypotheses: each arm meets the hub, the arms are at right angles in pairs, and the hub
relation holds. -/
theorem hub_chain (h a1 a2 a3 a4 : Fin 8 → ℤ) (n : ℤ)
    (hub : (2 : ℤ) • h + a1 + a2 + a3 + a4 = 0)
    (p1 : pair h a1 = -1) (p2 : pair h a2 = -1) (p3 : pair h a3 = -1) (p4 : pair h a4 = -1)
    (o12 : pair a1 a2 = 0) (o13 : pair a1 a3 = 0) (o14 : pair a1 a4 = 0)
    (o23 : pair a2 a3 = 0) (o24 : pair a2 a4 = 0) (o34 : pair a3 a4 = 0) :
    mirrorR (ofPair a4 1) (mirrorR (ofPair a3 1) (mirrorR (ofPair a2 1)
      (mirrorR (ofPair a1 1) (ofPair h n)))) = ofPair (-h) (n + 4) := by
  have q2 : pair (h + a1) a2 = -1 := by rw [pair_add_left, p2, o12]; norm_num
  have q3 : pair (h + a1 + a2) a3 = -1 := by
    rw [pair_add_left, pair_add_left, p3, o13, o23]; norm_num
  have q4 : pair (h + a1 + a2 + a3) a4 = -1 := by
    rw [pair_add_left, pair_add_left, pair_add_left, p4, o14, o24, o34]; norm_num
  rw [hop h a1 n 1 p1, hop _ a2 _ 1 q2, hop _ a3 _ 1 q3, hop _ a4 _ 1 q4]
  have e : h + a1 + a2 + a3 + a4 = -h := by
    funext i
    have := congrFun hub i
    simp at this ⊢
    omega
  rw [e]
  congr 1
  ring

/-! ## The eight whole steps, on clean objects -/

/-- Node 2's simple root of E8 in the tower's order (the hub, a "place"; our reading). -/
def rOne : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]
/-- Node 3's simple root. -/
def rI : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 0, 0, 0]
/-- Minus node 5's simple root. -/
def rJ : Fin 8 → ℤ := ![0, 0, 0, 0, -1, 0, 0, 0]
/-- The highest root of the first four (nodes 2 to 5). -/
def rK : Fin 8 → ℤ := ![0, 1, 1, 2, 1, 0, 0, 0]

/-- The whole step with signs `(x, y, z)`: `x rI + y rJ + z rK`. -/
def emb (p : ℤ × ℤ × ℤ) : Fin 8 → ℤ := p.1 • rI + p.2.1 • rJ + p.2.2 • rK

theorem emb_add (p q : ℤ × ℤ × ℤ) : emb (p + q) = emb p + emb q := by
  unfold emb
  simp only [Prod.fst_add, Prod.snd_add, add_smul]
  abel

theorem emb_zero : emb 0 = 0 := by simp [emb]

theorem emb_apply (x y z : ℤ) : emb (x, y, z) = ![0, z, x + z, 2 * z, z - y, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [emb, rI, rJ, rK] <;> ring

theorem emb_injective : Function.Injective emb := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  rw [emb_apply, emb_apply] at h
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp at h2 h3 h4
  simp only [Prod.mk.injEq]
  omega

/-- The root `hlf` with `2 hlf = rOne + step`: `(0, (1+z)/2, (x+z)/2, z, (z-y)/2, 0, 0, 0)`. -/
def hlf (x y z : ℤ) : Fin 8 → ℤ := ![0, (1 + z) / 2, (x + z) / 2, z, (z - y) / 2, 0, 0, 0]

/-- The steps, as sign triples. -/
def stepSet : Set (ℤ × ℤ × ℤ) :=
  {s | (s.1 = 1 ∨ s.1 = -1) ∧ (s.2.1 = 1 ∨ s.2.1 = -1) ∧ (s.2.2 = 1 ∨ s.2.2 = -1)}

theorem shiftBy_add' (β γ : Fin 8 → ℤ) (v : Fin 9 → ℤ) :
    shiftBy (β + γ) v = shiftBy β (shiftBy γ v) := by
  have hw : wOf (shiftBy γ v) = wOf v := by
    unfold shiftBy
    rw [wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]
  unfold shiftBy at *
  rw [hw, pair_add_right, add_smul]
  abel

theorem shiftBy_zero (v : Fin 9 → ℤ) : shiftBy 0 v = v := by
  unfold shiftBy
  have : pair (wOf v) 0 = 0 := by simp [pair]
  rw [this]; simp

/-- **The eight steps are two root shifts each.** For `(x, y, z)` in `{1, -1}³`: `hlf` and
`hlf - rOne` are roots; `rOne` meets `hlf - rOne` (pairing `-1`), so `hlf = rOne + (hlf - rOne)` is
a hop; `hlf` and `hlf - rOne` pair `+1`; and their sum is the step `emb (x, y, z)`. -/
theorem step_two_roots (x y z : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) :
    IsRoot E8 (hlf x y z) ∧ IsRoot E8 (hlf x y z - rOne) ∧
      pair rOne (hlf x y z - rOne) = -1 ∧ pair (hlf x y z) (hlf x y z - rOne) = 1 ∧
      hlf x y z + (hlf x y z - rOne) = emb (x, y, z) ∧ hlf x y z = rOne + (hlf x y z - rOne) := by
  have key : ∀ x y z : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) →
      pair (hlf x y z) (hlf x y z) = 2 ∧ pair (hlf x y z - rOne) (hlf x y z - rOne) = 2 ∧
      pair rOne (hlf x y z - rOne) = -1 ∧ pair (hlf x y z) (hlf x y z - rOne) = 1 ∧
      hlf x y z + (hlf x y z - rOne) = emb (x, y, z) := by
    intro x y z hx hy hz
    rw [emb_apply]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨k1, k2, k3, k4, k5⟩ := key x y z hx hy hz
  exact ⟨norm_two_root _ k1, norm_two_root _ k2, k3, k4, k5, by abel⟩

theorem step_in_group (x y z : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) : InGroup (shiftBy (emb (x, y, z))) := by
  obtain ⟨r1, r2, -, -, hs, -⟩ := step_two_roots x y z hx hy hz
  have e : ∀ v, shiftBy (emb (x, y, z)) v = shiftBy (hlf x y z) (shiftBy (hlf x y z - rOne) v) := by
    intro v
    rw [← hs, shiftBy_add']
  exact InGroup.congr e (InGroup.comp (shift_in_group _ r1) (shift_in_group _ r2))

/-- The four steps with an even number of minus signs: arms `hlf - rOne`. -/
def arm1 : Fin 8 → ℤ := hlf 1 1 1 - rOne
def arm2 : Fin 8 → ℤ := hlf 1 (-1) (-1) - rOne
def arm3 : Fin 8 → ℤ := hlf (-1) 1 (-1) - rOne
def arm4 : Fin 8 → ℤ := hlf (-1) (-1) 1 - rOne

/-- **The hub with four arms**, on the chosen four: `rOne` is a root of E8, so are the four arms,
`2 rOne + arms = 0`, each arm meets `rOne` (pairing `-1`), and the arms are at right angles in
pairs. -/
theorem hub_instance :
    IsRoot E8 rOne ∧ IsRoot E8 arm1 ∧ IsRoot E8 arm2 ∧ IsRoot E8 arm3 ∧ IsRoot E8 arm4 ∧
    (2 : ℤ) • rOne + arm1 + arm2 + arm3 + arm4 = 0 ∧
    pair rOne arm1 = -1 ∧ pair rOne arm2 = -1 ∧ pair rOne arm3 = -1 ∧ pair rOne arm4 = -1 ∧
    pair arm1 arm2 = 0 ∧ pair arm1 arm3 = 0 ∧ pair arm1 arm4 = 0 ∧
    pair arm2 arm3 = 0 ∧ pair arm2 arm4 = 0 ∧ pair arm3 arm4 = 0 := by
  have a : pair rOne rOne = 2 ∧ pair arm1 arm1 = 2 ∧ pair arm2 arm2 = 2 ∧ pair arm3 arm3 = 2 ∧
      pair arm4 arm4 = 2 := by
    unfold arm1 arm2 arm3 arm4 hlf rOne; decide +kernel
  have b : (2 : ℤ) • rOne + arm1 + arm2 + arm3 + arm4 = 0 := by
    unfold arm1 arm2 arm3 arm4 hlf rOne; decide +kernel
  have c : pair rOne arm1 = -1 ∧ pair rOne arm2 = -1 ∧ pair rOne arm3 = -1 ∧
      pair rOne arm4 = -1 ∧ pair arm1 arm2 = 0 ∧ pair arm1 arm3 = 0 ∧ pair arm1 arm4 = 0 ∧
      pair arm2 arm3 = 0 ∧ pair arm2 arm4 = 0 ∧ pair arm3 arm4 = 0 := by
    unfold arm1 arm2 arm3 arm4 hlf rOne; decide +kernel
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := c
  exact ⟨norm_two_root _ a0, norm_two_root _ a1, norm_two_root _ a2, norm_two_root _ a3,
    norm_two_root _ a4, b, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩

/-- **The hub in the stack, as the explorer computed it** (items 1 to 3 on the chosen four): the
five vectors add to `delta` with the fourth arm one frame up, and the four mirrors in the arms
taken one frame up in turn carry the hub at frame `n` to its opposite at frame `n + 4`. -/
theorem hub_stack (n : ℤ) :
    (2 : ℤ) • ofPair rOne 0 + ofPair arm1 0 + ofPair arm2 0 + ofPair arm3 0 + ofPair arm4 1
      = delta ∧
    mirrorR (ofPair arm4 1) (mirrorR (ofPair arm3 1) (mirrorR (ofPair arm2 1)
      (mirrorR (ofPair arm1 1) (ofPair rOne n)))) = ofPair (-rOne) (n + 4) := by
  obtain ⟨-, -, -, -, -, hub, p1, p2, p3, p4, o12, o13, o14, o23, o24, o34⟩ := hub_instance
  exact ⟨hub_delta _ _ _ _ _ hub, hub_chain _ _ _ _ _ n hub p1 p2 p3 p4 o12 o13 o14 o23 o24 o34⟩

/-- The table of the five nine-vectors of the stack under `C9`: 2 on the diagonal, `-1` from the
hub to each arm, `0` between arms (the frame counts do not enter, `pair9_ofPair`). -/
theorem hub_table :
    (ofPair rOne 0 ⬝ᵥ (C9 *ᵥ ofPair rOne 0) = 2 ∧ ofPair arm1 0 ⬝ᵥ (C9 *ᵥ ofPair arm1 0) = 2 ∧
      ofPair arm2 0 ⬝ᵥ (C9 *ᵥ ofPair arm2 0) = 2 ∧ ofPair arm3 0 ⬝ᵥ (C9 *ᵥ ofPair arm3 0) = 2 ∧
      ofPair arm4 1 ⬝ᵥ (C9 *ᵥ ofPair arm4 1) = 2) ∧
    (ofPair rOne 0 ⬝ᵥ (C9 *ᵥ ofPair arm1 0) = -1 ∧ ofPair rOne 0 ⬝ᵥ (C9 *ᵥ ofPair arm2 0) = -1 ∧
      ofPair rOne 0 ⬝ᵥ (C9 *ᵥ ofPair arm3 0) = -1 ∧ ofPair rOne 0 ⬝ᵥ (C9 *ᵥ ofPair arm4 1) = -1) ∧
    (ofPair arm1 0 ⬝ᵥ (C9 *ᵥ ofPair arm2 0) = 0 ∧ ofPair arm1 0 ⬝ᵥ (C9 *ᵥ ofPair arm3 0) = 0 ∧
      ofPair arm1 0 ⬝ᵥ (C9 *ᵥ ofPair arm4 1) = 0 ∧ ofPair arm2 0 ⬝ᵥ (C9 *ᵥ ofPair arm3 0) = 0 ∧
      ofPair arm2 0 ⬝ᵥ (C9 *ᵥ ofPair arm4 1) = 0 ∧ ofPair arm3 0 ⬝ᵥ (C9 *ᵥ ofPair arm4 1) = 0) := by
  obtain ⟨r0, r1, r2, r3, r4, -, p1, p2, p3, p4, o12, o13, o14, o23, o24, o34⟩ := hub_instance
  simp only [pair9_ofPair]
  exact ⟨⟨root_norm_two _ r0, root_norm_two _ r1, root_norm_two _ r2, root_norm_two _ r3,
    root_norm_two _ r4⟩, ⟨p1, p2, p3, p4⟩, ⟨o12, o13, o14, o23, o24, o34⟩⟩

/-! ## Two mirrors are a shift -/

theorem shift_two_mirrors_gen (a : Fin 8 → ℤ) (ha : pair a a = 2) (m : ℤ) (v : Fin 9 → ℤ) :
    mirrorR (ofPair a m) (mirrorR (ofPair a 0) v) = shiftBy (m • a) v := by
  rw [← ofPair_wOf v]
  rw [mirror_ofPair, mirror_ofPair, shiftBy_ofPair]
  have e : pair (wOf v - pair (wOf v) a • a) a = - pair (wOf v) a := by
    rw [pair_sub_left, pair_smul_left, ha]; ring
  rw [e, pair_smul_right]
  congr 1
  · simp
  · ring

theorem shift_two_mirrors_rev_gen (a : Fin 8 → ℤ) (ha : pair a a = 2) (m : ℤ) (v : Fin 9 → ℤ) :
    mirrorR (ofPair a 0) (mirrorR (ofPair a m) v) = shiftBy ((-m) • a) v := by
  rw [← ofPair_wOf v]
  rw [mirror_ofPair, mirror_ofPair, shiftBy_ofPair]
  have e : pair (wOf v - pair (wOf v) a • a) a = - pair (wOf v) a := by
    rw [pair_sub_left, pair_smul_left, ha]; ring
  rw [e, pair_smul_right]
  congr 1
  · simp
  · ring

/-- **Two mirrors make a shift.** For a root `a` (length two), the mirror in `ofPair a 1` after the
mirror in `ofPair a 0` is exactly `shiftBy a` on every nine-vector: the E8 part stays and the frame
count moves by `pair (wOf v) a`. The shift vector is `a`. -/
theorem shift_two_mirrors (a : Fin 8 → ℤ) (ha : IsRoot E8 a) (v : Fin 9 → ℤ) :
    mirrorR (ofPair a 1) (mirrorR (ofPair a 0) v) = shiftBy a v := by
  have := shift_two_mirrors_gen a (root_norm_two a ha) 1 v
  rwa [one_smul] at this

/-- In the other order the shift is by `-a`. -/
theorem shift_two_mirrors_rev (a : Fin 8 → ℤ) (ha : IsRoot E8 a) (v : Fin 9 → ℤ) :
    mirrorR (ofPair a 0) (mirrorR (ofPair a 1) v) = shiftBy (-a) v := by
  have := shift_two_mirrors_rev_gen a (root_norm_two a ha) 1 v
  rwa [neg_smul, one_smul] at this

/-! ## The reach of the eight steps -/

/-- Sums of exactly `k` steps `(±1, ±1, ±1)` in `ℤ³`. -/
def Sums : ℕ → Set (ℤ × ℤ × ℤ)
  | 0 => {0}
  | k + 1 => {p | ∃ q ∈ Sums k, ∃ s ∈ stepSet, p = q + s}

/-- Sums of at most `n` steps. -/
def Ball (n : ℕ) : Set (ℤ × ℤ × ℤ) := {p | ∃ k ≤ n, p ∈ Sums k}

/-- The integers `-k, -k + 2, ..., k`. -/
def Ev (k : ℕ) : Finset ℤ := (Finset.range (k + 1)).image (fun j : ℕ => 2 * (j : ℤ) - k)

def Cube (k : ℕ) : Finset (ℤ × ℤ × ℤ) := Ev k ×ˢ Ev k ×ˢ Ev k

theorem mem_Ev (k : ℕ) (x : ℤ) : x ∈ Ev k ↔ -(k : ℤ) ≤ x ∧ x ≤ k ∧ (x + k) % 2 = 0 := by
  unfold Ev
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨((x + k) / 2).toNat, by omega, by omega⟩

theorem card_Ev (k : ℕ) : (Ev k).card = k + 1 := by
  unfold Ev
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  simp only at h
  omega

theorem card_Cube (k : ℕ) : (Cube k).card = (k + 1) * ((k + 1) * (k + 1)) := by
  unfold Cube
  rw [Finset.card_product, Finset.card_product, card_Ev]

theorem sums_eq_cube (k : ℕ) : Sums k = ↑(Cube k) := by
  induction k with
  | zero =>
    ext ⟨a, b, c⟩
    simp only [Sums, Set.mem_singleton_iff, Finset.mem_coe, Cube, Finset.mem_product, mem_Ev,
      Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, Nat.cast_zero]
    omega
  | succ k ih =>
    ext ⟨a, b, c⟩
    simp only [Sums, Set.mem_ofPred_eq, ih, Finset.mem_coe, Cube, Finset.mem_product, mem_Ev,
      stepSet]
    constructor
    · rintro ⟨⟨q1, q2, q3⟩, ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩⟩, ⟨s1, s2, s3⟩,
        ⟨hs1, hs2, hs3⟩, h⟩
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
      dsimp only at *
      push_cast
      omega
    · rintro ⟨⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩, ⟨hc1, hc2, hc3⟩⟩
      push_cast at *
      refine ⟨(a - (if 1 ≤ a then 1 else -1), b - (if 1 ≤ b then 1 else -1),
        c - (if 1 ≤ c then 1 else -1)), ?_, ((if 1 ≤ a then 1 else -1), (if 1 ≤ b then 1 else -1),
        (if 1 ≤ c then 1 else -1)), ?_, ?_⟩
      · simp only
        split_ifs <;> omega
      · simp only
        split_ifs <;> omega
      · simp

theorem sums_card (n : ℕ) : (Sums n).ncard = (n + 1) ^ 3 := by
  rw [sums_eq_cube, Set.ncard_coe_finset, card_Cube]; ring

theorem ball_succ (m : ℕ) : Ball (m + 1) = ↑(Cube (m + 1) ∪ Cube m) := by
  ext ⟨a, b, c⟩
  simp only [Ball, Set.mem_ofPred_eq, sums_eq_cube, Finset.coe_union, Set.mem_union,
    Finset.mem_coe, Cube, Finset.mem_product, mem_Ev]
  constructor
  · rintro ⟨k, hk, ⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩, ⟨hc1, hc2, hc3⟩⟩
    by_cases hpar : (((m : ℤ) + 1) + k) % 2 = 0
    · left; push_cast; omega
    · right; omega
  · rintro (h | h)
    · exact ⟨m + 1, le_refl _, h⟩
    · exact ⟨m, by omega, h⟩

theorem ball_zero : Ball 0 = ↑(Cube 0) := by
  ext p
  simp only [Ball, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨k, hk, hp⟩
    have : k = 0 := by omega
    subst this
    rwa [sums_eq_cube] at hp
  · intro h
    exact ⟨0, le_refl _, by rw [sums_eq_cube]; exact h⟩

/-- **The reach, explicitly.** The sums of at most `n` steps `(±1, ±1, ±1)` are exactly the whole
points of the cube `[-n, n]³` whose three coordinates have one common parity (a body-centred net:
the points with all coordinates even or all odd). -/
theorem mem_ball_iff (n : ℕ) (a b c : ℤ) :
    (a, b, c) ∈ Ball n ↔
      (-(n : ℤ) ≤ a ∧ a ≤ n) ∧ (-(n : ℤ) ≤ b ∧ b ≤ n) ∧ (-(n : ℤ) ≤ c ∧ c ≤ n) ∧
      (a - b) % 2 = 0 ∧ (a - c) % 2 = 0 := by
  cases n with
  | zero =>
    rw [ball_zero]
    simp only [Finset.mem_coe, Cube, Finset.mem_product, mem_Ev]
    push_cast
    omega
  | succ m =>
    rw [ball_succ]
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Cube, Finset.mem_product, mem_Ev]
    push_cast
    omega

/-- **The count, for every `n`: `(n + 1)³ + n³`.** -/
theorem ball_card (n : ℕ) : (Ball n).ncard = (n + 1) ^ 3 + n ^ 3 := by
  cases n with
  | zero => rw [ball_zero, Set.ncard_coe_finset, card_Cube]; norm_num
  | succ m =>
    rw [ball_succ, Set.ncard_coe_finset, Finset.card_union_of_disjoint, card_Cube, card_Cube]
    · ring
    · rw [Finset.disjoint_left]
      rintro ⟨a, b, c⟩ h1 h2
      simp only [Cube, Finset.mem_product, mem_Ev] at h1 h2
      push_cast at h1 h2
      omega

/-! ## The reach as shifts of the stack -/

/-- A shift of the stack is determined by its vector. -/
theorem shiftBy_injective : Function.Injective (shiftBy : (Fin 8 → ℤ) → (Fin 9 → ℤ) → (Fin 9 → ℤ)) := by
  intro β γ h
  have key : ∀ j : Fin 8, (E8 *ᵥ β) j = (E8 *ᵥ γ) j := by
    intro j
    have := congrArg frameOf (congrFun h (ofPair (Pi.single j 1) 0))
    rw [shiftBy_ofPair, shiftBy_ofPair, frameOf_ofPair, frameOf_ofPair] at this
    rw [← pair_single_left, ← pair_single_left]
    have h2 : pair (Pi.single j 1) β = pair (Pi.single j 1) γ := by omega
    exact h2
  have e : E8 *ᵥ β = E8 *ᵥ γ := funext key
  calc β = (E8inv * E8) *ᵥ β := by rw [E8inv_mul, one_mulVec]
    _ = E8inv *ᵥ (E8 *ᵥ β) := by rw [mulVec_mulVec]
    _ = E8inv *ᵥ (E8 *ᵥ γ) := by rw [e]
    _ = (E8inv * E8) *ᵥ γ := by rw [mulVec_mulVec]
    _ = γ := by rw [E8inv_mul, one_mulVec]

/-- A step after a sum of steps is a shift after a shift. -/
theorem shift_emb_add (p s : ℤ × ℤ × ℤ) (v : Fin 9 → ℤ) :
    shiftBy (emb (p + s)) v = shiftBy (emb p) (shiftBy (emb s) v) := by
  rw [emb_add, shiftBy_add']

/-- Every sum of steps is a shift that is a word in the nine mirrors. -/
theorem sums_in_group (k : ℕ) : ∀ p ∈ Sums k, InGroup (shiftBy (emb p)) := by
  induction k with
  | zero =>
    intro p hp
    simp only [Sums, Set.mem_singleton_iff] at hp
    subst hp
    exact InGroup.congr (fun v => by rw [emb_zero, shiftBy_zero]) InGroup.id
  | succ k ih =>
    rintro p ⟨q, hq, ⟨x, y, z⟩, ⟨hx, hy, hz⟩, rfl⟩
    exact InGroup.congr (fun v => shift_emb_add q (x, y, z) v)
      (InGroup.comp (ih q hq) (step_in_group x y z hx hy hz))

/-- The shifts reached from the identity by at most `n` steps. -/
def Reached (n : ℕ) : Set ((Fin 9 → ℤ) → (Fin 9 → ℤ)) := (fun p => shiftBy (emb p)) '' Ball n

/-- **The reach of at most `n` steps, as shifts of the stack, has `(n + 1)³ + n³` members.** -/
theorem reached_card (n : ℕ) : (Reached n).ncard = (n + 1) ^ 3 + n ^ 3 := by
  unfold Reached
  rw [Set.ncard_image_of_injective _ (fun p q h => emb_injective (shiftBy_injective h)), ball_card]

/-! ## What the stack does not give -/

/-- **The step set is a choice.** A root of E8 outside the span of the three step directions
(node 1's simple root, whose first coordinate is not nought, while every `emb` has nought there)
has its shift in the nine mirrors as well. -/
theorem step_set_is_a_choice :
    ∃ β : Fin 8 → ℤ, IsRoot E8 β ∧ (∀ p, emb p ≠ β) ∧ InGroup (shiftBy β) := by
  refine ⟨Pi.single 0 1, IsRoot.simple 0, ?_, shift_in_group _ (IsRoot.simple 0)⟩
  rintro ⟨x, y, z⟩ h
  rw [emb_apply] at h
  have := congrFun h 0
  simp at this

end Physics.Tick.HopAndDay
