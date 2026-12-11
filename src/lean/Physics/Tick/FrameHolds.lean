import Physics.Stack.Nine

/-!
# What one frame holds

**Records:** CRY-046, CRY-047, CRY-049
**Shows:**
- The rule on every vector. `rule_rule`: done twice it gives back what went in. `rule_pair`: it keeps the form; `rule_isRoot`: it carries the 240 to themselves. `rule_keeps`, `rule_fixed_iff`: it keeps `ruleRoot`, and a vector is kept exactly when twice it is a multiple of `ruleRoot`.
- The wires. `wires_frame`: the eight doubled wires pair to nought with each other and have square 4 (64 pairings, `decide +kernel`). `four_smul_eq`: `4 v = sum over k of wire k v * wireV k`, so the eight wire amounts and the eight node coefficients fix each other (`wire_inj`).
- Amounts on roots. `moment_moved`: for any additive map `g` that carries a finite set `S` of vectors to itself with inverse `h` on `S`, moving the amounts with the vectors and then summing is summing and then moving the vector. `frame_moment_rule`: so for the 240 and the rule.
- The stack. `two_mirrors`: for any `β` of square 2, the mirror at frame count `n` and then at `n + k` leaves every nine-vector's E8 part and moves its frame count by `k` times its pairing with `β`; `two_mirrors_shift`: for `k = 1` this is `Nine.shiftBy β`.
**Does not show:**
- E8 and the order of its nodes (as `Ground`).
- `ruleRoot = (1, 3, 3, 5, 4, 3, 2, 1)`: the root of the old map's place rule (`Mixed/RoofIsThePlace.rho`; status there: proven for a chosen frame, the frame put in).
- `wireV`: the frame of eight doubled wires in node coordinates (`Mixed/RoofIsThePlace.uP`, Bourbaki's; one of 135 frames, put in). `wireForm k` is `E8 * wireV k` (proved, `E8_wireV`).
- `rule v := <v, ruleRoot> ruleRoot - v`: minus the mirror in `ruleRoot`. That this is "the tick at a place" is the old map's reading, not used here.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.FrameHolds

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine

/-! ## The form: what `Nine` does not already give -/

theorem pair_add_left (a b c : Fin 8 → ℤ) : pair (a + b) c = pair a c + pair b c := by
  simp [pair, add_dotProduct]

/-- Pairing with a fixed vector, as an additive map. -/
def pairL (w : Fin 8 → ℤ) : (Fin 8 → ℤ) →+ ℤ where
  toFun v := pair v w
  map_zero' := by simp [pair]
  map_add' a b := pair_add_left a b w

theorem pair_sum_left (S : Finset (Fin 8 → ℤ)) (f : (Fin 8 → ℤ) → (Fin 8 → ℤ)) (w : Fin 8 → ℤ) :
    pair (∑ r ∈ S, f r) w = ∑ r ∈ S, pair (f r) w :=
  map_sum (pairL w) f S

theorem pair_sum_right (S : Finset (Fin 8 → ℤ)) (f : (Fin 8 → ℤ) → (Fin 8 → ℤ)) (w : Fin 8 → ℤ) :
    pair w (∑ r ∈ S, f r) = ∑ r ∈ S, pair w (f r) := by
  rw [Physics.Stack.Nine.pair_comm, pair_sum_left]
  exact Finset.sum_congr rfl (fun r _ => Physics.Stack.Nine.pair_comm _ _)

/-! ## 1. The rule on every vector -/

/-- PUT IN: the root of the old map's place rule (`Bridge/RoofIsThePlace.rho`). -/
def ruleRoot : Fin 8 → ℤ := ![1, 3, 3, 5, 4, 3, 2, 1]

/-- Minus the mirror in `ruleRoot`, on every vector of eight whole numbers. PUT IN as "the place
rule" (the old map's reading); here it is only this map. -/
def rule (v : Fin 8 → ℤ) : Fin 8 → ℤ := pair v ruleRoot • ruleRoot - v

theorem ruleRoot_sq : pair ruleRoot ruleRoot = 2 := by decide

theorem ruleRoot_isRoot : IsRoot E8 ruleRoot := (root_iff_norm_two _).2 ruleRoot_sq

theorem ruleRoot_seven : ruleRoot 7 = 1 := by decide

/-- The rule keeps the pairing with its root: the one number it keeps. -/
theorem pair_rule (v : Fin 8 → ℤ) : pair (rule v) ruleRoot = pair v ruleRoot := by
  unfold rule
  rw [Physics.Stack.Nine.pair_sub_left, Physics.Stack.Nine.pair_smul_left, ruleRoot_sq]
  ring

/-- **Done twice, the rule gives back what went in.** -/
theorem rule_rule (v : Fin 8 → ℤ) : rule (rule v) = v := by
  have h := pair_rule v
  unfold rule at h ⊢
  rw [h]
  exact sub_sub_cancel _ _

/-- **The rule keeps the form.** -/
theorem rule_pair (u v : Fin 8 → ℤ) : pair (rule u) (rule v) = pair u v := by
  have h := Physics.Stack.Nine.pair_comm ruleRoot v
  simp only [rule, Physics.Stack.Nine.pair_sub_left, Physics.Stack.Nine.pair_sub_right, Physics.Stack.Nine.pair_smul_left,
    Physics.Stack.Nine.pair_smul_right, ruleRoot_sq, h]
  ring

/-- **The rule carries the 240 to themselves.** -/
theorem rule_isRoot {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : IsRoot E8 (rule v) := by
  rw [root_iff_norm_two] at hv ⊢
  rw [rule_pair]
  exact hv

/-- The rule keeps its own root. -/
theorem rule_keeps : rule ruleRoot = ruleRoot := by
  unfold rule
  rw [ruleRoot_sq, two_smul]
  exact add_sub_cancel_right _ _

/-- **The one kept direction.** A vector is kept exactly when twice it is its pairing times the
rule's root. -/
theorem rule_fixed_iff (v : Fin 8 → ℤ) : rule v = v ↔ (2 : ℤ) • v = pair v ruleRoot • ruleRoot := by
  unfold rule
  rw [sub_eq_iff_eq_add, two_smul]
  exact eq_comm

/-- **The seven turned directions.** A vector is turned round exactly when it pairs to nought with
the rule's root. -/
theorem rule_turned_iff (v : Fin 8 → ℤ) : rule v = -v ↔ pair v ruleRoot = 0 := by
  constructor
  · intro h
    have h1 : pair v ruleRoot • ruleRoot = 0 := by
      have h2 : rule v + v = 0 := by rw [h]; exact neg_add_cancel v
      unfold rule at h2
      rwa [sub_add_cancel] at h2
    have h0 := congrFun h1 7
    rw [Pi.smul_apply, ruleRoot_seven, smul_eq_mul, mul_one] at h0
    exact h0
  · intro h
    unfold rule
    rw [h, zero_smul, zero_sub]

theorem E8_ruleRoot : E8 *ᵥ ruleRoot = ![-1, 1, 0, 0, 0, 0, 0, 0] := by decide

/-- **What the rule keeps, in ceilings**: the pairing with the rule's root is the ceiling of node 2
less the ceiling of node 1. -/
theorem pair_ruleRoot (v : Fin 8 → ℤ) : pair v ruleRoot = ceiling 1 v - ceiling 0 v := by
  unfold pair ceiling
  rw [E8_ruleRoot]
  simp [dotProduct, Fin.sum_univ_eight]
  ring

/-- The rule as an additive map. -/
def ruleHom : (Fin 8 → ℤ) →+ (Fin 8 → ℤ) where
  toFun := rule
  map_zero' := by simp [rule, pair]
  map_add' a b := by
    unfold rule
    rw [pair_add_left, add_smul]
    abel

@[simp] theorem ruleHom_apply (v : Fin 8 → ℤ) : ruleHom v = rule v := rfl

/-! ## 2. The eight wires, as vectors in node coordinates -/

/-- PUT IN: the frame of eight wires, doubled, in node coordinates (`Bridge/RoofIsThePlace.uP`). -/
def wireV : Fin 8 → Fin 8 → ℤ :=
  ![![0, 1, -1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 0, 0, 0, 0],
    ![0, 1, 1, 2, 2, 0, 0, 0], ![0, 1, 1, 2, 2, 2, 0, 0], ![0, 1, 1, 2, 2, 2, 2, 0],
    ![0, 1, 1, 2, 2, 2, 2, 2], ![4, 5, 7, 10, 8, 6, 4, 2]]

/-- `E8 * wireV k`, written out. -/
def wireForm : Fin 8 → Fin 8 → ℤ :=
  ![![1, 2, -2, 0, 0, 0, 0, 0], ![-1, 2, 2, -2, 0, 0, 0, 0], ![-1, 0, 0, 2, -2, 0, 0, 0],
    ![-1, 0, 0, 0, 2, -2, 0, 0], ![-1, 0, 0, 0, 0, 2, -2, 0], ![-1, 0, 0, 0, 0, 0, 2, -2],
    ![-1, 0, 0, 0, 0, 0, 0, 2], ![1, 0, 0, 0, 0, 0, 0, 0]]

theorem E8_wireV : ∀ k : Fin 8, E8 *ᵥ wireV k = wireForm k := by decide +kernel

/-- The doubled amount on wire `k` of a vector: its pairing with the doubled wire. -/
def wire (k : Fin 8) (v : Fin 8 → ℤ) : ℤ := pair v (wireV k)

/-- **A frame**: the eight doubled wires pair to nought with each other and have square 4. -/
theorem wires_frame : ∀ i j : Fin 8, pair (wireV i) (wireV j) = if i = j then 4 else 0 := by
  decide +kernel

theorem wire_eq (k : Fin 8) (v : Fin 8 → ℤ) : wire k v = v ⬝ᵥ wireForm k := by
  unfold wire pair
  rw [E8_wireV]

/-- **The eight wire amounts and the eight node coefficients fix each other.** -/
theorem four_smul_eq (v : Fin 8 → ℤ) : (4 : ℤ) • v = ∑ k, wire k v • wireV k := by
  funext i
  simp only [wire_eq]
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_eight, wireForm, wireV] <;> ring

theorem wire_inj {v w : Fin 8 → ℤ} (h : ∀ k, wire k v = wire k w) : v = w := by
  have h4 : (4 : ℤ) • v = (4 : ℤ) • w := by
    rw [four_smul_eq v, four_smul_eq w]
    simp only [h]
  funext i
  have := congrFun h4 i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

/-- The sum of the eight doubled wire amounts is four times the number the rule keeps. -/
theorem wire_sum (v : Fin 8 → ℤ) : ∑ k, wire k v = 4 * pair v ruleRoot := by
  rw [pair_ruleRoot]
  simp only [wire_eq, ceiling]
  simp [dotProduct, Fin.sum_univ_eight, wireForm]
  ring

theorem wire_ruleRoot : ∀ k : Fin 8, wire k ruleRoot = 1 := by decide +kernel

/-- **The rule on the wires**: each wire amount goes to a quarter of the sum of the eight, less
itself (written without division). This is the old map's place rule on eight amounts. -/
theorem rule_in_wires (k : Fin 8) (v : Fin 8 → ℤ) :
    4 * wire k (rule v) = ∑ j, wire j v - 4 * wire k v := by
  have h : wire k (rule v) = pair v ruleRoot - wire k v := by
    have h1 := wire_ruleRoot k
    unfold wire at h1 ⊢
    unfold rule
    rw [Physics.Stack.Nine.pair_sub_left, Physics.Stack.Nine.pair_smul_left, h1, mul_one]
  rw [h, wire_sum]
  ring

/-! ## 3. Amounts on roots -/

/-- The sum of amount times vector over a finite set: the first moment. -/
def moment (S : Finset (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ) : Fin 8 → ℤ := ∑ r ∈ S, c r • r

/-- The sum of the amounts. -/
def total (S : Finset (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ) : ℤ := ∑ r ∈ S, c r

/-- **Moving the amounts with the vectors, then summing, is summing, then moving the vector.**
`g` additive, carrying `S` to itself, with inverse `h` on `S`; the amount that sat on `r` sits on
`g r` afterwards, so the new amount on `s` is `c (h s)`. -/
theorem moment_moved (g : (Fin 8 → ℤ) →+ (Fin 8 → ℤ)) (h : (Fin 8 → ℤ) → (Fin 8 → ℤ))
    (S : Finset (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ) (hg : ∀ r ∈ S, g r ∈ S) (hh : ∀ r ∈ S, h r ∈ S)
    (hl : ∀ r ∈ S, h (g r) = r) (hr : ∀ r ∈ S, g (h r) = r) :
    moment S (fun r => c (h r)) = g (moment S c) := by
  unfold moment
  rw [map_sum]
  refine Finset.sum_nbij' h g hh hg hr hl (fun a ha => ?_)
  rw [map_zsmul, hr a ha]

/-- The 240 roots as a finite set. -/
def rootsF : Finset (Fin 8 → ℤ) := (rootList (k := 8) P8).toFinset

theorem mem_rootsF (v : Fin 8 → ℤ) : v ∈ rootsF ↔ IsRoot E8 v := by
  rw [rootsF, List.mem_toFinset]
  exact cert8.mem_rootList.symm

/-- **For the 240 and the rule**: the amounts moved by the rule have the rule of the moment as
their moment. -/
theorem frame_moment_rule (c : (Fin 8 → ℤ) → ℤ) :
    moment rootsF (fun r => c (rule r)) = rule (moment rootsF c) := by
  have hS : ∀ r ∈ rootsF, rule r ∈ rootsF :=
    fun r hr => (mem_rootsF _).2 (rule_isRoot ((mem_rootsF _).1 hr))
  exact moment_moved ruleHom rule rootsF c hS hS (fun r _ => rule_rule r) (fun r _ => rule_rule r)

/-- The table behind `spread_and_back`: 64 sums of 240 terms. -/
theorem sixty_table : ∀ i j : Fin 8,
    ((rootList (k := 8) P8).map (fun r => (E8 *ᵥ r) i * r j)).sum = if i = j then 60 else 0 := by
  decide +kernel

/-- **A vector of eight spread over the 240 by pairing, and summed back, is sixty times itself.** -/
theorem spread_and_back (v : Fin 8 → ℤ) : moment rootsF (fun r => pair v r) = (60 : ℤ) • v := by
  unfold moment
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : ∀ r : Fin 8 → ℤ, pair v r * r j = ∑ i, v i * ((E8 *ᵥ r) i * r j) := by
    intro r
    simp only [pair, dotProduct, Finset.sum_mul, mul_assoc]
  simp only [h]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin 8, ∑ r ∈ rootsF, v i * ((E8 *ᵥ r) i * r j)
      = v i * (if i = j then 60 else 0) := by
    intro i
    rw [← Finset.mul_sum, rootsF, List.sum_toFinset _ cert8.nodup_rootList, sixty_table]
  simp only [h2]
  simp [mul_comm]

/-- The square of the moment as a sum over pairs. -/
theorem moment_sq (S : Finset (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ) :
    pair (moment S c) (moment S c) = ∑ r ∈ S, ∑ s ∈ S, c r * c s * pair r s := by
  unfold moment
  rw [pair_sum_left]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [pair_sum_right]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Physics.Stack.Nine.pair_smul_left, Physics.Stack.Nine.pair_smul_right]
  ring

/-- **The spread.** Twice the total squared, less the square of the moment, is the sum over pairs
of amount times amount times (2 less the pairing). -/
theorem spread (S : Finset (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ) :
    2 * (total S c) ^ 2 - pair (moment S c) (moment S c)
      = ∑ r ∈ S, ∑ s ∈ S, c r * c s * (2 - pair r s) := by
  rw [moment_sq]
  have h : 2 * (total S c) ^ 2 = ∑ r ∈ S, ∑ s ∈ S, c r * c s * 2 := by
    unfold total
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    ring
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  ring

/-- Two roots pair to at most 2. -/
theorem two_sub_pair_nonneg {r s : Fin 8 → ℤ} (hr : IsRoot E8 r) (hs : IsRoot E8 s) :
    0 ≤ 2 - pair r s := by
  have h := Physics.Stack.Nine.pair_nonneg (r - s)
  rw [Physics.Stack.Nine.pair_sub_left, Physics.Stack.Nine.pair_sub_right, Physics.Stack.Nine.pair_sub_right, root_norm_two r hr,
    root_norm_two s hs, Physics.Stack.Nine.pair_comm s r] at h
  omega

/-- Two roots pair to 2 only when they are the same root. -/
theorem pair_eq_two_iff {r s : Fin 8 → ℤ} (hr : IsRoot E8 r) (hs : IsRoot E8 s) :
    pair r s = 2 ↔ r = s := by
  constructor
  · intro h2
    have h : pair (r - s) (r - s) = 0 := by
      rw [Physics.Stack.Nine.pair_sub_left, Physics.Stack.Nine.pair_sub_right, Physics.Stack.Nine.pair_sub_right, root_norm_two r hr,
        root_norm_two s hs, Physics.Stack.Nine.pair_comm s r, h2]
      ring
    exact sub_eq_zero.1 ((Physics.Stack.Nine.pair_eq_zero_iff _).1 h)
  · rintro rfl
    exact root_norm_two r hr

/-- **For amounts not below nought on roots, the square of the moment is at most twice the total
squared**: a frame's vector is never longer than one dot's, per unit of amount. -/
theorem spread_nonneg (S : Finset (Fin 8 → ℤ)) (c : (Fin 8 → ℤ) → ℤ)
    (hS : ∀ r ∈ S, IsRoot E8 r) (hc : ∀ r ∈ S, 0 ≤ c r) :
    pair (moment S c) (moment S c) ≤ 2 * (total S c) ^ 2 := by
  have h := spread S c
  have h0 : 0 ≤ ∑ r ∈ S, ∑ s ∈ S, c r * c s * (2 - pair r s) :=
    Finset.sum_nonneg (fun r hr => Finset.sum_nonneg (fun s hs =>
      mul_nonneg (mul_nonneg (hc r hr) (hc s hs)) (two_sub_pair_nonneg (hS r hr) (hS s hs))))
  omega

/-! ## 4. The stack: two mirrors a frame apart -/

/-- The mirror in `β + n delta`, on nine-vectors (`Nine.mirrorRoot β` is the case `n = 0`). -/
def mirrorAt (β : Fin 8 → ℤ) (n : ℤ) (v : Fin 9 → ℤ) : Fin 9 → ℤ :=
  v - pair (wOf v) β • ofPair β n

theorem wOf_mirrorAt (β : Fin 8 → ℤ) (n : ℤ) (v : Fin 9 → ℤ) :
    wOf (mirrorAt β n v) = wOf v - pair (wOf v) β • β := by
  unfold mirrorAt
  rw [wOf_sub, wOf_smul, wOf_ofPair]

theorem frameOf_mirrorAt (β : Fin 8 → ℤ) (n : ℤ) (v : Fin 9 → ℤ) :
    frameOf (mirrorAt β n v) = frameOf v - pair (wOf v) β * n := by
  unfold mirrorAt
  rw [frameOf_sub, frameOf_smul, frameOf_ofPair]

/-- **Two mirrors in the same root, `k` frames apart, are a shift**: the E8 part comes back and the
frame count moves by `k` times the pairing with the root. -/
theorem two_mirrors (β : Fin 8 → ℤ) (hβ : pair β β = 2) (n k : ℤ) (v : Fin 9 → ℤ) :
    mirrorAt β (n + k) (mirrorAt β n v) = v + (k * pair (wOf v) β) • delta := by
  have hc : pair (wOf (mirrorAt β n v)) β = -pair (wOf v) β := by
    rw [wOf_mirrorAt, Physics.Stack.Nine.pair_sub_left, Physics.Stack.Nine.pair_smul_left, hβ]
    ring
  apply ext9
  · rw [wOf_mirrorAt, hc, wOf_mirrorAt, wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero,
      neg_smul, sub_neg_eq_add, sub_add_cancel]
  · rw [frameOf_mirrorAt, hc, frameOf_mirrorAt, frameOf_add, frameOf_smul, frameOf_delta]
    ring

/-- One frame apart: `Nine`'s shift by the root. -/
theorem two_mirrors_shift (β : Fin 8 → ℤ) (hβ : pair β β = 2) (n : ℤ) (v : Fin 9 → ℤ) :
    mirrorAt β (n + 1) (mirrorAt β n v) = shiftBy β v := by
  rw [two_mirrors β hβ n 1 v, one_mul]
  rfl

theorem wOf_neg (v : Fin 9 → ℤ) : wOf (-v) = -wOf v := by
  have h := wOf_smul (-1) v
  rwa [neg_one_smul, neg_one_smul] at h

theorem pair_neg_left (a b : Fin 8 → ℤ) : pair (-a) b = -pair a b := by
  have h := Physics.Stack.Nine.pair_smul_left (-1) a b
  rwa [neg_one_smul, neg_one_mul] at h

theorem mirrorAt_neg (β : Fin 8 → ℤ) (n : ℤ) (v : Fin 9 → ℤ) :
    mirrorAt β n (-v) = -mirrorAt β n v := by
  unfold mirrorAt
  rw [wOf_neg, pair_neg_left, neg_smul]
  abel

/-- The rule at frame count `n`: minus the mirror in `ruleRoot + n delta`, the minus on all nine
numbers (it turns the frame count round too). PUT IN as a reading of the rule's minus sign. -/
def ruleAt (n : ℤ) (v : Fin 9 → ℤ) : Fin 9 → ℤ := -mirrorAt ruleRoot n v

/-- On the E8 part, the rule at any frame count is the rule. -/
theorem ruleAt_wOf (n : ℤ) (v : Fin 9 → ℤ) : wOf (ruleAt n v) = rule (wOf v) := by
  unfold ruleAt rule
  rw [wOf_neg, wOf_mirrorAt, neg_sub]

/-- **The rule at one frame count and then `k` counts on is a shift**: every E8 part comes back,
and the frame count moves by `k` times the number the rule keeps. -/
theorem two_rules (n k : ℤ) (v : Fin 9 → ℤ) :
    ruleAt (n + k) (ruleAt n v) = v + (k * pair (wOf v) ruleRoot) • delta := by
  unfold ruleAt
  rw [mirrorAt_neg, neg_neg]
  exact two_mirrors ruleRoot ruleRoot_sq n k v

#print axioms rule_in_wires
#print axioms frame_moment_rule
#print axioms spread_and_back
#print axioms spread_nonneg
#print axioms two_rules

end Physics.Tick.FrameHolds
