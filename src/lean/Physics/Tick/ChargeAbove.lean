import Physics.E8.Hub
import Physics.Particles.Sixteen

/-!
# Above the hub: which hypercharge the sixteen want, and what keeps the charge

**Records:** CRY-012, CRY-057
**Shows:**
- Both readings give `3 Q` as a function of the ceilings:
- A: `3 Q = 3 c1 - 4 c3 + 3 c4`, B: `3 Q = 3 c1 - 4 c3` (`ci` is `ceiling i`, steps 1, 3, 4 are nodes 2, 4, 5). `qA6_eq`, `qB6_eq`: on every vector. `qA6_is_q3`: A is exactly `Sixteen.q3`; `qB6_is_hub`: B is `Hub.Qs` (six times it). The two differ by `3 c4`.
- `up_table_A`: over the sixteen roots of slab 6 with ceiling +1 (`Sixteen.Up`), the charge of reading A takes the values 0 twice, ±2 three times each, ±1 three times each, +3 once, -3 once (thirds), and these counts are `Sixteen.charge_counts` (`count_eq` ties the two through the bijection `Sixteen.up_bijOn`).
- `up_table_B`: under B the sixteen take -9 once, -6 once, -5 six times, -4 three times, -1 three times, 0 twice: no positive charge at all, no ±3, no ±2. `B_fails`: the root `(1,1,2,3,2,1,0,0)` has A charge -3 (the electron's) and B charge -9; the root `(0,0,0,0,1,1,0,0)` has A charge +3 and B charge 0.
- `sums_A_B`: the charges add to 0 over the sixteen under A and to -60 under B. `coefficient_forced`: among the charges `3 c1 - 4 c3 + x c4` (x any whole number), the sum over the sixteen is nought exactly for `x = 3`.
**Does not show:**
- E8 and the order of its nodes (as in `Ground`). The weak charge `2 T3 = pair v (node 2)` (`Hub.T3_half_root`; the model's reading, textbook). That the electric charge is `Q = T3 + Y` (textbook; `Hub.electric_is_sum` shows it for the five slots).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ChargeAbove

open Matrix Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof
open Physics.Particles.Sixteen (pr refR q3 Up evens plusSet charge)

/-! ## 1. The two readings as functions of the ceilings -/

/-- Six times the electric charge under reading A, `6 Q = 3 (2 T3) + 6 Y` with `2 T3 = pair v (node 2)`
and `6 Y = -(pair v hyperY)`. Put in: `Q = T3 + Y`. -/
def qA6 (v : Fin 8 → ℤ) : ℤ := 3 * pair v (node 1) - pair v hyperY

/-- Six times the electric charge under reading B, `6 Y = -5 * ceiling 3` (the hub's ceiling alone). -/
def qB6 (v : Fin 8 → ℤ) : ℤ := 3 * pair v (node 1) - 5 * ceiling 3 v

/-- Three times the electric charge under reading B, in the ceilings. -/
def q3B (v : Fin 8 → ℤ) : ℤ := 3 * ceiling 1 v - 4 * ceiling 3 v

theorem pair_node1 (v : Fin 8 → ℤ) : pair v (node 1) = 2 * v 1 - v 3 := by
  have hc : E8 *ᵥ node 1 = ![0, 2, 0, -1, 0, 0, 0, 0] := by decide +kernel
  simp only [pair, hc, dotProduct, Fin.sum_univ_succ]
  simp
  ring

/-- **Reading A in the ceilings:** `6 Q = 6 c1 - 8 c3 + 6 c4`, on every vector. -/
theorem qA6_eq (v : Fin 8 → ℤ) : qA6 v = 6 * ceiling 1 v - 8 * ceiling 3 v + 6 * ceiling 4 v := by
  unfold qA6
  rw [pair_node1, Physics.E8.Hub.pair_hyperY]
  simp only [ceiling]
  ring

/-- **Reading B in the ceilings:** `6 Q = 6 c1 - 8 c3`, on every vector. -/
theorem qB6_eq (v : Fin 8 → ℤ) : qB6 v = 6 * ceiling 1 v - 8 * ceiling 3 v := by
  unfold qB6
  rw [pair_node1]
  simp only [ceiling]
  ring

/-- Reading A is `Sixteen.q3` (twice it, as sixths against thirds). -/
theorem qA6_is_q3 (v : Fin 8 → ℤ) : qA6 v = 2 * q3 v := by
  rw [qA6_eq]
  unfold Physics.Particles.Sixteen.q3
  ring

theorem qB6_is_q3B (v : Fin 8 → ℤ) : qB6 v = 2 * q3B v := by
  rw [qB6_eq]
  unfold q3B
  ring

/-- Reading B is the hub's `Qs`: six times `Hub.chargeOf Qs`. -/
theorem qB6_is_hub (v : Fin 8 → ℤ) : (qB6 v : ℚ) = 6 * Physics.E8.Hub.chargeOf Physics.E8.Hub.Qs v := by
  rw [qB6_eq, (Physics.E8.Hub.charges_as_ceilings v).2.2]
  push_cast
  ring

/-- The two readings differ by `3 c4` in thirds. -/
theorem A_minus_B (v : Fin 8 → ℤ) : q3 v = q3B v + 3 * ceiling 4 v := by
  unfold Physics.Particles.Sixteen.q3 q3B
  ring

/-! ## 2. The sixteen's table under A and under B -/

/-- The set of roots of `Up` with a property is the filtered set of roots (for the finite checks). -/
theorem up_set (p : (Fin 8 → ℤ) → Prop) :
    {v : Fin 8 → ℤ | v ∈ Up ∧ p v} =
      {v | IsRoot E8 v ∧ ((v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0) ∧ p v)} := by
  ext v
  simp only [Set.mem_setOf_eq, Physics.Particles.Sixteen.mem_Up, and_assoc]

/-- **The counts over the sixteen are the counts of `Sixteen.charge_counts`.** For any charge in
thirds `c`, the roots of `Up` with `q3 = c` are as many as the even choices with `charge = c`. -/
theorem count_eq (c : ℤ) :
    {v : Fin 8 → ℤ | v ∈ Up ∧ q3 v = c}.ncard = (evens.filter (fun s => charge s = c)).card := by
  have himg : plusSet '' {v : Fin 8 → ℤ | v ∈ Up ∧ q3 v = c} =
      ↑(evens.filter (fun s => charge s = c)) := by
    ext s
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_filter]
    constructor
    · rintro ⟨v, ⟨hv, hq⟩, rfl⟩
      obtain ⟨-, he, hc⟩ := Physics.Particles.Sixteen.up_even_charge hv
      exact ⟨he, hc ▸ hq⟩
    · rintro ⟨hs, hc⟩
      obtain ⟨v, hv, hp⟩ := Physics.Particles.Sixteen.up_surj s hs
      refine ⟨v, ⟨hv, ?_⟩, hp⟩
      rw [(Physics.Particles.Sixteen.up_even_charge hv).2.2, hp]
      exact hc
  have hinj : Set.InjOn plusSet {v : Fin 8 → ℤ | v ∈ Up ∧ q3 v = c} :=
    fun v hv w hw h => Physics.Particles.Sixteen.plusSet_inj_up hv.1 hw.1 h
  rw [← hinj.ncard_image, himg, Set.ncard_coe_finset]

/-- **The sixteen under reading A: exactly the table of `Sixteen`.** In thirds of `Q`
(`3 Q = q3`): 0 twice, ±2 three times each, ±1 three times each, +3 once, -3 once. And
`qA6 = 2 q3`. -/
theorem up_table_A :
    (∀ v, qA6 v = 2 * q3 v) ∧
    {v | v ∈ Up ∧ q3 v = 0}.ncard = 2 ∧ {v | v ∈ Up ∧ q3 v = -2}.ncard = 3 ∧
    {v | v ∈ Up ∧ q3 v = 2}.ncard = 3 ∧ {v | v ∈ Up ∧ q3 v = -1}.ncard = 3 ∧
    {v | v ∈ Up ∧ q3 v = 1}.ncard = 3 ∧ {v | v ∈ Up ∧ q3 v = 3}.ncard = 1 ∧
    {v | v ∈ Up ∧ q3 v = -3}.ncard = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := Physics.Particles.Sixteen.charge_counts
  refine ⟨qA6_is_q3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [count_eq] <;> assumption

/-- **The sixteen under reading B.** In thirds (`q3B`): -9 once, -6 once, -5 six times, -4 three
times, -1 three times, 0 twice; no other value (16 roots: 1 + 1 + 6 + 3 + 3 + 2). -/
theorem up_table_B :
    {v | v ∈ Up ∧ q3B v = -9}.ncard = 1 ∧ {v | v ∈ Up ∧ q3B v = -6}.ncard = 1 ∧
    {v | v ∈ Up ∧ q3B v = -5}.ncard = 6 ∧ {v | v ∈ Up ∧ q3B v = -4}.ncard = 3 ∧
    {v | v ∈ Up ∧ q3B v = -1}.ncard = 3 ∧ {v | v ∈ Up ∧ q3B v = 0}.ncard = 2 ∧
    (∀ v ∈ Up, q3B v ≤ 0) := by
  have key : ∀ w ∈ rootList (k := 8) P8, (w 5 = 1 ∧ w 6 = 0 ∧ w 7 = 0) →
      q3B w ≤ 0 := by
    unfold q3B ceiling
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
  · rw [up_set, cert8.ncard_filter]; unfold q3B ceiling; decide +kernel
  · rw [up_set, cert8.ncard_filter]; unfold q3B ceiling; decide +kernel
  · rw [up_set, cert8.ncard_filter]; unfold q3B ceiling; decide +kernel
  · rw [up_set, cert8.ncard_filter]; unfold q3B ceiling; decide +kernel
  · rw [up_set, cert8.ncard_filter]; unfold q3B ceiling; decide +kernel
  · rw [up_set, cert8.ncard_filter]; unfold q3B ceiling; decide +kernel
  · obtain ⟨hr, h5, h6, h7⟩ := Physics.Particles.Sixteen.mem_Up.1 hv
    exact key v (cert8.mem_rootList.1 hr) ⟨h5, h6, h7⟩

/-- **Where B fails, with the roots.** The root `(1,1,2,3,2,1,0,0)` of the sixteen has charge -3
under A (thirds: the electron's) and -9 under B; the root `(0,0,0,0,1,1,0,0)` has +3 under A and 0
under B. -/
theorem B_fails :
    ∃ v ∈ Up, q3 v = -3 ∧ q3B v = -9 := by
  refine ⟨![1, 1, 2, 3, 2, 1, 0, 0], ?_, ?_, ?_⟩
  · rw [Physics.Particles.Sixteen.mem_Up]
    refine ⟨cert8.mem_rootList.2 (by decide +kernel), ?_⟩
    simp
  · unfold Physics.Particles.Sixteen.q3 ceiling; simp
  · unfold q3B ceiling; simp

theorem B_fails' :
    ∃ v ∈ Up, q3 v = 3 ∧ q3B v = 0 := by
  refine ⟨![0, 0, 0, 0, 1, 1, 0, 0], ?_, ?_, ?_⟩
  · rw [Physics.Particles.Sixteen.mem_Up]
    refine ⟨cert8.mem_rootList.2 (by decide +kernel), ?_⟩
    simp
  · unfold Physics.Particles.Sixteen.q3 ceiling; simp
  · unfold q3B ceiling; simp

/-- **B is not the table of the sixteen:** no root of the sixteen has B charge +3 (thirds), and
one has A charge +3. -/
theorem B_not_the_table :
    {v | v ∈ Up ∧ q3B v = 3}.ncard = 0 ∧ {v | v ∈ Up ∧ q3 v = 3}.ncard = 1 := by
  refine ⟨?_, up_table_A.2.2.2.2.2.2.1⟩
  rw [up_set, cert8.ncard_filter]; unfold q3B ceiling; decide +kernel

/-- The list of the sixteen, for sums. -/
def L16 : List (Fin 8 → ℤ) := (rootList (k := 8) P8).filter (fun v => v 5 = 1 ∧ v 6 = 0 ∧ v 7 = 0)

theorem mem_L16 (v : Fin 8 → ℤ) : v ∈ L16 ↔ v ∈ Up := by
  unfold L16
  rw [List.mem_filter, ← cert8.mem_rootList, Physics.Particles.Sixteen.mem_Up]
  simp [and_assoc]

theorem L16_length : L16.length = 16 := by unfold L16; decide +kernel

theorem sum_map_lin (f g : (Fin 8 → ℤ) → ℤ) (x : ℤ) (L : List (Fin 8 → ℤ)) :
    (L.map fun v => f v + x * g v).sum = (L.map f).sum + x * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **The sums over the sixteen.** Under A the charges add to 0, under B to -60 (thirds). -/
theorem sums_A_B :
    (L16.map q3).sum = 0 ∧ (L16.map q3B).sum = -60 := by
  unfold L16 Physics.Particles.Sixteen.q3 q3B ceiling
  constructor <;> decide +kernel

/-- **The weight on the ceiling of node 5 is forced to be 3.** Among the charges `3 c1 - 4 c3 +
x c4`, the sum over the sixteen is nought exactly for `x = 3` (reading A; `x = 0` is reading B). -/
theorem coefficient_forced (x : ℤ) :
    (L16.map fun v => 3 * ceiling 1 v - 4 * ceiling 3 v + x * ceiling 4 v).sum = 0 ↔ x = 3 := by
  rw [sum_map_lin (fun v => 3 * ceiling 1 v - 4 * ceiling 3 v) (fun v => ceiling 4 v)]
  have h : (L16.map fun v => 3 * ceiling 1 v - 4 * ceiling 3 v).sum = -60 ∧
      (L16.map fun v => ceiling 4 v).sum = 20 := by
    unfold L16 ceiling
    constructor <;> decide +kernel
  rw [h.1, h.2]
  omega

/-- **The sixteen decide the reading** (CRY-012): of the two put-in readings, only A makes the
charges of the sixteen add up and gives the table of `Sixteen`; B does neither. -/
theorem sixteen_decide :
    (L16.map q3).sum = 0 ∧ (L16.map q3B).sum ≠ 0 ∧
    {v | v ∈ Up ∧ q3 v = -3}.ncard = 1 ∧ {v | v ∈ Up ∧ q3B v = -3}.ncard = 0 := by
  refine ⟨sums_A_B.1, by rw [sums_A_B.2]; norm_num, up_table_A.2.2.2.2.2.2.2, ?_⟩
  rw [up_set, cert8.ncard_filter]; unfold q3B ceiling; decide +kernel

/-! ## 3. What keeps the charge: the mirrors -/

/-- A charge: a linear form on the root coordinates. The vectors below are the weights on the eight
nodes (what the charge gives to each simple root). -/
def elecAVec : Fin 8 → ℤ := ![0, 3, 0, -4, 3, 0, 0, 0]
/-- Three times the electric charge under B. -/
def elecBVec : Fin 8 → ℤ := ![0, 3, 0, -4, 0, 0, 0, 0]
/-- Six times hypercharge under A, `-(pair v hyperY)`. -/
def hypAVec : Fin 8 → ℤ := ![0, 0, 0, -5, 6, 0, 0, 0]
/-- Six times hypercharge under B, `-5 * ceiling 3`. -/
def hypBVec : Fin 8 → ℤ := ![0, 0, 0, -5, 0, 0, 0, 0]
/-- Twice the weak isospin, `pair v (node 2)`. -/
def weakVec : Fin 8 → ℤ := ![0, 2, 0, -1, 0, 0, 0, 0]

theorem elecAVec_eq (v : Fin 8 → ℤ) : elecAVec ⬝ᵥ v = q3 v := by
  simp [elecAVec, dotProduct, Fin.sum_univ_succ, Physics.Particles.Sixteen.q3, ceiling]
  ring
theorem elecBVec_eq (v : Fin 8 → ℤ) : elecBVec ⬝ᵥ v = q3B v := by
  simp [elecBVec, dotProduct, Fin.sum_univ_succ, q3B, ceiling]
  ring
theorem hypAVec_eq (v : Fin 8 → ℤ) : hypAVec ⬝ᵥ v = - pair v hyperY := by
  rw [Physics.E8.Hub.pair_hyperY]
  simp [hypAVec, dotProduct, Fin.sum_univ_succ, ceiling]
  ring
theorem hypBVec_eq (v : Fin 8 → ℤ) : hypBVec ⬝ᵥ v = -5 * ceiling 3 v := by
  simp [hypBVec, dotProduct, Fin.sum_univ_succ, ceiling]
theorem weakVec_eq (v : Fin 8 → ℤ) : weakVec ⬝ᵥ v = pair v (node 1) := by
  rw [pair_node1]
  simp [weakVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem pr_self_root {r : Fin 8 → ℤ} (hr : IsRoot E8 r) : pr r r = 2 := by
  have key : ∀ w ∈ rootList (k := 8) P8, pr w w = 2 := by
    unfold Physics.Particles.Sixteen.pr
    decide +kernel
  exact key r (cert8.mem_rootList.1 hr)

/-- **The mirror in a root keeps every vector's charge exactly when that root's own charge is
nought.** For any charge `a` (a linear form `a . v`) and any root `r`. -/
theorem mirror_keeps_iff (a : Fin 8 → ℤ) {r : Fin 8 → ℤ} (hr : IsRoot E8 r) :
    (∀ v, a ⬝ᵥ refR r v = a ⬝ᵥ v) ↔ a ⬝ᵥ r = 0 := by
  have h2 := pr_self_root hr
  have hform : ∀ v, a ⬝ᵥ refR r v = a ⬝ᵥ v - pr v r * (a ⬝ᵥ r) := by
    intro v
    unfold Physics.Particles.Sixteen.refR
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    have := h r
    rw [hform, h2] at this
    omega
  · intro h v
    rw [hform, h]
    ring

/-- **The mirror of a simple root (node `i`) keeps the charge exactly when `a i = 0`.** -/
theorem node_mirror_keeps (a : Fin 8 → ℤ) (i : Fin 8) :
    (∀ v, a ⬝ᵥ refR (node i) v = a ⬝ᵥ v) ↔ a i = 0 := by
  have hr : IsRoot E8 (node i) := node_isRoot i
  rw [mirror_keeps_iff a hr]
  simp [node, dotProduct_single]

/-- The eight nodes under each charge: which mirrors keep it. Electric A keeps nodes 1, 3, 6, 7, 8
(indices 0, 2, 5, 6, 7); hypercharge A keeps 1, 2, 3, 6, 7, 8; hypercharge B keeps all but the hub;
the weak charge keeps all but nodes 2 and 4. -/
theorem which_nodes :
    (∀ i : Fin 8, elecAVec i = 0 ↔ i ∈ ({0, 2, 5, 6, 7} : Finset (Fin 8))) ∧
    (∀ i : Fin 8, hypAVec i = 0 ↔ i ∈ ({0, 1, 2, 5, 6, 7} : Finset (Fin 8))) ∧
    (∀ i : Fin 8, hypBVec i = 0 ↔ i ≠ 3) ∧
    (∀ i : Fin 8, weakVec i = 0 ↔ i ∉ ({1, 3} : Finset (Fin 8))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> decide

/-! ## 4. The roots of nought charge, a root system with a base -/

/-- The sizes: roots with charge nought under each form (computed over the 240). -/
theorem zero_cards :
    {v : Fin 8 → ℤ | IsRoot E8 v ∧ elecAVec ⬝ᵥ v = 0}.ncard = 46 ∧
    {v : Fin 8 → ℤ | IsRoot E8 v ∧ hypAVec ⬝ᵥ v = 0}.ncard = 28 ∧
    {v : Fin 8 → ℤ | IsRoot E8 v ∧ hypBVec ⬝ᵥ v = 0}.ncard = 28 ∧
    {v : Fin 8 → ℤ | IsRoot E8 v ∧ weakVec ⬝ᵥ v = 0}.ncard = 126 ∧
    {v : Fin 8 → ℤ | IsRoot E8 v ∧ elecBVec ⬝ᵥ v = 0}.ncard = 26 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [cert8.ncard_filter] <;>
    simp only [elecAVec, hypAVec, hypBVec, weakVec, elecBVec] <;> decide +kernel

/-- Of the 46 roots of nought electric charge, 18 have nought on all three carrier nodes (2, 4, 5):
they lie in the span of the five nodes 1, 3, 6, 7, 8 (A2 + A3). The other 28 do not. -/
theorem zeroA_beyond_nodes :
    {v : Fin 8 → ℤ | IsRoot E8 v ∧ (elecAVec ⬝ᵥ v = 0 ∧ v 1 = 0 ∧ v 3 = 0 ∧ v 4 = 0)}.ncard = 18 := by
  rw [cert8.ncard_filter]
  simp only [elecAVec]
  decide +kernel

/-- The roots of nought electric charge (reading A), as a list of 46. -/
def Z46 : List (Fin 8 → ℤ) := (rootList (k := 8) P8).filter (fun w => elecAVec ⬝ᵥ w = 0)

/-- **The mirrors in the roots of nought charge keep that set**: a mirror in one of them sends
another to a root of nought charge (46 x 46 pairs, finite check). -/
theorem zeroA_closed : ∀ r ∈ Z46, ∀ w ∈ Z46, refR r w ∈ Z46 := by
  unfold Z46 Physics.Particles.Sixteen.refR Physics.Particles.Sixteen.pr
  decide +kernel

theorem Z46_length : Z46.length = 46 := by
  unfold Z46
  decide +kernel

/-! ### A base: seven roots, Cartan matrix, integer combinations of one sign -/

/-- Coefficients of a vector in a base `S` with the adjugate `Adj` of the Gram matrix of determinant `d`. -/
def coefs {n : ℕ} (S : Fin n → Fin 8 → ℤ) (Adj : Fin n → Fin n → ℤ) (d : ℤ) (r : Fin 8 → ℤ)
    (i : Fin n) : ℤ := (∑ j, Adj i j * pr r (S j)) / d

/-- The certificate: `S` are roots of nought charge `a`; `Adj` is `d` times the inverse of their Gram
matrix (so `d` is a nonzero multiple of the inverse's denominators and the `S` are independent);
every root of nought charge is the combination of the `S` with the coefficients `coefs`, all of one
sign. -/
abbrev BaseCert {n : ℕ} (a : Fin 8 → ℤ) (S : Fin n → Fin 8 → ℤ) (Adj : Fin n → Fin n → ℤ)
    (d : ℤ) : Prop :=
  d ≠ 0 ∧ (∀ i, S i ∈ rootList (k := 8) P8 ∧ a ⬝ᵥ S i = 0) ∧
  (∀ i k, ∑ j, pr (S i) (S j) * Adj j k = if i = k then d else 0) ∧
  ∀ w ∈ rootList (k := 8) P8, a ⬝ᵥ w = 0 →
    (∑ i, coefs S Adj d w i • S i = w) ∧
    ((∀ i, 0 ≤ coefs S Adj d w i) ∨ (∀ i, coefs S Adj d w i ≤ 0))

theorem pr_sum_smul {n : ℕ} (c : Fin n → ℤ) (S : Fin n → Fin 8 → ℤ) (w : Fin 8 → ℤ) :
    pr (∑ i, c i • S i) w = ∑ i, c i * pr (S i) w := by
  unfold Physics.Particles.Sixteen.pr
  simp [dotProduct, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **What a certificate gives:** the `n` roots are independent, each is a root of nought charge, and
every root of nought charge is an integer combination of them with coefficients of one sign: they
are a base of the root system of the roots of nought charge, which has rank `n`. -/
theorem base_of_cert {n : ℕ} {a : Fin 8 → ℤ} {S : Fin n → Fin 8 → ℤ} {Adj : Fin n → Fin n → ℤ}
    {d : ℤ} (h : BaseCert a S Adj d) :
    (∀ i, IsRoot E8 (S i) ∧ a ⬝ᵥ S i = 0) ∧
    (∀ c : Fin n → ℤ, ∑ i, c i • S i = 0 → c = 0) ∧
    (∀ w, IsRoot E8 w → a ⬝ᵥ w = 0 → ∃ c : Fin n → ℤ, ∑ i, c i • S i = w ∧
      ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0))) := by
  obtain ⟨hd, hS, hG, hw⟩ := h
  refine ⟨fun i => ⟨cert8.mem_rootList.2 (hS i).1, (hS i).2⟩, ?_, ?_⟩
  · intro c hc
    funext k
    have h1 : ∀ j, ∑ i, c i * pr (S i) (S j) = 0 := by
      intro j
      rw [← pr_sum_smul, hc]
      simp [Physics.Particles.Sixteen.pr]
    have h2 : d * c k = ∑ j, (∑ i, c i * pr (S i) (S j)) * Adj j k := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have e : ∀ i, ∑ j, c i * pr (S i) (S j) * Adj j k = c i * (if i = k then d else 0) := by
        intro i
        rw [← hG i k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [e]
      simp
      ring
    simp_rw [h1] at h2
    simp at h2
    rcases h2 with h2 | h2
    · exact absurd h2 hd
    · simpa using h2
  · intro w hwr hwa
    obtain ⟨e1, e2⟩ := hw w (cert8.mem_rootList.1 hwr) hwa
    exact ⟨coefs S Adj d w, e1, e2⟩

/-! ### The four instances (bases found by a script, certified here by `decide`) -/

/-- Seven simple roots of the roots of nought charge (`elecAVec`). -/
def base_elecA : Fin 7 → Fin 8 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 3, 3, 2, 1, 0], ![1, 2, 2, 3, 2, 1, 0, 0]]
/-- `12` times the inverse of their Gram matrix. -/
def adj_elecA : Fin 7 → Fin 7 → ℤ := ![![24, 24, 12, 0, 0, 12, 12], ![24, 36, 18, 0, 0, 12, 18], ![12, 18, 15, 0, 0, 6, 9], ![0, 0, 0, 8, 4, 0, 0], ![0, 0, 0, 4, 8, 0, 0], ![12, 12, 6, 0, 0, 12, 6], ![12, 18, 9, 0, 0, 6, 15]]
/-- **The roots of nought `elecA` charge have a base of seven roots** with this Cartan matrix
(read off, computed: D5 + A2: components of 5 and 2 base roots (40 + 6 roots)); the certificate `BaseCert` with `d = 12`. -/
theorem elecA_base :
    (∀ i j, pr (base_elecA i) (base_elecA j) = (![![2, -1, 0, 0, 0, -1, 0], ![-1, 2, -1, 0, 0, 0, -1], ![0, -1, 2, 0, 0, 0, 0], ![0, 0, 0, 2, -1, 0, 0], ![0, 0, 0, -1, 2, 0, 0], ![-1, 0, 0, 0, 0, 2, 0], ![0, -1, 0, 0, 0, 0, 2]] : Fin 7 → Fin 7 → ℤ) i j) ∧
    BaseCert elecAVec base_elecA adj_elecA 12 := by
  constructor
  · decide +kernel
  · unfold BaseCert
    decide +kernel

theorem elecA_system :
    (∀ i, IsRoot E8 (base_elecA i) ∧ elecAVec ⬝ᵥ base_elecA i = 0) ∧
    (∀ c : Fin 7 → ℤ, ∑ i, c i • base_elecA i = 0 → c = 0) ∧
    (∀ w, IsRoot E8 w → elecAVec ⬝ᵥ w = 0 → ∃ c : Fin 7 → ℤ, ∑ i, c i • base_elecA i = w ∧
      ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0))) :=
  base_of_cert (n := 7) elecA_base.2

/-- Seven simple roots of the roots of nought charge (`hypAVec`). -/
def base_hypA : Fin 7 → Fin 8 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![2, 3, 4, 6, 5, 3, 2, 1]]
/-- `30` times the inverse of their Gram matrix. -/
def adj_hypA : Fin 7 → Fin 7 → ℤ := ![![24, 18, 12, 0, 0, 0, 6], ![18, 36, 24, 0, 0, 0, 12], ![12, 24, 36, 0, 0, 0, 18], ![0, 0, 0, 20, 0, 10, 0], ![0, 0, 0, 0, 15, 0, 0], ![0, 0, 0, 10, 0, 20, 0], ![6, 12, 18, 0, 0, 0, 24]]
/-- **The roots of nought `hypA` charge have a base of seven roots** with this Cartan matrix
(read off, computed: A4 + A2 + A1 (20 + 6 + 2 roots)); the certificate `BaseCert` with `d = 30`. -/
theorem hypA_base :
    (∀ i j, pr (base_hypA i) (base_hypA j) = (![![2, -1, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0], ![0, -1, 2, 0, 0, 0, -1], ![0, 0, 0, 2, 0, -1, 0], ![0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, -1, 0, 2, 0], ![0, 0, -1, 0, 0, 0, 2]] : Fin 7 → Fin 7 → ℤ) i j) ∧
    BaseCert hypAVec base_hypA adj_hypA 30 := by
  constructor
  · decide +kernel
  · unfold BaseCert
    decide +kernel

theorem hypA_system :
    (∀ i, IsRoot E8 (base_hypA i) ∧ hypAVec ⬝ᵥ base_hypA i = 0) ∧
    (∀ c : Fin 7 → ℤ, ∑ i, c i • base_hypA i = 0 → c = 0) ∧
    (∀ w, IsRoot E8 w → hypAVec ⬝ᵥ w = 0 → ∃ c : Fin 7 → ℤ, ∑ i, c i • base_hypA i = w ∧
      ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0))) :=
  base_of_cert (n := 7) hypA_base.2

/-- Seven simple roots of the roots of nought charge (`hypBVec`). -/
def base_hypB : Fin 7 → Fin 8 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0]]
/-- `30` times the inverse of their Gram matrix. -/
def adj_hypB : Fin 7 → Fin 7 → ℤ := ![![24, 18, 12, 6, 0, 0, 0], ![18, 36, 24, 12, 0, 0, 0], ![12, 24, 36, 18, 0, 0, 0], ![6, 12, 18, 24, 0, 0, 0], ![0, 0, 0, 0, 20, 0, 10], ![0, 0, 0, 0, 0, 15, 0], ![0, 0, 0, 0, 10, 0, 20]]
/-- **The roots of nought `hypB` charge have a base of seven roots** with this Cartan matrix
(read off, computed: A4 + A2 + A1 (20 + 6 + 2 roots)); the certificate `BaseCert` with `d = 30`. -/
theorem hypB_base :
    (∀ i j, pr (base_hypB i) (base_hypB j) = (![![2, -1, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0], ![0, -1, 2, -1, 0, 0, 0], ![0, 0, -1, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, -1], ![0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, -1, 0, 2]] : Fin 7 → Fin 7 → ℤ) i j) ∧
    BaseCert hypBVec base_hypB adj_hypB 30 := by
  constructor
  · decide +kernel
  · unfold BaseCert
    decide +kernel

theorem hypB_system :
    (∀ i, IsRoot E8 (base_hypB i) ∧ hypBVec ⬝ᵥ base_hypB i = 0) ∧
    (∀ c : Fin 7 → ℤ, ∑ i, c i • base_hypB i = 0 → c = 0) ∧
    (∀ w, IsRoot E8 w → hypBVec ⬝ᵥ w = 0 → ∃ c : Fin 7 → ℤ, ∑ i, c i • base_hypB i = w ∧
      ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0))) :=
  base_of_cert (n := 7) hypB_base.2

/-- Seven simple roots of the roots of nought charge (`weakVec`). -/
def base_weak : Fin 7 → Fin 8 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0]]
/-- `2` times the inverse of their Gram matrix. -/
def adj_weak : Fin 7 → Fin 7 → ℤ := ![![4, 6, 8, 4, 2, 6, 4], ![6, 12, 16, 8, 4, 12, 8], ![8, 16, 24, 12, 6, 18, 12], ![4, 8, 12, 7, 3, 9, 6], ![2, 4, 6, 3, 3, 5, 4], ![6, 12, 18, 9, 5, 15, 10], ![4, 8, 12, 6, 4, 10, 8]]
/-- **The roots of nought `weak` charge have a base of seven roots** with this Cartan matrix
(read off, computed: E7 (126 roots)); the certificate `BaseCert` with `d = 2`. -/
theorem weak_base :
    (∀ i j, pr (base_weak i) (base_weak j) = (![![2, -1, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0], ![0, -1, 2, -1, 0, -1, 0], ![0, 0, -1, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, -1], ![0, 0, -1, 0, 0, 2, -1], ![0, 0, 0, 0, -1, -1, 2]] : Fin 7 → Fin 7 → ℤ) i j) ∧
    BaseCert weakVec base_weak adj_weak 2 := by
  constructor
  · decide +kernel
  · unfold BaseCert
    decide +kernel

theorem weak_system :
    (∀ i, IsRoot E8 (base_weak i) ∧ weakVec ⬝ᵥ base_weak i = 0) ∧
    (∀ c : Fin 7 → ℤ, ∑ i, c i • base_weak i = 0 → c = 0) ∧
    (∀ w, IsRoot E8 w → weakVec ⬝ᵥ w = 0 → ∃ c : Fin 7 → ℤ, ∑ i, c i • base_weak i = w ∧
      ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0))) :=
  base_of_cert (n := 7) weak_base.2

end Physics.Tick.ChargeAbove
