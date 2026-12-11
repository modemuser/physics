import Physics.Tick.ChargeAbove
import Physics.Particles.Families

/-!
# Above the hub: the sum over the sixteen is one linear condition

**Records:** CRY-125
**Shows:**
- §1 The sum. `sum_sixteen`: the sixteen roots of `Up` (a list without repeats, `L16_nodup`) add up to `S16 = (8, 12, 16, 24, 20, 16, 0, 0)` in node coefficients (the number computed in the model's calculator is now proven). `sum_dot`: any linear charge `a . v` summed over the sixteen is `a . S16` (`sum_charge`).
- `sum_pairing`: a charge that is the pairing `v -> pr v u` with a vector `u` adds over the sixteen to `12 u5 - 16 u6`.
- §2 The family. `InFamily a`: a whole-number charge that agrees with `elecAVec` on the first four nodes (equivalently on every root of storey 4: `agree_storey4`) and adds to nought on the sixteen.
- What a further plain property decides (`InFamily a` throughout):
- zero on nodes 6, 7, 8 (`a5 = a6 = a7 = 0`) forces `a = elecAVec` (`zero678_iff`). Already `a5 = 0` fixes `t = 0` (`a5_zero_iff`); then `x`, `y` are free, but the sixteen cannot see them (their roots have nought on nodes 7 and 8).
**Does not show:**
- E8 and the order of its nodes (as in `Ground`). That the electric charge is `elecAVec` (CRY-028: `Q = T3 + Y`, weak charge half the pairing with node 2, hypercharge reading A; its value on the first four nodes, `(0, 3, 0, -4)` in thirds, is what the family below keeps fixed: "agree with the put-in charge on storey.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.SumOverSixteen

open Matrix Physics.E8.Storeys Physics.E8.Ground Physics.E8.Roof
open Physics.Particles.Sixteen (pr refR q3 Up)
open Physics.Tick.ChargeAbove (L16 mem_L16 L16_length elecAVec elecBVec elecAVec_eq
  node_mirror_keeps)

/-! ## 1. The sum of the sixteen -/

/-- The sum of the sixteen roots of `Up`, in node coefficients. -/
def S16 : Fin 8 → ℤ := ![8, 12, 16, 24, 20, 16, 0, 0]

theorem L16_nodup : L16.Nodup := by
  unfold L16
  decide +kernel

/-- **The sum of the sixteen is `S16`.** -/
theorem sum_sixteen : L16.sum = S16 := by
  have h : ∀ i : Fin 8, (L16.map fun v => v i).sum = S16 i := by
    unfold L16 S16
    decide +kernel
  funext i
  rw [Pi.list_sum_apply, h]

theorem sum_dot (a : Fin 8 → ℤ) (L : List (Fin 8 → ℤ)) :
    (L.map fun v => a ⬝ᵥ v).sum = a ⬝ᵥ L.sum := by
  induction L with
  | nil => simp
  | cons b t ih => simp only [List.map_cons, List.sum_cons, ih, dotProduct_add]

theorem sum_dot' (w : Fin 8 → ℤ) (L : List (Fin 8 → ℤ)) :
    (L.map fun v => v ⬝ᵥ w).sum = L.sum ⬝ᵥ w := by
  induction L with
  | nil => simp
  | cons b t ih => simp only [List.map_cons, List.sum_cons, ih, add_dotProduct]

/-- **Any linear charge summed over the sixteen is its pairing with `S16`.** -/
theorem sum_charge (a : Fin 8 → ℤ) : (L16.map fun v => a ⬝ᵥ v).sum = a ⬝ᵥ S16 := by
  rw [sum_dot, sum_sixteen]

/-- The diagram's form sees `S16` at nodes 6 and 7 only: 12 and -16. -/
theorem E8_S16 : E8 *ᵥ S16 = ![0, 0, 0, 0, 0, 12, -16, 0] := by
  unfold S16
  decide +kernel

theorem S16_vecMul : S16 ᵥ* E8 = ![0, 0, 0, 0, 0, 12, -16, 0] := by
  unfold S16
  decide +kernel

/-- The fundamental directions of nodes 6 and 7: `pr (w6) (node j)` is 1 at node 6 and nought
elsewhere (`E8 w6 = e6`). -/
def w6 : Fin 8 → ℤ := ![6, 9, 12, 18, 15, 12, 8, 4]
def w7 : Fin 8 → ℤ := ![4, 6, 8, 12, 10, 8, 6, 3]

theorem E8_w6 : E8 *ᵥ w6 = ![0, 0, 0, 0, 0, 1, 0, 0] := by unfold w6; decide +kernel
theorem E8_w7 : E8 *ᵥ w7 = ![0, 0, 0, 0, 0, 0, 1, 0] := by unfold w7; decide +kernel

/-- **`S16` in the fundamental directions:** `12 w6 - 16 w7`, not a multiple of one direction. -/
theorem S16_weights : S16 = (12 : ℤ) • w6 - (16 : ℤ) • w7 := by
  unfold S16 w6 w7
  decide +kernel

/-- `pr u S16 = 12 u5 - 16 u6` on every vector (nodes 6 and 7 are indices 5 and 6). -/
theorem pr_S (u : Fin 8 → ℤ) : pr u S16 = 12 * u 5 - 16 * u 6 := by
  unfold Sixteen.pr
  rw [E8_S16]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- **`S16` is blind to storey 5, to nodes 1 to 5 and to node 8:** its pairing with the node `j`
is nought exactly for `j` not node 6 or 7 (indices 5, 6). -/
theorem blind_nodes (j : Fin 8) : pr (node j) S16 = 0 ↔ (j ≠ 5 ∧ j ≠ 6) := by
  rw [pr_S]
  fin_cases j <;> simp [node]

/-- Every vector with nought on nodes 6 and 7 pairs to nought with `S16`; in particular every root
of storey 5. -/
theorem pr_S_storey5 {u : Fin 8 → ℤ} (h5 : u 5 = 0) (h6 : u 6 = 0) : pr u S16 = 0 := by
  rw [pr_S, h5, h6]; norm_num

/-- **The vectors at right angles to `S16`** are exactly those with `3 u5 = 4 u6`: the kernel of
one linear form. -/
theorem pr_S_dir (u : Fin 8 → ℤ) : pr u S16 = 0 ↔ 3 * u 5 = 4 * u 6 := by
  rw [pr_S]; omega

/-- The form is not nought: nodes 6 and 7 do not pair to nought with `S16`, so its kernel has rank
seven, not eight. -/
theorem pr_node6_S : pr (node 5) S16 = 12 ∧ pr (node 6) S16 = -16 := by
  rw [pr_S, pr_S]; simp [node]

/-- **A charge that is the pairing with a vector `u` adds over the sixteen to `12 u5 - 16 u6`.** -/
theorem sum_pairing (u : Fin 8 → ℤ) :
    (L16.map fun v => pr v u).sum = 12 * u 5 - 16 * u 6 := by
  unfold Sixteen.pr
  rw [sum_dot', sum_sixteen, Matrix.dotProduct_mulVec, S16_vecMul]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- **Every charge that pairs with a vector of storey 5's span adds to nought on the sixteen.** -/
theorem sum_pairing_storey5 {u : Fin 8 → ℤ} (h5 : u 5 = 0) (h6 : u 6 = 0) :
    (L16.map fun v => pr v u).sum = 0 := by
  rw [sum_pairing, h5, h6]; norm_num

/-- The vector of reading A: `E8 uA` is `elecAVec`. A vector of storey 4. -/
def uA : Fin 8 → ℤ := ![-1, 0, -2, -3, 0, 0, 0, 0]
/-- The vector of reading B. -/
def uB : Fin 8 → ℤ := ![-25, -36, -50, -75, -60, -45, -30, -15]

theorem E8_uA : E8 *ᵥ uA = elecAVec := by unfold uA elecAVec; decide +kernel
theorem E8_uB : E8 *ᵥ uB = elecBVec := by unfold uB elecBVec; decide +kernel

/-- **Reading A is the pairing with a vector of storey 4:** `3 Q = pr v uA`. -/
theorem qA_is_pairing (v : Fin 8 → ℤ) : q3 v = pr v uA := by
  unfold Sixteen.pr
  rw [E8_uA, ← elecAVec_eq, dotProduct_comm]

theorem qB_is_pairing (v : Fin 8 → ℤ) : Physics.Tick.ChargeAbove.q3B v = pr v uB := by
  unfold Sixteen.pr
  rw [E8_uB, ← Physics.Tick.ChargeAbove.elecBVec_eq, dotProduct_comm]

/-- **The sixteen add up under A for free**: `uA` has nought on nodes 6 and 7. -/
theorem sums_A_free : (L16.map q3).sum = 0 := by
  have : (L16.map q3) = L16.map fun v => pr v uA := List.map_congr_left fun v _ => qA_is_pairing v
  rw [this]
  exact sum_pairing_storey5 (by simp [uA]) (by simp [uA])

/-- Under B, `uB` has -45 and -30 on nodes 6 and 7: the sum is `12 (-45) - 16 (-30) = -60`. -/
theorem sums_B_blind : (L16.map Physics.Tick.ChargeAbove.q3B).sum = -60 := by
  have : (L16.map Physics.Tick.ChargeAbove.q3B) = L16.map fun v => pr v uB :=
    List.map_congr_left fun v _ => qB_is_pairing v
  rw [this, sum_pairing]
  simp [uB]

/-! ## 2. The family of charges that agree on storey 4 and add to nought on the sixteen -/

/-- A whole-number charge `a . v` that agrees with the put-in charge on the first four nodes
(`elecAVec = (0, 3, 0, -4, 3, 0, 0, 0)`) and adds to nought over the sixteen. -/
def InFamily (a : Fin 8 → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 3 ∧ a 2 = 0 ∧ a 3 = -4 ∧ (L16.map fun v => a ⬝ᵥ v).sum = 0

/-- Agreeing with the put-in charge on every root of storey 4 is agreeing on the first four nodes. -/
theorem agree_storey4 (a : Fin 8 → ℤ) :
    (∀ v : Fin 8 → ℤ, IsRoot E8 v → v 4 = 0 → v 5 = 0 → v 6 = 0 → v 7 = 0 →
        a ⬝ᵥ v = elecAVec ⬝ᵥ v) ↔ (a 0 = 0 ∧ a 1 = 3 ∧ a 2 = 0 ∧ a 3 = -4) := by
  constructor
  · intro h
    have k : ∀ i : Fin 8, (i : ℕ) < 4 → a i = elecAVec i := by
      intro i hi
      have := h (node i) (node_isRoot i)
        (by fin_cases i <;> simp_all [node]) (by fin_cases i <;> simp_all [node])
        (by fin_cases i <;> simp_all [node]) (by fin_cases i <;> simp_all [node])
      simpa [node, dotProduct_single] using this
    have k0 := k 0 (by decide)
    have k1 := k 1 (by decide)
    have k2 := k 2 (by decide)
    have k3 := k 3 (by decide)
    simp [elecAVec] at k0 k1 k2 k3
    exact ⟨k0, k1, k2, k3⟩
  · rintro ⟨h0, h1, h2, h3⟩ v _ h4 h5 h6 h7
    simp [dotProduct, Fin.sum_univ_succ, elecAVec, h0, h1, h2, h3, h4, h5, h6, h7]

theorem dot_S16 (a : Fin 8 → ℤ) :
    a ⬝ᵥ S16 = 8 * a 0 + 12 * a 1 + 16 * a 2 + 24 * a 3 + 20 * a 4 + 16 * a 5 := by
  simp [S16, dotProduct, Fin.sum_univ_succ]
  ring

/-- The members, by three whole numbers. -/
def fam (t x y : ℤ) : Fin 8 → ℤ := ![0, 3, 0, -4, 3 + 4 * t, -5 * t, x, y]

/-- **The family is exactly `fam t x y`** (three free whole numbers; the criterion took one of the
four free coordinates of nodes 5 to 8 away). -/
theorem family_iff (a : Fin 8 → ℤ) : InFamily a ↔ ∃ t x y : ℤ, a = fam t x y := by
  unfold InFamily
  rw [sum_charge, dot_S16]
  constructor
  · rintro ⟨h0, h1, h2, h3, h⟩
    refine ⟨-(a 5) / 5, a 6, a 7, ?_⟩
    funext i
    fin_cases i <;> simp [fam] <;> omega
  · rintro ⟨t, x, y, rfl⟩
    simp [fam]
    omega

theorem fam_inj {t x y t' x' y' : ℤ} (h : fam t x y = fam t' x' y') :
    t = t' ∧ x = x' ∧ y = y' := by
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp [fam] at h5 h6 h7
  exact ⟨h5, h6, h7⟩

theorem elecA_in : InFamily elecAVec := by
  rw [family_iff]
  exact ⟨0, 0, 0, by simp [elecAVec, fam]⟩

theorem elecA_eq_fam : elecAVec = fam 0 0 0 := by
  unfold elecAVec fam; decide

/-- **Nought on nodes 6, 7, 8 forces the first reading.** -/
theorem zero678_iff {a : Fin 8 → ℤ} (h : InFamily a) :
    (a 5 = 0 ∧ a 6 = 0 ∧ a 7 = 0) ↔ a = elecAVec := by
  obtain ⟨t, x, y, rfl⟩ := (family_iff a).1 h
  rw [elecA_eq_fam]
  constructor
  · rintro ⟨h5, h6, h7⟩
    simp [fam] at h5 h6 h7
    subst h6; subst h7
    have : t = 0 := by omega
    subst this
    rfl
  · intro he
    obtain ⟨h1, h2, h3⟩ := fam_inj he
    subst h1; subst h2; subst h3
    simp [fam]

/-- Already nought on node 6 alone fixes the one coordinate `t`. -/
theorem a5_zero_iff (t x y : ℤ) : fam t x y 5 = 0 ↔ t = 0 := by
  simp [fam]

/-- **Kept by the mirrors of nodes 6, 7, 8 forces the first reading.** -/
theorem mirrors678_iff {a : Fin 8 → ℤ} (h : InFamily a) :
    (∀ i : Fin 8, 5 ≤ (i : ℕ) → ∀ v, a ⬝ᵥ Sixteen.refR (node i) v = a ⬝ᵥ v) ↔ a = elecAVec := by
  rw [← zero678_iff h]
  constructor
  · intro hk
    have k5 := (node_mirror_keeps a 5).1 (hk 5 (by decide))
    have k6 := (node_mirror_keeps a 6).1 (hk 6 (by decide))
    have k7 := (node_mirror_keeps a 7).1 (hk 7 (by decide))
    exact ⟨k5, k6, k7⟩
  · rintro ⟨h5, h6, h7⟩ i hi
    rw [node_mirror_keeps]
    fin_cases i <;> simp_all

/-- The family has a second member, so whole values on all 240 roots do not force the first
reading. -/
theorem family_not_single : ∃ a, InFamily a ∧ a ≠ elecAVec := by
  refine ⟨fam 1 0 0, (family_iff _).2 ⟨1, 0, 0, rfl⟩, fun h => ?_⟩
  have := (zero678_iff ((family_iff _).2 ⟨1, 0, 0, rfl⟩)).2 h
  simp [fam] at this

/-! ### Length in the diagram's own form -/

/-- The inverse of the Cartan matrix of E8 (whole numbers: E8 is unimodular). -/
def Einv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
     10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4;
     4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2]

theorem Einv_E8 : Einv * E8 = 1 := by unfold Einv; decide +kernel

/-- The squared length of a charge direction in the diagram's own form: `a . E8^-1 a`, which is
`pr u u` for the vector `u` with `E8 u = a` (`chargeLen_E8`). -/
def chargeLen (a : Fin 8 → ℤ) : ℤ := a ⬝ᵥ (Einv *ᵥ a)

theorem chargeLen_E8 (u : Fin 8 → ℤ) : chargeLen (E8 *ᵥ u) = pr u u := by
  unfold chargeLen Sixteen.pr
  rw [Matrix.mulVec_mulVec, Einv_E8, Matrix.one_mulVec, dotProduct_comm]

theorem chargeLen_elecA : chargeLen elecAVec = 12 := by
  unfold chargeLen Einv elecAVec
  decide +kernel

/-- **The length of a member of the family:** `12 + 20 t^2 + 6 x^2 + 6 x y + 2 y^2`. -/
theorem chargeLen_fam (t x y : ℤ) :
    chargeLen (fam t x y) = 12 + 20 * t ^ 2 + 6 * x ^ 2 + 6 * x * y + 2 * y ^ 2 := by
  unfold chargeLen fam Einv
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- **The first reading is the shortest member, and only it has length 12.** -/
theorem length_min {a : Fin 8 → ℤ} (h : InFamily a) :
    12 ≤ chargeLen a ∧ (chargeLen a = 12 ↔ a = elecAVec) := by
  obtain ⟨t, x, y, rfl⟩ := (family_iff a).1 h
  rw [chargeLen_fam, elecA_eq_fam]
  have p1 := sq_nonneg t
  have p2 := sq_nonneg (2 * y + 3 * x)
  have p3 := sq_nonneg x
  refine ⟨by nlinarith, ?_, ?_⟩
  · intro h12
    have e1 : t ^ 2 = 0 := by nlinarith
    have e2 : (2 * y + 3 * x) ^ 2 = 0 := by nlinarith
    have e3 : x ^ 2 = 0 := by nlinarith
    have ht : t = 0 := by simpa using e1
    have hx : x = 0 := by simpa using e3
    have hy : 2 * y + 3 * x = 0 := by simpa using e2
    have hy' : y = 0 := by omega
    subst ht; subst hx; subst hy'
    rfl
  · intro he
    obtain ⟨h1, h2, h3⟩ := fam_inj he
    subst h1; subst h2; subst h3
    norm_num

/-! ## 3. The table of the sixteen -/

/-- On the sixteen a member of the family is the first reading shifted by `t (4 v4 - 5)`. -/
theorem fam_dot_up (t x y : ℤ) {v : Fin 8 → ℤ} (hv : v ∈ Up) :
    fam t x y ⬝ᵥ v = q3 v + t * (4 * v 4 - 5) := by
  obtain ⟨-, h5, h6, h7⟩ := Sixteen.mem_Up.1 hv
  simp [fam, dotProduct, Fin.sum_univ_succ, Sixteen.q3, ceiling, h5, h6, h7]
  ring

theorem sum_map_quad (f g : (Fin 8 → ℤ) → ℤ) (t : ℤ) (L : List (Fin 8 → ℤ)) :
    (L.map fun v => (f v + t * g v) ^ 2).sum =
      (L.map fun v => f v ^ 2).sum + 2 * t * (L.map fun v => f v * g v).sum
        + t ^ 2 * (L.map fun v => g v ^ 2).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem three_sums :
    (L16.map fun v => q3 v ^ 2).sum = 48 ∧ (L16.map fun v => q3 v * (4 * v 4 - 5)).sum = 0 ∧
    (L16.map fun v => (4 * v 4 - 5) ^ 2).sum = 80 := by
  unfold L16 Sixteen.q3 ceiling
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem sq_sum_fam (t x y : ℤ) :
    (L16.map fun v => (fam t x y ⬝ᵥ v) ^ 2).sum = 48 + 80 * t ^ 2 := by
  have e : (L16.map fun v => (fam t x y ⬝ᵥ v) ^ 2) =
      L16.map fun v => (q3 v + t * (4 * v 4 - 5)) ^ 2 :=
    List.map_congr_left fun v hv => by rw [fam_dot_up _ _ _ ((mem_L16 v).1 hv)]
  rw [e, sum_map_quad (fun v => q3 v) (fun v => 4 * v 4 - 5) t L16]
  obtain ⟨h1, h2, h3⟩ := three_sums
  rw [h1, h2, h3]
  ring

/-- **The table decides.** The table of the sixteen (the multiset of their charges) under
`fam t x y` is the table of the first reading exactly when `t = 0`. -/
theorem table_iff (t x y : ℤ) :
    (L16.map fun v => fam t x y ⬝ᵥ v).Perm (L16.map q3) ↔ t = 0 := by
  constructor
  · intro h
    have hsq := (h.map (fun z : ℤ => z ^ 2)).sum_eq
    simp only [List.map_map, Function.comp_def] at hsq
    have h0 := sq_sum_fam t x y
    have h48 := three_sums.1
    have ht : t ^ 2 = 0 := by
      rw [h0, h48] at hsq
      omega
    simpa using ht
  · rintro rfl
    have : (L16.map fun v => fam 0 x y ⬝ᵥ v) = L16.map q3 :=
      List.map_congr_left fun v hv => by
        rw [fam_dot_up _ _ _ ((mem_L16 v).1 hv)]; ring
    rw [this]

/-- For a member of the family, the table is the first reading's exactly when `a5 = 0`
(then `t = 0`; `x`, `y` are not seen by the sixteen). -/
theorem table_decides {a : Fin 8 → ℤ} (h : InFamily a) :
    (L16.map fun v => a ⬝ᵥ v).Perm (L16.map q3) ↔ a 5 = 0 := by
  obtain ⟨t, x, y, rfl⟩ := (family_iff a).1 h
  rw [table_iff, a5_zero_iff]

/-- **With the criterion and the table: only the first reading (up to the unseen `x`, `y`).**
A member of the family with nought on nodes 7 and 8 whose table is the table of reading A IS
`elecAVec`. -/
theorem table_forces {a : Fin 8 → ℤ} (h : InFamily a) (h6 : a 6 = 0) (h7 : a 7 = 0)
    (ht : (L16.map fun v => a ⬝ᵥ v).Perm (L16.map q3)) : a = elecAVec :=
  (zero678_iff h).1 ⟨(table_decides h).1 ht, h6, h7⟩

/-- **The table is its own negative**, so it cannot give the sign; the sign is the put-in charge on
storey 4. -/
theorem table_symmetric : (L16.map fun v => - q3 v).Perm (L16.map q3) := by
  unfold L16 Sixteen.q3 ceiling
  decide +kernel

/-! ## 4. The other seven copies of the sixteen -/

/-- The roots of the copy with triple `t`, as a list. -/
def Lc (t : Families.Trip) : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun v => decide (Families.trip v = t)

theorem Lc_first : Lc (1, 0, 0) = L16 := by
  unfold Lc L16 Families.trip ceiling
  decide +kernel

/-- **On every one of the eight copies the first reading adds to nought and gives the table of the
sixteen; the second reading adds to nought on none.** -/
theorem copies_A_sum : ∀ t ∈ Families.eight, ((Lc t).map fun v => elecAVec ⬝ᵥ v).sum = 0 := by
  unfold Lc Families.eight Families.trip ceiling elecAVec
  decide +kernel

theorem copies_A_table : ∀ t ∈ Families.eight,
    ((Lc t).map fun v => elecAVec ⬝ᵥ v).Perm (L16.map fun v => elecAVec ⬝ᵥ v) := by
  unfold Lc L16 Families.eight Families.trip ceiling elecAVec
  decide +kernel

theorem copies_B_sum : ∀ t ∈ Families.eight, ((Lc t).map fun v => elecBVec ⬝ᵥ v).sum ≠ 0 := by
  unfold Lc Families.eight Families.trip ceiling elecBVec
  decide +kernel

/-- **Each copy's sum of roots is seen by the diagram's form only at nodes 6, 7, 8.** -/
theorem copies_blind : ∀ t ∈ Families.eight, ∀ i : Fin 8, (i : ℕ) < 5 →
    ((Lc t).sum ᵥ* E8) i = 0 := by
  unfold Lc Families.eight Families.trip ceiling
  decide +kernel

/-- **Every charge pairing with a vector of storey 5's span adds to nought on every copy.** -/
theorem copies_pairing {t : Families.Trip} (ht : t ∈ Families.eight) {u : Fin 8 → ℤ}
    (h5 : u 5 = 0) (h6 : u 6 = 0) (h7 : u 7 = 0) :
    ((Lc t).map fun v => pr v u).sum = 0 := by
  unfold Sixteen.pr
  rw [sum_dot', Matrix.dotProduct_mulVec]
  have hb := copies_blind t ht
  simp [dotProduct, Fin.sum_univ_succ, hb 0 (by decide), hb 1 (by decide), hb 2 (by decide),
    hb 3 (by decide), hb 4 (by decide), h5, h6, h7]

end Physics.Particles.SumOverSixteen
