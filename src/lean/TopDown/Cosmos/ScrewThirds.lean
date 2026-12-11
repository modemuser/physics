import TopDown.Rule.TickAsGraph

/-!
# The screw of period three and the tick in thirds (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** COS-048
**Shows:**
- Formalises top-down statements including mem_box, fwd_box, nAx_succ, screwLayer_eq_box, screw_layer_box, screw_layer_card.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.ScrewThirds

open TopDown.Rule.TickAsRounds TopDown.Rule.TickAsGraph Matrix

/-- Gates of a screw layer are places `v : Fin 3 → ℕ`. One layer on: every gate feeds the gate at
its own place and the gate one step on along axis `k`. -/
def fwd (k : Fin 3) (S : Finset (Fin 3 → ℕ)) : Finset (Fin 3 → ℕ) :=
  S ∪ S.image (· + Pi.single k 1)

/-- The axis of layer `t`: `t mod 3`. -/
def ax (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩

def screwLayer : ℕ → Finset (Fin 3 → ℕ)
  | 0 => {0}
  | t + 1 => fwd (ax t) (screwLayer t)

def nAx (t : ℕ) (k : Fin 3) : ℕ := ((Finset.range t).filter (fun j => j % 3 = k.val)).card

/-- The box of places `v + c` with `c i ≤ n i`. -/
def box (v n : Fin 3 → ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset (fun i => Finset.Ico (v i) (v i + n i + 1))

theorem mem_box {v n w : Fin 3 → ℕ} : w ∈ box v n ↔ ∀ i, v i ≤ w i ∧ w i ≤ v i + n i := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  omega

theorem fwd_box (k : Fin 3) (v n : Fin 3 → ℕ) : fwd k (box v n) = box v (n + Pi.single k 1) := by
  ext w
  simp only [fwd, Finset.mem_union, Finset.mem_image, mem_box]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · intro i
      have := h i
      by_cases hi : i = k
      · subst hi; simp; omega
      · simp [hi]; omega
    · intro i
      have := hu i
      by_cases hi : i = k
      · subst hi; simp; omega
      · simp [hi]; omega
  · intro h
    by_cases hk : w k ≤ v k + n k
    · left
      intro i
      have := h i
      by_cases hi : i = k
      · subst hi; omega
      · simp [hi] at this; omega
    · right
      refine ⟨Function.update w k (w k - 1), ?_, ?_⟩
      · intro i
        have := h i
        by_cases hi : i = k
        · subst hi; simp at this ⊢; omega
        · simp [hi] at this ⊢; omega
      · ext i
        by_cases hi : i = k
        · subst hi
          have := h i
          simp at this ⊢; omega
        · simp [hi]

theorem nAx_succ (t : ℕ) (k : Fin 3) :
    nAx (t + 1) k = nAx t k + if t % 3 = k.val then 1 else 0 := by
  unfold nAx
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem screwLayer_eq_box (t : ℕ) : screwLayer t = box 0 (fun k => nAx t k) := by
  induction t with
  | zero =>
    ext w
    simp [screwLayer, mem_box, nAx, funext_iff]
  | succ t ih =>
    show fwd (ax t) (screwLayer t) = _
    rw [ih, fwd_box]
    congr 1
    funext k
    rw [nAx_succ]
    simp [Pi.single_apply, ax, Fin.ext_iff, eq_comm]

/-- **Box (1), `screw_layer_box`.** Layer `t` of the screw is the box with sides `nAx t k + 1`. -/
theorem screw_layer_box (t : ℕ) :
    screwLayer t = Fintype.piFinset (fun k => Finset.range (nAx t k + 1)) := by
  rw [screwLayer_eq_box]
  ext w
  simp only [box, Pi.zero_apply, zero_add, ← Finset.range_eq_Ico]

theorem screw_layer_card (t : ℕ) : (screwLayer t).card = ∏ k, (nAx t k + 1) := by
  rw [screw_layer_box]; simp

theorem nAx_three_mul (j : ℕ) (k : Fin 3) : nAx (3 * j) k = j := by
  induction j with
  | zero => simp [nAx]
  | succ j ih =>
    have e : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by ring
    rw [e, nAx_succ, nAx_succ, nAx_succ, ih]
    have h0 : (3 * j) % 3 = 0 := by omega
    have h1 : (3 * j + 1) % 3 = 1 := by omega
    have h2 : (3 * j + 1 + 1) % 3 = 2 := by omega
    rw [h0, h1, h2]
    fin_cases k <;> simp

/-- Box (1): `(j+1)^3` gates at layer `3 j`. -/
theorem screw_cube (j : ℕ) : (screwLayer (3 * j)).card = (j + 1) ^ 3 := by
  rw [screw_layer_card]
  simp [nAx_three_mul]

/-! ## 2. The fed ticks -/

/-- Gate `v` at layer `t+1` reads the gate `v` and the gate `v - e_k` (`k` the axis of layer `t`)
at layer `t`. `fed t` counts the reads that come from outside layer `t`. -/
def fed (t : ℕ) : ℕ :=
  ∑ v ∈ screwLayer (t + 1),
    ((if v ∈ screwLayer t then 0 else 1) +
      (if 1 ≤ v (ax t) ∧ v - Pi.single (ax t) 1 ∈ screwLayer t then 0 else 1))

theorem subset_next (t : ℕ) : screwLayer t ⊆ screwLayer (t + 1) :=
  Finset.subset_union_left

theorem filter_read_one (t : ℕ) :
    (screwLayer (t + 1)).filter (fun v => v ∈ screwLayer t) = screwLayer t := by
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨subset_next t h, h⟩⟩

theorem filter_read_two (t : ℕ) :
    (screwLayer (t + 1)).filter (fun v => 1 ≤ v (ax t) ∧ v - Pi.single (ax t) 1 ∈ screwLayer t) =
      (screwLayer t).image (· + Pi.single (ax t) 1) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨v - Pi.single (ax t) 1, h2, ?_⟩
    ext i
    by_cases hi : i = ax t
    · subst hi; simp; omega
    · simp [hi]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show _ ∈ fwd (ax t) (screwLayer t)
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, hu, rfl⟩)
    · simp
    · convert hu using 1
      ext i
      by_cases hi : i = ax t
      · subst hi; simp
      · simp [hi]

theorem fed_eq (t : ℕ) : fed t = 2 * ((screwLayer (t + 1)).card - (screwLayer t).card) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := screwLayer (t + 1))
    (fun v => v ∈ screwLayer t)
  have h2 := Finset.card_filter_add_card_filter_not (s := screwLayer (t + 1))
    (fun v => 1 ≤ v (ax t) ∧ v - Pi.single (ax t) 1 ∈ screwLayer t)
  rw [filter_read_one] at h1
  rw [filter_read_two, Finset.card_image_of_injective _ (add_left_injective _)] at h2
  have e : fed t = ((screwLayer (t + 1)).filter (fun v => ¬ v ∈ screwLayer t)).card +
      ((screwLayer (t + 1)).filter
        (fun v => ¬ (1 ≤ v (ax t) ∧ v - Pi.single (ax t) 1 ∈ screwLayer t))).card := by
    unfold fed
    rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]
    simp only [ite_not]
  omega

/-- **Box (2), `screw_fed_law`.** `2 N(t+1) = 2 N(t) + fed t`, and `fed t` is twice the product
of the other two sides (for every `t`, not only `t ≥ 1`). -/
theorem screw_fed_law (t : ℕ) :
    2 * (screwLayer (t + 1)).card = 2 * (screwLayer t).card + fed t ∧
    fed t = 2 * ∏ j ∈ ({ax t}ᶜ : Finset (Fin 3)), (nAx t j + 1) := by
  have hmono : (screwLayer t).card ≤ (screwLayer (t + 1)).card := Finset.card_le_card (subset_next t)
  have hP : ∏ j ∈ ({ax t}ᶜ : Finset (Fin 3)), (nAx (t + 1) j + 1) =
      ∏ j ∈ ({ax t}ᶜ : Finset (Fin 3)), (nAx t j + 1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≠ ax t := by simpa using hj
    rw [nAx_succ]
    have : ¬ (t % 3 = j.val) := fun h => hj' (Fin.ext (by simpa [ax] using h.symm))
    simp [this]
  have hk : nAx (t + 1) (ax t) = nAx t (ax t) + 1 := by
    rw [nAx_succ]; simp [ax]
  have c1 := Finset.prod_compl_mul_prod ({ax t} : Finset (Fin 3)) (fun j => nAx (t + 1) j + 1)
  have c0 := Finset.prod_compl_mul_prod ({ax t} : Finset (Fin 3)) (fun j => nAx t j + 1)
  simp only [Finset.prod_singleton] at c1 c0
  rw [← screw_layer_card] at c1 c0
  rw [hP, hk] at c1
  have hd : (screwLayer (t + 1)).card - (screwLayer t).card =
      ∏ j ∈ ({ax t}ᶜ : Finset (Fin 3)), (nAx t j + 1) := by
    have : (screwLayer (t + 1)).card = (screwLayer t).card +
        ∏ j ∈ ({ax t}ᶜ : Finset (Fin 3)), (nAx t j + 1) := by
      rw [← c1, ← c0]; ring
    omega
  have := fed_eq t
  rw [hd] at this
  refine ⟨?_, this⟩
  rw [this]
  have hh : (screwLayer (t + 1)).card = (screwLayer t).card +
        ∏ j ∈ ({ax t}ᶜ : Finset (Fin 3)), (nAx t j + 1) := by omega
  omega


/-! ## 3. Three layers reach the eight corners -/

/-- The coordinates `x = 2 v - n(t)` (scale two and a shift). -/
def X (t : ℕ) (v : Fin 3 → ℕ) : Fin 3 → ℤ := fun k => 2 * (v k : ℤ) - nAx t k

/-- Where one gate at layer `t` can be after three more layers. -/
def reach3 (t : ℕ) (v : Fin 3 → ℕ) : Finset (Fin 3 → ℕ) :=
  fwd (ax (t + 2)) (fwd (ax (t + 1)) (fwd (ax t) {v}))

theorem nAx_add_three {t : ℕ} (ht : t % 3 = 0) (k : Fin 3) : nAx (t + 3) k = nAx t k + 1 := by
  have e : t + 3 = t + 1 + 1 + 1 := by ring
  rw [e, nAx_succ, nAx_succ, nAx_succ]
  have h1 : (t + 1) % 3 = 1 := by omega
  have h2 : (t + 1 + 1) % 3 = 2 := by omega
  rw [ht, h1, h2]
  fin_cases k <;> simp

theorem single_box (v : Fin 3 → ℕ) : ({v} : Finset (Fin 3 → ℕ)) = box v 0 := by
  ext w
  simp only [Finset.mem_singleton, mem_box, Pi.zero_apply, add_zero]
  constructor
  · rintro rfl i; exact ⟨le_rfl, le_rfl⟩
  · intro h; funext i; exact le_antisymm (h i).2 (h i).1

theorem reach3_eq_box {t : ℕ} (ht : t % 3 = 0) (v : Fin 3 → ℕ) : reach3 t v = box v (fun _ => 1) := by
  have a0 : ax t = 0 := Fin.ext (by simp [ax, ht])
  have a1 : ax (t + 1) = 1 := Fin.ext (by simp [ax]; omega)
  have a2 : ax (t + 2) = 2 := Fin.ext (by simp [ax]; omega)
  unfold reach3
  rw [a0, a1, a2, single_box, fwd_box, fwd_box, fwd_box]
  congr 1
  funext i
  fin_cases i <;> simp

/-- **Box (3), part one.** Three layers reach the eight corners `v + c`, `c : Fin 3 → Fin 2`,
each once. -/
theorem screw_three_layers_corners {t : ℕ} (ht : t % 3 = 0) (v : Fin 3 → ℕ) :
    reach3 t v = (Finset.univ : Finset (Fin 3 → Fin 2)).image (fun c i => v i + (c i : ℕ)) ∧
    (reach3 t v).card = 8 := by
  have hq : reach3 t v = (Finset.univ : Finset (Fin 3 → Fin 2)).image (fun c i => v i + (c i : ℕ)) := by
    rw [reach3_eq_box ht]
    ext w
    simp only [mem_box, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun i => ⟨w i - v i, by have := h i; omega⟩, ?_⟩
      funext i
      have := h i
      simp only
      omega
    · rintro ⟨c, rfl⟩ i
      have := (c i).2
      dsimp only
      constructor <;> omega
  refine ⟨hq, ?_⟩
  rw [hq, Finset.card_image_of_injective]
  · simp
  · intro c d h
    funext i
    have := congrFun h i
    simp only at this
    exact Fin.ext (by omega)

/-- **Box (3), part two.** In the coordinates `x`, one layer is a step `- e_k` or `+ e_k`, each
once. -/
theorem screw_layer_step (t : ℕ) (u : Fin 3 → ℕ) :
    (fwd (ax t) {u}).image (X (t + 1)) =
      {X t u - Pi.single (ax t) 1, X t u + Pi.single (ax t) 1} ∧
    X (t + 1) u ≠ X (t + 1) (u + Pi.single (ax t) 1) := by
  have hX : X (t + 1) u = X t u - Pi.single (ax t) 1 := by
    funext i
    simp only [X, Pi.sub_apply, nAx_succ]
    by_cases h : i = ax t
    · subst h; simp [ax]; omega
    · have : ¬ (t % 3 = i.val) := fun h' => h (Fin.ext (by simpa [ax] using h'.symm))
      simp [h, this]
  have hY : X (t + 1) (u + Pi.single (ax t) 1) = X t u + Pi.single (ax t) 1 := by
    funext i
    simp only [X, Pi.add_apply, nAx_succ]
    by_cases h : i = ax t
    · subst h; simp [ax]; ring
    · have : ¬ (t % 3 = i.val) := fun h' => h (Fin.ext (by simpa [ax] using h'.symm))
      simp [h, this]
  have hne : X t u - Pi.single (ax t) 1 ≠ X t u + Pi.single (ax t) 1 := by
    intro h
    have := congrFun h (ax t)
    simp at this
    omega
  refine ⟨?_, by rw [hX, hY]; exact hne⟩
  rw [fwd, Finset.image_union, Finset.image_singleton, Finset.image_image,
    Finset.image_singleton]
  simp only [Function.comp, hX, hY]
  ext w; simp [or_comm]

theorem X_injective (t : ℕ) : Function.Injective (X t) := by
  intro v w h
  funext i
  have := congrFun h i
  simp only [X] at this
  omega

/-- **Box (3), part three.** Three layers, in the coordinates `x`: a step `(±1, ±1, ±1)`, each of
the eight once. -/
theorem screw_three_layers_step {t : ℕ} (ht : t % 3 = 0) (v : Fin 3 → ℕ) :
    (reach3 t v).image (X (t + 3)) =
      (Fintype.piFinset (fun _ : Fin 3 => ({1, -1} : Finset ℤ))).image (X t v + ·) ∧
    Set.InjOn (X (t + 3)) (reach3 t v) := by
  refine ⟨?_, (X_injective _).injOn⟩
  have hsub : (reach3 t v).image (X (t + 3)) ⊆
      (Fintype.piFinset (fun _ : Fin 3 => ({1, -1} : Finset ℤ))).image (X t v + ·) := by
    intro y hy
    simp only [Finset.mem_image] at hy ⊢
    obtain ⟨w, hw, rfl⟩ := hy
    rw [reach3_eq_box ht, mem_box] at hw
    refine ⟨fun i => 2 * ((w i : ℤ) - v i) - 1, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      have := hw i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · funext i
      simp only [X, Pi.add_apply, nAx_add_three ht]
      push_cast
      ring
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ (add_right_injective _),
    Finset.card_image_of_injective _ (X_injective _), (screw_three_layers_corners ht v).2]
  simp


/-! ## 4. At places the tick in thirds is three screw layers -/

/-- The algebra of travel written in monomials: `X^v` for `v : Fin 3 → ℤ`. -/
abbrev Alg := AddMonoidAlgebra ℤ (Fin 3 → ℤ)

/-- A step forward along axis `k`, as a monomial. -/
noncomputable def aa (k : Fin 3) : Alg := AddMonoidAlgebra.single (Pi.single k 1) 1

/-- A step backward along axis `k`, as a monomial. -/
noncomputable def bb (k : Fin 3) : Alg := AddMonoidAlgebra.single (Pi.single k (-1)) 1

/-- Each sign turned over (the new name of a link). -/
def flipL (s : Link) : Link := (!s.1, !s.2.1, !s.2.2)

/-- `true` (minus) is `-1`, `false` (plus) is `+1`. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

/-- The exponent vector of a link: its three signs as `±1`. -/
def diagV (u : Link) : Fin 3 → ℤ := ![sg u.1, sg u.2.1, sg u.2.2]

set_option maxHeartbeats 4000000 in
theorem Gprod (s t : Link) :
    (G1 (aa 0) (bb 0) * G2 (aa 1) (bb 1) * G3 (aa 2) (bb 2)) s t =
      if t = flipL s then AddMonoidAlgebra.single (diagV t) 1 else 0 := by
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨t1, t2, t3⟩ := t
  cases s1 <;> cases s2 <;> cases s3 <;> cases t1 <;> cases t2 <;> cases t3 <;>
    simp [Matrix.mul_apply, G1, G2, G3, aa, bb, flipL, diagV, sg,
      AddMonoidAlgebra.single_mul_single] <;>
    first | done | (congr 1; funext i; fin_cases i <;> simp)

/-- The three travelling rounds of `tick_in_thirds`, travel in monomials. -/
noncomputable def thirds : Matrix Link Link Alg :=
  (G1 (aa 0) (bb 0) * R1) * (G2 (aa 1) (bb 1) * R2) * (G3 (aa 2) (bb 2) * R3)

theorem W_sqe : ∀ s t, W s t * W s t = 1 := by decide

theorem W_pm (s t : Link) : W s t = 1 ∨ W s t = -1 := by
  have := W_sqe s t
  have h : (W s t - 1) * (W s t + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h with h | h
  · left; linarith
  · right; linarith

/-- The three travelling rounds are the three travels, then the three rounds (the `step` of
`tick_in_thirds`, with nothing between). -/
theorem thirds_split (a b : Fin 3 → Alg) :
    (G1 (a 0) (b 0) * R1) * (G2 (a 1) (b 1) * R2) * (G3 (a 2) (b 2) * R3) =
      (G1 (a 0) (b 0) * G2 (a 1) (b 1) * G3 (a 2) (b 2)) * (R1 * R2 * R3 : Matrix Link Link Alg) := by
  have h21 := G2_comm_R1 (a 1) (b 1)
  have h31 := G3_comm_R1 (a 2) (b 2)
  have h32 := G3_comm_R2 (a 2) (b 2)
  calc (G1 (a 0) (b 0) * R1) * (G2 (a 1) (b 1) * R2) * (G3 (a 2) (b 2) * R3)
      = G1 (a 0) (b 0) * R1 * (G2 (a 1) (b 1) * (G3 (a 2) (b 2) * R2)) * R3 := by
        rw [h32]; simp only [mul_assoc]
    _ = G1 (a 0) (b 0) * ((G2 (a 1) (b 1) * R1) * G3 (a 2) (b 2)) * R2 * R3 := by
        rw [h21]; simp only [mul_assoc]
    _ = G1 (a 0) (b 0) * (G2 (a 1) (b 1) * (G3 (a 2) (b 2) * R1)) * R2 * R3 := by
        rw [h31]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- **Box (4), `thirds_place_shadow`.** With the travel written in monomials (`aa k` a step
forward on axis `k`, `bb k` back), every entry of the product of the three rounds of
`TickAsGraph` is `W (flipL s) t`, which is `± 1`, times one monomial; the monomial depends only on
the row `s` (the link's new name). The sign convention: `diagV u k` is `-1` where sign `k` of `u`
is minus, and the row `s` has the monomial of `flipL s`, because `G_k` names a link by where it
came from. -/
theorem thirds_place_shadow (s t : Link) :
    thirds s t =
      (W (flipL s) t : ℤ) • (AddMonoidAlgebra.single (diagV (flipL s)) 1 : Alg) := by
  have hR : (R1 * R2 * R3 : Matrix Link Link Alg) = Wc Alg := by
    unfold R1 R2 R3 Wc W
    simp only [Matrix.map_mul]
  have h := thirds_split (fun k => aa k) (fun k => bb k)
  unfold thirds
  rw [h, hR, Matrix.mul_apply]
  simp only [Gprod, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Wc, Matrix.map_apply, eq_intCast, zsmul_eq_mul]
  rw [mul_comm]

theorem thirds_entry_monomial (s t : Link) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      thirds s t =
        e • (AddMonoidAlgebra.single (diagV (flipL s)) 1 : Alg) :=
  ⟨W (flipL s) t, W_pm _ _, thirds_place_shadow s t⟩

theorem flipL_involutive : ∀ s : Link, flipL (flipL s) = s := by decide

theorem diagV_injective : Function.Injective diagV := by decide

theorem diagV_range :
    (Finset.univ : Finset Link).image diagV =
      Fintype.piFinset (fun _ : Fin 3 => ({1, -1} : Finset ℤ)) := by decide


theorem exponents_image :
    (Finset.univ : Finset Link).image (fun s => diagV (flipL s)) =
      Fintype.piFinset (fun _ : Fin 3 => ({1, -1} : Finset ℤ)) := by
  rw [← diagV_range]
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨flipL s, by rw [flipL_involutive]⟩

/-- **So, at places, the map's tick in thirds is three screw layers.** The exponents that occur in
`thirds` (`thirds_place_shadow`) are exactly the steps `(±1, ±1, ±1)` that three screw layers
make in the coordinates `x`: one for each of the eight links, each once. -/
theorem thirds_exponents_are_screw_steps {t : ℕ} (ht : t % 3 = 0) (v : Fin 3 → ℕ) :
    (Finset.univ : Finset Link).image (fun s => diagV (flipL s)) =
      (reach3 t v).image (fun w => X (t + 3) w - X t v) := by
  rw [exponents_image]
  have h := (screw_three_layers_step ht v).1
  have e : (reach3 t v).image (fun w => X (t + 3) w - X t v) =
      ((reach3 t v).image (X (t + 3))).image (fun y => y - X t v) := by
    rw [Finset.image_image]; rfl
  rw [e, h, Finset.image_image]
  ext y
  simp only [Finset.mem_image, Function.comp]
  constructor
  · intro hy; exact ⟨y, hy, by simp⟩
  · rintro ⟨z, hz, rfl⟩; simpa using hz


/-! ## 5. The two graphs, gate by gate -/

/-- One step of size one along axis `k`: forward for `sk = false`, back for `sk = true`. -/
def stepV (k : Fin 3) (sk : Bool) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  Function.update x k (x k + if sk then -1 else 1)

/-- The screw in the coordinates `x`: gate `x` at layer `m` feeds `x ± e_k`, `k = m mod 3`. -/
def gAt : ℕ → Finset (Fin 3 → ℤ)
  | 0 => {0}
  | m + 1 => (gAt m).image (stepV (ax m) false) ∪ (gAt m).image (stepV (ax m) true)

/-- An event of the thirds' graph (the graph read off from `G1, G2, G3` and `R1, R2, R3` of
`TickAsGraph`, see the header): a place, and the two signs of the wires of the pair (the signs of
the two axes other than the one being turned). At third `m` (axis `k = m mod 3`) it takes the two
wires that differ in sign `k`; the out wire of sign `sk` goes one step along axis `k`, and is
paired, at the next third, with the wire that differs from it in the next axis's sign. -/
abbrev Ev := (Fin 3 → ℤ) × (Bool × Bool)

def evOut (m : ℕ) (sk : Bool) (e : Ev) : Ev :=
  (stepV (ax m) sk e.1,
    match m % 3 with
    | 0 => (sk, e.2.2)
    | 1 => (e.2.1, sk)
    | _ => (e.2.2, sk))

def evStart : Ev := (0, (false, false))

/-- The events at third `m` in the future of the start event. -/
def evAt : ℕ → Finset Ev
  | 0 => {evStart}
  | m + 1 => (evAt m).image (evOut m false) ∪ (evAt m).image (evOut m true)

/-- The words of length `n` in two letters: the ways of going `n` steps (a letter is which of the
two outputs of a gate or event is taken). -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (words n).image (List.cons false) ∪ (words n).image (List.cons true)

/-- Going along the word `w` from event `e` at third `m`. -/
def evPath : ℕ → List Bool → Ev → Ev
  | _, [], e => e
  | m, sk :: w, e => evPath (m + 1) w (evOut m sk e)

/-- Going along the word `w` from the gate `x` at layer `m` in the screw. -/
def scPath : ℕ → List Bool → (Fin 3 → ℤ) → (Fin 3 → ℤ)
  | _, [], x => x
  | m, sk :: w, x => scPath (m + 1) w (stepV (ax m) sk x)

set_option maxRecDepth 100000 in
theorem words_card : ∀ n < 7, (words n).card = 2 ^ n := by decide

set_option maxRecDepth 100000 in
theorem ends_ev_distinct :
    ∀ n < 6, ((words n).image (fun w => evPath 0 w evStart)).card = 2 ^ n := by decide

set_option maxRecDepth 100000 in
theorem ends_screw_distinct :
    ∀ n < 4, ((words n).image (fun w => scPath 0 w 0)).card = 2 ^ n := by decide


set_option maxRecDepth 100000 in
theorem ends_ev_four : ((words 4).image (fun w => evPath 0 w evStart)).card = 16 := by decide

set_option maxRecDepth 100000 in
theorem ends_ev_six : ((words 6).image (fun w => evPath 0 w evStart)).card = 48 := by decide

set_option maxRecDepth 100000 in
theorem ends_screw_four : ((words 4).image (fun w => scPath 0 w 0)).card = 12 := by decide

/-- **Box (5), `not_isomorphic`.** From one gate or event (at layer 0): the 16 paths of length 4
end at 16 distinct events in the thirds' graph and at 12 distinct gates in the screw; in the
thirds' graph all `2^n` paths end apart for `n < 6` and not for `n = 6` (48 ends of 64 paths); in
the screw all end apart for `n < 4` and not for `n = 4`. So the two graphs are not isomorphic
by a map that takes the start to the start and layer to layer. -/
theorem not_isomorphic :
    (words 4).card = 16 ∧
    ((words 4).image (fun w => evPath 0 w evStart)).card = 16 ∧
    ((words 4).image (fun w => scPath 0 w 0)).card = 12 ∧
    (∀ n < 6, ((words n).image (fun w => evPath 0 w evStart)).card = (words n).card) ∧
    ((words 6).image (fun w => evPath 0 w evStart)).card < (words 6).card ∧
    (∀ n < 4, ((words n).image (fun w => scPath 0 w 0)).card = (words n).card) ∧
    ((words 4).image (fun w => scPath 0 w 0)).card < (words 4).card := by
  have w4 := words_card 4 (by norm_num)
  have w6 := words_card 6 (by norm_num)
  refine ⟨by simpa using w4, ends_ev_four, ends_screw_four, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [ends_ev_distinct n hn, words_card n (by omega)]
  · rw [ends_ev_six, w6]; norm_num
  · intro n hn
    rw [ends_screw_distinct n hn, words_card n (by omega)]
  · rw [ends_screw_four, w4]; norm_num

/-! The shadow map `(place, third, other two signs) ↦ (place, third)`. -/

theorem shadow_edge (m : ℕ) (sk : Bool) (e : Ev) : (evOut m sk e).1 = stepV (ax m) sk e.1 := rfl

theorem shadow_onto (m : ℕ) : (evAt m).image Prod.fst = gAt m := by
  induction m with
  | zero => simp [evAt, gAt, evStart]
  | succ m ih =>
    rw [evAt, gAt, Finset.image_union, Finset.image_image, Finset.image_image, ← ih,
      Finset.image_image, Finset.image_image]
    rfl

theorem fibre_le_four (m : ℕ) (x : Fin 3 → ℤ) :
    ((evAt m).filter (fun e => e.1 = x)).card ≤ 4 := by
  have : ((evAt m).filter (fun e => e.1 = x)).card ≤ (Finset.univ : Finset (Bool × Bool)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
    intro e he f hf h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he hf
    exact Prod.ext (he.2.trans hf.2.symm) h
  simpa using this

set_option maxRecDepth 100000 in
/-- At third 6, over the 27 places: 12 places with one event, 12 with two, 3 with four. (The
worded "four to one at places of the interior" holds only at some places; the fibres have size 1,
2 or 4.) -/
theorem fibres_at_six :
    ((gAt 6).filter (fun x => ((evAt 6).filter (fun e => e.1 = x)).card = 1)).card = 12 ∧
    ((gAt 6).filter (fun x => ((evAt 6).filter (fun e => e.1 = x)).card = 2)).card = 12 ∧
    ((gAt 6).filter (fun x => ((evAt 6).filter (fun e => e.1 = x)).card = 4)).card = 3 := by decide

theorem stepV_true (k : Fin 3) (x : Fin 3 → ℤ) : stepV k true x = x - Pi.single k 1 := by
  funext i
  by_cases h : i = k
  · subst h; simp [stepV]; omega
  · simp [stepV, h]

theorem stepV_false (k : Fin 3) (x : Fin 3 → ℤ) : stepV k false x = x + Pi.single k 1 := by
  funext i
  by_cases h : i = k
  · subst h; simp [stepV]
  · simp [stepV, h]

theorem X_succ_self (t : ℕ) (u : Fin 3 → ℕ) : X (t + 1) u = stepV (ax t) true (X t u) := by
  rw [stepV_true]
  funext i
  simp only [X, Pi.sub_apply, nAx_succ]
  by_cases h : i = ax t
  · subst h; simp [ax]; omega
  · have : ¬ (t % 3 = i.val) := fun h' => h (Fin.ext (by simpa [ax] using h'.symm))
    simp [h, this]

theorem X_succ_step (t : ℕ) (u : Fin 3 → ℕ) :
    X (t + 1) (u + Pi.single (ax t) 1) = stepV (ax t) false (X t u) := by
  rw [stepV_false]
  funext i
  simp only [X, Pi.add_apply, nAx_succ]
  by_cases h : i = ax t
  · subst h; simp [ax]; ring
  · have : ¬ (t % 3 = i.val) := fun h' => h (Fin.ext (by simpa [ax] using h'.symm))
    simp [h, this]

/-- The screw's gates in the coordinates `x` are the places of `gAt`. -/
theorem screw_gates_are_gAt (t : ℕ) : (screwLayer t).image (X t) = gAt t := by
  induction t with
  | zero =>
    have : X 0 0 = 0 := by funext i; simp [X, nAx]
    simp [screwLayer, gAt, this]
  | succ t ih =>
    rw [gAt, ← ih, Finset.image_image, Finset.image_image]
    show Finset.image (X (t + 1)) (fwd (ax t) (screwLayer t)) = _
    rw [fwd, Finset.image_union, Finset.image_image]
    have e1 : X (t + 1) = stepV (ax t) true ∘ X t := funext fun u => X_succ_self t u
    have e2 : X (t + 1) ∘ (· + Pi.single (ax t) 1) = stepV (ax t) false ∘ X t :=
      funext fun u => X_succ_step t u
    rw [e2, e1, Finset.union_comm]

/-- **Box (5), `shadow_is_graph_map`.** The map (place, third, other two signs) to (place, third):
edges go to edges, it is onto the screw's gates (in the coordinates `x`), and the fibres have at most
four events (they are 1, 2 or 4: not four everywhere). -/
theorem shadow_is_graph_map :
    (∀ (m : ℕ) (sk : Bool) (e : Ev), (evOut m sk e).1 = stepV (ax m) sk e.1) ∧
    (∀ m : ℕ, (evAt m).image Prod.fst = (screwLayer m).image (X m)) ∧
    (∀ (m : ℕ) (x : Fin 3 → ℤ), ((evAt m).filter (fun e => e.1 = x)).card ≤ 4) :=
  ⟨shadow_edge, fun m => by rw [shadow_onto, screw_gates_are_gAt], fibre_le_four⟩

end TopDown.Cosmos.ScrewThirds
