import Physics.Stack.Turn
import Physics.Tick.HubArms
import Physics.Stack.Nine

/-!
# A day of thirty nine-turns is the hub's level, in a mirror-turned frame

**Records:** CRY-056
**Shows:**
- THE HUB'S OWN DIRECTION (`E8_h`, `pair_h`, `h_unique`, `pair_h_h`, `hubLevel_eq_pair`, `h_is_fourth_column`).
- THE WORDS (`word_d70`, `word_d36`, `beta_vs_h`). Computed by the standard descent to the dominant chamber: apply to `beta` the mirror of any node it pairs negatively with, until none does.
- THE STATEMENT (`pair_via`, `pair_via'`, `shift_is_hub_level`, `hub_level_is_shift`, `shift_is_neg_hub_level`, `thirty_is_hub_level`). Write `w alpha` for `word d70.reverse alpha`: the SAME mirrors, in the same order as the descent, applied to `alpha`.
- hubLevel (w36 alpha)`. For every nine-vector `ofPair alpha n`, thirty nine-turns keep `alpha` and send the frame count `n` to `n + hubLevel (w alpha)` (`thirty_is_hub_level`, from `Turn.thirty_on_root`).
- THE COUNTS AGREE BECAUSE `w` PERMUTES THE 240 (`word_root`, `w_bij_roots`, `fibre_bij`, `fibre_ncard`, `shift_counts_from_levels`).
**Does not show:**
- E8 and the model's order of nodes (as in `Ground`); the hub is node 4, the diagram's only node with three neighbours (HubArms); the nine-turn (the product of the nine mirrors in the model's order) and our picture that it is "a day" (`Turn`): all are readings (model status: our reading), none is derived.
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 1000000

namespace Physics.Tick.DayIsHub

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HubArms

/-! ## 1. The hub's own direction -/

/-- **The hub's own direction (a found vector, checked below).** The fourth column of the inverse
Cartan matrix of E8, in the nodes' coordinates. -/
def hVec : Fin 8 → ℤ := ![10, 15, 20, 30, 24, 18, 12, 6]

/-- It pairs to 1 with node 4 and to nought with the other seven nodes. -/
theorem E8_h : E8 *ᵥ hVec = Pi.single 3 1 := by decide +kernel

/-- Pairing with `hVec` IS the coefficient on node 4, for every vector. -/
theorem pair_h (v : Fin 8 → ℤ) : pair v hVec = v 3 := by
  unfold pair
  rw [E8_h]
  simp [dotProduct_single]

/-- The hub's level (`HubArms.hubLevel`) is the pairing with `hVec`, for every vector and so for
every root. -/
theorem hubLevel_eq_pair (v : Fin 8 → ℤ) : hubLevel v = pair v hVec := by
  rw [hubLevel_eq, pair_h]

/-- It is the only such vector: whole, and unique. -/
theorem h_unique (g : Fin 8 → ℤ) (hg : E8 *ᵥ g = Pi.single 3 1) : g = hVec := by
  have e1 : E8inv *ᵥ (E8 *ᵥ g) = g := by
    rw [Matrix.mulVec_mulVec, E8inv_mul, Matrix.one_mulVec]
  have e2 : E8inv *ᵥ (Pi.single 3 1 : Fin 8 → ℤ) = hVec := by decide +kernel
  rw [← e1, hg, e2]

/-- `hVec` is the fourth column of `E8inv`. -/
theorem h_is_fourth_column : (fun i => E8inv i 3) = hVec := by decide +kernel

/-- Its length is 30. -/
theorem pair_h_h : pair hVec hVec = 30 := by decide +kernel

/-! ## 2. The words -/

/-- The descent of `beta` to the dominant chamber: the mirrors (nodes counted from 0) in the order
they are applied to `beta`; there are 70. Computed with `tower/`, checked in `word_d70`. -/
def d70 : List (Fin 8) :=
  [0, 1, 2, 0, 3, 1, 2, 0, 3, 4, 3, 1, 2, 0, 3, 4, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5, 6, 5, 4, 3, 1, 2,
   0, 3, 2, 4, 3, 1, 5, 4, 6, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1,
   2, 7, 6, 5, 4, 3]

/-- The same for `-beta`: 36 mirrors. -/
def d36 : List (Fin 8) :=
  [3, 4, 3, 5, 4, 3, 2, 6, 5, 4, 3, 1, 2, 3, 4, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2,
   6, 5, 4, 3]

/-- A word of E8's mirrors applied to a vector is `Nine.word` (the first of the list is applied
last). -/
theorem d70_length : d70.length = 70 := by decide
theorem d36_length : d36.length = 36 := by decide

/-- **The mirrors turn `hVec` into `beta`**: applying the 70 mirrors of `d70` (the last of the list
first) to the explicit vector `hVec` gives `Turn.beta` (equivalently: the descent of `beta` ends
at `hVec`). -/
theorem word_d70 : word d70 hVec = Physics.Stack.Turn.beta := by decide +kernel

/-- The same with 36 mirrors for `-beta`. -/
theorem word_d36 : word d36 hVec = -Physics.Stack.Turn.beta := by decide +kernel

/-- `beta` is not the hub's direction as it stands: it is neither `hVec` nor `-hVec`. -/
theorem beta_vs_h : Physics.Stack.Turn.beta ≠ hVec ∧ Physics.Stack.Turn.beta ≠ -hVec := by decide +kernel

/-! ## 3. The statement -/

theorem word_pair (l : List (Fin 8)) (u v : Fin 8 → ℤ) : pair (word l u) (word l v) = pair u v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show pair (refl E8 a (word l u)) (refl E8 a (word l v)) = _
    rw [pair_refl, ih]

theorem word_append (l m : List (Fin 8)) (v : Fin 8 → ℤ) :
    word (l ++ m) v = word l (word m v) := by
  simp [word, List.foldr_append]

/-- The reversed word undoes the word. -/
theorem word_rev (l : List (Fin 8)) (v : Fin 8 → ℤ) : word l.reverse (word l v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, word_append]
    have e : word [a] (word (a :: l) v) = word l v := by
      show refl E8 a (refl E8 a (word l v)) = _
      exact refl_refl a _
    rw [e, ih]

theorem word_rev' (l : List (Fin 8)) (v : Fin 8 → ℤ) : word l (word l.reverse v) = v := by
  have := word_rev l.reverse v
  rwa [List.reverse_reverse] at this

theorem word_root (l : List (Fin 8)) {v : Fin 8 → ℤ} (h : IsRoot E8 v) : IsRoot E8 (word l v) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact IsRoot.refl a ih

/-- **For any word that turns `hVec` into `t`: the pairing with `t` is the hub's level of the
mirror-turned vector.** -/
theorem pair_via {d : List (Fin 8)} {t : Fin 8 → ℤ} (hd : word d hVec = t) (α : Fin 8 → ℤ) :
    pair α t = hubLevel (word d.reverse α) := by
  calc pair α t = pair (word d (word d.reverse α)) (word d hVec) := by rw [word_rev', hd]
    _ = pair (word d.reverse α) hVec := word_pair d _ _
    _ = hubLevel (word d.reverse α) := (hubLevel_eq_pair _).symm

/-- The other way: the pairing of the turned vector with `t` is the hub's level of the vector. -/
theorem pair_via' {d : List (Fin 8)} {t : Fin 8 → ℤ} (hd : word d hVec = t) (γ : Fin 8 → ℤ) :
    pair (word d γ) t = hubLevel γ := by
  rw [← hd, word_pair, hubLevel_eq_pair]

/-- **The shift of thirty nine-turns is the hub's level, in a mirror-turned frame.** For every
vector `alpha`: `pair alpha beta = hubLevel (w alpha)` where `w = word d70.reverse` (the mirrors of
the descent applied to `alpha`). -/
theorem shift_is_hub_level (α : Fin 8 → ℤ) :
    pair α Physics.Stack.Turn.beta = hubLevel (word d70.reverse α) := pair_via word_d70 α

theorem hub_level_is_shift (γ : Fin 8 → ℤ) :
    pair (word d70 γ) Physics.Stack.Turn.beta = hubLevel γ := pair_via' word_d70 γ

/-- With the shorter word (36 mirrors), up to a sign. -/
theorem shift_is_neg_hub_level (α : Fin 8 → ℤ) :
    pair α Physics.Stack.Turn.beta = -hubLevel (word d36.reverse α) := by
  have h := pair_via word_d36 α
  have e : pair α (-Physics.Stack.Turn.beta) = -pair α Physics.Stack.Turn.beta := by
    simp [pair, Matrix.mulVec_neg, dotProduct_neg]
  rw [e] at h
  linarith

/-- **A day moves each root along the straight by its hub level (turned).** For every `alpha` and
every frame count `n`: thirty nine-turns keep the E8 part `alpha` and send the frame count to
`n + hubLevel (w alpha)`. -/
theorem thirty_is_hub_level (α : Fin 8 → ℤ) (n : ℤ) :
    wOf (Physics.Stack.Turn.step9^[30] (ofPair α n)) = α ∧
      frameOf (Physics.Stack.Turn.step9^[30] (ofPair α n)) = n + hubLevel (word d70.reverse α) := by
  rw [← shift_is_hub_level]
  exact Physics.Stack.Turn.thirty_on_root α n

/-! ## 4. The counts agree because `w` permutes the 240 -/

/-- `w` sends roots to roots. -/
theorem w_maps_roots : Set.MapsTo (word d70.reverse) (roots E8) (roots E8) :=
  fun _ h => word_root _ h

/-- `w` is a bijection of the 240 roots (its inverse is `word d70`). -/
theorem w_bij_roots : Set.BijOn (word d70.reverse) (roots E8) (roots E8) := by
  refine ⟨w_maps_roots, ?_, ?_⟩
  · intro a _ b _ h
    have := congrArg (word d70) h
    rwa [word_rev', word_rev'] at this
  · intro γ hγ
    exact ⟨word d70 γ, word_root _ hγ, word_rev d70 γ⟩

/-- **The roots with shift `k` go one to one onto the roots at hub level `k`.** -/
theorem fibre_bij (k : ℤ) :
    Set.BijOn (word d70.reverse) {α | IsRoot E8 α ∧ pair α Physics.Stack.Turn.beta = k} (LevelSet k) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro α ⟨hr, hk⟩
    refine ⟨word_root _ hr, ?_⟩
    rw [← shift_is_hub_level]
    exact hk
  · intro a _ b _ h
    have := congrArg (word d70) h
    rwa [word_rev', word_rev'] at this
  · rintro γ ⟨hr, hk⟩
    refine ⟨word d70 γ, ⟨word_root _ hr, ?_⟩, word_rev d70 γ⟩
    rw [hub_level_is_shift]
    exact hk

/-- The two counts are equal at every level. -/
theorem fibre_ncard (k : ℤ) :
    {α | IsRoot E8 α ∧ pair α Physics.Stack.Turn.beta = k}.ncard = (LevelSet k).ncard := by
  exact (fibre_bij k).ncard_eq

/-- **The thirteen counts of the frame shift**, from the thirteen counts of the hub's level and the
bijection (`Turn.shift_counts` proves the same numbers by a finite check on the 240). -/
theorem shift_counts_from_levels (j : Fin 13) :
    {α | IsRoot E8 α ∧ pair α Physics.Stack.Turn.beta = ((j : ℕ) : ℤ) - 6}.ncard =
      [5, 6, 15, 20, 30, 30, 28, 30, 30, 20, 15, 6, 5].getD j 0 := by
  rw [fibre_ncard]
  exact level_counts j

/-! ## 5. Other orders of the nine mirrors -/

/-- The row-times-column matrix: the identity plus `delta` times the row `c`. -/
def Pm (c : Fin 9 → ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + delta i * c j

theorem Pm_mulVec (c v : Fin 9 → ℤ) : Pm c *ᵥ v = v + (c ⬝ᵥ v) • delta := by
  ext i
  have e : ∑ j, delta i * c j * v j = (∑ j, c j * v j) * delta i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [Pm, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  simp

/-- Order with the hub first: mirrors 4, 9, 3, 2, 8, 1, 7, 6, 5 (counted from 1), the first applied
first. As a product of matrices the first mirror stands on the right. -/
def MFirst : Matrix (Fin 9) (Fin 9) ℤ :=
  Physics.Stack.Turn.smat9 4 * Physics.Stack.Turn.smat9 5 * Physics.Stack.Turn.smat9 6 * Physics.Stack.Turn.smat9 0 * Physics.Stack.Turn.smat9 7 * Physics.Stack.Turn.smat9 1 *
    Physics.Stack.Turn.smat9 2 * Physics.Stack.Turn.smat9 8 * Physics.Stack.Turn.smat9 3

/-- Order with the hub last: mirrors 2, 3, 9, 1, 8, 7, 6, 5, 4. -/
def MLast : Matrix (Fin 9) (Fin 9) ℤ :=
  Physics.Stack.Turn.smat9 3 * Physics.Stack.Turn.smat9 4 * Physics.Stack.Turn.smat9 5 * Physics.Stack.Turn.smat9 6 * Physics.Stack.Turn.smat9 7 * Physics.Stack.Turn.smat9 0 *
    Physics.Stack.Turn.smat9 8 * Physics.Stack.Turn.smat9 2 * Physics.Stack.Turn.smat9 1

/-- The shift vectors (the row `cc` of the thirtieth power is `E8 t` on the first eight places). -/
def tFirst : Fin 8 → ℤ := ![5, 6, 8, 9, 10, 6, 3, 1]
def tLast : Fin 8 → ℤ := ![5, 6, 8, 15, 10, 6, 3, 1]

/-- The row for the hub-first order. -/
def ccFirst : Fin 9 → ℤ := ![2, 3, 2, -6, 5, -1, -1, -1, -1]
/-- The row for the hub-last order. -/
def ccLast : Fin 9 → ℤ := ![2, -3, -4, 6, -1, -1, -1, -1, -1]

/-- The thirtieth power of the hub-first order is a pure shift (`delta` times a row). -/
theorem MFirst_pow : MFirst ^ 30 = Pm ccFirst := by decide +kernel

/-- The thirtieth power of the hub-last order is a pure shift. -/
theorem MLast_pow : MLast ^ 30 = Pm ccLast := by decide +kernel

theorem ccFirst_dot (v : Fin 9 → ℤ) : ccFirst ⬝ᵥ v = pair (wOf v) tFirst := by
  simp [ccFirst, tFirst, pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, E8, CartanMatrix.E]
  ring

theorem ccLast_dot (v : Fin 9 → ℤ) : ccLast ⬝ᵥ v = pair (wOf v) tLast := by
  simp [ccLast, tLast, pair, wOf, dotProduct, mulVec, Fin.sum_univ_succ, E8, CartanMatrix.E]
  ring

/-- **Hub first: thirty turns are the shift by `tFirst`.** -/
theorem hubFirst_thirty (v : Fin 9 → ℤ) : (MFirst ^ 30) *ᵥ v = shiftBy tFirst v := by
  rw [MFirst_pow, Pm_mulVec, ccFirst_dot]
  rfl

/-- **Hub last: thirty turns are the shift by `tLast`.** -/
theorem hubLast_thirty (v : Fin 9 → ℤ) : (MLast ^ 30) *ᵥ v = shiftBy tLast v := by
  rw [MLast_pow, Pm_mulVec, ccLast_dot]
  rfl

/-- Neither is the shift by the hub's own direction (or its negative), and neither is the shift by
`beta`: the translation part depends on the order, and these two orders do not give `hVec`. -/
theorem hubFirst_not_h : tFirst ≠ hVec ∧ tFirst ≠ -hVec ∧ tFirst ≠ Physics.Stack.Turn.beta := by
  decide +kernel

theorem hubLast_not_h : tLast ≠ hVec ∧ tLast ≠ -hVec ∧ tLast ≠ Physics.Stack.Turn.beta := by
  decide +kernel

/-- The shifts differ as functions on the roots, not only as vectors: a root on which the shift by
`hVec` (the hub's level itself) and the shift by `tLast` differ. -/
theorem hubLast_differs : ∃ α, IsRoot E8 α ∧ pair α tLast ≠ pair α hVec := by
  refine ⟨Pi.single 0 1, IsRoot.simple 0, ?_⟩
  decide +kernel

end Physics.Tick.DayIsHub
