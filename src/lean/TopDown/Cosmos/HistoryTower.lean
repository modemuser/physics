import Mathlib

/-!
# The history model and four small counting lemmas (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** COS-035, COS-036, COS-037, COS-039
**Shows:**
- Formalises top-down statements including piece_eq, rtg_drop_prefix, rtg_drop_suffix, rtg_infix, reach_iff_infix, infix_iff_piece.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
- Wiring only, a textbook object (the de Bruijn model), used as one candidate wiring; reach set = pieces, the size bound, and the path weights (choose (T-s) i, total 2^(T-s)) are in Lean (History chain); the totals 126 to 133 at T=18 are.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Cosmos.HistoryTower

/-! ## 1. The shift-register tower -/

/-- One step of the tower on a history: drop the newest, or drop the oldest. -/
def Step (y z : List Bool) : Prop := z = y.dropLast ∨ z = y.tail

/-- Lists of length `s` reachable from `x` in finitely many steps. -/
def reach (x : List Bool) (s : ℕ) : Set (List Bool) :=
  {z | z.length = s ∧ Relation.ReflTransGen Step x z}

/-- The pieces of length `s` of `x`, as in the record. -/
def pieces (x : List Bool) (s : ℕ) : Finset (List Bool) :=
  (Finset.range (x.length - s + 1)).image fun i => List.drop i (List.take (i + s) x)

theorem piece_eq (x : List Bool) (i s : ℕ) :
    List.drop i (List.take (i + s) x) = (x.drop i).take s := by
  rw [List.drop_take]; simp

theorem rtg_drop_prefix (z : List Bool) (r : List Bool) :
    Relation.ReflTransGen Step (z ++ r) z := by
  induction r using List.reverseRecOn with
  | nil => simpa using Relation.ReflTransGen.refl
  | append_singleton r a ih =>
    refine Relation.ReflTransGen.head ?_ ih
    left
    simp

theorem rtg_drop_suffix (l z : List Bool) :
    Relation.ReflTransGen Step (l ++ z) z := by
  induction l with
  | nil => simpa using Relation.ReflTransGen.refl
  | cons a l ih =>
    refine Relation.ReflTransGen.head ?_ ih
    right
    simp

theorem rtg_infix {x z : List Bool} (h : Relation.ReflTransGen Step x z) : z <:+: x := by
  induction h with
  | refl => exact List.infix_refl _
  | tail _ hs ih =>
    rcases hs with rfl | rfl
    · exact (List.dropLast_prefix _).isInfix.trans ih
    · exact (List.tail_suffix _).isInfix.trans ih

theorem reach_iff_infix (x z : List Bool) :
    Relation.ReflTransGen Step x z ↔ z <:+: x := by
  refine ⟨rtg_infix, ?_⟩
  rintro ⟨l, r, rfl⟩
  rw [List.append_assoc]
  exact (rtg_drop_suffix l (z ++ r)).trans (rtg_drop_prefix z r)

theorem infix_iff_piece {x z : List Bool} {s : ℕ} (hz : z.length = s) :
    z <:+: x ↔ ∃ i ≤ x.length - s, z = (x.drop i).take s := by
  constructor
  · rintro ⟨l, r, rfl⟩
    refine ⟨l.length, ?_, ?_⟩
    · simp [← hz]; omega
    · simp [hz]
  · rintro ⟨i, -, rfl⟩
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- COS-035, first box: the reachable set is the set of pieces. -/
theorem reach_eq_pieces (x : List Bool) (s : ℕ) (hs : s ≤ x.length) :
    reach x s = ↑(pieces x s) := by
  ext z
  simp only [reach, Set.mem_ofPred_eq, pieces, Finset.coe_image, Finset.coe_range, Set.mem_image,
    Set.mem_Iio, reach_iff_infix]
  constructor
  · rintro ⟨hz, hi⟩
    obtain ⟨i, hi, rfl⟩ := (infix_iff_piece hz).1 hi
    exact ⟨i, by omega, (piece_eq x i s)⟩
  · rintro ⟨i, hi, rfl⟩
    rw [piece_eq]
    have hlen : ((x.drop i).take s).length = s := by simp; omega
    exact ⟨hlen, (infix_iff_piece hlen).2 ⟨i, by omega, rfl⟩⟩

/-! ## 2. Its size -/

theorem card_pieces_le (x : List Bool) (s : ℕ) (hs : s ≤ x.length) :
    (pieces x s).card ≤ min (2 ^ s) (x.length - s + 1) := by
  refine le_min ?_ ?_
  · have hsub : pieces x s ⊆ (Finset.univ : Finset (Fin s → Bool)).image List.ofFn := by
      intro z hz
      simp only [pieces, Finset.mem_image, Finset.mem_range] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      rw [piece_eq]
      have hlen : ((x.drop i).take s).length = s := by simp; omega
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun j => ((x.drop i).take s).get (Fin.cast hlen.symm j), ?_⟩
      apply List.ext_get <;> simp [hlen]
    calc (pieces x s).card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin s → Bool)).card := Finset.card_image_le
      _ = 2 ^ s := by simp
  · calc (pieces x s).card ≤ (Finset.range (x.length - s + 1)).card := Finset.card_image_le
      _ = _ := by simp

/-- COS-035, second box: if every list of length `s` is a piece, `2^s + s - 1 ≤ T`. -/
theorem all_pieces_bound (x : List Bool) (s : ℕ) (hs : s ≤ x.length)
    (hall : ∀ z : List Bool, z.length = s → z ∈ pieces x s) :
    2 ^ s + s ≤ x.length + 1 ∧ 2 ^ s + s - 1 ≤ x.length := by
  have h1 : 2 ^ s ≤ (pieces x s).card := by
    have : (Finset.univ : Finset (Fin s → Bool)).card ≤ (pieces x s).card := by
      refine Finset.card_le_card_of_injOn List.ofFn ?_ ?_
      · intro f _
        exact hall _ (by simp)
      · intro f _ g _ h
        exact List.ofFn_injective h
    simpa using this
  have h2 := card_pieces_le x s hs
  have h3 : 2 ^ s ≤ x.length - s + 1 := h1.trans (h2.trans (min_le_right _ _))
  omega


/-! ## 3. Path weights -/

/-- One step of a word: `true` drops the newest, `false` drops the oldest. -/
def stepB (b : Bool) (y : List Bool) : List Bool := if b then y.dropLast else y.tail

/-- Run a word on a history. -/
def run (u : List Bool) (x : List Bool) : List Bool := u.foldl (fun y b => stepB b y) x

theorem run_general (u : List Bool) : ∀ y : List Bool,
    run u y = (y.drop (u.count false)).take (y.length - u.length) := by
  induction u with
  | nil => intro y; simp [run]
  | cons b u ih =>
    intro y
    have h1 : run (b :: u) y = run u (stepB b y) := rfl
    rw [h1, ih]
    have hc : u.count false ≤ u.length := List.count_le_length
    cases b
    · simp only [stepB, Bool.false_eq_true, ite_false, List.length_tail, List.length_cons,
        List.count_cons_self]
      have : y.length - 1 - u.length = y.length - (u.length + 1) := by omega
      rw [this, ← List.drop_one, List.drop_drop, Nat.add_comm 1 (u.count false)]
    · simp only [stepB, ite_true, List.dropLast_eq_take, List.length_take, List.length_cons]
      rw [List.drop_take, List.take_take]
      simp only [List.count_cons, beq_iff_eq, Bool.true_eq_false, ite_false, Nat.add_zero]
      congr 1
      omega

theorem count_ofFn : ∀ (n : ℕ) (w : Fin n → Bool),
    (List.ofFn w).count false = ∑ j, if w j = false then 1 else 0 := by
  intro n
  induction n with
  | zero => intro w; simp
  | succ n ih =>
    intro w
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih (fun i => w i.succ)]
    cases w 0 <;> simp [Nat.add_comm]

/-- COS-035, third box (a): a word of `n` steps with `i` "drop oldest" steps takes `x` to the piece at
position `i`. -/
theorem run_eq {n : ℕ} (w : Fin n → Bool) (x : List Bool) :
    run (List.ofFn w) x =
      (x.drop (Finset.univ.filter fun j => w j = false).card).take (x.length - n) := by
  rw [run_general]
  simp only [List.length_ofFn]
  congr 2
  rw [count_ofFn, Finset.card_filter]


/-- COS-035, third box (b): the number of words of `n` steps with exactly `i` "drop oldest" steps is
`n.choose i`. -/
theorem card_words_tails (n i : ℕ) :
    (Finset.univ.filter fun w : Fin n → Bool =>
        (Finset.univ.filter fun j => w j = false).card = i).card = n.choose i := by
  have : (Finset.univ.filter fun w : Fin n → Bool =>
        (Finset.univ.filter fun j => w j = false).card = i).card
      = (Finset.powersetCard i (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter fun j => w j = false) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [Finset.mem_powersetCard, hw]
    · intro w _ v _ h
      funext j
      have := congrArg (fun A : Finset (Fin n) => j ∈ A) h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
      cases hw : w j <;> cases hv : v j <;> simp_all
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun j => !decide (j ∈ A), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hA.2]
        congr 1
        ext j
        simp
      · ext j
        simp
  rw [this, Finset.card_powersetCard]
  simp

/-- COS-035, third box (c): summed over the positions, `2^n`. -/
theorem sum_card_words_tails (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (Finset.univ.filter fun w : Fin n → Bool =>
        (Finset.univ.filter fun j => w j = false).card = i).card = 2 ^ n := by
  simp_rw [card_words_tails]
  exact Nat.sum_range_choose n

/-! ## 4. The layer count -/

/-- COS-036: `m` gates each reading two wires; a wire comes from a gate of the layer before
(`some u`, `n` gates) or is a fed tick (`none`). Each earlier gate feeds exactly `k` reads, `F` reads
are fed ticks. Then `2 m = k n + F`. -/
theorem layer_count {n m k F : ℕ} (inp : Fin m → Fin 2 → Option (Fin n))
    (hout : ∀ u : Fin n,
      (Finset.univ.filter fun p : Fin m × Fin 2 => inp p.1 p.2 = some u).card = k)
    (hF : (Finset.univ.filter fun p : Fin m × Fin 2 => inp p.1 p.2 = none).card = F) :
    2 * m = k * n + F := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin m × Fin 2 => inp p.1 p.2) (s := (Finset.univ : Finset (Fin m × Fin 2)))
    (t := (Finset.univ : Finset (Option (Fin n)))) (fun _ _ => Finset.mem_univ _)
  rw [Fintype.sum_option] at h
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  simp only [hout, hF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [Nat.mul_comm 2 m, h]
  ring

/-- The same, for a layered graph with layer sizes `N` and fed ticks `F t`: `2 N(t+1) = k N(t) + F(t)`. -/
theorem layer_count_N {N F : ℕ → ℕ} {k : ℕ} (t : ℕ)
    (inp : Fin (N (t + 1)) → Fin 2 → Option (Fin (N t)))
    (hout : ∀ u : Fin (N t),
      (Finset.univ.filter fun p : Fin (N (t + 1)) × Fin 2 => inp p.1 p.2 = some u).card = k)
    (hF : (Finset.univ.filter fun p : Fin (N (t + 1)) × Fin 2 => inp p.1 p.2 = none).card = F t) :
    2 * N (t + 1) = k * N t + F t :=
  layer_count inp hout hF

/-! ## 5. The odd circulant -/

/-- COS-037: a symmetric set of nonzero residues of odd size forces `N` even and the half-ring
chord `N/2`. (`N/2` is the natural-number half, cast.) -/
theorem circulant_chord (N : ℕ) (S : Finset (ZMod N)) (h0 : (0 : ZMod N) ∉ S)
    (hS : ∀ x, x ∈ S ↔ -x ∈ S) (hodd : Odd S.card) :
    Even N ∧ ((N / 2 : ℕ) : ZMod N) ∈ S := by
  -- a fixed point of negation in S
  have hfix : ∃ x ∈ S, -x = x := by
    by_contra hno
    push Not at hno
    have hsum : (∑ x ∈ S, (1 : ZMod 2)) = 0 := by
      refine Finset.sum_involution (fun x _ => -x) ?_ ?_ ?_ ?_
      · intro a _
        have : (1 : ZMod 2) + 1 = 0 := by decide
        exact this
      · intro a ha _
        exact fun h => hno a ha h
      · intro a ha
        exact (hS a).1 ha
      · intro a _
        simp
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    obtain ⟨c, hc⟩ := hodd
    rw [hc] at hsum
    have : ((2 * c + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast
      have : (2 : ZMod 2) = 0 := by decide
      rw [this]; simp
    rw [this] at hsum
    exact one_ne_zero hsum
  obtain ⟨x, hx, hxx⟩ := hfix
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  have h2 : x + x = 0 := by
    calc x + x = -x + x := by rw [hxx]
      _ = 0 := neg_add_cancel x
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    exfalso
    apply hx0
    have key : ∀ y : ℤ, y + y = 0 → y = 0 := by intro y hy; omega
    exact key x h2
  · have : NeZero N := ⟨by omega⟩
    have hv0 : x.val ≠ 0 := fun h => hx0 ((ZMod.val_eq_zero x).1 h)
    have hvl : x.val < N := ZMod.val_lt x
    have hdiv : N ∣ 2 * x.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, two_mul]
      exact h2
    obtain ⟨c, hc⟩ := hdiv
    have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · omega
      · rfl
      · nlinarith
    subst hc1
    have hN2 : N = 2 * x.val := by omega
    refine ⟨⟨x.val, by omega⟩, ?_⟩
    have : N / 2 = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
    exact hx

/-! ## 6. Two steps in a commutative group -/

section TwoSteps

variable {G : Type*} [AddCommGroup G]

/-- Points reached from `0` by `k` steps, each subtracting `a` or `b`. -/
def reachAB (a b : G) : ℕ → Set G
  | 0 => {0}
  | k + 1 => {z | ∃ y ∈ reachAB a b k, z = y - a ∨ z = y - b}

/-- COS-036 (the 1+1 claim): the reached set is `{-(i•a + (k-i)•b) | i ≤ k}`. -/
theorem two_steps (a b : G) (k : ℕ) :
    reachAB a b k = (fun i : ℕ => -(i • a + (k - i) • b)) '' {i | i ≤ k} := by
  induction k with
  | zero => ext z; simp [reachAB]
  | succ k ih =>
    ext z
    simp only [reachAB, ih, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨i, hi, rfl⟩, rfl | rfl⟩
      · refine ⟨i + 1, by omega, ?_⟩
        rw [show k + 1 - (i + 1) = k - i by omega, succ_nsmul]
        abel
      · refine ⟨i, by omega, ?_⟩
        rw [show k + 1 - i = (k - i) + 1 by omega, succ_nsmul]
        abel
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero =>
        refine ⟨-(0 • a + (k - 0) • b), ⟨0, by omega, rfl⟩, Or.inr ?_⟩
        rw [show k + 1 - 0 = (k - 0) + 1 by omega, succ_nsmul]
        abel
      | succ j =>
        refine ⟨-(j • a + (k - j) • b), ⟨j, by omega, rfl⟩, Or.inl ?_⟩
        rw [show k + 1 - (j + 1) = k - j by omega, succ_nsmul]
        abel

theorem two_steps_card (a b : G) (k : ℕ) : (reachAB a b k).ncard ≤ k + 1 := by
  rw [two_steps]
  calc _ ≤ ({i : ℕ | i ≤ k}).ncard := Set.ncard_image_le (Set.finite_le_nat k)
    _ = k + 1 := by
      have : {i : ℕ | i ≤ k} = ↑(Finset.range (k + 1)) := by ext; simp
      rw [this, Set.ncard_coe_finset]; simp

end TwoSteps

end TopDown.Cosmos.HistoryTower
