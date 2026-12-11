import Physics.Tick.ThreeSixtyFours

/-!
# Kochen-Specker Uncolourability on `E_8`'s `120` Root Lines

**Records:** CRY-893
**Shows:**
- Shown (kernel-checked finite certificates via `decide +kernel` plus algebraic proofs; no `sorry`, no custom `axiom`, no `native_decide`).**
- §1 **120 root lines from the 240 roots:** `posRoot120 : Fin 120 → (Fin 8 → ℤ)` indexes the `120` positive roots `P8`; `e8Roots_bijection_lines` proves every root of `E8` equals `± posRoot120 L` for a unique `L : Fin 120`; `pair_posRoot120_self` proves self-pairing `2`; `orthMask_testBit_iff` certifies the `120 × 120`.
- §2 **The `2025` orthogonal `8`-bases:** `IsE8OrthoBasis` defines mutually `pair`-orthogonal `8`-tuples of root lines; `orthoBasis_basis_rat` and `orthoBasis_basis_real` prove every `IsE8OrthoBasis` yields a genuine `Module.Basis` of `ℚ^8` and `ℝ^8`.
- §3 **The `9`-basis / `36`-line odd parity proof and Kochen-Specker no-go:** the `9` bases `ks9` (indices `[753, 755, 1074, 1534, 1742, 1764, 1824, 1866, 1892]` in `bases2025`) cover exactly `36` distinct lines (`ks9Lines36`), each **twice**, and the remaining `84` lines zero times (`ks9_cover_twice_36`).
**Does not show:**
- Exhaustiveness of the `2025` bases over all `120`-choose-`8` subsets of the `120` root lines (certified by exhaustive clique search in `sims/run1665/run.py`, `82,540` search-tree nodes; not re-run inside `decide` so kernel verification stays fast).
- Minimality of `9` bases among parity proofs (the ILP in `sims/run1665/run.py` stopped at dual bound `7`; `9` is the literature minimum, with a different `9`-basis `34`-ray witness also existing).
- Any physical identification of lines or colourings with measurement outcomes or Gleason's form.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.KochenSpeckerRoots

open Matrix BigOperators
open Physics.E8.Storeys Physics.E8.FirstFiveStoreys Physics.Tick.ThreeSixtyFours

/-! ## §0 Fast Kernel Helpers (`BTree`, `pairL`, `listLexLt`, Base-`2048` Tally) -/

private inductive BTree (α : Type*) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : ℕ → BTree α → BTree α → BTree α

private def btreeGet {α : Type*} (d : α) : BTree α → ℕ → α
  | .nil, _ => d
  | .leaf v, _ => v
  | .node m l r, i => if i < m then btreeGet d l i else btreeGet d r i

private def btreeOfListAux {α : Type*} : ℕ → ℕ → List α → BTree α
  | _, 0, _ => .nil
  | _, 1, xs => match xs with | [] => .nil | x :: _ => .leaf x
  | offset, n + 2, xs =>
      let mid := (n + 2) / 2
      .node (offset + mid)
        (btreeOfListAux offset mid (xs.take mid))
        (btreeOfListAux (offset + mid) (n + 2 - mid) (xs.drop mid))

private def btreeOfList {α : Type*} (xs : List α) : BTree α :=
  btreeOfListAux 0 xs.length xs

private def pairL : List ℤ → List ℤ → ℤ
  | [v0, v1, v2, v3, v4, v5, v6, v7], [w0, w1, w2, w3, w4, w5, w6, w7] =>
      2 * (v0 * w0 + v1 * w1 + v2 * w2 + v3 * w3 + v4 * w4 + v5 * w5 + v6 * w6 + v7 * w7) -
      (v0 * w2 + v2 * w0 + v2 * w3 + v3 * w2 + v3 * w1 + v1 * w3 + v3 * w4 +
        v4 * w3 + v4 * w5 + v5 * w4 + v5 * w6 + v6 * w5 + v6 * w7 + v7 * w6)
  | _, _ => 0

private lemma list_len8_exists {α : Type*} : ∀ {l : List α}, l.length = 8 →
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7]
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ => ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

private lemma pairL_eq_pairD {v w : List ℤ} (hv : v.length = 8) (hw : w.length = 8) :
    pairL v w = pairD (toFun (k := 8) v) (toFun (k := 8) w) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list_len8_exists hv
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list_len8_exists hw
  simp [pairL, pairD, toFun]

private def listLexLt : List ℕ → List ℕ → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => decide (x < y) || (decide (x = y) && listLexLt xs ys)
  | _, _ => false

private lemma listLexLt_irrefl : ∀ x : List ℕ, listLexLt x x = false
  | [] => rfl
  | x :: xs => by
      simp [listLexLt, listLexLt_irrefl xs]

private lemma listLexLt_trans : ∀ x y z : List ℕ,
    listLexLt x y = true → listLexLt y z = true → listLexLt x z = true
  | [], [], _, hxy, _ => by simp [listLexLt] at hxy
  | [], _ :: _, [], _, hyz => by simp [listLexLt] at hyz
  | [], _ :: _, _ :: _, _, _ => by simp [listLexLt]
  | _ :: _, [], _, hxy, _ => by simp [listLexLt] at hxy
  | _ :: _, _ :: _, [], _, hyz => by simp [listLexLt] at hyz
  | x0 :: xs, y0 :: ys, z0 :: zs, hxy, hyz => by
      simp only [listLexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy hyz ⊢
      rcases hxy with hxy | ⟨rfl, hxy'⟩
      · rcases hyz with hyz | ⟨rfl, _⟩
        · exact Or.inl (lt_trans hxy hyz)
        · exact Or.inl hxy
      · rcases hyz with hyz | ⟨rfl, hyz'⟩
        · exact Or.inl hyz
        · exact Or.inr ⟨rfl, listLexLt_trans xs ys zs hxy' hyz'⟩

private def isLexChain : List (List ℕ) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => listLexLt x y && isLexChain (y :: rest)

private lemma isLexChain_lt_mem : ∀ (xs : List (List ℕ)) (x y : List ℕ),
    isLexChain (x :: xs) = true → y ∈ xs → listLexLt x y = true
  | [], _, _, _, hy => by cases hy
  | z :: zs, x, y, h, hy => by
      simp only [isLexChain, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h.1
      · exact listLexLt_trans x z y h.1 (isLexChain_lt_mem zs z y h.2 hy')

private lemma isLexChain_nodup : ∀ xs : List (List ℕ), isLexChain xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: rest, h => by
      have hsub : isLexChain (y :: rest) = true := by
        simp only [isLexChain, Bool.and_eq_true] at h
        exact h.2
      refine List.nodup_cons.mpr ⟨fun hx => ?_, isLexChain_nodup (y :: rest) hsub⟩
      have hlt : listLexLt x x = true := isLexChain_lt_mem (y :: rest) x x h hx
      rw [listLexLt_irrefl] at hlt
      exact Bool.false_ne_true hlt

private lemma list_eq_map_finRange {α : Type*} (d : α) :
    ∀ (n : ℕ) (xs : List α), xs.length = n → xs = (List.finRange n).map fun i => xs.getD i.1 d := by
  intro n xs hlen
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h1]

private lemma list_toFinset_card_filter {α : Type*} [Fintype α] [DecidableEq α] (p : α → Bool)
    (l : List α) (hnd : l.Nodup) (huniv : ∀ x : α, x ∈ l) :
    ((l.filter p).length) = (Finset.univ.filter fun x : α => p x = true).card := by
  have hndf : (l.filter p).Nodup := hnd.filter p
  rw [← List.toFinset_card_of_nodup hndf]
  congr 1
  ext x
  simp [huniv x]

private lemma list_flatMap_map {α β γ : Type*} (f : α → β) (g : β → List γ) :
    ∀ xs : List α, (xs.map f).flatMap g = xs.flatMap (fun x => g (f x))
  | [] => rfl
  | x :: xs => by simp [list_flatMap_map f g xs]

private def tallyBase2048 (acc : ℕ) (b : List ℕ) : ℕ :=
  b.foldl (fun s a => s + (1 <<< (11 * a))) acc

private def tallyAll2048 (bases : List (List ℕ)) : ℕ :=
  bases.foldl tallyBase2048 0

private def target135_2048 : ℕ :=
  (List.range 120).foldl (fun s a => s + 135 * (1 <<< (11 * a))) 0

private lemma foldl_add_shift (l : List ℕ) (acc : ℕ) :
    l.foldl (fun s a => s + (1 <<< (11 * a))) acc = acc + (l.map fun a => 2048 ^ a).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      rw [Nat.shiftLeft_eq, one_mul, pow_mul]
      have h2048 : (2 : ℕ) ^ 11 = 2048 := rfl
      rw [h2048]
      omega

private lemma tallyAll2048_eq (bases : List (List ℕ)) (acc : ℕ) :
    bases.foldl tallyBase2048 acc = acc + (bases.map fun b => (b.map fun a => 2048 ^ a).sum).sum := by
  induction bases generalizing acc with
  | nil => simp
  | cons b bs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, tallyBase2048, foldl_add_shift]
      omega

private lemma foldl_target135_aux (l : List ℕ) (acc : ℕ) :
    l.foldl (fun s a => s + 135 * (1 <<< (11 * a))) acc =
      acc + (l.map fun a => 135 * 2048 ^ a).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      rw [Nat.shiftLeft_eq, one_mul, pow_mul]
      have h2048 : (2 : ℕ) ^ 11 = 2048 := rfl
      rw [h2048]
      omega

private lemma target135_2048_eq_sum :
    target135_2048 = ∑ i ∈ Finset.range 120, 135 * 2048 ^ i := by
  unfold target135_2048
  rw [foldl_target135_aux, zero_add]
  have hrange : ∀ n : ℕ, ((List.range n).map fun a => 135 * 2048 ^ a).sum =
      ∑ i ∈ Finset.range n, 135 * 2048 ^ i := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
  exact hrange 120

private lemma nodup_list_sum_eq_range_sum (f : ℕ → ℕ) :
    ∀ b : List ℕ, b.Nodup → (∀ x ∈ b, x < 120) →
      (b.map f).sum = ∑ i ∈ Finset.range 120, if b.contains i then f i else 0
  | [], _, _ => by simp
  | x :: xs, hnd, hlt => by
      obtain ⟨hx_notin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_lt : x < 120 := hlt x (List.mem_cons_self ..)
      have hxs_lt : ∀ y ∈ xs, y < 120 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
      have ih := nodup_list_sum_eq_range_sum f xs hxs_nd hxs_lt
      simp only [List.map_cons, List.sum_cons, ih]
      have hsplit : ∀ i : ℕ,
          (if (x :: xs).contains i then f i else 0) =
            (if i = x then f x else 0) + (if xs.contains i then f i else 0) := by
        intro i
        by_cases hix : i = x
        · subst hix
          have hc1 : (i :: xs).contains i = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
          have hc2 : xs.contains i = false := by
            cases hxs : xs.contains i
            · rfl
            · exact absurd (List.contains_iff_mem.mp hxs) hx_notin
          rw [hc1, hc2]
          simp
        · by_cases hmem : i ∈ xs
          · have hc1 : (x :: xs).contains i = true :=
              List.contains_iff_mem.mpr (List.mem_cons_of_mem _ hmem)
            have hc2 : xs.contains i = true := List.contains_iff_mem.mpr hmem
            rw [hc1, hc2]
            simp [hix]
          · have hc1 : (x :: xs).contains i = false := by
              cases hxs : (x :: xs).contains i
              · rfl
              · rcases List.mem_cons.mp (List.contains_iff_mem.mp hxs) with rfl | h'
                · exact absurd rfl hix
                · exact absurd h' hmem
            have hc2 : xs.contains i = false := by
              cases hxs : xs.contains i
              · rfl
              · exact absurd (List.contains_iff_mem.mp hxs) hmem
            rw [hc1, hc2]
            simp [hix]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsingle : (∑ i ∈ Finset.range 120, if i = x then f x else 0) = f x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hbx; simp [hbx]
        · intro hxmem; exact absurd (Finset.mem_range.mpr hx_lt) hxmem
      rw [hsingle]

private lemma list_sum_range_swap (bases : List (List ℕ)) :
    (bases.map fun b => ∑ i ∈ Finset.range 120, if b.contains i then (2048 : ℕ) ^ i else 0).sum =
      ∑ i ∈ Finset.range 120, (bases.countP fun b => b.contains i) * 2048 ^ i := by
  induction bases with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases b.contains i <;> simp [add_mul, add_comm]

private lemma base_repr_inj (B : ℕ) (hB : B ≠ 0) :
    ∀ (n : ℕ) (a c : ℕ → ℕ),
      (∀ i < n, a i < B) → (∀ i < n, c i < B) →
      (∑ i ∈ Finset.range n, a i * B ^ i) = (∑ i ∈ Finset.range n, c i * B ^ i) →
      ∀ i < n, a i = c i
  | 0, _, _, _, _, _, i, hi => by omega
  | n + 1, a, c, ha, hc, hsum, i, hi => by
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
      simp only [pow_zero, mul_one] at hsum
      have hfactor : ∀ (g : ℕ → ℕ),
          ∑ j ∈ Finset.range n, g (j + 1) * B ^ (j + 1) =
            B * ∑ j ∈ Finset.range n, g (j + 1) * B ^ j := fun g => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
        ring
      rw [hfactor a, hfactor c] at hsum
      set Sa := ∑ j ∈ Finset.range n, a (j + 1) * B ^ j
      set Sc := ∑ j ∈ Finset.range n, c (j + 1) * B ^ j
      have ha0 : a 0 < B := ha 0 (Nat.zero_lt_succ n)
      have hc0 : c 0 < B := hc 0 (Nat.zero_lt_succ n)
      have h0 : a 0 = c 0 := by
        have hmod : (B * Sa + a 0) % B = (B * Sc + c 0) % B := congrArg (· % B) hsum
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha0] at hmod
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc0] at hmod
        exact hmod
      have hS : Sa = Sc := by
        have hmul : B * Sa = B * Sc := by omega
        exact mul_left_cancel₀ hB hmul
      have hrest := base_repr_inj B hB n (fun j => a (j + 1)) (fun j => c (j + 1))
        (fun j hj => ha (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hc (j + 1) (Nat.succ_lt_succ hj)) hS
      rcases i with _ | j
      · exact h0
      · exact hrest j (Nat.lt_of_succ_lt_succ hi)

/-! ## §1 The `240` Roots and `120` Root Lines of `E_8` -/

/-- The `120` positive `E_8` root lines indexed by `Fin 120` in exact `E8Storeys.P8` order. -/
def posRoot120 (L : Fin 120) : Fin 8 → ℤ :=
  toFun (k := 8) (P8.getD L.1 [])

private theorem P8_length_eq : P8.length = 120 := by decide +kernel
private theorem P8_row_len : (P8.all fun l => l.length == 8) = true := by decide +kernel
private theorem pairL_P8_self_two : (P8.all fun l => pairL l l == 2) = true := by decide +kernel

private def p8Tree : BTree (List ℤ) := btreeOfList P8

private theorem p8Tree_eq : ∀ L : Fin 120, btreeGet [] p8Tree L.1 = P8.getD L.1 [] := by
  decide +kernel

private theorem P8_getD_mem (L : Fin 120) : P8.getD L.1 [] ∈ P8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [P8_length_eq]; exact L.isLt)]
  exact List.getElem_mem _

private theorem P8_getD_len (L : Fin 120) : (P8.getD L.1 []).length = 8 :=
  beq_iff_eq.mp (List.all_eq_true.mp P8_row_len _ (P8_getD_mem L))

/-- Every `posRoot120 L` is a root of `E_8`. -/
theorem posRoot120_isRoot (L : Fin 120) : IsRoot E8 (posRoot120 L) :=
  (cert8.sound _ (P8_getD_mem L)).1

/-- Every `posRoot120 L` has self-pairing `2` under `Space.pair`. -/
theorem pair_posRoot120_self (L : Fin 120) : pair (posRoot120 L) (posRoot120 L) = 2 := by
  have h := beq_iff_eq.mp (List.all_eq_true.mp pairL_P8_self_two _ (P8_getD_mem L))
  rw [pair_eq_D, posRoot120, ← pairL_eq_pairD (P8_getD_len L) (P8_getD_len L)]
  exact h

/-- **240 roots give 120 lines:** every root of `E_8` equals `± posRoot120 L` for a unique `L : Fin 120`. -/
theorem e8Roots_bijection_lines (v : Fin 8 → ℤ) (hv : IsRoot E8 v) :
    ∃! L : Fin 120, v = posRoot120 L ∨ v = -posRoot120 L := by
  have hmem : v ∈ rootList (k := 8) P8 := cert8.mem_rootList.1 hv
  simp only [rootList, List.mem_append, List.mem_map] at hmem
  have hex : ∃ L : Fin 120, v = posRoot120 L ∨ v = -posRoot120 L := by
    rcases hmem with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · obtain ⟨s, hs, hget⟩ := List.getElem_of_mem hl
      refine ⟨⟨s, by rw [← P8_length_eq]; exact hs⟩, Or.inl ?_⟩
      simp only [posRoot120, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
        Option.getD_some, hget]
    · obtain ⟨s, hs, hget⟩ := List.getElem_of_mem hl
      refine ⟨⟨s, by rw [← P8_length_eq]; exact hs⟩, Or.inr ?_⟩
      simp only [posRoot120, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
        Option.getD_some, hget]
  obtain ⟨L, hL⟩ := hex
  refine ⟨L, hL, fun L' hL' => ?_⟩
  have hpos_ne_neg : ∀ A B : Fin 120, posRoot120 A ≠ -posRoot120 B := by
    intro A B heq
    have hmA := P8_getD_mem A
    have hmB := P8_getD_mem B
    obtain ⟨j, hj⟩ := posB_pos (cert8.pos' _ hmA) (cert8.sound _ hmA).2
    have hnb := posB_nonneg (cert8.pos' _ hmB) j
    have hj' := congrFun heq j
    simp only [posRoot120, Pi.neg_apply] at hj hj' hnb
    linarith
  have hinj : posRoot120 L' = posRoot120 L → L' = L := by
    intro heq
    have hpeq : P8.getD L'.1 [] = P8.getD L.1 [] :=
      toFun_inj (P8_getD_len L') (P8_getD_len L) heq
    have h1 : P8[L'.1]'(by rw [P8_length_eq]; exact L'.isLt) =
        P8[L.1]'(by rw [P8_length_eq]; exact L.isLt) := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, P8_length_eq,
        L.isLt, L'.isLt] using hpeq
    exact Fin.ext ((List.Nodup.getElem_inj_iff cert8.nodup').mp h1)
  rcases hL with rfl | rfl <;> rcases hL' with h1 | h1
  · exact hinj h1.symm
  · exact absurd h1 (hpos_ne_neg L L')
  · exact absurd h1.symm (hpos_ne_neg L' L)
  · exact hinj (neg_injective h1.symm)

/-- Precomputed `120`-bit orthogonality bitmasks for the `120` lines (`orthMasks[i].testBit j ↔ pair = 0`). DATA. -/
private def orthMasks : List ℕ := [

  332300914181426926065724961251556604, 830718819259245387667310746068121848, 1079770584174887336206583802482487537, 1203688741519005446144469256508686819,
  1263268060818200161569039593575842695, 1290169875874641440843033872162719567, 1288663080018955173891655804225963951, 1313662791363262435700231855930060639,
  498416552903500068316258544308288248, 913654944332773204736863232859469296, 1120752468658976157992170080957156065, 1222268447715324293841714288969987459,
  1271105768692552039332044219068115719, 1270083034976667075093529409804737415, 1300774763497601216430726335155246927, 581352677848651430958448497967461618,
  954636812063567876470596847128201700, 1139330095113547255089301796244271753, 1230002208240455038630449314401043731, 1229083401353182113772584768393119123,
  1262343852275414469970924813415138071, 1278303211502098333705029738196020007, 622334543478028637746126201469946598, 973214178515587310365318769208505740,
  1147030579810345435198298511616625177, 1146144919225421043773862339616541337, 1221240271302708375675710572138167555, 1236347789846647943951373779237279027,
  1255911515831306841809885621131973431, 640911877431937797775415904857568910, 980910503732756577919236982252424476, 980028984790393132596549743683997084,
  1138268513346614740997249845838213641, 1202175825274649723063839582652072299, 1153168266718099722374360480545610297, 1213956073655247358462610427243474211,
  648607682714218606432338272979209758, 647726681470674756160368694588018334, 972148419431957917264859549838144780, 1119201987576808337785267149991612001,
  986981638983962864653764161473781052, 1130776421000715105639293635255837225, 1191484182813775224636045559378366795, 639845596177351081931707612239066638,
  953081633659599850850517376302025060, 1078080677985315197548417786234089589, 654670499008359742929347021529095742, 964589775429510281465780109370238252,
  1108302450417495221213440187016207937, 1178590732771992145034346123361790427, 620778777906882741655232577954253414, 911960307314812560568414067372472176,
  632278633217838295907965159110944302, 942115544843738733863278425338009924, 1066329279622648691977624635320918101, 1095375724547379577037568751297799889,
  579657449460677986633165817756497010, 828986321830469704632683487240697978, 609804370133956475264612199086840390, 900142357295598056224772097984325456,
  929184659493994180456829434074603988, 1053298606403311921583727465526401221, 496683463847958689463367812874320760, 567831180484398357783114283917763666,
  816960477112816635329438770289764442, 596872964849323569345197559295255254, 887107524596632586043857218206965696, 1030340234834321919147620310181242029,
  330563092057415934866184743897939069, 484649300173242172066883424425175896, 554795827850547723178402771931602114, 803892368585525409046731036139360458,
  864148893025104430339531252663280552, 1006001426337685444459337441968807101, 318462376726205442929868198766079069, 471580671711167024585845356029744072,
  531837163781118479686440452437500074, 780931657272681820636403210472778914, 839810066692264624986141723340397496, 305389588786146537317221337547412685,
  448619927903280339340709144663715744, 738836793763333170114859886887588534, 507498335225597719465707778261440698, 756592701441526329259836996307375282,
  282428585028409798818500573534840997, 406525062398144117361938134439940532, 424280970035982091536633641231341488, 714497817839981672470608549701380774,
  240333703527975915686249391645710001, 258089610894438224240498792831996085, 382186087379513035230214804106373540, 691536774644135290307032226909722318,
  157116333787061642350633343173024187, 215994735856619541313151453577408161, 359225060429445426063054585201989068, 678463355355318711165187579378888286,
  132777430636822394714583559392879019, 193033838855112643838368034665763529, 346151901107965137813787077845380444, 666352538433407435061537331614793342,
  109817573502466745797979569099709891, 179962759271801441350607513420687961, 334045243664584708105581777821547900, 67731562654814925825268449250943959,
  96763131833206965163164670435485011, 167889377656640984266232045242268281, 54729094660162084432568045018995527, 84793697567264034366694844250928499,
  32011438018454199942289825661036335, 43185590995895819820745840978201447, 8646016242653972048590037989171007, 22171656760894675062595385073465103,
  11694348761896391066738383914241951, 5621124611921408422209714490953503, 2932261900725365869130724928239503, 740403777912971262133369087904743,
  183894244335737507852529542854131, 43269433894110279274870121298681, 5408682257899052752927268470268, 676082563332442856586121019134
]

private def orthTree : BTree ℕ := btreeOfList orthMasks

private theorem orthMasks_length : orthMasks.length = 120 := by decide +kernel

private theorem orthTree_eq : ∀ L : Fin 120, btreeGet 0 orthTree L.1 = orthMasks.getD L.1 0 := by
  decide +kernel

private def orthMasksOk : Bool :=
  (List.finRange 120).all fun i =>
    let vi := btreeGet [] p8Tree i.1
    let mi := btreeGet 0 orthTree i.1
    (List.finRange 120).all fun j =>
      if i.1 < j.1 then
        mi.testBit j.1 == (pairL vi (btreeGet [] p8Tree j.1) == 0)
      else if i.1 == j.1 then
        !mi.testBit i.1
      else
        mi.testBit j.1 == (btreeGet 0 orthTree j.1).testBit i.1

private theorem orthMasksOk_eq : orthMasksOk = true := by decide +kernel

/-- The orthogonality bitmask `orthMasks` matches `Space.pair` on all `120 × 120` pairs of lines. -/
theorem orthMask_testBit_iff (i j : Fin 120) :
    (orthMasks.getD i.1 0).testBit j.1 = true ↔ pair (posRoot120 i) (posRoot120 j) = 0 := by
  have hok := orthMasksOk_eq
  unfold orthMasksOk at hok
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hok
  have hij := hok i j
  rw [p8Tree_eq i, orthTree_eq i] at hij
  by_cases hlt : i.1 < j.1
  · simp only [hlt, ↓reduceIte, p8Tree_eq j, beq_iff_eq] at hij
    rw [hij, pair_eq_D, posRoot120, posRoot120, ← pairL_eq_pairD (P8_getD_len i) (P8_getD_len j)]
    exact beq_iff_eq
  · by_cases heq : i.1 = j.1
    · have hij' : i = j := Fin.ext heq
      subst hij'
      simp only [hlt, ↓reduceIte, beq_self_eq_true, Bool.not_eq_true'] at hij
      rw [hij, pair_posRoot120_self]
      decide
    · have hgt : j.1 < i.1 := by omega
      have hnot_eq : (i.1 == j.1) = false := beq_false_of_ne heq
      simp only [hlt, ↓reduceIte, hnot_eq, Bool.false_eq_true, orthTree_eq j, beq_iff_eq] at hij
      have hji := hok j i
      rw [p8Tree_eq j, orthTree_eq j] at hji
      simp only [hgt, ↓reduceIte, p8Tree_eq i, beq_iff_eq] at hji
      rw [hij, hji, pair_comm, pair_eq_D, posRoot120, posRoot120,
        ← pairL_eq_pairD (P8_getD_len j) (P8_getD_len i)]
      exact beq_iff_eq

private def orthDeg63Ok : Bool :=
  (List.finRange 120).all fun i =>
    ((List.finRange 120).filter fun j => (btreeGet 0 orthTree i.1).testBit j.1).length == 63

private theorem orthDeg63Ok_eq : orthDeg63Ok = true := by decide +kernel

/-- Each of the `120` root lines is orthogonal to exactly `63` others. -/
theorem line_orth_degree_63 (i : Fin 120) :
    (Finset.univ.filter fun j : Fin 120 => pair (posRoot120 i) (posRoot120 j) = 0).card = 63 := by
  have hok := orthDeg63Ok_eq
  unfold orthDeg63Ok at hok
  have hi := beq_iff_eq.mp (List.all_eq_true.mp hok i (List.mem_finRange i))
  rw [orthTree_eq i] at hi
  rw [list_toFinset_card_filter _ (List.finRange 120) (List.nodup_finRange 120)
    (fun j => List.mem_finRange j)] at hi
  rw [← hi]
  congr 1
  exact Finset.filter_congr fun j _ => (orthMask_testBit_iff i j).symm

/-! ## §2 The `2025` Orthogonal `8`-Bases -/

/-- An orthogonal `8`-tuple of `E_8` root lines (`IsE8OrthoBasis`). -/
def IsE8OrthoBasis (F : Fin 8 → Fin 120) : Prop :=
  ∀ a b : Fin 8, a ≠ b → pair (posRoot120 (F a)) (posRoot120 (F b)) = 0

/-- Bilinear pairing on `ℚ^8` induced by `E8`. -/
def pairQ (x y : Fin 8 → ℚ) : ℚ :=
  x ⬝ᵥ (E8.map (Int.castRingHom ℚ) *ᵥ y)

/-- Bilinear pairing on `ℝ^8` induced by `E8`. -/
def pairR (x y : Fin 8 → ℝ) : ℝ :=
  x ⬝ᵥ (E8.map (Int.castRingHom ℝ) *ᵥ y)

/-- `posRoot120 L` embedded in `ℚ^8`. -/
def posRoot120Q (L : Fin 120) : Fin 8 → ℚ := fun j => (posRoot120 L j : ℚ)

/-- `posRoot120 L` embedded in `ℝ^8`. -/
def posRoot120R (L : Fin 120) : Fin 8 → ℝ := fun j => (posRoot120 L j : ℝ)

private lemma pairQ_eq_cast (x y : Fin 8 → ℤ) :
    pairQ (fun j => (x j : ℚ)) (fun j => (y j : ℚ)) = (pair x y : ℚ) := by
  simp [pairQ, pair, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

private lemma pairR_eq_cast (x y : Fin 8 → ℤ) :
    pairR (fun j => (x j : ℝ)) (fun j => (y j : ℝ)) = (pair x y : ℝ) := by
  simp [pairR, pair, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

private lemma pairQ_sum_right (x : Fin 8 → ℚ) (f : Fin 8 → (Fin 8 → ℚ)) (c : Fin 8 → ℚ) :
    pairQ x (∑ k : Fin 8, c k • f k) = ∑ k : Fin 8, c k * pairQ x (f k) := by
  simp only [pairQ, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
    smul_eq_mul]

private lemma pairR_sum_right (x : Fin 8 → ℝ) (f : Fin 8 → (Fin 8 → ℝ)) (c : Fin 8 → ℝ) :
    pairR x (∑ k : Fin 8, c k • f k) = ∑ k : Fin 8, c k * pairR x (f k) := by
  simp only [pairR, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
    smul_eq_mul]

private lemma pairQ_zero_right (x : Fin 8 → ℚ) : pairQ x 0 = 0 := by
  simp [pairQ]

private lemma pairR_zero_right (x : Fin 8 → ℝ) : pairR x 0 = 0 := by
  simp [pairR]

/-- Any `IsE8OrthoBasis F` is linearly independent over `ℚ`. -/
theorem orthoBasis_linearIndependent_rat {F : Fin 8 → Fin 120} (hF : IsE8OrthoBasis F) :
    LinearIndependent ℚ (fun k => posRoot120Q (F k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hdot := congrArg (pairQ (posRoot120Q (F i))) hc
  rw [pairQ_sum_right, pairQ_zero_right] at hdot
  have hdiag : ∀ k : Fin 8, pairQ (posRoot120Q (F i)) (posRoot120Q (F k)) = if i = k then 2 else 0 := by
    intro k
    have hcast : pairQ (posRoot120Q (F i)) (posRoot120Q (F k)) =
        (pair (posRoot120 (F i)) (posRoot120 (F k)) : ℚ) :=
      pairQ_eq_cast (posRoot120 (F i)) (posRoot120 (F k))
    rw [hcast]
    by_cases hik : i = k
    · subst hik; simp [pair_posRoot120_self]
    · simp [hik, hF i k hik]
  simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
  linarith

/-- Any `IsE8OrthoBasis F` forms a `Module.Basis (Fin 8) ℚ (Fin 8 → ℚ)`. -/
noncomputable def orthoBasis_basis_rat {F : Fin 8 → Fin 120} (hF : IsE8OrthoBasis F) :
    Module.Basis (Fin 8) ℚ (Fin 8 → ℚ) :=
  basisOfLinearIndependentOfCardEqFinrank (orthoBasis_linearIndependent_rat hF) (by simp)

/-- Any `IsE8OrthoBasis F` is linearly independent over `ℝ`. -/
theorem orthoBasis_linearIndependent_real {F : Fin 8 → Fin 120} (hF : IsE8OrthoBasis F) :
    LinearIndependent ℝ (fun k => posRoot120R (F k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hdot := congrArg (pairR (posRoot120R (F i))) hc
  rw [pairR_sum_right, pairR_zero_right] at hdot
  have hdiag : ∀ k : Fin 8, pairR (posRoot120R (F i)) (posRoot120R (F k)) = if i = k then 2 else 0 := by
    intro k
    have hcast : pairR (posRoot120R (F i)) (posRoot120R (F k)) =
        (pair (posRoot120 (F i)) (posRoot120 (F k)) : ℝ) :=
      pairR_eq_cast (posRoot120 (F i)) (posRoot120 (F k))
    rw [hcast]
    by_cases hik : i = k
    · subst hik; simp [pair_posRoot120_self]
    · simp [hik, hF i k hik]
  simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
  linarith

/-- Any `IsE8OrthoBasis F` forms a `Module.Basis (Fin 8) ℝ (Fin 8 → ℝ)`. -/
noncomputable def orthoBasis_basis_real {F : Fin 8 → Fin 120} (hF : IsE8OrthoBasis F) :
    Module.Basis (Fin 8) ℝ (Fin 8 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (orthoBasis_linearIndependent_real hF) (by simp)

private def f8 (a b c d e f g h : ℕ) : List ℕ := [a, b, c, d, e, f, g, h]

private def b2025_00 : List (List ℕ) := [
  f8 0 2 4 7 73 89 103 112, f8 0 2 4 20 45 68 112 113, f8 0 2 4 28 54 74 110 112, f8 0 2 5 6 45 68 109 115,
  f8 0 2 5 21 73 89 108 109, f8 0 2 5 28 67 84 109 110, f8 0 2 6 7 61 79 103 115, f8 0 2 6 14 54 74 106 115,
  f8 0 2 7 13 67 84 103 114, f8 0 2 12 13 45 68 111 114, f8 0 2 12 14 73 89 106 111, f8 0 2 12 28 61 79 110 111,
  f8 0 2 13 21 54 74 108 114, f8 0 2 14 20 67 84 106 113, f8 0 2 20 21 61 79 108 113, f8 0 3 5 6 33 68 105 117,
  f8 0 3 5 34 73 96 105 108, f8 0 3 5 41 67 92 105 110, f8 0 3 6 7 49 79 97 117, f8 0 3 6 14 42 74 101 117,
  f8 0 3 7 17 73 96 97 112, f8 0 3 7 25 67 92 97 114, f8 0 3 14 24 73 96 101 111, f8 0 3 14 32 67 92 101 113,
  f8 0 3 17 32 33 68 112 113, f8 0 3 17 41 42 74 110 112, f8 0 3 24 25 33 68 111 114, f8 0 3 24 41 49 79 110 111,
  f8 0 3 25 34 42 74 108 114, f8 0 3 32 34 49 79 108 113, f8 0 4 7 19 49 88 89 117, f8 0 4 7 25 55 89 92 116,
  f8 0 4 18 19 20 68 105 117, f8 0 4 18 34 73 103 104 105, f8 0 4 18 54 55 92 105 110, f8 0 4 19 27 28 74 101 117,
  f8 0 4 20 24 25 68 107 116, f8 0 4 24 27 73 101 103 107, f8 0 4 24 49 54 88 107 110, f8 0 4 25 28 34 74 104 116,
  f8 0 4 27 45 55 92 101 113, f8 0 4 34 45 49 88 104 113, f8 0 5 6 10 39 68 107 116, f8 0 5 10 27 73 93 107 108,
  f8 0 5 10 35 67 88 107 110, f8 0 5 21 33 35 88 89 117, f8 0 5 21 39 41 89 92 116, f8 0 5 27 28 33 84 93 117,
  f8 0 5 27 41 45 92 93 115, f8 0 5 28 34 39 84 96 116, f8 0 5 34 35 45 88 96 115, f8 0 6 7 10 55 79 100 116,
  f8 0 6 10 14 48 74 104 116, f8 0 6 33 48 61 103 104 105, f8 0 6 33 54 55 100 105 106, f8 0 6 39 42 61 101 103 107,
  f8 0 6 39 49 54 97 106 107, f8 0 6 42 45 55 100 101 109, f8 0 6 45 48 49 97 104 109, f8 0 7 10 11 73 93 100 112,
  f8 0 7 10 19 67 88 100 114, f8 0 7 11 13 49 84 93 117, f8 0 7 11 25 61 92 93 115, f8 0 7 13 17 55 84 96 116,
  f8 0 7 17 19 61 88 96 115, f8 0 10 11 26 39 68 112 113, f8 0 10 11 35 48 74 110 112, f8 0 10 14 18 73 93 104 111,
  f8 0 10 14 26 67 88 104 113, f8 0 10 18 19 39 68 111 114, f8 0 10 18 35 55 79 110 111, f8 0 10 19 27 48 74 108 114,
  f8 0 10 26 27 55 79 108 113, f8 0 11 12 13 26 68 105 117, f8 0 11 12 34 73 100 105 106, f8 0 11 12 48 61 92 105 110,
  f8 0 11 13 21 35 74 101 117, f8 0 11 21 24 73 100 101 109, f8 0 11 21 39 61 92 101 113, f8 0 11 24 25 26 68 109 115,
  f8 0 11 24 48 49 84 109 110, f8 0 11 25 34 35 74 106 115, f8 0 11 34 39 49 84 106 113, f8 0 12 13 17 32 68 107 116,
  f8 0 12 14 26 42 88 89 117, f8 0 12 14 32 48 89 92 116, f8 0 12 17 27 73 97 106 107, f8 0 12 17 42 61 88 107 110,
  f8 0 12 26 27 28 79 97 117, f8 0 12 27 45 48 92 97 114, f8 0 12 28 32 34 79 100 116, f8 0 12 34 42 45 88 100 114,
  f8 0 13 17 21 41 74 104 116, f8 0 13 26 41 67 103 104 105, f8 0 13 26 54 55 96 105 108, f8 0 13 32 35 67 101 103 107,
  f8 0 13 32 49 54 93 107 108, f8 0 13 35 45 55 96 101 111, f8 0 13 41 45 49 93 104 111, f8 0 14 18 20 42 84 93 117
]
private def b2025_01 : List (List ℕ) := [
  f8 0 14 18 32 54 92 93 115, f8 0 14 20 24 48 84 96 116, f8 0 14 24 26 54 88 96 115, f8 0 17 18 19 32 68 109 115,
  f8 0 17 18 21 73 97 104 109, f8 0 17 18 42 55 84 109 110, f8 0 17 19 27 41 74 106 115, f8 0 17 21 33 61 88 104 113,
  f8 0 17 27 33 55 84 106 113, f8 0 18 20 21 35 79 97 117, f8 0 18 21 39 54 92 97 114, f8 0 18 32 34 35 79 103 115,
  f8 0 18 34 39 42 84 103 114, f8 0 19 20 41 67 100 105 106, f8 0 19 20 48 61 96 105 108, f8 0 19 28 32 67 100 101 109,
  f8 0 19 28 39 61 96 101 111, f8 0 19 32 48 49 89 108 109, f8 0 19 39 41 49 89 106 111, f8 0 20 21 24 41 79 100 116,
  f8 0 20 25 35 67 97 106 107, f8 0 20 25 42 61 93 107 108, f8 0 20 35 45 48 96 97 112, f8 0 20 41 42 45 93 100 112,
  f8 0 21 24 33 54 88 100 114, f8 0 24 26 27 41 79 103 115, f8 0 24 27 33 48 84 103 114, f8 0 25 26 28 67 97 104 109,
  f8 0 25 26 42 55 89 108 109, f8 0 25 28 33 61 93 104 111, f8 0 25 33 35 55 89 106 111, f8 0 26 28 39 54 96 97 112,
  f8 0 26 39 41 42 89 103 112, f8 0 28 32 33 54 93 100 112, f8 0 32 33 35 48 89 103 112, f8 1 3 5 6 33 57 99 119,
  f8 1 3 5 46 82 96 99 108, f8 1 3 5 52 76 92 99 110, f8 1 3 6 7 49 71 91 119, f8 1 3 6 14 42 64 95 119,
  f8 1 3 7 29 82 91 96 112, f8 1 3 7 37 76 91 92 114, f8 1 3 14 36 82 95 96 111, f8 1 3 14 43 76 92 95 113,
  f8 1 3 29 33 43 57 112 113, f8 1 3 29 42 52 64 110 112, f8 1 3 33 36 37 57 111 114, f8 1 3 36 49 52 71 110 111,
  f8 1 3 37 42 46 64 108 114, f8 1 3 43 46 49 71 108 113, f8 1 4 7 15 82 83 103 112, f8 1 4 7 19 49 81 83 119,
  f8 1 4 7 37 65 83 92 116, f8 1 4 15 20 56 57 112 113, f8 1 4 15 28 63 64 110 112, f8 1 4 18 19 20 57 99 119,
  f8 1 4 18 46 82 99 103 104, f8 1 4 18 63 65 92 99 110, f8 1 4 19 27 28 64 95 119, f8 1 4 20 36 37 57 107 116,
  f8 1 4 27 36 82 95 103 107, f8 1 4 27 56 65 92 95 113, f8 1 4 28 37 46 64 104 116, f8 1 4 36 49 63 81 107 110,
  f8 1 4 46 49 56 81 104 113, f8 1 5 6 15 56 57 109 115, f8 1 5 6 22 50 57 107 116, f8 1 5 15 21 82 83 108 109,
  f8 1 5 15 28 76 77 109 110, f8 1 5 21 33 35 81 83 119, f8 1 5 21 50 52 83 92 116, f8 1 5 22 27 82 87 107 108,
  f8 1 5 22 35 76 81 107 110, f8 1 5 27 28 33 77 87 119, f8 1 5 27 52 56 87 92 115, f8 1 5 28 46 50 77 96 116,
  f8 1 5 35 46 56 81 96 115, f8 1 6 7 15 70 71 103 115, f8 1 6 7 22 65 71 100 116, f8 1 6 14 15 63 64 106 115,
  f8 1 6 14 22 58 64 104 116, f8 1 6 33 58 70 99 103 104, f8 1 6 33 63 65 99 100 106, f8 1 6 42 50 70 95 103 107,
  f8 1 6 42 56 65 95 100 109, f8 1 6 49 50 63 91 106 107, f8 1 6 49 56 58 91 104 109, f8 1 7 11 13 49 77 87 119,
  f8 1 7 11 22 82 87 100 112, f8 1 7 11 37 70 87 92 115, f8 1 7 13 15 76 77 103 114, f8 1 7 13 29 65 77 96 116,
  f8 1 7 19 22 76 81 100 114, f8 1 7 19 29 70 81 96 115, f8 1 11 12 13 26 57 99 119, f8 1 11 12 46 82 99 100 106,
  f8 1 11 12 58 70 92 99 110, f8 1 11 13 21 35 64 95 119, f8 1 11 21 36 82 95 100 109, f8 1 11 21 50 70 92 95 113
]
private def b2025_02 : List (List ℕ) := [
  f8 1 11 22 26 50 57 112 113, f8 1 11 22 35 58 64 110 112, f8 1 11 26 36 37 57 109 115, f8 1 11 35 37 46 64 106 115,
  f8 1 11 36 49 58 77 109 110, f8 1 11 46 49 50 77 106 113, f8 1 12 13 15 56 57 111 114, f8 1 12 13 29 43 57 107 116,
  f8 1 12 14 15 82 83 106 111, f8 1 12 14 26 42 81 83 119, f8 1 12 14 43 58 83 92 116, f8 1 12 15 28 70 71 110 111,
  f8 1 12 26 27 28 71 91 119, f8 1 12 27 29 82 91 106 107, f8 1 12 27 56 58 91 92 114, f8 1 12 28 43 46 71 100 116,
  f8 1 12 29 42 70 81 107 110, f8 1 12 42 46 56 81 100 114, f8 1 13 15 21 63 64 108 114, f8 1 13 21 29 52 64 104 116,
  f8 1 13 26 52 76 99 103 104, f8 1 13 26 63 65 96 99 108, f8 1 13 35 43 76 95 103 107, f8 1 13 35 56 65 95 96 111,
  f8 1 13 43 49 63 87 107 108, f8 1 13 49 52 56 87 104 111, f8 1 14 15 20 76 77 106 113, f8 1 14 18 20 42 77 87 119,
  f8 1 14 18 22 82 87 104 111, f8 1 14 18 43 63 87 92 115, f8 1 14 20 36 58 77 96 116, f8 1 14 22 26 76 81 104 113,
  f8 1 14 26 36 63 81 96 115, f8 1 15 20 21 70 71 108 113, f8 1 18 19 22 50 57 111 114, f8 1 18 19 29 43 57 109 115,
  f8 1 18 20 21 35 71 91 119, f8 1 18 21 29 82 91 104 109, f8 1 18 21 50 63 91 92 114, f8 1 18 22 35 65 71 110 111,
  f8 1 18 29 42 65 77 109 110, f8 1 18 35 43 46 71 103 115, f8 1 18 42 46 50 77 103 114, f8 1 19 20 52 76 99 100 106,
  f8 1 19 20 58 70 96 99 108, f8 1 19 22 27 58 64 108 114, f8 1 19 27 29 52 64 106 115, f8 1 19 28 43 76 95 100 109,
  f8 1 19 28 50 70 95 96 111, f8 1 19 43 49 58 83 108 109, f8 1 19 49 50 52 83 106 111, f8 1 20 21 36 52 71 100 116,
  f8 1 20 35 37 76 91 106 107, f8 1 20 35 56 58 91 96 112, f8 1 20 37 42 70 87 107 108, f8 1 20 42 52 56 87 100 112,
  f8 1 21 29 33 70 81 104 113, f8 1 21 33 36 63 81 100 114, f8 1 22 26 27 65 71 108 113, f8 1 26 27 36 52 71 103 115,
  f8 1 26 28 37 76 91 104 109, f8 1 26 28 50 63 91 96 112, f8 1 26 37 42 65 83 108 109, f8 1 26 42 50 52 83 103 112,
  f8 1 27 29 33 65 77 106 113, f8 1 27 33 36 58 77 103 114, f8 1 28 33 37 70 87 104 111, f8 1 28 33 43 63 87 100 112,
  f8 1 33 35 37 65 83 106 111, f8 1 33 35 43 58 83 103 112, f8 2 4 7 31 60 73 81 119, f8 2 4 7 37 65 73 85 118,
  f8 2 4 20 30 31 45 99 119, f8 2 4 20 36 37 45 102 118, f8 2 4 28 31 40 54 95 119, f8 2 4 28 37 46 54 98 118,
  f8 2 4 30 46 89 98 99 103, f8 2 4 30 65 74 85 99 110, f8 2 4 36 40 89 95 102 103, f8 2 4 36 60 74 81 102 110,
  f8 2 4 40 65 68 85 95 113, f8 2 4 46 60 68 81 98 113, f8 2 5 6 16 44 45 99 119, f8 2 5 6 22 45 50 102 118,
  f8 2 5 16 46 89 90 99 108, f8 2 5 16 52 84 85 99 110, f8 2 5 21 44 47 73 81 119, f8 2 5 21 50 52 73 85 118,
  f8 2 5 22 40 87 89 102 108, f8 2 5 22 47 81 84 102 110, f8 2 5 28 40 44 67 87 119, f8 2 5 28 46 50 67 90 118,
  f8 2 5 40 52 68 85 87 115, f8 2 5 46 47 68 81 90 115, f8 2 6 7 16 60 61 91 119, f8 2 6 7 22 61 65 94 118,
  f8 2 6 14 16 53 54 95 119, f8 2 6 14 22 54 58 98 118, f8 2 6 44 58 79 98 99 103, f8 2 6 44 65 74 94 99 106
]
private def b2025_03 : List (List ℕ) := [
  f8 2 6 50 53 79 95 102 103, f8 2 6 50 60 74 91 102 106, f8 2 6 53 65 68 94 95 109, f8 2 6 58 60 68 91 98 109,
  f8 2 7 13 23 60 67 87 119, f8 2 7 13 29 65 67 90 118, f8 2 7 16 29 89 90 91 112, f8 2 7 16 37 84 85 91 114,
  f8 2 7 22 23 87 89 94 112, f8 2 7 22 31 81 84 94 114, f8 2 7 23 37 79 85 87 115, f8 2 7 29 31 79 81 90 115,
  f8 2 12 13 23 38 45 99 119, f8 2 12 13 29 43 45 102 118, f8 2 12 14 38 53 73 81 119, f8 2 12 14 43 58 73 85 118,
  f8 2 12 23 46 89 94 99 106, f8 2 12 23 58 79 85 99 110, f8 2 12 28 38 40 61 91 119, f8 2 12 28 43 46 61 94 118,
  f8 2 12 29 40 89 91 102 106, f8 2 12 29 53 79 81 102 110, f8 2 12 40 58 68 85 91 114, f8 2 12 46 53 68 81 94 114,
  f8 2 13 21 23 47 54 95 119, f8 2 13 21 29 52 54 98 118, f8 2 13 38 52 84 98 99 103, f8 2 13 38 65 74 90 99 108,
  f8 2 13 43 47 84 95 102 103, f8 2 13 43 60 74 87 102 108, f8 2 13 47 65 68 90 95 111, f8 2 13 52 60 68 87 98 111,
  f8 2 14 16 36 89 90 95 111, f8 2 14 16 43 84 85 95 113, f8 2 14 20 30 53 67 87 119, f8 2 14 20 36 58 67 90 118,
  f8 2 14 22 30 87 89 98 111, f8 2 14 22 38 81 84 98 113, f8 2 14 30 43 74 85 87 115, f8 2 14 36 38 74 81 90 115,
  f8 2 16 29 43 44 45 112 113, f8 2 16 29 52 53 54 110 112, f8 2 16 36 37 44 45 111 114, f8 2 16 36 52 60 61 110 111,
  f8 2 16 37 46 53 54 108 114, f8 2 16 43 46 60 61 108 113, f8 2 20 21 30 47 61 91 119, f8 2 20 21 36 52 61 94 118,
  f8 2 20 31 52 84 94 99 106, f8 2 20 31 58 79 90 99 108, f8 2 20 37 47 84 91 102 106, f8 2 20 37 53 79 87 102 108,
  f8 2 20 47 58 68 90 91 112, f8 2 20 52 53 68 87 94 112, f8 2 21 23 36 89 94 95 109, f8 2 21 23 50 79 85 95 113,
  f8 2 21 29 30 89 91 98 109, f8 2 21 29 44 79 81 98 113, f8 2 21 30 50 74 85 91 114, f8 2 21 36 44 74 81 94 114,
  f8 2 22 23 38 45 50 112 113, f8 2 22 23 47 54 58 110 112, f8 2 22 30 31 45 50 111 114, f8 2 22 30 47 61 65 110 111,
  f8 2 22 31 40 54 58 108 114, f8 2 22 38 40 61 65 108 113, f8 2 23 36 37 38 45 109 115, f8 2 23 36 58 60 67 109 110,
  f8 2 23 37 46 47 54 106 115, f8 2 23 46 50 60 67 106 113, f8 2 28 31 43 84 94 95 109, f8 2 28 31 50 79 90 95 111,
  f8 2 28 37 38 84 91 98 109, f8 2 28 37 44 79 87 98 111, f8 2 28 38 50 74 90 91 112, f8 2 28 43 44 74 87 94 112,
  f8 2 29 30 31 43 45 109 115, f8 2 29 30 53 65 67 109 110, f8 2 29 31 40 52 54 106 115, f8 2 29 40 44 65 67 106 113,
  f8 2 30 43 46 47 61 103 115, f8 2 30 46 50 53 67 103 114, f8 2 31 43 58 60 73 108 109, f8 2 31 50 52 60 73 106 111,
  f8 2 36 38 40 52 61 103 115, f8 2 36 40 44 58 67 103 114, f8 2 37 38 53 65 73 108 109, f8 2 37 44 47 65 73 106 111,
  f8 2 38 50 52 53 73 103 112, f8 2 43 44 47 58 73 103 112, f8 3 5 6 8 33 62 102 118, f8 3 5 8 40 78 96 102 108,
  f8 3 5 8 47 72 92 102 110, f8 3 5 34 47 57 72 73 119, f8 3 5 34 52 62 73 76 118, f8 3 5 40 41 57 67 78 119,
  f8 3 5 40 52 68 76 78 117, f8 3 5 41 46 62 67 82 118, f8 3 5 46 47 68 72 82 117, f8 3 6 7 8 49 75 94 118
]
private def b2025_04 : List (List ℕ) := [
  f8 3 6 8 14 42 69 98 118, f8 3 6 57 69 79 97 98 99, f8 3 6 57 74 75 94 99 101, f8 3 6 62 64 79 95 97 102,
  f8 3 6 62 71 74 91 101 102, f8 3 6 64 68 75 94 95 105, f8 3 6 68 69 71 91 98 105, f8 3 7 8 23 78 94 96 112,
  f8 3 7 8 31 72 92 94 114, f8 3 7 17 31 71 72 73 119, f8 3 7 17 37 73 75 76 118, f8 3 7 23 25 67 71 78 119,
  f8 3 7 23 37 76 78 79 117, f8 3 7 25 29 67 75 82 118, f8 3 7 29 31 72 79 82 117, f8 3 8 14 30 78 96 98 111,
  f8 3 8 14 38 72 92 98 113, f8 3 8 23 33 38 62 112 113, f8 3 8 23 42 47 69 110 112, f8 3 8 30 31 33 62 111 114,
  f8 3 8 30 47 49 75 110 111, f8 3 8 31 40 42 69 108 114, f8 3 8 38 40 49 75 108 113, f8 3 14 24 38 64 72 73 119,
  f8 3 14 24 43 69 73 76 118, f8 3 14 30 32 64 67 78 119, f8 3 14 30 43 74 76 78 117, f8 3 14 32 36 67 69 82 118,
  f8 3 14 36 38 72 74 82 117, f8 3 17 30 31 32 33 99 119, f8 3 17 30 46 96 97 98 99, f8 3 17 30 74 75 76 99 110,
  f8 3 17 31 40 41 42 95 119, f8 3 17 32 33 36 37 102 118, f8 3 17 36 40 95 96 97 102, f8 3 17 36 71 72 74 102 110,
  f8 3 17 37 41 42 46 98 118, f8 3 17 40 68 75 76 95 113, f8 3 17 46 68 71 72 98 113, f8 3 23 24 25 33 38 99 119,
  f8 3 23 24 46 94 96 99 101, f8 3 23 24 69 76 79 99 110, f8 3 23 25 34 42 47 95 119, f8 3 23 33 36 37 38 105 117,
  f8 3 23 34 36 94 95 96 105, f8 3 23 34 62 76 79 95 113, f8 3 23 36 67 69 71 105 110, f8 3 23 37 42 46 47 101 117,
  f8 3 23 46 62 67 71 101 113, f8 3 24 25 29 33 43 102 118, f8 3 24 29 40 91 96 101 102, f8 3 24 29 64 72 79 102 110,
  f8 3 24 38 40 41 49 91 119, f8 3 24 40 68 69 76 91 114, f8 3 24 41 43 46 49 94 118, f8 3 24 46 64 68 72 94 114,
  f8 3 25 29 34 42 52 98 118, f8 3 25 38 52 92 97 98 99, f8 3 25 38 74 75 82 99 108, f8 3 25 43 47 92 95 97 102,
  f8 3 25 43 71 74 78 102 108, f8 3 25 47 68 75 82 95 111, f8 3 25 52 68 71 78 98 111, f8 3 29 30 31 33 43 105 117,
  f8 3 29 30 34 91 96 98 105, f8 3 29 30 64 67 75 105 110, f8 3 29 31 40 42 52 101 117, f8 3 29 34 57 72 79 98 113,
  f8 3 29 40 57 67 75 101 113, f8 3 30 32 34 47 49 91 119, f8 3 30 34 62 74 76 91 114, f8 3 30 43 46 47 49 97 117,
  f8 3 30 46 62 64 67 97 114, f8 3 31 32 52 92 94 99 101, f8 3 31 32 69 79 82 99 108, f8 3 31 41 43 92 94 95 105,
  f8 3 31 41 62 79 82 95 111, f8 3 31 43 69 71 73 105 108, f8 3 31 52 62 71 73 101 111, f8 3 32 34 36 49 52 94 118,
  f8 3 32 37 47 91 92 101 102, f8 3 32 37 64 78 79 102 108, f8 3 32 47 68 69 82 91 112, f8 3 32 52 64 68 78 94 112,
  f8 3 34 36 57 72 74 94 114, f8 3 36 38 40 49 52 97 117, f8 3 36 40 57 67 69 97 114, f8 3 37 38 41 91 92 98 105,
  f8 3 37 38 64 73 75 105 108, f8 3 37 41 57 78 79 98 111, f8 3 37 47 57 73 75 101 111, f8 3 38 41 62 74 82 91 112,
  f8 3 38 52 62 64 73 97 112, f8 3 41 43 57 74 78 94 112, f8 3 43 47 57 69 73 97 112, f8 4 7 8 9 78 86 103 112,
  f8 4 7 8 19 49 85 86 118, f8 4 7 8 31 60 86 92 116, f8 4 7 9 25 55 78 81 119, f8 4 7 9 37 65 78 88 117
]
private def b2025_05 : List (List ℕ) := [
  f8 4 7 15 25 55 82 85 118, f8 4 7 15 31 60 82 88 117, f8 4 8 9 20 51 62 112 113, f8 4 8 9 28 59 69 110 112,
  f8 4 8 18 19 20 62 102 118, f8 4 8 18 40 78 102 103 104, f8 4 8 18 59 60 92 102 110, f8 4 8 19 27 28 69 98 118,
  f8 4 8 20 30 31 62 107 116, f8 4 8 27 30 78 98 103 107, f8 4 8 27 51 60 92 98 113, f8 4 8 28 31 40 69 104 116,
  f8 4 8 30 49 59 85 107 110, f8 4 8 40 49 51 85 104 113, f8 4 9 20 24 25 51 99 119, f8 4 9 20 36 37 51 105 117,
  f8 4 9 24 46 86 99 101 103, f8 4 9 24 65 69 88 99 110, f8 4 9 25 28 34 59 95 119, f8 4 9 28 37 46 59 101 117,
  f8 4 9 34 36 86 95 103 105, f8 4 9 34 62 65 88 95 113, f8 4 9 36 55 69 81 105 110, f8 4 9 46 55 62 81 101 113,
  f8 4 15 20 24 25 56 102 118, f8 4 15 20 30 31 56 105 117, f8 4 15 24 40 83 101 102 103, f8 4 15 24 60 64 88 102 110,
  f8 4 15 25 28 34 63 98 118, f8 4 15 28 31 40 63 101 117, f8 4 15 30 34 83 98 103 105, f8 4 15 30 55 64 85 105 110,
  f8 4 15 34 57 60 88 98 113, f8 4 15 40 55 57 85 101 113, f8 4 18 34 57 59 60 73 119, f8 4 18 34 62 63 65 73 118,
  f8 4 18 40 54 55 57 78 119, f8 4 18 40 63 65 68 78 117, f8 4 18 46 54 55 62 82 118, f8 4 18 46 59 60 68 82 117,
  f8 4 19 57 69 88 89 98 99, f8 4 19 57 74 85 86 99 101, f8 4 19 62 64 88 89 95 102, f8 4 19 62 74 81 83 101 102,
  f8 4 19 64 68 85 86 95 105, f8 4 19 68 69 81 83 98 105, f8 4 24 27 51 60 64 73 119, f8 4 24 27 56 65 69 73 118,
  f8 4 24 40 49 51 54 83 119, f8 4 24 40 65 68 69 83 116, f8 4 24 46 49 54 56 86 118, f8 4 24 46 60 64 68 86 116,
  f8 4 25 51 63 89 92 98 99, f8 4 25 51 74 82 85 99 104, f8 4 25 56 59 89 92 95 102, f8 4 25 56 74 78 81 102 104,
  f8 4 25 59 68 82 85 95 107, f8 4 25 63 68 78 81 98 107, f8 4 27 30 45 55 64 78 119, f8 4 27 30 56 65 74 78 117,
  f8 4 27 36 45 55 69 82 118, f8 4 27 36 51 60 74 82 117, f8 4 30 34 45 49 59 83 119, f8 4 30 34 62 65 74 83 116,
  f8 4 30 46 49 56 59 89 117, f8 4 30 46 55 62 64 89 116, f8 4 31 45 63 86 92 99 101, f8 4 31 45 69 82 88 99 104,
  f8 4 31 54 56 86 92 95 105, f8 4 31 54 62 82 88 95 107, f8 4 31 56 69 73 81 104 105, f8 4 31 62 63 73 81 101 107,
  f8 4 34 36 45 49 63 86 118, f8 4 34 36 57 60 74 86 116, f8 4 36 40 49 51 63 89 117, f8 4 36 40 55 57 69 89 116,
  f8 4 37 45 59 83 92 101 102, f8 4 37 45 64 78 88 102 104, f8 4 37 51 54 83 92 98 105, f8 4 37 51 64 73 85 104 105,
  f8 4 37 54 57 78 88 98 107, f8 4 37 57 59 73 85 101 107, f8 4 45 59 68 69 82 83 112, f8 4 45 63 64 68 78 86 112,
  f8 4 51 54 62 74 82 83 112, f8 4 51 62 63 64 73 89 112, f8 4 54 56 57 74 78 86 112, f8 4 56 57 59 69 73 89 112,
  f8 5 6 8 9 51 62 109 115, f8 5 6 8 16 44 62 107 116, f8 5 6 9 10 39 51 99 119, f8 5 6 9 22 50 51 105 117,
  f8 5 6 10 15 39 56 102 118, f8 5 6 15 16 44 56 105 117, f8 5 8 9 21 78 86 108 109, f8 5 8 9 28 72 80 109 110,
  f8 5 8 16 27 78 90 107 108, f8 5 8 16 35 72 85 107 110, f8 5 8 21 33 35 85 86 118, f8 5 8 21 44 47 86 92 116
]
private def b2025_06 : List (List ℕ) := [
  f8 5 8 27 28 33 80 90 118, f8 5 8 27 47 51 90 92 115, f8 5 8 28 40 44 80 96 116, f8 5 8 35 40 51 85 96 115,
  f8 5 9 10 46 86 93 99 108, f8 5 9 10 52 80 88 99 110, f8 5 9 21 39 41 78 81 119, f8 5 9 21 50 52 78 88 117,
  f8 5 9 22 34 86 87 105 108, f8 5 9 22 41 80 81 105 110, f8 5 9 28 34 39 72 87 119, f8 5 9 28 46 50 72 93 117,
  f8 5 9 34 52 62 87 88 115, f8 5 9 41 46 62 81 93 115, f8 5 10 15 40 83 93 102 108, f8 5 10 15 47 77 88 102 110,
  f8 5 10 27 47 51 73 77 119, f8 5 10 27 52 56 73 80 118, f8 5 10 35 40 51 67 83 119, f8 5 10 35 46 56 67 86 118,
  f8 5 10 40 52 68 80 83 116, f8 5 10 46 47 68 77 86 116, f8 5 15 16 34 83 90 105 108, f8 5 15 16 41 77 85 105 110,
  f8 5 15 21 39 41 82 85 118, f8 5 15 21 44 47 82 88 117, f8 5 15 28 34 39 76 90 118, f8 5 15 28 40 44 76 93 117,
  f8 5 15 34 47 57 88 90 115, f8 5 15 40 41 57 85 93 115, f8 5 16 27 41 45 77 78 119, f8 5 16 27 52 56 78 84 117,
  f8 5 16 34 35 45 72 83 119, f8 5 16 34 52 62 83 84 116, f8 5 16 35 46 56 72 89 117, f8 5 16 41 46 62 77 89 116,
  f8 5 22 27 41 45 80 82 118, f8 5 22 27 47 51 82 84 117, f8 5 22 34 35 45 76 86 118, f8 5 22 34 47 57 84 86 116,
  f8 5 22 35 40 51 76 89 117, f8 5 22 40 41 57 80 89 116, f8 5 33 57 80 88 89 90 99, f8 5 33 57 84 85 86 93 99,
  f8 5 33 62 77 87 88 89 102, f8 5 33 62 81 83 84 93 102, f8 5 33 68 77 85 86 87 105, f8 5 33 68 80 81 83 90 105,
  f8 5 39 51 76 89 90 92 99, f8 5 39 51 82 84 85 96 99, f8 5 39 56 72 87 89 92 102, f8 5 39 56 78 81 84 96 102,
  f8 5 39 68 72 82 85 87 107, f8 5 39 68 76 78 81 90 107, f8 5 44 45 76 86 92 93 99, f8 5 44 45 80 82 88 96 99,
  f8 5 44 56 67 86 87 92 105, f8 5 44 56 73 80 81 96 105, f8 5 44 62 67 82 87 88 107, f8 5 44 62 73 76 81 93 107,
  f8 5 45 50 72 83 92 93 102, f8 5 45 50 77 78 88 96 102, f8 5 45 68 72 80 82 83 109, f8 5 45 68 76 77 78 86 109,
  f8 5 50 51 67 83 90 92 105, f8 5 50 51 73 77 85 96 105, f8 5 50 57 67 78 88 90 107, f8 5 50 57 72 73 85 93 107,
  f8 5 51 62 67 82 83 84 109, f8 5 51 62 73 76 77 89 109, f8 5 56 57 67 78 84 86 109, f8 5 56 57 72 73 80 89 109,
  f8 6 7 8 9 66 75 103 115, f8 6 7 8 16 60 75 100 116, f8 6 7 9 10 55 66 91 119, f8 6 7 9 22 65 66 97 117,
  f8 6 7 10 15 55 70 94 118, f8 6 7 15 16 60 70 97 117, f8 6 8 9 14 59 69 106 115, f8 6 8 14 16 53 69 104 116,
  f8 6 8 33 53 66 102 103 104, f8 6 8 33 59 60 100 102 106, f8 6 8 42 44 66 98 103 107, f8 6 8 42 51 60 98 100 109,
  f8 6 8 44 49 59 94 106 107, f8 6 8 49 51 53 94 104 109, f8 6 9 10 14 48 59 95 119, f8 6 9 14 22 58 59 101 117,
  f8 6 9 39 58 75 99 101 103, f8 6 9 39 65 69 97 99 106, f8 6 9 48 50 75 95 103 105, f8 6 9 48 62 65 95 97 109,
  f8 6 9 50 55 69 91 105 106, f8 6 9 55 58 62 91 101 109, f8 6 10 14 15 48 63 98 118, f8 6 10 51 63 79 98 99 100,
  f8 6 10 51 70 74 94 99 104, f8 6 10 56 59 79 95 100 102, f8 6 10 56 66 74 91 102 104, f8 6 10 59 68 70 94 95 107
]
private def b2025_07 : List (List ℕ) := [
  f8 6 10 63 66 68 91 98 107, f8 6 14 15 16 53 63 101 117, f8 6 15 39 53 71 101 102 103, f8 6 15 39 60 64 97 102 106,
  f8 6 15 44 48 71 98 103 105, f8 6 15 44 55 64 94 105 106, f8 6 15 48 57 60 97 98 109, f8 6 15 53 55 57 94 101 109,
  f8 6 16 45 63 75 99 100 101, f8 6 16 45 69 70 97 99 104, f8 6 16 54 56 75 95 100 105, f8 6 16 54 62 70 95 97 107,
  f8 6 16 56 61 69 91 104 105, f8 6 16 61 62 63 91 101 107, f8 6 22 45 59 71 100 101 102, f8 6 22 45 64 66 97 102 104,
  f8 6 22 51 54 71 98 100 105, f8 6 22 51 61 64 94 104 105, f8 6 22 54 57 66 97 98 107, f8 6 22 57 59 61 94 101 107,
  f8 6 33 48 57 59 60 61 119, f8 6 33 48 61 62 63 65 118, f8 6 33 53 54 55 57 66 119, f8 6 33 53 63 65 66 68 117,
  f8 6 33 54 55 58 62 70 118, f8 6 33 58 59 60 68 70 117, f8 6 39 42 51 60 61 64 119, f8 6 39 42 56 61 65 69 118,
  f8 6 39 49 51 53 54 71 119, f8 6 39 49 54 56 58 75 118, f8 6 39 53 65 68 69 71 116, f8 6 39 58 60 64 68 75 116,
  f8 6 42 44 45 55 64 66 119, f8 6 42 44 56 65 66 74 117, f8 6 42 45 50 55 69 70 118, f8 6 42 50 51 60 70 74 117,
  f8 6 44 45 48 49 59 71 119, f8 6 44 48 62 65 71 74 116, f8 6 44 49 56 58 59 79 117, f8 6 44 55 58 62 64 79 116,
  f8 6 45 48 49 50 63 75 118, f8 6 45 59 68 69 70 71 115, f8 6 45 63 64 66 68 75 115, f8 6 48 50 57 60 74 75 116,
  f8 6 49 50 51 53 63 79 117, f8 6 50 53 55 57 69 79 116, f8 6 51 54 62 70 71 74 115, f8 6 51 61 62 63 64 79 115,
  f8 6 54 56 57 66 74 75 115, f8 6 56 57 59 61 69 79 115, f8 7 8 9 13 72 80 103 114, f8 7 8 11 13 49 80 90 118,
  f8 7 8 11 16 78 90 100 112, f8 7 8 11 31 66 90 92 115, f8 7 8 13 23 60 80 96 116, f8 7 8 16 19 72 85 100 114,
  f8 7 8 19 23 66 85 96 115, f8 7 9 10 29 86 91 93 112, f8 7 9 10 37 80 88 91 114, f8 7 9 13 17 55 72 87 119,
  f8 7 9 13 29 65 72 93 117, f8 7 9 17 22 86 87 97 112, f8 7 9 17 37 75 87 88 115, f8 7 9 22 25 80 81 97 114,
  f8 7 9 25 29 75 81 93 115, f8 7 10 11 31 66 73 77 119, f8 7 10 11 37 70 73 80 118, f8 7 10 15 23 83 93 94 112,
  f8 7 10 15 31 77 88 94 114, f8 7 10 19 23 66 67 83 119, f8 7 10 19 29 67 70 86 118, f8 7 10 23 37 79 80 83 116,
  f8 7 10 29 31 77 79 86 116, f8 7 11 16 25 61 77 78 119, f8 7 11 16 37 70 78 84 117, f8 7 11 22 25 61 80 82 118,
  f8 7 11 22 31 66 82 84 117, f8 7 13 15 17 55 76 90 118, f8 7 13 15 23 60 76 93 117, f8 7 15 16 17 83 90 97 112,
  f8 7 15 16 25 77 85 97 114, f8 7 15 17 31 71 88 90 115, f8 7 15 23 25 71 85 93 115, f8 7 16 17 19 61 72 83 119,
  f8 7 16 17 37 75 83 84 116, f8 7 16 19 29 70 72 89 117, f8 7 16 25 29 75 77 89 116, f8 7 17 19 22 61 76 86 118,
  f8 7 17 22 31 71 84 86 116, f8 7 19 22 23 66 76 89 117, f8 7 22 23 25 71 80 89 116, f8 7 49 71 80 88 89 90 91,
  f8 7 49 71 84 85 86 91 93, f8 7 49 75 77 87 88 89 94, f8 7 49 75 81 83 84 93 94, f8 7 49 77 79 85 86 87 97,
  f8 7 49 79 80 81 83 90 97, f8 7 55 66 76 89 90 91 92, f8 7 55 66 82 84 85 91 96, f8 7 55 70 72 87 89 92 94
]
private def b2025_08 : List (List ℕ) := [
  f8 7 55 70 78 81 84 94 96, f8 7 55 72 79 82 85 87 100, f8 7 55 76 78 79 81 90 100, f8 7 60 61 76 86 91 92 93,
  f8 7 60 61 80 82 88 91 96, f8 7 60 67 70 86 87 92 97, f8 7 60 67 75 82 87 88 100, f8 7 60 70 73 80 81 96 97,
  f8 7 60 73 75 76 81 93 100, f8 7 61 65 72 83 92 93 94, f8 7 61 65 77 78 88 94 96, f8 7 61 72 79 80 82 83 103,
  f8 7 61 76 77 78 79 86 103, f8 7 65 66 67 83 90 92 97, f8 7 65 66 73 77 85 96 97, f8 7 65 67 71 78 88 90 100,
  f8 7 65 71 72 73 85 93 100, f8 7 66 67 75 82 83 84 103, f8 7 66 73 75 76 77 89 103, f8 7 67 70 71 78 84 86 103,
  f8 7 70 71 72 73 80 89 103, f8 8 9 12 13 51 62 111 114, f8 8 9 12 14 78 86 106 111, f8 8 9 12 28 66 75 110 111,
  f8 8 9 13 21 59 69 108 114, f8 8 9 14 20 72 80 106 113, f8 8 9 20 21 66 75 108 113, f8 8 11 12 13 26 62 102 118,
  f8 8 11 12 40 78 100 102 106, f8 8 11 12 53 66 92 102 110, f8 8 11 13 21 35 69 98 118, f8 8 11 16 26 44 62 112 113,
  f8 8 11 16 35 53 69 110 112, f8 8 11 21 30 78 98 100 109, f8 8 11 21 44 66 92 98 113, f8 8 11 26 30 31 62 109 115,
  f8 8 11 30 49 53 80 109 110, f8 8 11 31 35 40 69 106 115, f8 8 11 40 44 49 80 106 113, f8 8 12 13 23 38 62 107 116,
  f8 8 12 14 26 42 85 86 118, f8 8 12 14 38 53 86 92 116, f8 8 12 23 27 78 94 106 107, f8 8 12 23 42 66 85 107 110,
  f8 8 12 26 27 28 75 94 118, f8 8 12 27 51 53 92 94 114, f8 8 12 28 38 40 75 100 116, f8 8 12 40 42 51 85 100 114,
  f8 8 13 21 23 47 69 104 116, f8 8 13 26 47 72 102 103 104, f8 8 13 26 59 60 96 102 108, f8 8 13 35 38 72 98 103 107,
  f8 8 13 35 51 60 96 98 111, f8 8 13 38 49 59 90 107 108, f8 8 13 47 49 51 90 104 111, f8 8 14 16 18 78 90 104 111,
  f8 8 14 16 26 72 85 104 113, f8 8 14 18 20 42 80 90 118, f8 8 14 18 38 59 90 92 115, f8 8 14 20 30 53 80 96 116,
  f8 8 14 26 30 59 85 96 115, f8 8 16 18 19 44 62 111 114, f8 8 16 18 35 60 75 110 111, f8 8 16 19 27 53 69 108 114,
  f8 8 16 26 27 60 75 108 113, f8 8 18 19 23 38 62 109 115, f8 8 18 20 21 35 75 94 118, f8 8 18 21 23 78 94 104 109,
  f8 8 18 21 44 59 92 94 114, f8 8 18 23 42 60 80 109 110, f8 8 18 35 38 40 75 103 115, f8 8 18 40 42 44 80 103 114,
  f8 8 19 20 47 72 100 102 106, f8 8 19 20 53 66 96 102 108, f8 8 19 23 27 47 69 106 115, f8 8 19 28 38 72 98 100 109,
  f8 8 19 28 44 66 96 98 111, f8 8 19 38 49 53 86 108 109, f8 8 19 44 47 49 86 106 111, f8 8 20 21 30 47 75 100 116,
  f8 8 20 31 35 72 94 106 107, f8 8 20 31 42 66 90 107 108, f8 8 20 35 51 53 94 96 112, f8 8 20 42 47 51 90 100 112,
  f8 8 21 23 33 66 85 104 113, f8 8 21 30 33 59 85 100 114, f8 8 23 27 33 60 80 106 113, f8 8 26 27 30 47 75 103 115,
  f8 8 26 28 31 72 94 104 109, f8 8 26 28 44 59 94 96 112, f8 8 26 31 42 60 86 108 109, f8 8 26 42 44 47 86 103 112,
  f8 8 27 30 33 53 80 103 114, f8 8 28 31 33 66 90 104 111, f8 8 28 33 38 59 90 100 112, f8 8 31 33 35 60 86 106 111,
  f8 8 33 35 38 53 86 103 112, f8 9 10 14 36 86 93 95 111, f8 9 10 14 43 80 88 95 113, f8 9 10 29 39 43 51 112 113
]
private def b2025_09 : List (List ℕ) := [
  f8 9 10 29 48 52 59 110 112, f8 9 10 36 37 39 51 111 114, f8 9 10 36 52 55 66 110 111, f8 9 10 37 46 48 59 108 114,
  f8 9 10 43 46 55 66 108 113, f8 9 12 13 17 32 51 99 119, f8 9 12 13 29 43 51 105 117, f8 9 12 14 32 48 78 81 119,
  f8 9 12 14 43 58 78 88 117, f8 9 12 17 46 86 97 99 106, f8 9 12 17 58 75 88 99 110, f8 9 12 28 32 34 66 91 119,
  f8 9 12 28 43 46 66 97 117, f8 9 12 29 34 86 91 105 106, f8 9 12 29 48 75 81 105 110, f8 9 12 34 58 62 88 91 114,
  f8 9 12 46 48 62 81 97 114, f8 9 13 17 21 41 59 95 119, f8 9 13 21 29 52 59 101 117, f8 9 13 32 52 80 99 101 103,
  f8 9 13 32 65 69 93 99 108, f8 9 13 41 43 80 95 103 105, f8 9 13 41 62 65 93 95 111, f8 9 13 43 55 69 87 105 108,
  f8 9 13 52 55 62 87 101 111, f8 9 14 20 24 48 72 87 119, f8 9 14 20 36 58 72 93 117, f8 9 14 22 24 86 87 101 111,
  f8 9 14 22 32 80 81 101 113, f8 9 14 24 43 69 87 88 115, f8 9 14 32 36 69 81 93 115, f8 9 17 21 36 86 95 97 109,
  f8 9 17 21 50 75 88 95 113, f8 9 17 22 32 50 51 112 113, f8 9 17 22 41 58 59 110 112, f8 9 17 32 36 37 51 109 115,
  f8 9 17 36 55 58 72 109 110, f8 9 17 37 41 46 59 106 115, f8 9 17 46 50 55 72 106 113, f8 9 20 21 24 41 66 91 119,
  f8 9 20 21 36 52 66 97 117, f8 9 20 25 52 80 97 99 106, f8 9 20 25 58 75 93 99 108, f8 9 20 37 41 80 91 105 106,
  f8 9 20 37 48 75 87 105 108, f8 9 20 41 58 62 91 93 112, f8 9 20 48 52 62 87 97 112, f8 9 21 24 29 86 91 101 109,
  f8 9 21 24 50 69 88 91 114, f8 9 21 29 39 75 81 101 113, f8 9 21 36 39 69 81 97 114, f8 9 22 24 25 50 51 111 114,
  f8 9 22 24 41 65 66 110 111, f8 9 22 25 34 58 59 108 114, f8 9 22 32 34 65 66 108 113, f8 9 24 25 29 43 51 109 115,
  f8 9 24 29 48 65 72 109 110, f8 9 24 41 43 46 66 103 115, f8 9 24 46 48 50 72 103 114, f8 9 25 28 43 80 95 97 109,
  f8 9 25 28 50 75 93 95 111, f8 9 25 29 34 52 59 106 115, f8 9 25 43 55 58 78 108 109, f8 9 25 50 52 55 78 106 111,
  f8 9 28 32 37 80 91 101 109, f8 9 28 32 50 69 91 93 112, f8 9 28 37 39 75 87 101 111, f8 9 28 39 43 69 87 97 112,
  f8 9 29 34 39 65 72 106 113, f8 9 32 34 36 52 66 103 115, f8 9 32 37 48 65 78 108 109, f8 9 32 48 50 52 78 103 112,
  f8 9 34 36 39 58 72 103 114, f8 9 37 39 41 65 78 106 111, f8 9 39 41 43 58 78 103 112, f8 10 11 26 30 31 39 99 119,
  f8 10 11 26 36 37 39 102 118, f8 10 11 30 46 93 98 99 100, f8 10 11 30 70 74 80 99 110, f8 10 11 31 35 40 48 95 119,
  f8 10 11 35 37 46 48 98 118, f8 10 11 36 40 93 95 100 102, f8 10 11 36 66 74 77 102 110, f8 10 11 40 68 70 80 95 113,
  f8 10 11 46 66 68 77 98 113, f8 10 14 15 30 83 93 98 111, f8 10 14 15 38 77 88 98 113, f8 10 14 18 38 59 73 77 119,
  f8 10 14 18 43 63 73 80 118, f8 10 14 26 30 59 67 83 119, f8 10 14 26 36 63 67 86 118, f8 10 14 30 43 74 80 83 116,
  f8 10 14 36 38 74 77 86 116, f8 10 15 23 38 39 56 112 113, f8 10 15 23 47 48 63 110 112, f8 10 15 30 31 39 56 111 114,
  f8 10 15 30 47 55 70 110 111, f8 10 15 31 40 48 63 108 114, f8 10 15 38 40 55 70 108 113, f8 10 18 19 23 38 39 99 119
]
private def b2025_10 : List (List ℕ) := [
  f8 10 18 19 29 39 43 102 118, f8 10 18 23 46 93 94 99 104, f8 10 18 23 63 79 80 99 110, f8 10 18 29 40 91 93 102 104,
  f8 10 18 29 59 77 79 102 110, f8 10 18 35 38 40 55 91 119, f8 10 18 35 43 46 55 94 118, f8 10 18 40 63 68 80 91 114,
  f8 10 18 46 59 68 77 94 114, f8 10 19 23 27 47 48 95 119, f8 10 19 27 29 48 52 98 118, f8 10 19 38 52 88 98 99 100,
  f8 10 19 38 70 74 86 99 108, f8 10 19 43 47 88 95 100 102, f8 10 19 43 66 74 83 102 108, f8 10 19 47 68 70 86 95 111,
  f8 10 19 52 66 68 83 98 111, f8 10 23 27 36 93 94 95 107, f8 10 23 27 56 79 80 95 113, f8 10 23 36 37 38 39 107 116,
  f8 10 23 36 63 66 67 107 110, f8 10 23 37 46 47 48 104 116, f8 10 23 46 56 66 67 104 113, f8 10 26 27 30 47 55 91 119,
  f8 10 26 27 36 52 55 94 118, f8 10 26 31 52 88 94 99 104, f8 10 26 31 63 79 86 99 108, f8 10 26 37 47 88 91 102 104,
  f8 10 26 37 59 79 83 102 108, f8 10 26 47 63 68 86 91 112, f8 10 26 52 59 68 83 94 112, f8 10 27 29 30 91 93 98 107,
  f8 10 27 29 51 77 79 98 113, f8 10 27 30 56 74 80 91 114, f8 10 27 36 51 74 77 94 114, f8 10 29 30 31 39 43 107 116,
  f8 10 29 30 59 67 70 107 110, f8 10 29 31 40 48 52 104 116, f8 10 29 40 51 67 70 104 113, f8 10 30 43 46 47 55 100 116,
  f8 10 30 46 56 59 67 100 114, f8 10 31 35 43 88 94 95 107, f8 10 31 35 56 79 86 95 111, f8 10 31 43 63 66 73 107 108,
  f8 10 31 52 56 66 73 104 111, f8 10 35 37 38 88 91 98 107, f8 10 35 37 51 79 83 98 111, f8 10 35 38 56 74 86 91 112,
  f8 10 35 43 51 74 83 94 112, f8 10 36 38 40 52 55 100 116, f8 10 36 40 51 63 67 100 114, f8 10 37 38 59 70 73 107 108,
  f8 10 37 47 51 70 73 104 111, f8 10 38 52 56 59 73 100 112, f8 10 43 47 51 63 73 100 112, f8 11 12 34 53 57 66 73 119,
  f8 11 12 34 58 62 70 73 118, f8 11 12 40 48 57 61 78 119, f8 11 12 40 58 68 70 78 117, f8 11 12 46 48 61 62 82 118,
  f8 11 12 46 53 66 68 82 117, f8 11 13 57 69 84 93 98 99, f8 11 13 57 74 80 90 99 101, f8 11 13 62 64 84 93 95 102,
  f8 11 13 62 74 77 87 101 102, f8 11 13 64 68 80 90 95 105, f8 11 13 68 69 77 87 98 105, f8 11 16 24 25 26 44 99 119,
  f8 11 16 24 46 90 99 100 101, f8 11 16 24 69 70 84 99 110, f8 11 16 25 34 35 53 95 119, f8 11 16 26 36 37 44 105 117,
  f8 11 16 34 36 90 95 100 105, f8 11 16 34 62 70 84 95 113, f8 11 16 35 37 46 53 101 117, f8 11 16 36 61 69 77 105 110,
  f8 11 16 46 61 62 77 101 113, f8 11 21 24 44 64 66 73 119, f8 11 21 24 50 69 70 73 118, f8 11 21 30 39 61 64 78 119,
  f8 11 21 30 50 70 74 78 117, f8 11 21 36 39 61 69 82 118, f8 11 21 36 44 66 74 82 117, f8 11 22 24 25 26 50 102 118,
  f8 11 22 24 40 87 100 101 102, f8 11 22 24 64 66 84 102 110, f8 11 22 25 34 35 58 98 118, f8 11 22 26 30 31 50 105 117,
  f8 11 22 30 34 87 98 100 105, f8 11 22 30 61 64 80 105 110, f8 11 22 31 35 40 58 101 117, f8 11 22 34 57 66 84 98 113,
  f8 11 22 40 57 61 80 101 113, f8 11 24 40 44 48 49 87 119, f8 11 24 40 68 69 70 87 115, f8 11 24 46 48 49 50 90 118,
  f8 11 24 46 64 66 68 90 115, f8 11 25 44 58 92 93 98 99, f8 11 25 44 74 80 82 99 106, f8 11 25 50 53 92 93 95 102
]
private def b2025_11 : List (List ℕ) := [
  f8 11 25 50 74 77 78 102 106, f8 11 25 53 68 80 82 95 109, f8 11 25 58 68 77 78 98 109, f8 11 30 34 39 49 53 87 119,
  f8 11 30 34 62 70 74 87 115, f8 11 30 46 49 50 53 93 117, f8 11 30 46 61 62 64 93 115, f8 11 31 39 58 90 92 99 101,
  f8 11 31 39 69 82 84 99 106, f8 11 31 48 50 90 92 95 105, f8 11 31 48 62 82 84 95 109, f8 11 31 50 69 73 77 105 106,
  f8 11 31 58 62 73 77 101 109, f8 11 34 36 39 49 58 90 118, f8 11 34 36 57 66 74 90 115, f8 11 36 40 44 49 58 93 117,
  f8 11 36 40 57 61 69 93 115, f8 11 37 39 53 87 92 101 102, f8 11 37 39 64 78 84 102 106, f8 11 37 44 48 87 92 98 105,
  f8 11 37 44 64 73 80 105 106, f8 11 37 48 57 78 84 98 109, f8 11 37 53 57 73 80 101 109, f8 11 39 53 68 69 82 87 112,
  f8 11 39 58 64 68 78 90 112, f8 11 44 48 62 74 82 87 112, f8 11 44 58 62 64 73 93 112, f8 11 48 50 57 74 78 90 112,
  f8 11 50 53 57 69 73 93 112, f8 12 13 15 17 32 56 102 118, f8 12 13 15 23 38 56 105 117, f8 12 14 15 32 48 82 85 118,
  f8 12 14 15 38 53 82 88 117, f8 12 15 17 40 83 97 102 106, f8 12 15 17 53 71 88 102 110, f8 12 15 23 34 83 94 105 106,
  f8 12 15 23 48 71 85 105 110, f8 12 15 28 32 34 70 94 118, f8 12 15 28 38 40 70 97 117, f8 12 15 34 53 57 88 94 114,
  f8 12 15 40 48 57 85 97 114, f8 12 17 27 51 53 71 73 119, f8 12 17 27 56 58 73 75 118, f8 12 17 40 42 51 61 83 119,
  f8 12 17 40 58 68 75 83 116, f8 12 17 42 46 56 61 86 118, f8 12 17 46 53 68 71 86 116, f8 12 23 27 45 48 71 78 119,
  f8 12 23 27 56 58 78 79 117, f8 12 23 34 42 45 66 83 119, f8 12 23 34 58 62 79 83 116, f8 12 23 42 46 56 66 89 117,
  f8 12 23 46 48 62 71 89 116, f8 12 26 57 75 88 89 94 99, f8 12 26 57 79 85 86 97 99, f8 12 26 62 71 88 89 91 102,
  f8 12 26 62 79 81 83 97 102, f8 12 26 68 71 85 86 91 105, f8 12 26 68 75 81 83 94 105, f8 12 27 29 45 48 75 82 118,
  f8 12 27 29 51 53 79 82 117, f8 12 29 34 42 45 70 86 118, f8 12 29 34 53 57 79 86 116, f8 12 29 40 42 51 70 89 117,
  f8 12 29 40 48 57 75 89 116, f8 12 32 51 70 89 92 94 99, f8 12 32 51 79 82 85 99 100, f8 12 32 56 66 89 91 92 102,
  f8 12 32 56 78 79 81 100 102, f8 12 32 66 68 82 85 91 107, f8 12 32 68 70 78 81 94 107, f8 12 38 45 70 86 92 97 99,
  f8 12 38 45 75 82 88 99 100, f8 12 38 56 61 86 91 92 105, f8 12 38 56 73 75 81 100 105, f8 12 38 61 62 82 88 91 107,
  f8 12 38 62 70 73 81 97 107, f8 12 43 45 66 83 92 97 102, f8 12 43 45 71 78 88 100 102, f8 12 43 51 61 83 92 94 105,
  f8 12 43 51 71 73 85 100 105, f8 12 43 57 61 78 88 94 107, f8 12 43 57 66 73 85 97 107, f8 12 45 66 68 75 82 83 111,
  f8 12 45 68 70 71 78 86 111, f8 12 51 61 62 79 82 83 111, f8 12 51 62 70 71 73 89 111, f8 12 56 57 61 78 79 86 111,
  f8 12 56 57 66 73 75 89 111, f8 13 15 17 21 41 63 98 118, f8 13 15 21 23 47 63 101 117, f8 13 15 32 47 77 101 102 103,
  f8 13 15 32 60 64 93 102 108, f8 13 15 38 41 77 98 103 105, f8 13 15 38 55 64 90 105 108, f8 13 15 41 57 60 93 98 111,
  f8 13 15 47 55 57 90 101 111, f8 13 17 51 63 84 96 98 99, f8 13 17 51 74 76 90 99 104, f8 13 17 56 59 84 95 96 102
]
private def b2025_12 : List (List ℕ) := [
  f8 13 17 56 72 74 87 102 104, f8 13 17 59 68 76 90 95 107, f8 13 17 63 68 72 87 98 107, f8 13 23 45 63 80 96 99 101,
  f8 13 23 45 69 76 93 99 104, f8 13 23 54 56 80 95 96 105, f8 13 23 54 62 76 93 95 107, f8 13 23 56 67 69 87 104 105,
  f8 13 23 62 63 67 87 101 107, f8 13 26 41 57 59 60 67 119, f8 13 26 41 62 63 65 67 118, f8 13 26 47 54 55 57 72 119,
  f8 13 26 47 63 65 68 72 117, f8 13 26 52 54 55 62 76 118, f8 13 26 52 59 60 68 76 117, f8 13 29 45 59 77 96 101 102,
  f8 13 29 45 64 72 93 102 104, f8 13 29 51 54 77 96 98 105, f8 13 29 51 64 67 90 104 105, f8 13 29 54 57 72 93 98 107,
  f8 13 29 57 59 67 90 101 107, f8 13 32 35 51 60 64 67 119, f8 13 32 35 56 65 67 69 118, f8 13 32 47 49 51 54 77 119,
  f8 13 32 47 65 68 69 77 116, f8 13 32 49 52 54 56 80 118, f8 13 32 52 60 64 68 80 116, f8 13 35 38 45 55 64 72 119,
  f8 13 35 38 56 65 72 74 117, f8 13 35 43 45 55 69 76 118, f8 13 35 43 51 60 74 76 117, f8 13 38 41 45 49 59 77 119,
  f8 13 38 41 62 65 74 77 116, f8 13 38 49 52 56 59 84 117, f8 13 38 52 55 62 64 84 116, f8 13 41 43 45 49 63 80 118,
  f8 13 41 43 57 60 74 80 116, f8 13 43 47 49 51 63 84 117, f8 13 43 47 55 57 69 84 116, f8 13 45 59 68 69 76 77 114,
  f8 13 45 63 64 68 72 80 114, f8 13 51 54 62 74 76 77 114, f8 13 51 62 63 64 67 84 114, f8 13 54 56 57 72 74 80 114,
  f8 13 56 57 59 67 69 84 114, f8 14 15 16 24 83 90 101 111, f8 14 15 16 32 77 85 101 113, f8 14 15 20 24 48 76 90 118,
  f8 14 15 20 30 53 76 93 117, f8 14 15 24 38 64 88 90 115, f8 14 15 30 32 64 85 93 115, f8 14 16 18 32 54 77 78 119,
  f8 14 16 18 43 63 78 84 117, f8 14 16 24 26 54 72 83 119, f8 14 16 24 43 69 83 84 116, f8 14 16 26 36 63 72 89 117,
  f8 14 16 32 36 69 77 89 116, f8 14 18 22 32 54 80 82 118, f8 14 18 22 38 59 82 84 117, f8 14 22 24 26 54 76 86 118,
  f8 14 22 24 38 64 84 86 116, f8 14 22 26 30 59 76 89 117, f8 14 22 30 32 64 80 89 116, f8 14 42 64 80 88 89 90 95,
  f8 14 42 64 84 85 86 93 95, f8 14 42 69 77 87 88 89 98, f8 14 42 69 81 83 84 93 98, f8 14 42 74 77 85 86 87 101,
  f8 14 42 74 80 81 83 90 101, f8 14 48 59 76 89 90 92 95, f8 14 48 59 82 84 85 95 96, f8 14 48 63 72 87 89 92 98,
  f8 14 48 63 78 81 84 96 98, f8 14 48 72 74 82 85 87 104, f8 14 48 74 76 78 81 90 104, f8 14 53 54 76 86 92 93 95,
  f8 14 53 54 80 82 88 95 96, f8 14 53 63 67 86 87 92 101, f8 14 53 63 73 80 81 96 101, f8 14 53 67 69 82 87 88 104,
  f8 14 53 69 73 76 81 93 104, f8 14 54 58 72 83 92 93 98, f8 14 54 58 77 78 88 96 98, f8 14 54 72 74 80 82 83 106,
  f8 14 54 74 76 77 78 86 106, f8 14 58 59 67 83 90 92 101, f8 14 58 59 73 77 85 96 101, f8 14 58 64 67 78 88 90 104,
  f8 14 58 64 72 73 85 93 104, f8 14 59 67 69 82 83 84 106, f8 14 59 69 73 76 77 89 106, f8 14 63 64 67 78 84 86 106,
  f8 14 63 64 72 73 80 89 106, f8 15 16 17 32 44 56 112 113, f8 15 16 17 41 53 63 110 112, f8 15 16 24 25 44 56 111 114,
  f8 15 16 24 41 60 70 110 111, f8 15 16 25 34 53 63 108 114, f8 15 16 32 34 60 70 108 113, f8 15 17 21 30 83 97 98 109
]
private def b2025_13 : List (List ℕ) := [
  f8 15 17 21 44 71 88 98 113, f8 15 17 30 31 32 56 109 115, f8 15 17 30 53 55 76 109 110, f8 15 17 31 40 41 63 106 115,
  f8 15 17 40 44 55 76 106 113, f8 15 20 21 24 41 70 94 118, f8 15 20 21 30 47 70 97 117, f8 15 20 25 47 77 97 102 106,
  f8 15 20 25 53 71 93 102 108, f8 15 20 31 41 77 94 105 106, f8 15 20 31 48 71 90 105 108, f8 15 20 41 53 57 93 94 112,
  f8 15 20 47 48 57 90 97 112, f8 15 21 23 24 83 94 101 109, f8 15 21 23 39 71 85 101 113, f8 15 21 24 44 64 88 94 114,
  f8 15 21 30 39 64 85 97 114, f8 15 23 24 25 38 56 109 115, f8 15 23 24 48 60 76 109 110, f8 15 23 25 34 47 63 106 115,
  f8 15 23 34 39 60 76 106 113, f8 15 24 38 40 41 70 103 115, f8 15 24 40 44 48 76 103 114, f8 15 25 28 38 77 97 98 109,
  f8 15 25 28 44 71 93 98 111, f8 15 25 38 53 55 82 108 109, f8 15 25 44 47 55 82 106 111, f8 15 28 31 32 77 94 101 109,
  f8 15 28 31 39 71 90 101 111, f8 15 28 32 44 64 93 94 112, f8 15 28 38 39 64 90 97 112, f8 15 30 32 34 47 70 103 115,
  f8 15 30 34 39 53 76 103 114, f8 15 31 32 48 60 82 108 109, f8 15 31 39 41 60 82 106 111, f8 15 32 44 47 48 82 103 112,
  f8 15 38 39 41 53 82 103 112, f8 16 17 18 19 32 44 99 119, f8 16 17 18 46 90 97 99 104, f8 16 17 18 63 75 84 99 110,
  f8 16 17 19 27 41 53 95 119, f8 16 17 27 36 90 95 97 107, f8 16 17 27 56 75 84 95 113, f8 16 17 32 36 37 44 107 116,
  f8 16 17 36 61 63 72 107 110, f8 16 17 37 41 46 53 104 116, f8 16 17 46 56 61 72 104 113, f8 16 18 19 29 43 44 105 117,
  f8 16 18 29 34 90 91 104 105, f8 16 18 29 54 75 77 105 110, f8 16 18 32 34 35 60 91 119, f8 16 18 34 62 63 84 91 114,
  f8 16 18 35 43 46 60 97 117, f8 16 18 46 54 62 77 97 114, f8 16 19 27 29 52 53 101 117, f8 16 19 32 52 85 99 100 101,
  f8 16 19 32 69 70 89 99 108, f8 16 19 41 43 85 95 100 105, f8 16 19 41 62 70 89 95 111, f8 16 19 43 61 69 83 105 108,
  f8 16 19 52 61 62 83 101 111, f8 16 24 25 29 43 44 107 116, f8 16 24 26 27 41 60 91 119, f8 16 24 27 29 90 91 101 107,
  f8 16 24 27 56 69 84 91 114, f8 16 24 29 54 70 72 107 110, f8 16 24 41 43 46 60 100 116, f8 16 24 46 54 56 72 100 114,
  f8 16 25 26 52 85 97 99 104, f8 16 25 26 63 75 89 99 108, f8 16 25 29 34 52 53 104 116, f8 16 25 35 43 85 95 97 107,
  f8 16 25 35 56 75 89 95 111, f8 16 25 43 61 63 78 107 108, f8 16 25 52 56 61 78 104 111, f8 16 26 27 36 52 60 97 117,
  f8 16 26 37 41 85 91 104 105, f8 16 26 37 54 75 83 105 108, f8 16 26 41 62 63 89 91 112, f8 16 26 52 54 62 83 97 112,
  f8 16 27 29 45 75 77 101 113, f8 16 27 36 45 69 77 97 114, f8 16 29 34 45 70 72 104 113, f8 16 32 34 36 52 60 100 116,
  f8 16 32 35 37 85 91 101 107, f8 16 32 35 56 69 89 91 112, f8 16 32 37 54 70 78 107 108, f8 16 32 52 54 56 78 100 112,
  f8 16 34 36 45 63 72 100 114, f8 16 35 37 45 75 83 101 111, f8 16 35 43 45 69 83 97 112, f8 16 37 41 45 70 78 104 111,
  f8 16 41 43 45 63 78 100 112, f8 17 18 19 22 32 50 102 118, f8 17 18 21 44 59 71 73 119, f8 17 18 21 50 63 73 75 118,
  f8 17 18 22 40 87 97 102 104, f8 17 18 22 59 71 84 102 110, f8 17 18 40 42 44 55 87 119, f8 17 18 40 63 68 75 87 115
]
private def b2025_14 : List (List ℕ) := [
  f8 17 18 42 46 50 55 90 118, f8 17 18 46 59 68 71 90 115, f8 17 19 22 27 41 58 98 118, f8 17 19 44 58 88 96 98 99,
  f8 17 19 44 74 76 86 99 106, f8 17 19 50 53 88 95 96 102, f8 17 19 50 72 74 83 102 106, f8 17 19 53 68 76 86 95 109,
  f8 17 19 58 68 72 83 98 109, f8 17 21 30 33 59 61 83 119, f8 17 21 30 50 74 75 83 116, f8 17 21 33 36 61 63 86 118,
  f8 17 21 36 44 71 74 86 116, f8 17 22 27 30 87 97 98 107, f8 17 22 27 51 71 84 98 113, f8 17 22 30 31 32 50 107 116,
  f8 17 22 30 59 61 76 107 110, f8 17 22 31 40 41 58 104 116, f8 17 22 40 51 61 76 104 113, f8 17 27 30 33 53 55 87 119,
  f8 17 27 30 56 74 75 87 115, f8 17 27 33 36 55 58 90 118, f8 17 27 36 51 71 74 90 115, f8 17 30 46 50 53 55 96 116,
  f8 17 30 46 56 59 61 96 115, f8 17 31 33 58 88 90 99 104, f8 17 31 33 63 84 86 99 106, f8 17 31 42 50 88 90 95 107,
  f8 17 31 42 56 84 86 95 109, f8 17 31 50 63 72 73 106 107, f8 17 31 56 58 72 73 104 109, f8 17 33 37 53 87 88 102 104,
  f8 17 33 37 59 83 84 102 106, f8 17 33 53 63 68 86 87 112, f8 17 33 58 59 68 83 90 112, f8 17 36 40 44 55 58 96 116,
  f8 17 36 40 51 61 63 96 115, f8 17 37 42 44 87 88 98 107, f8 17 37 42 51 83 84 98 109, f8 17 37 44 59 73 76 106 107,
  f8 17 37 51 53 73 76 104 109, f8 17 42 44 56 74 86 87 112, f8 17 42 50 51 74 83 90 112, f8 17 44 56 58 59 73 96 112,
  f8 17 50 51 53 63 73 96 112, f8 18 19 22 23 38 50 105 117, f8 18 20 57 75 84 93 94 99, f8 18 20 57 79 80 90 97 99,
  f8 18 20 62 71 84 91 93 102, f8 18 20 62 77 79 87 97 102, f8 18 20 68 71 80 90 91 105, f8 18 20 68 75 77 87 94 105,
  f8 18 21 23 39 54 71 78 119, f8 18 21 23 50 63 78 79 117, f8 18 21 29 39 54 75 82 118, f8 18 21 29 44 59 79 82 117,
  f8 18 22 23 34 87 94 104 105, f8 18 22 23 54 71 80 105 110, f8 18 22 32 34 35 65 94 118, f8 18 22 34 57 59 84 94 114,
  f8 18 22 35 38 40 65 97 117, f8 18 22 40 54 57 80 97 114, f8 18 23 34 39 42 60 87 119, f8 18 23 34 62 63 79 87 115,
  f8 18 23 42 46 50 60 93 117, f8 18 23 46 54 62 71 93 115, f8 18 29 34 39 42 65 90 118, f8 18 29 34 57 59 79 90 115,
  f8 18 29 40 42 44 65 93 117, f8 18 29 40 54 57 75 93 115, f8 18 32 44 65 92 93 94 99, f8 18 32 44 79 80 82 99 103,
  f8 18 32 50 60 91 92 93 102, f8 18 32 50 77 78 79 102 103, f8 18 32 60 68 80 82 91 109, f8 18 32 65 68 77 78 94 109,
  f8 18 38 39 65 90 92 97 99, f8 18 38 39 75 82 84 99 103, f8 18 38 50 55 90 91 92 105, f8 18 38 50 73 75 77 103 105,
  f8 18 38 55 62 82 84 91 109, f8 18 38 62 65 73 77 97 109, f8 18 39 43 60 87 92 97 102, f8 18 39 43 71 78 84 102 103,
  f8 18 39 60 68 75 82 87 111, f8 18 39 65 68 71 78 90 111, f8 18 43 44 55 87 92 94 105, f8 18 43 44 71 73 80 103 105,
  f8 18 43 55 57 78 84 94 109, f8 18 43 57 60 73 80 97 109, f8 18 44 55 62 79 82 87 111, f8 18 44 62 65 71 73 93 111,
  f8 18 50 55 57 78 79 90 111, f8 18 50 57 60 73 75 93 111, f8 19 20 41 53 57 66 67 119, f8 19 20 41 58 62 67 70 118,
  f8 19 20 47 48 57 61 72 119, f8 19 20 47 58 68 70 72 117, f8 19 20 48 52 61 62 76 118, f8 19 20 52 53 66 68 76 117
]
private def b2025_15 : List (List ℕ) := [
  f8 19 22 23 27 47 58 101 117, f8 19 22 32 47 81 100 101 102, f8 19 22 32 64 66 89 102 108, f8 19 22 38 41 81 98 100 105,
  f8 19 22 38 61 64 86 105 108, f8 19 22 41 57 66 89 98 111, f8 19 22 47 57 61 86 101 111, f8 19 23 39 58 85 96 99 101,
  f8 19 23 39 69 76 89 99 106, f8 19 23 48 50 85 95 96 105, f8 19 23 48 62 76 89 95 109, f8 19 23 50 67 69 83 105 106,
  f8 19 23 58 62 67 83 101 109, f8 19 28 32 44 64 66 67 119, f8 19 28 32 50 67 69 70 118, f8 19 28 38 39 61 64 72 119,
  f8 19 28 38 50 70 72 74 117, f8 19 28 39 43 61 69 76 118, f8 19 28 43 44 66 74 76 117, f8 19 29 39 53 81 96 101 102,
  f8 19 29 39 64 72 89 102 106, f8 19 29 44 48 81 96 98 105, f8 19 29 44 64 67 86 105 106, f8 19 29 48 57 72 89 98 109,
  f8 19 29 53 57 67 86 101 109, f8 19 32 44 47 48 49 81 119, f8 19 32 47 68 69 70 81 115, f8 19 32 48 49 50 52 85 118,
  f8 19 32 52 64 66 68 85 115, f8 19 38 39 41 49 53 81 119, f8 19 38 41 62 70 74 81 115, f8 19 38 49 50 52 53 88 117,
  f8 19 38 52 61 62 64 88 115, f8 19 39 41 43 49 58 85 118, f8 19 39 53 68 69 76 81 114, f8 19 39 58 64 68 72 85 114,
  f8 19 41 43 57 66 74 85 115, f8 19 43 44 47 49 58 88 117, f8 19 43 47 57 61 69 88 115, f8 19 44 48 62 74 76 81 114,
  f8 19 44 58 62 64 67 88 114, f8 19 48 50 57 72 74 85 114, f8 19 50 53 57 67 69 88 114, f8 20 24 51 70 84 94 96 99,
  f8 20 24 51 76 79 90 99 100, f8 20 24 56 66 84 91 96 102, f8 20 24 56 72 79 87 100 102, f8 20 24 66 68 76 90 91 107,
  f8 20 24 68 70 72 87 94 107, f8 20 25 35 51 53 67 71 119, f8 20 25 35 56 58 67 75 118, f8 20 25 42 47 51 61 77 119,
  f8 20 25 42 52 56 61 80 118, f8 20 25 47 58 68 75 77 116, f8 20 25 52 53 68 71 80 116, f8 20 30 45 70 80 96 97 99,
  f8 20 30 45 75 76 93 99 100, f8 20 30 56 61 80 91 96 105, f8 20 30 56 67 75 87 100 105, f8 20 30 61 62 76 91 93 107,
  f8 20 30 62 67 70 87 97 107, f8 20 31 35 45 48 71 72 119, f8 20 31 35 56 58 72 79 117, f8 20 31 41 42 45 66 77 119,
  f8 20 31 41 58 62 77 79 116, f8 20 31 42 52 56 66 84 117, f8 20 31 48 52 62 71 84 116, f8 20 35 37 45 48 75 76 118,
  f8 20 35 37 51 53 76 79 117, f8 20 36 45 66 77 96 97 102, f8 20 36 45 71 72 93 100 102, f8 20 36 51 61 77 94 96 105,
  f8 20 36 51 67 71 90 100 105, f8 20 36 57 61 72 93 94 107, f8 20 36 57 66 67 90 97 107, f8 20 37 41 42 45 70 80 118,
  f8 20 37 41 53 57 79 80 116, f8 20 37 42 47 51 70 84 117, f8 20 37 47 48 57 75 84 116, f8 20 45 66 68 75 76 77 113,
  f8 20 45 68 70 71 72 80 113, f8 20 51 61 62 76 77 79 113, f8 20 51 62 67 70 71 84 113, f8 20 56 57 61 72 79 80 113,
  f8 20 56 57 66 67 75 84 113, f8 21 23 24 33 54 66 83 119, f8 21 23 24 50 69 79 83 116, f8 21 23 33 36 63 66 89 117,
  f8 21 23 36 39 69 71 89 116, f8 21 24 29 33 54 70 86 118, f8 21 24 29 44 64 79 86 116, f8 21 29 30 33 59 70 89 117,
  f8 21 29 30 39 64 75 89 116, f8 21 35 64 75 88 89 94 95, f8 21 35 64 79 85 86 95 97, f8 21 35 69 71 88 89 91 98,
  f8 21 35 69 79 81 83 97 98, f8 21 35 71 74 85 86 91 101, f8 21 35 74 75 81 83 94 101, f8 21 41 59 70 89 92 94 95
]
private def b2025_16 : List (List ℕ) := [
  f8 21 41 59 79 82 85 95 100, f8 21 41 63 66 89 91 92 98, f8 21 41 63 78 79 81 98 100, f8 21 41 66 74 82 85 91 104,
  f8 21 41 70 74 78 81 94 104, f8 21 47 54 70 86 92 95 97, f8 21 47 54 75 82 88 95 100, f8 21 47 61 63 86 91 92 101,
  f8 21 47 61 69 82 88 91 104, f8 21 47 63 73 75 81 100 101, f8 21 47 69 70 73 81 97 104, f8 21 52 54 66 83 92 97 98,
  f8 21 52 54 71 78 88 98 100, f8 21 52 59 61 83 92 94 101, f8 21 52 59 71 73 85 100 101, f8 21 52 61 64 78 88 94 104,
  f8 21 52 64 66 73 85 97 104, f8 21 54 66 74 75 82 83 108, f8 21 54 70 71 74 78 86 108, f8 21 59 61 69 79 82 83 108,
  f8 21 59 69 70 71 73 89 108, f8 21 61 63 64 78 79 86 108, f8 21 63 64 66 73 75 89 108, f8 22 23 24 25 38 50 107 116,
  f8 22 23 24 27 87 94 101 107, f8 22 23 24 54 66 76 107 110, f8 22 23 25 34 47 58 104 116, f8 22 23 27 45 71 80 101 113,
  f8 22 23 34 45 66 76 104 113, f8 22 24 26 27 41 65 94 118, f8 22 24 27 51 64 84 94 114, f8 22 24 38 40 41 65 100 116,
  f8 22 24 40 51 54 76 100 114, f8 22 25 26 47 81 97 102 104, f8 22 25 26 59 71 89 102 108, f8 22 25 35 38 81 97 98 107,
  f8 22 25 35 51 71 89 98 111, f8 22 25 38 59 61 82 107 108, f8 22 25 47 51 61 82 104 111, f8 22 26 27 30 47 65 97 117,
  f8 22 26 31 41 81 94 104 105, f8 22 26 31 54 71 86 105 108, f8 22 26 41 57 59 89 94 112, f8 22 26 47 54 57 86 97 112,
  f8 22 27 30 45 64 80 97 114, f8 22 30 32 34 47 65 100 116, f8 22 30 34 45 59 76 100 114, f8 22 31 32 35 81 94 101 107,
  f8 22 31 32 54 66 82 107 108, f8 22 31 35 45 71 86 101 111, f8 22 31 41 45 66 82 104 111, f8 22 32 35 51 64 89 94 112,
  f8 22 32 47 51 54 82 100 112, f8 22 35 38 45 64 86 97 112, f8 22 38 41 45 59 82 100 112, f8 23 24 27 33 48 60 87 119,
  f8 23 24 27 56 69 79 87 115, f8 23 24 46 48 50 60 96 116, f8 23 24 46 54 56 66 96 115, f8 23 25 33 58 85 93 99 104,
  f8 23 25 33 63 80 89 99 106, f8 23 25 42 50 85 93 95 107, f8 23 25 42 56 80 89 95 109, f8 23 25 50 63 67 78 106 107,
  f8 23 25 56 58 67 78 104 109, f8 23 27 33 36 58 60 93 117, f8 23 27 36 45 69 71 93 115, f8 23 33 37 48 85 87 104 105,
  f8 23 33 37 54 80 83 105 106, f8 23 33 48 62 63 87 89 112, f8 23 33 54 58 62 83 93 112, f8 23 34 36 39 58 60 96 116,
  f8 23 34 36 45 63 66 96 115, f8 23 37 39 42 85 87 101 107, f8 23 37 39 54 76 78 106 107, f8 23 37 42 45 80 83 101 109,
  f8 23 37 45 48 76 78 104 109, f8 23 39 42 56 69 87 89 112, f8 23 39 54 56 58 78 96 112, f8 23 42 45 50 69 83 93 112,
  f8 23 45 48 50 63 78 96 112, f8 24 26 44 65 88 94 96 99, f8 24 26 44 76 79 86 99 103, f8 24 26 50 60 88 91 96 102,
  f8 24 26 50 72 79 83 102 103, f8 24 26 60 68 76 86 91 109, f8 24 26 65 68 72 83 94 109, f8 24 27 29 33 48 65 90 118,
  f8 24 27 29 51 64 79 90 115, f8 24 29 40 44 48 65 96 116, f8 24 29 40 51 54 70 96 115, f8 24 33 38 65 88 90 99 100,
  f8 24 33 38 70 84 86 99 103, f8 24 33 43 60 87 88 100 102, f8 24 33 43 66 83 84 102 103, f8 24 33 60 68 70 86 87 111,
  f8 24 33 65 66 68 83 90 111, f8 24 38 49 50 88 90 91 107, f8 24 38 49 56 84 86 91 109, f8 24 38 50 70 72 73 103 107
]
private def b2025_17 : List (List ℕ) := [
  f8 24 38 56 65 72 73 100 109, f8 24 43 44 49 87 88 94 107, f8 24 43 44 66 73 76 103 107, f8 24 43 49 51 83 84 94 109,
  f8 24 43 51 60 73 76 100 109, f8 24 44 49 56 79 86 87 111, f8 24 44 56 65 66 73 96 111, f8 24 49 50 51 79 83 90 111,
  f8 24 50 51 60 70 73 96 111, f8 25 26 28 44 59 67 71 119, f8 25 26 28 50 63 67 75 118, f8 25 26 42 44 47 55 81 119,
  f8 25 26 42 50 52 55 85 118, f8 25 26 47 63 68 75 81 115, f8 25 26 52 59 68 71 85 115, f8 25 28 33 38 59 61 77 119,
  f8 25 28 33 43 61 63 80 118, f8 25 28 38 50 74 75 77 116, f8 25 28 43 44 71 74 80 116, f8 25 29 33 53 81 93 102 104,
  f8 25 29 33 59 77 89 102 106, f8 25 29 42 44 81 93 98 107, f8 25 29 42 51 77 89 98 109, f8 25 29 44 59 67 82 106 107,
  f8 25 29 51 53 67 82 104 109, f8 25 33 35 38 53 55 81 119, f8 25 33 35 43 55 58 85 118, f8 25 33 53 63 68 80 81 114,
  f8 25 33 58 59 68 77 85 114, f8 25 35 38 56 74 75 81 115, f8 25 35 43 51 71 74 85 115, f8 25 38 50 52 53 55 92 116,
  f8 25 38 52 56 59 61 92 115, f8 25 42 44 56 74 80 81 114, f8 25 42 50 51 74 77 85 114, f8 25 43 44 47 55 58 92 116,
  f8 25 43 47 51 61 63 92 115, f8 25 44 56 58 59 67 92 114, f8 25 50 51 53 63 67 92 114, f8 26 28 31 39 54 71 72 119,
  f8 26 28 31 50 63 72 79 117, f8 26 28 37 39 54 75 76 118, f8 26 28 37 44 59 76 79 117, f8 26 30 39 65 85 96 97 99,
  f8 26 30 39 75 76 89 99 103, f8 26 30 50 55 85 91 96 105, f8 26 30 50 67 75 83 103 105, f8 26 30 55 62 76 89 91 109,
  f8 26 30 62 65 67 83 97 109, f8 26 31 39 41 42 60 81 119, f8 26 31 41 62 63 79 81 115, f8 26 31 42 50 52 60 88 117,
  f8 26 31 52 54 62 71 88 115, f8 26 36 39 60 81 96 97 102, f8 26 36 39 71 72 89 102 103, f8 26 36 44 55 81 94 96 105,
  f8 26 36 44 67 71 86 103 105, f8 26 36 55 57 72 89 94 109, f8 26 36 57 60 67 86 97 109, f8 26 37 39 41 42 65 85 118,
  f8 26 37 41 57 59 79 85 115, f8 26 37 42 44 47 65 88 117, f8 26 37 47 54 57 75 88 115, f8 26 39 60 68 75 76 81 113,
  f8 26 39 65 68 71 72 85 113, f8 26 44 55 62 76 79 81 113, f8 26 44 62 65 67 71 88 113, f8 26 50 55 57 72 79 85 113,
  f8 26 50 57 60 67 75 88 113, f8 27 28 64 75 84 93 94 95, f8 27 28 64 79 80 90 95 97, f8 27 28 69 71 84 91 93 98,
  f8 27 28 69 77 79 87 97 98, f8 27 28 71 74 80 90 91 101, f8 27 28 74 75 77 87 94 101, f8 27 29 30 33 53 65 93 117,
  f8 27 29 30 45 64 75 93 115, f8 27 41 53 65 92 93 94 95, f8 27 41 53 79 80 82 95 103, f8 27 41 58 60 91 92 93 98,
  f8 27 41 58 77 78 79 98 103, f8 27 41 60 74 80 82 91 106, f8 27 41 65 74 77 78 94 106, f8 27 47 48 65 90 92 95 97,
  f8 27 47 48 75 82 84 95 103, f8 27 47 55 58 90 91 92 101, f8 27 47 55 69 82 84 91 106, f8 27 47 58 73 75 77 101 103,
  f8 27 47 65 69 73 77 97 106, f8 27 48 52 60 87 92 97 98, f8 27 48 52 71 78 84 98 103, f8 27 48 60 74 75 82 87 108,
  f8 27 48 65 71 74 78 90 108, f8 27 52 53 55 87 92 94 101, f8 27 52 53 71 73 80 101 103, f8 27 52 55 64 78 84 94 106,
  f8 27 52 60 64 73 80 97 106, f8 27 53 55 69 79 82 87 108, f8 27 53 65 69 71 73 93 108, f8 27 55 58 64 78 79 90 108
]
private def b2025_18 : List (List ℕ) := [
  f8 27 58 60 64 73 75 93 108, f8 28 31 32 33 54 66 77 119, f8 28 31 32 50 69 77 79 116, f8 28 31 33 43 63 66 84 117,
  f8 28 31 39 43 69 71 84 116, f8 28 32 33 37 54 70 80 118, f8 28 32 37 44 64 79 80 116, f8 28 33 37 38 59 70 84 117,
  f8 28 34 59 70 84 94 95 96, f8 28 34 59 76 79 90 95 100, f8 28 34 63 66 84 91 96 98, f8 28 34 63 72 79 87 98 100,
  f8 28 34 66 74 76 90 91 104, f8 28 34 70 72 74 87 94 104, f8 28 37 38 39 64 75 84 116, f8 28 40 54 70 80 95 96 97,
  f8 28 40 54 75 76 93 95 100, f8 28 40 61 63 80 91 96 101, f8 28 40 61 69 76 91 93 104, f8 28 40 63 67 75 87 100 101,
  f8 28 40 67 69 70 87 97 104, f8 28 46 54 66 77 96 97 98, f8 28 46 54 71 72 93 98 100, f8 28 46 59 61 77 94 96 101,
  f8 28 46 59 67 71 90 100 101, f8 28 46 61 64 72 93 94 104, f8 28 46 64 66 67 90 97 104, f8 28 54 66 74 75 76 77 110,
  f8 28 54 70 71 72 74 80 110, f8 28 59 61 69 76 77 79 110, f8 28 59 67 69 70 71 84 110, f8 28 61 63 64 72 79 80 110,
  f8 28 63 64 66 67 75 84 110, f8 29 30 34 39 53 65 96 116, f8 29 30 34 45 59 70 96 115, f8 29 31 33 48 81 90 104 105,
  f8 29 31 33 54 77 86 105 106, f8 29 31 39 42 81 90 101 107, f8 29 31 39 54 72 82 106 107, f8 29 31 42 45 77 86 101 109,
  f8 29 31 45 48 72 82 104 109, f8 29 33 48 57 59 89 90 112, f8 29 33 53 54 57 86 93 112, f8 29 39 42 51 64 89 90 112,
  f8 29 39 51 53 54 82 96 112, f8 29 42 44 45 64 86 93 112, f8 29 44 45 48 59 82 96 112, f8 30 32 33 65 85 93 99 100,
  f8 30 32 33 70 80 89 99 103, f8 30 32 49 50 85 91 93 107, f8 30 32 49 56 80 89 91 109, f8 30 32 50 67 70 78 103 107,
  f8 30 32 56 65 67 78 100 109, f8 30 33 43 55 85 87 100 105, f8 30 33 43 61 80 83 103 105, f8 30 33 55 62 70 87 89 111,
  f8 30 33 61 62 65 83 93 111, f8 30 39 43 49 85 87 97 107, f8 30 39 43 61 76 78 103 107, f8 30 39 49 56 75 87 89 111,
  f8 30 39 56 61 65 78 96 111, f8 30 43 45 49 80 83 97 109, f8 30 43 45 55 76 78 100 109, f8 30 45 49 50 75 83 93 111,
  f8 30 45 50 55 70 78 96 111, f8 31 32 33 35 48 60 81 119, f8 31 32 35 56 69 79 81 115, f8 31 32 48 50 52 60 92 116,
  f8 31 32 52 54 56 66 92 115, f8 31 33 35 43 58 60 88 117, f8 31 33 48 62 63 81 84 114, f8 31 33 54 58 62 77 88 114,
  f8 31 35 43 45 69 71 88 115, f8 31 39 41 43 58 60 92 116, f8 31 39 42 56 69 81 84 114, f8 31 39 54 56 58 72 92 114,
  f8 31 41 43 45 63 66 92 115, f8 31 42 45 50 69 77 88 114, f8 31 45 48 50 63 72 92 114, f8 32 33 35 37 48 65 85 118,
  f8 32 33 36 60 81 93 100 102, f8 32 33 36 66 77 89 102 103, f8 32 33 60 68 70 80 81 113, f8 32 33 65 66 68 77 85 113,
  f8 32 35 37 51 64 79 85 115, f8 32 36 44 49 81 93 94 107, f8 32 36 44 66 67 82 103 107, f8 32 36 49 51 77 89 94 109,
  f8 32 36 51 60 67 82 100 109, f8 32 37 44 47 48 65 92 116, f8 32 37 47 51 54 70 92 115, f8 32 44 49 56 79 80 81 113,
  f8 32 44 56 65 66 67 92 113, f8 32 49 50 51 77 79 85 113, f8 32 50 51 60 67 70 92 113, f8 33 35 37 38 53 65 88 117,
  f8 33 36 38 55 81 90 100 105, f8 33 36 38 61 77 86 103 105, f8 33 36 55 57 66 89 90 111, f8 33 36 57 60 61 86 93 111
]
private def b2025_19 : List (List ℕ) := [
  f8 33 37 48 57 59 84 85 114, f8 33 37 53 54 57 80 88 114, f8 33 38 55 62 70 81 84 113, f8 33 38 61 62 65 77 88 113,
  f8 33 43 55 57 66 84 85 113, f8 33 43 57 60 61 80 88 113, f8 34 35 53 65 88 94 95 96, f8 34 35 53 76 79 86 95 103,
  f8 34 35 58 60 88 91 96 98, f8 34 35 58 72 79 83 98 103, f8 34 35 60 74 76 86 91 106, f8 34 35 65 72 74 83 94 106,
  f8 34 42 47 65 88 90 95 100, f8 34 42 47 70 84 86 95 103, f8 34 42 52 60 87 88 98 100, f8 34 42 52 66 83 84 98 103,
  f8 34 42 60 70 74 86 87 108, f8 34 42 65 66 74 83 90 108, f8 34 47 49 58 88 90 91 104, f8 34 47 49 63 84 86 91 106,
  f8 34 47 58 70 72 73 103 104, f8 34 47 63 65 72 73 100 106, f8 34 49 52 53 87 88 94 104, f8 34 49 52 59 83 84 94 106,
  f8 34 49 53 63 79 86 87 108, f8 34 49 58 59 79 83 90 108, f8 34 52 53 66 73 76 103 104, f8 34 52 59 60 73 76 100 106,
  f8 34 53 63 65 66 73 96 108, f8 34 58 59 60 70 73 96 108, f8 35 37 38 45 64 75 88 115, f8 35 40 48 65 85 95 96 97,
  f8 35 40 48 75 76 89 95 103, f8 35 40 55 58 85 91 96 101, f8 35 40 55 69 76 89 91 106, f8 35 40 58 67 75 83 101 103,
  f8 35 40 65 67 69 83 97 106, f8 35 46 48 60 81 96 97 98, f8 35 46 48 71 72 89 98 103, f8 35 46 53 55 81 94 96 101,
  f8 35 46 53 67 71 86 101 103, f8 35 46 55 64 72 89 94 106, f8 35 46 60 64 67 86 97 106, f8 35 48 60 74 75 76 81 110,
  f8 35 48 65 71 72 74 85 110, f8 35 53 55 69 76 79 81 110, f8 35 53 65 67 69 71 88 110, f8 35 55 58 64 72 79 85 110,
  f8 35 58 60 64 67 75 88 110, f8 36 38 39 49 81 90 97 107, f8 36 38 39 61 72 82 103 107, f8 36 38 45 49 77 86 97 109,
  f8 36 38 45 55 72 82 100 109, f8 36 39 49 51 71 89 90 111, f8 36 39 51 60 61 82 96 111, f8 36 44 45 49 71 86 93 111,
  f8 36 44 45 55 66 82 96 111, f8 37 38 39 41 53 65 92 116, f8 37 38 41 45 59 70 92 115, f8 37 39 42 51 64 84 85 114,
  f8 37 39 51 53 54 76 92 114, f8 37 42 44 45 64 80 88 114, f8 37 44 45 48 59 76 92 114, f8 38 39 49 56 75 81 84 113,
  f8 38 39 56 61 65 72 92 113, f8 38 45 49 50 75 77 88 113, f8 38 45 50 55 70 72 92 113, f8 39 43 49 51 71 84 85 113,
  f8 39 43 51 60 61 76 92 113, f8 40 41 42 65 85 93 95 100, f8 40 41 42 70 80 89 95 103, f8 40 41 49 58 85 91 93 104,
  f8 40 41 49 63 80 89 91 106, f8 40 41 58 67 70 78 103 104, f8 40 41 63 65 67 78 100 106, f8 40 42 52 55 85 87 100 101,
  f8 40 42 52 61 80 83 101 103, f8 40 42 55 69 70 87 89 108, f8 40 42 61 65 69 83 93 108, f8 40 48 49 52 85 87 97 104,
  f8 40 48 49 63 75 87 89 108, f8 40 48 52 61 76 78 103 104, f8 40 48 61 63 65 78 96 108, f8 40 49 52 54 80 83 97 106,
  f8 40 49 54 58 75 83 93 108, f8 40 52 54 55 76 78 100 106, f8 40 54 55 58 70 78 96 108, f8 41 42 46 60 81 93 98 100,
  f8 41 42 46 66 77 89 98 103, f8 41 42 60 70 74 80 81 110, f8 41 42 65 66 74 77 85 110, f8 41 46 49 53 81 93 94 104,
  f8 41 46 49 59 77 89 94 106, f8 41 46 53 66 67 82 103 104, f8 41 46 59 60 67 82 100 106, f8 41 49 53 63 79 80 81 110,
  f8 41 49 58 59 77 79 85 110, f8 41 53 63 65 66 67 92 110, f8 41 58 59 60 67 70 92 110, f8 42 46 47 55 81 90 100 101
]
private def b2025_20 : List (List ℕ) := [
  f8 42 46 47 61 77 86 101 103, f8 42 46 55 64 66 89 90 108, f8 42 46 60 61 64 86 93 108, f8 42 47 55 69 70 81 84 110,
  f8 42 47 61 65 69 77 88 110, f8 42 52 55 64 66 84 85 110, f8 42 52 60 61 64 80 88 110, f8 43 44 45 49 71 80 88 113,
  f8 43 44 45 55 66 76 92 113, f8 46 47 48 49 81 90 97 104, f8 46 47 48 61 72 82 103 104, f8 46 47 49 54 77 86 97 106,
  f8 46 47 54 55 72 82 100 106, f8 46 48 49 59 71 89 90 108, f8 46 48 59 60 61 82 96 108, f8 46 49 53 54 71 86 93 108,
  f8 46 53 54 55 66 82 96 108, f8 47 48 49 63 75 81 84 110, f8 47 48 61 63 65 72 92 110, f8 47 49 54 58 75 77 88 110,
  f8 47 54 55 58 70 72 92 110, f8 48 49 52 59 71 84 85 110, f8 48 52 59 60 61 76 92 110, f8 49 52 53 54 71 80 88 110,
  f8 52 53 54 55 66 76 92 110
]

/-- The `2025` orthogonal `8`-bases of `E_8`'s `120` root lines (sorted `8`-tuples in `Fin 120`). DATA. -/
def bases2025List : List (List ℕ) :=
  b2025_00 ++ b2025_01 ++ b2025_02 ++ b2025_03 ++ b2025_04 ++ b2025_05 ++ b2025_06 ++ b2025_07 ++ b2025_08 ++ b2025_09 ++ b2025_10 ++ b2025_11 ++ b2025_12 ++ b2025_13 ++ b2025_14 ++ b2025_15 ++ b2025_16 ++ b2025_17 ++ b2025_18 ++ b2025_19 ++ b2025_20

/-- The `r`-th orthogonal `8`-basis (`Fin 2025 → Fin 8 → Fin 120`). -/
def bases2025 (r : Fin 2025) (k : Fin 8) : Fin 120 :=
  ⟨(bases2025List.getD r.1 []).getD k.1 0 % 120, Nat.mod_lt _ (by decide)⟩

private def baseOrthoBool (b : List ℕ) : Bool :=
  match b with
  | [a0, a1, a2, a3, a4, a5, a6, a7] =>
      decide (a0 < a1) && decide (a1 < a2) && decide (a2 < a3) && decide (a3 < a4) &&
      decide (a4 < a5) && decide (a5 < a6) && decide (a6 < a7) && decide (a7 < 120) &&
      let m0 := btreeGet 0 orthTree a0
      let m1 := btreeGet 0 orthTree a1
      let m2 := btreeGet 0 orthTree a2
      let m3 := btreeGet 0 orthTree a3
      let m4 := btreeGet 0 orthTree a4
      let m5 := btreeGet 0 orthTree a5
      let m6 := btreeGet 0 orthTree a6
      m0.testBit a1 && m0.testBit a2 && m0.testBit a3 && m0.testBit a4 && m0.testBit a5 && m0.testBit a6 && m0.testBit a7 &&
      m1.testBit a2 && m1.testBit a3 && m1.testBit a4 && m1.testBit a5 && m1.testBit a6 && m1.testBit a7 &&
      m2.testBit a3 && m2.testBit a4 && m2.testBit a5 && m2.testBit a6 && m2.testBit a7 &&
      m3.testBit a4 && m3.testBit a5 && m3.testBit a6 && m3.testBit a7 &&
      m4.testBit a5 && m4.testBit a6 && m4.testBit a7 &&
      m5.testBit a6 && m5.testBit a7 &&
      m6.testBit a7
  | _ => false

private theorem bases2025List_length : bases2025List.length = 2025 := by decide +kernel
private theorem bases2025List_ortho_ok : (bases2025List.all baseOrthoBool) = true := by decide +kernel
private theorem bases2025List_lex_ok : isLexChain bases2025List = true := by decide +kernel
private theorem bases2025List_tally_ok : tallyAll2048 bases2025List = target135_2048 := by decide +kernel

private lemma baseOrthoBool_props {b : List ℕ} (hb : baseOrthoBool b = true) :
    b.length = 8 ∧
    b.Nodup ∧
    (∀ x ∈ b, x < 120) ∧
    (∀ i j : Fin 8, i < j → b.getD i.1 0 < b.getD j.1 0) ∧
    (∀ i j : Fin 8, i < j → (orthMasks.getD (b.getD i.1 0) 0).testBit (b.getD j.1 0) = true) := by
  rcases b with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [baseOrthoBool] at hb; done)
  simp only [baseOrthoBool, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hb
  rcases hb with ⟨h01, h12, h23, h34, h45, h56, h67, h7lt,
    t01, t02, t03, t04, t05, t06, t07,
    t12, t13, t14, t15, t16, t17,
    t23, t24, t25, t26, t27,
    t34, t35, t36, t37,
    t45, t46, t47,
    t56, t57,
    t67⟩
  have hlt_step : ∀ k : ℕ, k < 7 →
      ([a0, a1, a2, a3, a4, a5, a6, a7] : List ℕ).getD k 0 <
        ([a0, a1, a2, a3, a4, a5, a6, a7] : List ℕ).getD (k + 1) 0 := by
    intro k hk
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h67
    · omega
  have hmono_nat : ∀ d i : ℕ, i + (d + 1) < 8 →
      ([a0, a1, a2, a3, a4, a5, a6, a7] : List ℕ).getD i 0 <
        ([a0, a1, a2, a3, a4, a5, a6, a7] : List ℕ).getD (i + d + 1) 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact hlt_step i (by omega)
    | succ d ih =>
      intro i hi
      exact lt_trans (ih i (by omega)) (hlt_step (i + d + 1) (by omega))
  have hmono : ∀ i j : Fin 8, i < j →
      ([a0, a1, a2, a3, a4, a5, a6, a7] : List ℕ).getD i.1 0 <
        ([a0, a1, a2, a3, a4, a5, a6, a7] : List ℕ).getD j.1 0 := by
    intro i j hij
    have hlt_ij : i.1 < j.1 := hij
    obtain ⟨d, hd⟩ : ∃ d, j.1 = i.1 + d + 1 := ⟨j.1 - i.1 - 1, by omega⟩
    rw [hd]
    exact hmono_nat d i.1 (by omega)
  have h0lt : a0 < 120 := Nat.lt_trans (hmono 0 7 (by decide)) h7lt
  have h1lt : a1 < 120 := Nat.lt_trans (hmono 1 7 (by decide)) h7lt
  have h2lt : a2 < 120 := Nat.lt_trans (hmono 2 7 (by decide)) h7lt
  have h3lt : a3 < 120 := Nat.lt_trans (hmono 3 7 (by decide)) h7lt
  have h4lt : a4 < 120 := Nat.lt_trans (hmono 4 7 (by decide)) h7lt
  have h5lt : a5 < 120 := Nat.lt_trans (hmono 5 7 (by decide)) h7lt
  have h6lt : a6 < 120 := Nat.lt_trans (hmono 6 7 (by decide)) h7lt
  rw [orthTree_eq ⟨a0, h0lt⟩] at t01 t02 t03 t04 t05 t06 t07
  rw [orthTree_eq ⟨a1, h1lt⟩] at t12 t13 t14 t15 t16 t17
  rw [orthTree_eq ⟨a2, h2lt⟩] at t23 t24 t25 t26 t27
  rw [orthTree_eq ⟨a3, h3lt⟩] at t34 t35 t36 t37
  rw [orthTree_eq ⟨a4, h4lt⟩] at t45 t46 t47
  rw [orthTree_eq ⟨a5, h5lt⟩] at t56 t57
  rw [orthTree_eq ⟨a6, h6lt⟩] at t67
  have hnd : ([a0, a1, a2, a3, a4, a5, a6, a7] : List ℕ).Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hlt_j
    have hj8 : j < 8 := hlt_j
    have hi8 : i < 8 := lt_trans hij hj8
    have hlt_get := hmono ⟨i, hi8⟩ ⟨j, hj8⟩ hij
    rw [List.getD_eq_getElem _ _ hi8, List.getD_eq_getElem _ _ hj8] at hlt_get
    dsimp only at hlt_get
    rw [List.getElem?_eq_getElem hi8, List.getElem?_eq_getElem hj8]
    intro heq
    have hv := Option.some.inj heq
    omega
  refine ⟨rfl, hnd, ?_, hmono, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0lt
    · exact h1lt
    · exact h2lt
    · exact h3lt
    · exact h4lt
    · exact h5lt
    · exact h6lt
    · exact h7lt
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

private theorem bases2025List_getD_mem (r : Fin 2025) :
    bases2025List.getD r.1 [] ∈ bases2025List := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [bases2025List_length]; exact r.isLt)]
  exact List.getElem_mem _

private theorem bases2025List_getD_props (r : Fin 2025) :
    (bases2025List.getD r.1 []).length = 8 ∧
    (bases2025List.getD r.1 []).Nodup ∧
    (∀ x ∈ bases2025List.getD r.1 [], x < 120) ∧
    (∀ i j : Fin 8, i < j →
      (bases2025List.getD r.1 []).getD i.1 0 < (bases2025List.getD r.1 []).getD j.1 0) ∧
    (∀ i j : Fin 8, i < j →
      (orthMasks.getD ((bases2025List.getD r.1 []).getD i.1 0) 0).testBit
        ((bases2025List.getD r.1 []).getD j.1 0) = true) :=
  baseOrthoBool_props (List.all_eq_true.mp bases2025List_ortho_ok _ (bases2025List_getD_mem r))

private lemma bases2025_val_eq (r : Fin 2025) (k : Fin 8) :
    (bases2025 r k).1 = (bases2025List.getD r.1 []).getD k.1 0 := by
  have hp := bases2025List_getD_props r
  have hk : k.1 < (bases2025List.getD r.1 []).length := by rw [hp.1]; exact k.isLt
  have hmem : (bases2025List.getD r.1 []).getD k.1 0 ∈ bases2025List.getD r.1 [] := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  exact Nat.mod_eq_of_lt (hp.2.2.1 _ hmem)

/-- Every entry in `bases2025` is strictly increasing (`8` distinct lines per basis). -/
theorem bases2025_strictMono (r : Fin 2025) : StrictMono (bases2025 r) := by
  intro i j hij
  rw [Fin.lt_def, bases2025_val_eq, bases2025_val_eq]
  exact (bases2025List_getD_props r).2.2.2.1 i j hij

/-- Every `bases2025 r` (`r : Fin 2025`) is a valid `IsE8OrthoBasis`. -/
theorem bases2025_valid (r : Fin 2025) : IsE8OrthoBasis (bases2025 r) := by
  intro a b hab
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have htb := (bases2025List_getD_props r).2.2.2.2 a b hlt
    rw [← bases2025_val_eq r a, ← bases2025_val_eq r b] at htb
    exact (orthMask_testBit_iff (bases2025 r a) (bases2025 r b)).mp htb
  · have htb := (bases2025List_getD_props r).2.2.2.2 b a hgt
    rw [← bases2025_val_eq r b, ← bases2025_val_eq r a] at htb
    rw [pair_comm]
    exact (orthMask_testBit_iff (bases2025 r b) (bases2025 r a)).mp htb

private lemma strictMono_eq_of_image_eq {n : ℕ} {α : Type*} [LinearOrder α]
    {f g : Fin n → α} (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have key : ∀ k : ℕ, ∀ hk : k < n, f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hmem_g : f ⟨k, hk⟩ ∈ Finset.univ.image g := by
          rw [← him]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hmem_g
        have hkm : k ≤ m.1 := by
          by_contra hlt
          have hm_lt : m.1 < k := Nat.lt_of_not_le hlt
          have heq := ih m.1 hm_lt m.isLt
          have hfm : f m < f ⟨k, hk⟩ := hf (Fin.lt_def.mpr hm_lt)
          rw [heq, hm] at hfm
          exact lt_irrefl _ hfm
        have hmem_f : g ⟨k, hk⟩ ∈ Finset.univ.image f := by
          rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
        obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem_f
        have hkp : k ≤ p.1 := by
          by_contra hlt
          have hp_lt : p.1 < k := Nat.lt_of_not_le hlt
          have heq := ih p.1 hp_lt p.isLt
          have hgp : g p < g ⟨k, hk⟩ := hg (Fin.lt_def.mpr hp_lt)
          rw [← heq, hp] at hgp
          exact lt_irrefl _ hgp
        have hle1 : g ⟨k, hk⟩ ≤ f ⟨k, hk⟩ := by
          rw [← hm]; exact hg.monotone (show (⟨k, hk⟩ : Fin n) ≤ m from hkm)
        have hle2 : f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ := by
          rw [← hp]; exact hf.monotone (show (⟨k, hk⟩ : Fin n) ≤ p from hkp)
        exact le_antisymm hle2 hle1
  funext ⟨k, hk⟩
  exact key k hk

/-- All `2025` bases are pairwise distinct as unordered `8`-sets of lines. -/
theorem bases2025_set_injective :
    Function.Injective (fun r : Fin 2025 => Finset.univ.image (bases2025 r)) := by
  intro r s hrs
  dsimp only at hrs
  have hfun : bases2025 r = bases2025 s :=
    strictMono_eq_of_image_eq (bases2025_strictMono r) (bases2025_strictMono s) hrs
  have hr_len := (bases2025List_getD_props r).1
  have hs_len := (bases2025List_getD_props s).1
  have hlist : bases2025List.getD r.1 [] = bases2025List.getD s.1 [] := by
    refine List.ext_getElem (hr_len.trans hs_len.symm) fun k h1 h2 => ?_
    have hk : k < 8 := hr_len ▸ h1
    have hval := congrArg Fin.val (congrFun hfun ⟨k, hk⟩)
    rw [bases2025_val_eq r ⟨k, hk⟩, bases2025_val_eq s ⟨k, hk⟩] at hval
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hval
    exact hval
  have hnd : bases2025List.Nodup := isLexChain_nodup bases2025List bases2025List_lex_ok
  have h1 : bases2025List[r.1]'(by rw [bases2025List_length]; exact r.isLt) =
      bases2025List[s.1]'(by rw [bases2025List_length]; exact s.isLt) := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, bases2025List_length,
      r.isLt, s.isLt] using hlist
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)

/-- Each of the `120` root lines belongs to exactly `135` of the `2025` bases. -/
theorem bases2025_line_count_135 (L : Fin 120) :
    (Finset.univ.filter fun r : Fin 2025 => L ∈ Set.range (bases2025 r)).card = 135 := by
  have hsum : (∑ i ∈ Finset.range 120, (bases2025List.countP fun b => b.contains i) * 2048 ^ i) =
      ∑ i ∈ Finset.range 120, 135 * 2048 ^ i := by
    rw [← target135_2048_eq_sum, ← bases2025List_tally_ok, tallyAll2048, tallyAll2048_eq, zero_add]
    rw [← list_sum_range_swap]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    have hp := baseOrthoBool_props (List.all_eq_true.mp bases2025List_ortho_ok b hb)
    exact (nodup_list_sum_eq_range_sum (fun a => 2048 ^ a) b hp.2.1 hp.2.2.1).symm
  have hlt_cnt : ∀ i < 120, (bases2025List.countP fun b => b.contains i) < 2048 := fun i _ => by
    have hle := List.countP_le_length (p := fun b : List ℕ => b.contains i) (l := bases2025List)
    rw [bases2025List_length] at hle
    omega
  have hcnt135 : (bases2025List.countP fun b => b.contains L.1) = 135 :=
    base_repr_inj 2048 (by omega) 120 _ _ hlt_cnt (fun _ _ => by omega) hsum L.1 L.isLt
  have hmap : bases2025List = (List.finRange 2025).map fun r : Fin 2025 => bases2025List.getD r.1 [] :=
    list_eq_map_finRange [] 2025 bases2025List bases2025List_length
  rw [hmap, List.countP_map] at hcnt135
  rw [List.countP_eq_length_filter] at hcnt135
  rw [list_toFinset_card_filter _ (List.finRange 2025) (List.nodup_finRange 2025)
    (fun r => List.mem_finRange r)] at hcnt135
  rw [← hcnt135]
  refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
  simp only [Function.comp_apply, List.contains_iff_mem, Set.mem_range]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : (bases2025List.getD r.1 []).getD k.1 0 ∈ bases2025List.getD r.1 [] := by
      have hlen : k.1 < (bases2025List.getD r.1 []).length := by
        rw [(bases2025List_getD_props r).1]; exact k.isLt
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    have hv := congrArg Fin.val hk
    rw [bases2025_val_eq r k] at hv
    exact hv ▸ hmem
  · intro hmem
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    have hk8 : k < 8 := (bases2025List_getD_props r).1 ▸ hk
    refine ⟨⟨k, hk8⟩, Fin.ext ?_⟩
    rw [bases2025_val_eq r ⟨k, hk8⟩, List.getD_eq_getElem _ _ hk, hget]

/-! ## §3 The Odd `9`-Basis / `36`-Line Parity Proof & Kochen-Specker No-Coloring -/

/-- Indices into `bases2025` of an odd set of `9` bases covering `36` lines twice each. DATA. -/
def ks9Indices : List ℕ := [753, 755, 1074, 1534, 1742, 1764, 1824, 1866, 1892]

private def ks9BasesList : List (List ℕ) := [

  f8 7 8 11 31 66 90 92 115,
  f8 7 8 16 19 72 85 100 114,
  f8 11 16 35 37 46 53 101 117,
  f8 19 39 53 68 69 76 81 114,
  f8 26 28 37 44 59 76 79 117,
  f8 26 39 65 68 71 72 85 113,
  f8 28 46 59 67 71 90 100 101,
  f8 31 32 35 56 69 79 81 115,
  f8 32 44 56 65 66 67 92 113
]

private def ks9Lines36Nat : List ℕ := [
  7, 8, 11, 16, 19, 26, 28, 31, 32, 35, 37, 39,
  44, 46, 53, 56, 59, 65, 66, 67, 68, 69, 71, 72,
  76, 79, 81, 85, 90, 92, 100, 101, 113, 114, 115, 117
]

/-- The `i`-th basis (`i : Fin 9`) of the `9`-basis parity witness inside `bases2025`. -/
def ks9 (i : Fin 9) : Fin 2025 :=
  ⟨ks9Indices.getD i.1 0 % 2025, Nat.mod_lt _ (by decide)⟩

/-- The `36` distinct lines covered by `ks9` (each covered twice). -/
def ks9Lines36 : List (Fin 120) :=
  ks9Lines36Nat.map fun x => ⟨x % 120, Nat.mod_lt _ (by decide)⟩

private def ks9FastEntries : List (Fin 120) :=
  ks9BasesList.flatMap fun fr =>
    (List.finRange 8).map fun k => ⟨fr.getD k.1 0 % 120, Nat.mod_lt _ (by decide)⟩

/-- All `72` line occurrences across the `9` bases of `ks9`. -/
def ks9Entries : List (Fin 120) :=
  (List.finRange 9).flatMap fun i =>
    (List.finRange 8).map fun k => bases2025 (ks9 i) k

private theorem ks9_indices_eq :
    ks9Indices.map (fun idx => bases2025List.getD idx []) = ks9BasesList := by
  decide +kernel

private theorem ks9_indices_lt : (ks9Indices.all (· < 2025)) = true := by decide +kernel
private theorem ks9_indices_nodup : ks9Indices.Nodup := by decide +kernel
private theorem ks9_indices_len : ks9Indices.length = 9 := by decide +kernel
private theorem ks9Lines36_len : ks9Lines36.length = 36 := by decide +kernel
private theorem ks9Lines36_nodup : ks9Lines36.Nodup := by decide +kernel

private theorem ks9Fast_counts :
    ∀ L : Fin 120, ks9FastEntries.count L = if L ∈ ks9Lines36 then 2 else 0 := by
  decide +kernel

private theorem ks9Entries_eq_fast : ks9Entries = ks9FastEntries := by
  unfold ks9Entries ks9FastEntries
  have hlen : ks9Indices.length = 9 := ks9_indices_len
  have hmap : ks9Indices = (List.finRange 9).map fun i : Fin 9 => ks9Indices.getD i.1 0 :=
    list_eq_map_finRange 0 9 ks9Indices hlen
  have hk9 : ks9BasesList = (List.finRange 9).map fun i : Fin 9 => bases2025List.getD (ks9 i).1 [] := by
    rw [← ks9_indices_eq]
    conv_lhs => rw [hmap]
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have hmem : ks9Indices.getD i.1 0 ∈ ks9Indices := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt)]
      exact List.getElem_mem _
    have hlt := decide_eq_true_eq.mp (List.all_eq_true.mp ks9_indices_lt _ hmem)
    simp only [Function.comp_apply, ks9, Nat.mod_eq_of_lt hlt]
  rw [hk9, list_flatMap_map]
  rfl

/-- The `9` bases of `ks9` are distinct (`ks9` is injective) and cover `36` distinct lines
each exactly twice (and all other `84` lines zero times). -/
theorem ks9_cover_twice_36 :
    Function.Injective ks9 ∧
    ks9Lines36.length = 36 ∧
    ks9Lines36.Nodup ∧
    ∀ L : Fin 120, ks9Entries.count L = if L ∈ ks9Lines36 then 2 else 0 := by
  refine ⟨?_, ks9Lines36_len, ks9Lines36_nodup, fun L => by rw [ks9Entries_eq_fast]; exact ks9Fast_counts L⟩
  intro i j hij
  have hi_mem : ks9Indices.getD i.1 0 ∈ ks9Indices := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ks9_indices_len]; exact i.isLt)]
    exact List.getElem_mem _
  have hj_mem : ks9Indices.getD j.1 0 ∈ ks9Indices := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ks9_indices_len]; exact j.isLt)]
    exact List.getElem_mem _
  have hi_lt := decide_eq_true_eq.mp (List.all_eq_true.mp ks9_indices_lt _ hi_mem)
  have hj_lt := decide_eq_true_eq.mp (List.all_eq_true.mp ks9_indices_lt _ hj_mem)
  have hval := congrArg Fin.val hij
  simp only [ks9, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hval
  have h1 : ks9Indices[i.1]'(by rw [ks9_indices_len]; exact i.isLt) =
      ks9Indices[j.1]'(by rw [ks9_indices_len]; exact j.isLt) := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, ks9_indices_len, i.isLt, j.isLt] using hval
  exact Fin.ext ((List.Nodup.getElem_inj_iff ks9_indices_nodup).mp h1)

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (f : α → List β) :
    ∀ (xs : List α), (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum
  | [] => by simp
  | x :: xs => by simp [list_sum_flatMap f xs]

private lemma list_sum_map_nat_eq_count {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℕ) :
    ∀ (xs : List α), (xs.map g).sum = ∑ L : α, xs.count L * g L
  | [] => by simp
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, list_sum_map_nat_eq_count g xs]
      have hcnt : ∀ L : α, (x :: xs).count L * g L =
          (if L = x then g x else 0) + xs.count L * g L := by
        intro L
        by_cases hLx : L = x
        · subst hLx; simp [List.count_cons_self, add_mul, add_comm]
        · simp [List.count_cons_of_ne (Ne.symm hLx), hLx]
      simp_rw [hcnt, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro L _ hLx; simp [hLx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- **Parity identity for the `9`-basis cover:** summing any `0/1` colouring `c` over the `9`
bases equals `2` times its sum over the `36` covered lines. -/
theorem ks9_parity_sum (c : Fin 120 → Bool) :
    (∑ i : Fin 9, ∑ k : Fin 8, if c (bases2025 (ks9 i) k) = true then (1 : ℕ) else 0) =
      2 * ∑ L ∈ ks9Lines36.toFinset, if c L = true then (1 : ℕ) else 0 := by
  let g : Fin 120 → ℕ := fun L => if c L = true then 1 else 0
  have hleft : (ks9Entries.map g).sum =
      ∑ i : Fin 9, ∑ k : Fin 8, g (bases2025 (ks9 i) k) := by
    unfold ks9Entries
    rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
  rw [← hleft, list_sum_map_nat_eq_count g ks9Entries]
  have hcounts := ks9_cover_twice_36.2.2.2
  simp_rw [hcounts, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact congrArg (2 * ·) (Finset.sum_congr (by ext L; simp) fun _ _ => rfl)

/-- **9-basis parity Kochen-Specker theorem (`Bool`):** no `0/1` colouring puts exactly one `true`
in each of the `9` bases of `ks9`. -/
theorem ks9_no_coloring :
    ¬ ∃ c : Fin 120 → Bool,
      ∀ i : Fin 9, (Finset.univ.filter fun k : Fin 8 => c (bases2025 (ks9 i) k) = true).card = 1 := by
  rintro ⟨c, hc⟩
  have h9 : (∑ i : Fin 9, ∑ k : Fin 8, if c (bases2025 (ks9 i) k) = true then (1 : ℕ) else 0) = 9 := by
    have hrow : ∀ i : Fin 9, (∑ k : Fin 8, if c (bases2025 (ks9 i) k) = true then (1 : ℕ) else 0) = 1 := fun i => by
      rw [← Finset.card_filter]
      exact hc i
    simp_rw [hrow]
    simp
  have hpar := ks9_parity_sum c
  omega

/-- **9-basis parity Kochen-Specker theorem (`{0, 1} ⊂ ℕ`):** no `0/1` function puts sum `1` on
each of the `9` bases of `ks9`. -/
theorem ks9_no_nat01_coloring :
    ¬ ∃ w : Fin 120 → ℕ, (∀ L, w L = 0 ∨ w L = 1) ∧
      ∀ i : Fin 9, (∑ k : Fin 8, w (bases2025 (ks9 i) k)) = 1 := by
  rintro ⟨w, hw01, hsum⟩
  refine ks9_no_coloring ⟨fun L => decide (w L = 1), fun i => ?_⟩
  have h1 : ∀ k : Fin 8, (if w (bases2025 (ks9 i) k) = 1 then (1 : ℕ) else 0) = w (bases2025 (ks9 i) k) := by
    intro k
    rcases hw01 (bases2025 (ks9 i) k) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Finset.card_filter]
  simp_rw [decide_eq_true_eq, h1]
  exact hsum i

/-- **Kochen-Specker theorem on the `2025` orthogonal `8`-bases (`Bool`):** no `0/1` colouring puts
exactly one `true` in every one of the `2025` bases. -/
theorem bases2025_no_coloring :
    ¬ ∃ c : Fin 120 → Bool,
      ∀ r : Fin 2025, (Finset.univ.filter fun k : Fin 8 => c (bases2025 r k) = true).card = 1 :=
  fun ⟨c, hc⟩ => ks9_no_coloring ⟨c, fun i => hc (ks9 i)⟩

/-- **Kochen-Specker theorem on the `2025` orthogonal `8`-bases (`{0, 1} ⊂ ℕ`).** -/
theorem bases2025_no_nat01_coloring :
    ¬ ∃ w : Fin 120 → ℕ, (∀ L, w L = 0 ∨ w L = 1) ∧
      ∀ r : Fin 2025, (∑ k : Fin 8, w (bases2025 r k)) = 1 :=
  fun ⟨w, hw01, hsum⟩ => ks9_no_nat01_coloring ⟨w, hw01, fun i => hsum (ks9 i)⟩

/-- **Kochen-Specker theorem on all `IsE8OrthoBasis`es.** -/
theorem e8OrthoBasis_no_coloring :
    ¬ ∃ c : Fin 120 → Bool,
      ∀ F : Fin 8 → Fin 120, IsE8OrthoBasis F →
        (Finset.univ.filter fun k : Fin 8 => c (F k) = true).card = 1 :=
  fun ⟨c, hc⟩ => bases2025_no_coloring ⟨c, fun r => hc _ (bases2025_valid r)⟩

/-- **Kochen-Specker theorem on `E_8` roots directly:** no `0/1` colouring of `E_8`'s roots
assigns exactly one `true` to every mutually orthogonal `8`-tuple of roots. -/
theorem e8Roots_no_coloring :
    ¬ ∃ c : (Fin 8 → ℤ) → Bool,
      ∀ F : Fin 8 → (Fin 8 → ℤ),
        (∀ a : Fin 8, IsRoot E8 (F a)) →
        (∀ a b : Fin 8, a ≠ b → pair (F a) (F b) = 0) →
        (Finset.univ.filter fun k : Fin 8 => c (F k) = true).card = 1 := by
  rintro ⟨c, hc⟩
  refine e8OrthoBasis_no_coloring ⟨fun L => c (posRoot120 L), fun F hF => ?_⟩
  exact hc (fun k => posRoot120 (F k)) (fun k => posRoot120_isRoot (F k)) hF

end Physics.Particles.KochenSpeckerRoots
