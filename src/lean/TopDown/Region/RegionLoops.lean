import Mathlib
import TopDown.Region.RegionSettles

/-!
# Which regions settle: exactly those without an inner loop (WAL-021) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-021
**Shows:**
- `leaks_iff_kept`: `Leaks` holds exactly when no nonzero filling of the inner links is kept.
- `hidden_is_kept`: a hidden filling is kept.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Region.RegionLoops

open Finset Filter Topology TopDown.Region.RegionBalance TopDown.Region.RegionSettles

variable {ι L : Type*} [Fintype L] [DecidableEq ι]

/-- What arrives at place `p`. -/
def arr (N : Net ι L) (x : L → ℝ) (p : ι) : ℝ := ∑ l ∈ univ.filter (fun l => N.dst l = p), x l

/-- What is sent from place `p`. -/
def sent (N : Net ι L) (x : L → ℝ) (p : ι) : ℝ := ∑ m ∈ univ.filter (fun m => N.src m = p), x m

/-- A filling of the inner links: nothing on any other link. -/
def Inner (N : Net ι L) (R : Finset ι) (x : L → ℝ) : Prop :=
  ∀ l, ¬ (N.src l ∈ R ∧ N.dst l ∈ R) → x l = 0

/-- Hidden: on the inner links, adding to nothing at every place of `R`, received and sent. -/
def Hidden (N : Net ι L) (R : Finset ι) (x : L → ℝ) : Prop :=
  Inner N R x ∧ (∀ p ∈ R, arr N x p = 0) ∧ (∀ p ∈ R, sent N x p = 0)

/-- Kept: no squares lost at any tick. -/
def Kept (N : Net ι L) (q : ℝ) (R : Finset ι) (x : L → ℝ) : Prop :=
  ∀ n, squares ((echo N q R ^ n) x) = squares x

/-- No inner loop: every nonempty set of places of `R` has a place receiving at most one link
from the set. -/
def NoInnerLoop (N : Net ι L) (R : Finset ι) : Prop :=
  ∀ S ⊆ R, S.Nonempty → ∃ p ∈ S, (univ.filter (fun l => N.dst l = p ∧ N.src l ∈ S)).card ≤ 1

omit [Fintype L] in
lemma inside_of_inner {N : Net ι L} {R : Finset ι} {x : L → ℝ} (h : Inner N R x) :
    inside N R x = x := by
  funext l; simp only [inside]; split_ifs with h'
  · rfl
  · exact (h l h').symm

lemma echo_inner (N : Net ι L) (q : ℝ) (R : Finset ι) (x : L → ℝ) :
    Inner N R (echo N q R x) := by
  intro l hl
  show inside N R (tick N q (inside N R x)) l = 0
  simp [inside, hl]

lemma pow_inner (N : Net ι L) (q : ℝ) (R : Finset ι) (x : L → ℝ) (hx : Inner N R x) :
    ∀ n, Inner N R ((echo N q R ^ n) x)
  | 0 => by simpa using hx
  | n + 1 => by rw [pow_succ_apply]; exact echo_inner N q R _

lemma echo_apply (N : Net ι L) (q : ℝ) (R : Finset ι) (x : L → ℝ) (hx : Inner N R x) (m : L)
    (hm : N.src m ∈ R ∧ N.dst m ∈ R) :
    echo N q R x m = 2 / q * arr N x (N.src m) - x (N.rev m) := by
  show inside N R (tick N q (inside N R x)) m = _
  rw [inside_of_inner hx]
  simp only [inside, hm, and_self, ite_true, tick, arr]

/-- Squares never grow, read from the start. -/
lemma squares_pow_le (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (x : L → ℝ) (n : ℕ) :
    squares ((echo N q R ^ n) x) ≤ squares x := by
  have := squares_antitone _ (echo_no_more N q hq R hcard) x (Nat.zero_le n)
  simpa using this

/-- **`Leaks` is: no nonzero filling of the inner links is kept.** -/
theorem leaks_iff_kept (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) :
    Leaks N q R ↔ ∀ x, Inner N R x → Kept N q R x → x = 0 := by
  constructor
  · intro hL x hx hk
    by_contra hne
    obtain ⟨n, hn⟩ := hL x hx hne
    rw [hk n] at hn; exact lt_irrefl _ hn
  · intro H x hx hne
    by_contra hno
    push Not at hno
    exact hne (H x hx fun n => le_antisymm (squares_pow_le N q hq R hcard x n) (hno n))

/-- A filling that comes back after `j ≥ 1` ticks is kept. -/
lemma kept_of_return (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (x : L → ℝ) (j : ℕ)
    (hj : 1 ≤ j) (hret : (echo N q R ^ j) x = x) : Kept N q R x := by
  intro n
  refine le_antisymm (squares_pow_le N q hq R hcard x n) ?_
  have hb : (echo N q R ^ (j * n)) x = x := by
    rw [pow_mul]; exact pow_fixed _ hret n
  have hle : n ≤ j * n := Nat.le_mul_of_pos_left n hj
  have := squares_antitone _ (echo_no_more N q hq R hcard) x hle
  rwa [hb] at this

/-- **A hidden filling is kept.** -/
theorem hidden_is_kept (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (x : L → ℝ)
    (hx : Hidden N R x) : Kept N q R x := by
  by_cases h0 : x = 0
  · intro n; rw [h0, map_zero]
  obtain ⟨h2, -⟩ := hidden_never_settles N q R x hx.1 hx.2.1 hx.2.2 h0
  refine kept_of_return N q hq R hcard x 2 (by norm_num) ?_
  rw [sq, Module.End.mul_apply]; exact h2

/-- If a filling is kept, nothing is sent over the edge: a place of `R` with a link to the
outside has field nothing at every tick. -/
lemma kept_edge (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) (x : L → ℝ)
    (hx : Inner N R x) (hk : Kept N q R x) (t : ℕ) (m : L) (hs : N.src m ∈ R)
    (hd : N.dst m ∉ R) : arr N ((echo N q R ^ t) x) (N.src m) = 0 := by
  have hy : Inner N R ((echo N q R ^ t) x) := pow_inner N q R x hx t
  have hb := echo_balance N q hq R hcard ((echo N q R ^ t) x)
  rw [inside_of_inner hy] at hb
  have h1 : squares (echo N q R ((echo N q R ^ t) x)) = squares ((echo N q R ^ t) x) := by
    rw [← pow_succ_apply, hk, hk]
  have hsum : ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R),
      tick N q ((echo N q R ^ t) x) l ^ 2 = 0 := by linarith
  have hm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).1 hsum m
    (by simp [hs, hd])
  have hm1 : tick N q ((echo N q R ^ t) x) m = 0 := (pow_eq_zero_iff two_ne_zero).1 hm0
  have hrev : (echo N q R ^ t) x (N.rev m) = 0 :=
    hy _ (by rw [N.src_rev, N.dst_rev]; exact fun h => hd h.1)
  simp only [tick] at hm1
  rw [hrev, sub_zero] at hm1
  exact (mul_eq_zero.1 hm1).resolve_left (div_ne_zero two_ne_zero hq)

/-- **With no inner loop, no nonzero filling is kept.** -/
theorem noLoop_kept_zero (N : Net ι L) (q : ℝ) (hq2 : 2 ≤ q) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)
    (hloop : NoInnerLoop N R) (x : L → ℝ) (hx : Inner N R x) (hk : Kept N q R x) : x = 0 := by
  have hq : q ≠ 0 := by linarith
  have hq2' : 2 / q ≠ 0 := div_ne_zero two_ne_zero hq
  set X : ℕ → L → ℝ := fun t => (echo N q R ^ t) x with hXdef
  have hX : ∀ t, Inner N R (X t) := pow_inner N q R x hx
  have hstep : ∀ t m, N.src m ∈ R ∧ N.dst m ∈ R →
      X (t + 1) m = 2 / q * arr N (X t) (N.src m) - X t (N.rev m) := by
    intro t m hm
    simp only [hXdef]
    rw [pow_succ_apply]; exact echo_apply N q R _ (hX t) m hm
  have hedge : ∀ t m, N.src m ∈ R → N.dst m ∉ R → arr N (X t) (N.src m) = 0 :=
    fun t m hs hd => kept_edge N q hq R hcard x hx hk t m hs hd
  -- the peeled set `P` carries nothing from tick `k` on
  let Inv : Finset ι → ℕ → Prop := fun P k =>
    ∀ t, k ≤ t → ∀ m, (N.src m ∈ P ∨ N.dst m ∈ P) → X t m = 0
  have hpeel : ∀ P k, P ⊆ R → Inv P k → P ≠ R → ∃ p ∈ R, p ∉ P ∧ Inv (insert p P) (k + 1) := by
    intro P k hPR hI hne
    have hSne : (R \ P).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro h; exact hne (Finset.Subset.antisymm hPR h)
    obtain ⟨p, hpS, hcardp⟩ := hloop (R \ P) sdiff_subset hSne
    have hpR : p ∈ R := (mem_sdiff.1 hpS).1
    have hpP : p ∉ P := (mem_sdiff.1 hpS).2
    -- a link arriving at `p` from the outside or from what is peeled
    obtain ⟨l0, hl0d, hl0S⟩ : ∃ l0, N.dst l0 = p ∧ N.src l0 ∉ R \ P := by
      by_contra hc
      push Not at hc
      have hsub : univ.filter (fun l => N.dst l = p) ⊆
          univ.filter (fun l => N.dst l = p ∧ N.src l ∈ R \ P) := by
        intro l hl
        simp only [mem_filter, mem_univ, true_and] at hl ⊢
        exact ⟨hl, hc l hl⟩
      have h1 := (card_le_card hsub).trans hcardp
      have h1' : ((univ.filter (fun l => N.dst l = p)).card : ℝ) ≤ 1 := by exact_mod_cast h1
      rw [hcard p] at h1'
      linarith
    -- so the field at `p` is nothing from tick `k` on
    have hA : ∀ t, k ≤ t → arr N (X t) p = 0 := by
      intro t ht
      by_cases hl0R : N.src l0 ∈ R
      · have hl0P : N.src l0 ∈ P := by
          by_contra h; exact hl0S (mem_sdiff.2 ⟨hl0R, h⟩)
        have hin : N.src (N.rev l0) ∈ R ∧ N.dst (N.rev l0) ∈ R := by
          rw [N.src_rev, N.dst_rev, hl0d]; exact ⟨hpR, hl0R⟩
        have e1 := hstep t (N.rev l0) hin
        have e2 : X (t + 1) (N.rev l0) = 0 :=
          hI (t + 1) (by omega) _ (Or.inr (by rw [N.dst_rev]; exact hl0P))
        have e3 : X t (N.rev (N.rev l0)) = 0 := by
          rw [N.rev_rev]; exact hI t ht _ (Or.inl hl0P)
        rw [e2, e3, sub_zero, N.src_rev, hl0d] at e1
        exact (mul_eq_zero.1 e1.symm).resolve_left hq2'
      · have := hedge t (N.rev l0) (by rw [N.src_rev, hl0d]; exact hpR)
          (by rw [N.dst_rev]; exact hl0R)
        rwa [N.src_rev, hl0d] at this
    -- so every link arriving at `p` is empty from tick `k` on
    have harr : ∀ t, k ≤ t → ∀ l, N.dst l = p → X t l = 0 := by
      intro t ht l hl
      by_cases hlP : N.src l ∈ P
      · exact hI t ht l (Or.inl hlP)
      by_cases hlR : N.src l ∈ R
      swap
      · exact hX t l (fun h => hlR h.1)
      have hlS : N.src l ∈ R \ P := mem_sdiff.2 ⟨hlR, hlP⟩
      have hsum := hA t ht
      unfold arr at hsum
      rw [Finset.sum_eq_single_of_mem l (by simp [hl])] at hsum
      · exact hsum
      · intro l' hl' hne'
        simp only [mem_filter, mem_univ, true_and] at hl'
        by_cases h'P : N.src l' ∈ P
        · exact hI t ht l' (Or.inl h'P)
        by_cases h'R : N.src l' ∈ R
        · exfalso
          have h'S : N.src l' ∈ R \ P := mem_sdiff.2 ⟨h'R, h'P⟩
          exact hne' (Finset.card_le_one.1 hcardp l'
            (by simp only [mem_filter, mem_univ, true_and]; exact ⟨hl', h'S⟩) l
            (by simp only [mem_filter, mem_univ, true_and]; exact ⟨hl, hlS⟩))
        · exact hX t l' (fun h => h'R h.1)
    refine ⟨p, hpR, hpP, ?_⟩
    intro t ht m hm
    rcases hm with hs | hd
    · rw [mem_insert] at hs
      rcases hs with hs | hs
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        by_cases hmin : N.src m ∈ R ∧ N.dst m ∈ R
        · rw [hstep t' m hmin, hs, hA t' (by omega),
            harr t' (by omega) (N.rev m) (by rw [N.dst_rev, hs])]
          ring
        · exact hX _ m hmin
      · exact hI t (by omega) m (Or.inl hs)
    · rw [mem_insert] at hd
      rcases hd with hd | hd
      · exact harr t (by omega) m hd
      · exact hI t (by omega) m (Or.inr hd)
  have hall : ∀ n : ℕ, ∃ P, P ⊆ R ∧ ∃ k, Inv P k ∧ (n ≤ P.card ∨ P = R) := by
    intro n
    induction n with
    | zero => exact ⟨∅, empty_subset _, 0, fun t _ m hm => by simp at hm, Or.inl (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨P, hPR, k, hI, hn⟩ := ih
      by_cases hPeq : P = R
      · exact ⟨P, hPR, k, hI, Or.inr hPeq⟩
      obtain ⟨p, hpR, hpP, hI'⟩ := hpeel P k hPR hI hPeq
      refine ⟨insert p P, insert_subset hpR hPR, k + 1, hI', ?_⟩
      rcases hn with hn | hn
      · left; rw [card_insert_of_notMem hpP]; omega
      · exact absurd hn hPeq
  obtain ⟨P, hPR, k, hI, hn⟩ := hall R.card
  have hPR' : P = R := hn.elim (fun h => eq_of_subset_of_card_le hPR h) id
  have hXk : X k = 0 := by
    funext m
    by_cases hmin : N.src m ∈ R ∧ N.dst m ∈ R
    · exact hI k le_rfl m (Or.inl (hPR' ▸ hmin.1))
    · exact hX k m hmin
  have h0 : squares x = 0 := by
    rw [← hk k]
    have : (echo N q R ^ k) x = 0 := hXk
    rw [this, squares_zero]
  exact eq_zero_of_squares h0

/-- **With no inner loop the region leaks**, so it settles (`region_settles`). -/
theorem noLoop_leaks (N : Net ι L) (q : ℝ) (hq2 : 2 ≤ q) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)
    (hloop : NoInnerLoop N R) : Leaks N q R :=
  (leaks_iff_kept N q (by linarith) R hcard).2 (noLoop_kept_zero N q hq2 R hcard hloop)

/-! ## An inner loop always hides something -/

/-- A filling of the links inside `S`, put on the whole net. -/
def extendS (N : Net ι L) (S : Finset ι) (y : {l : L // N.src l ∈ S ∧ N.dst l ∈ S} → ℝ) :
    L → ℝ :=
  fun l => if h : N.src l ∈ S ∧ N.dst l ∈ S then y ⟨l, h⟩ else 0

omit [Fintype L] in
lemma extendS_add (N : Net ι L) (S : Finset ι) (y z : {l : L // N.src l ∈ S ∧ N.dst l ∈ S} → ℝ) :
    extendS N S (y + z) = extendS N S y + extendS N S z := by
  funext l; simp only [extendS, Pi.add_apply]; split_ifs <;> simp

omit [Fintype L] in
lemma extendS_smul (N : Net ι L) (S : Finset ι) (a : ℝ)
    (y : {l : L // N.src l ∈ S ∧ N.dst l ∈ S} → ℝ) :
    extendS N S (a • y) = a • extendS N S y := by
  funext l; simp only [extendS, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- **An inner loop carries a nonzero hidden filling.** -/
theorem loop_hidden (N : Net ι L) (R : Finset ι) (hR : ¬ NoInnerLoop N R) :
    ∃ x, Hidden N R x ∧ x ≠ 0 := by
  unfold NoInnerLoop at hR
  push Not at hR
  obtain ⟨S, hSR, hSne, hS⟩ := hR
  obtain ⟨p0, hp0⟩ := hSne
  let F : ({l : L // N.src l ∈ S ∧ N.dst l ∈ S} → ℝ) →ₗ[ℝ] ((S → ℝ) × (S.erase p0 → ℝ)) :=
    { toFun := fun y => (fun p => arr N (extendS N S y) p, fun p => sent N (extendS N S y) p)
      map_add' := by
        intro y z
        simp only [extendS_add, arr, sent, Pi.add_apply, Finset.sum_add_distrib]
        rfl
      map_smul' := by
        intro a y
        simp only [extendS_smul, arr, sent, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          RingHom.id_apply]
        rfl }
  have hE : 2 * S.card ≤ Fintype.card {l : L // N.src l ∈ S ∧ N.dst l ∈ S} := by
    rw [Fintype.card_subtype, card_eq_sum_card_fiberwise (f := N.dst) (t := S)
      (fun l hl => (mem_filter.1 hl).2.2)]
    calc 2 * S.card = ∑ _p ∈ S, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun p hp => ?_
        refine (hS p hp).trans_le (card_le_card ?_)
        intro l hl
        simp only [mem_filter, mem_univ, true_and] at hl ⊢
        exact ⟨⟨hl.2, hl.1 ▸ hp⟩, hl.1⟩
  have hdim : Module.finrank ℝ ((S → ℝ) × (S.erase p0 → ℝ)) <
      Module.finrank ℝ ({l : L // N.src l ∈ S ∧ N.dst l ∈ S} → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe, card_erase_of_mem hp0]
    have : 0 < S.card := card_pos.2 ⟨p0, hp0⟩
    omega
  obtain ⟨y, hyker, hy0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  have hyk : F y = 0 := LinearMap.mem_ker.1 hyker
  have hA : ∀ p (hp : p ∈ S), arr N (extendS N S y) p = 0 := fun p hp => by
    have := congrFun (congrArg Prod.fst hyk) ⟨p, hp⟩
    exact this
  have hS' : ∀ p (hp : p ∈ S.erase p0), sent N (extendS N S y) p = 0 := fun p hp => by
    have := congrFun (congrArg Prod.snd hyk) ⟨p, hp⟩
    exact this
  set x := extendS N S y with hxdef
  have hxS : ∀ l, ¬ (N.src l ∈ S ∧ N.dst l ∈ S) → x l = 0 := by
    intro l hl; simp [hxdef, extendS, hl]
  refine ⟨x, ⟨fun l hl => hxS l (fun h => hl ⟨hSR h.1, hSR h.2⟩), ?_, ?_⟩, ?_⟩
  · intro p _
    by_cases hp : p ∈ S
    · exact hA p hp
    · exact Finset.sum_eq_zero fun l hl =>
        hxS l (fun h => hp ((mem_filter.1 hl).2 ▸ h.2))
  · intro p _
    by_cases hp : p ∈ S
    swap
    · exact Finset.sum_eq_zero fun l hl =>
        hxS l (fun h => hp ((mem_filter.1 hl).2 ▸ h.1))
    by_cases hpp : p = p0
    swap
    · exact hS' p (mem_erase.2 ⟨hpp, hp⟩)
    subst hpp
    -- the last condition follows from the others: all sent equals all received
    have htot : ∑ q ∈ S, sent N x q = ∑ q ∈ S, arr N x q := by
      unfold sent arr
      rw [sum_src N S x, sum_dst N S x,
        Finset.sum_filter_of_ne (fun l _ hl => (not_not.1 (mt (hxS l) hl)).1),
        Finset.sum_filter_of_ne (fun l _ hl => (not_not.1 (mt (hxS l) hl)).2)]
    rw [Finset.sum_eq_zero (fun q hq => hA q hq), ← Finset.add_sum_erase S _ hp,
      Finset.sum_eq_zero (fun q hq => hS' q hq), add_zero] at htot
    exact htot
  · intro h0
    apply hy0
    funext e
    have := congrFun h0 e.1
    simp [hxdef, extendS, e.2] at this
    exact this

/-- **Which regions settle.** With at least two links arriving at every place: the region
leaks (so settles) exactly when it has no inner loop, and exactly when it holds no nonzero
hidden filling. -/
theorem leaks_iff_noLoop (N : Net ι L) (q : ℝ) (hq2 : 2 ≤ q) (R : Finset ι)
    (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q) :
    (Leaks N q R ↔ NoInnerLoop N R) ∧ (Leaks N q R ↔ ∀ x, Hidden N R x → x = 0) := by
  have hq : q ≠ 0 := by linarith
  have hHL : (∀ x, Hidden N R x → x = 0) → NoInnerLoop N R := by
    intro H
    by_contra hR
    obtain ⟨x, hx, hne⟩ := loop_hidden N R hR
    exact hne (H x hx)
  have hLH : Leaks N q R → ∀ x, Hidden N R x → x = 0 := fun hL x hx =>
    (leaks_iff_kept N q hq R hcard).1 hL x hx.1 (hidden_is_kept N q hq R hcard x hx)
  refine ⟨⟨fun hL => hHL (hLH hL), noLoop_leaks N q hq2 R hcard⟩, ⟨hLH, fun H => ?_⟩⟩
  exact noLoop_leaks N q hq2 R hcard (hHL H)

/-! ## A kept filling that is not hidden -/

/-- **The net of three and three.** Places `0, 1, 2` on one side, `3, 4, 5` on the other, one
pair of links between every place of one side and every place of the other. Three links arrive
at every place. -/
def k33 : Net (Fin 6) (Fin 18) where
  src := ![0, 3, 0, 4, 0, 5, 1, 3, 1, 4, 1, 5, 2, 3, 2, 4, 2, 5]
  dst := ![3, 0, 4, 0, 5, 0, 3, 1, 4, 1, 5, 1, 3, 2, 4, 2, 5, 2]
  rev := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16]
  src_rev := by decide
  dst_rev := by decide
  rev_rev := by decide

/-- The region: all places but `2`. -/
def k33R : Finset (Fin 6) := {0, 1, 3, 4, 5}

lemma k33_card : ∀ p, ((univ.filter (fun l => k33.dst l = p)).card : ℝ) = 3 := by
  have : ∀ p, (univ.filter (fun l => k33.dst l = p)).card = 3 := by decide
  intro p; rw [this p]; norm_num

/-- The filling: `+1` on the links from `3, 4, 5` into `0`, `−1` on those into `1`. -/
noncomputable def k33x : Fin 18 → ℝ := ![0, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0]

/-- After one tick: `+1` on the links out of `0`, `−1` on those out of `1`. -/
noncomputable def k33y : Fin 18 → ℝ := ![1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0]

lemma k33_step1 : echo k33 3 k33R k33x = k33y := by
  funext m
  fin_cases m <;>
    simp only [echo, LinearMap.coe_mk, AddHom.coe_mk, inside, tick, Finset.sum_filter] <;>
    simp [Fin.sum_univ_succ, k33, k33R, k33x, k33y] <;> norm_num

lemma k33_step2 : echo k33 3 k33R k33y = -k33x := by
  funext m
  fin_cases m <;>
    simp only [echo, LinearMap.coe_mk, AddHom.coe_mk, inside, tick, Finset.sum_filter] <;>
    simp [Fin.sum_univ_succ, k33, k33R, k33x, k33y]

/-- **Kept**: the filling comes back with a minus sign after two ticks and loses nothing. -/
theorem k33_kept : Inner k33 k33R k33x ∧ Kept k33 3 k33R k33x := by
  refine ⟨?_, ?_⟩
  · intro l hl
    fin_cases l <;> simp [k33, k33R] at hl <;> simp [k33x]
  · refine kept_of_return k33 3 (by norm_num) k33R k33_card k33x 4 (by norm_num) ?_
    have h2 : (echo k33 3 k33R ^ 2) k33x = -k33x := by
      rw [sq, Module.End.mul_apply, k33_step1, k33_step2]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, Module.End.mul_apply, h2, map_neg, h2,
      neg_neg]

/-- **Not hidden**: it adds to three at place `0`. -/
theorem k33_not_hidden : arr k33 k33x 0 = 3 ∧ ¬ Hidden k33 k33R k33x := by
  have h : arr k33 k33x 0 = 3 := by
    simp only [arr, Finset.sum_filter]; simp [Fin.sum_univ_succ, k33, k33x]; norm_num
  refine ⟨h, fun hH => ?_⟩
  have := hH.2.1 0 (by simp [k33R])
  rw [h] at this; norm_num at this

end TopDown.Region.RegionLoops
