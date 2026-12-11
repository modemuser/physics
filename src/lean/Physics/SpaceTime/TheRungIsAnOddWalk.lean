import Mathlib
import Physics.E8.Basic

/-!
# TheRungIsAnOddWalk

**Records:** CRY-1212
**Shows:**
- Proves the main results (hasEdge_symm, hasEdge_undirEdge_mem, edgeVec_undirEdge, sum_eVec, sum_edgeVec, int_natAbs_sub_even, parity_sum_c, parity_odd_l1) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TheRungIsAnOddWalk

section GeneralGraph

variable {n : ℕ}

def eVec (v : Fin n) (x : Fin n) : ℤ :=
  if x = v then 1 else 0

def edgeVec (e : Fin n × Fin n) (x : Fin n) : ℤ :=
  eVec e.1 x + eVec e.2 x

def undirEdge (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

def hasEdge (E : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  (u < v ∧ (u, v) ∈ E) ∨ (v < u ∧ (v, u) ∈ E)

lemma hasEdge_symm (E : Finset (Fin n × Fin n)) {u v : Fin n} :
    hasEdge E u v ↔ hasEdge E v u := by
  simp only [hasEdge, or_comm]

lemma hasEdge_undirEdge_mem {E : Finset (Fin n × Fin n)} {u v : Fin n}
    (h : hasEdge E u v) : undirEdge u v ∈ E := by
  rcases h with ⟨huv, hm⟩ | ⟨hvu, hm⟩
  · simp [undirEdge, huv, hm]
  · have hn : ¬ u < v := by exact not_lt_of_gt hvu
    simp [undirEdge, hn, hm]

lemma edgeVec_undirEdge (u v x : Fin n) :
    edgeVec (undirEdge u v) x = eVec u x + eVec v x := by
  by_cases huv : u < v
  · simp [undirEdge, huv, edgeVec]
  · simp [undirEdge, huv, edgeVec, add_comm]

lemma sum_eVec (v : Fin n) : ∑ x : Fin n, eVec v x = 1 := by
  simp [eVec]

lemma sum_edgeVec (e : Fin n × Fin n) : ∑ x : Fin n, edgeVec e x = 2 := by
  simp only [edgeVec, Finset.sum_add_distrib, sum_eVec]
  norm_num

lemma int_natAbs_sub_even (a : ℤ) : ∃ k : ℤ, (a.natAbs : ℤ) - a = 2 * k := by
  by_cases ha : 0 ≤ a
  · refine ⟨0, ?_⟩
    rw [Int.natAbs_of_nonneg ha]
    ring
  · have hlt : a ≤ 0 := le_of_not_ge ha
    refine ⟨-a, ?_⟩
    rw [Int.ofNat_natAbs_of_nonpos hlt]
    ring

/-- Any solution `∑ c e * (e_{u} + e_{v}) = e_p + e_q` has `∑ c e = 1`. -/
theorem parity_sum_c (E : Finset (Fin n × Fin n)) (p q : Fin n) (c : Fin n × Fin n → ℤ)
    (hc : ∀ x : Fin n, ∑ e ∈ E, c e * edgeVec e x = eVec p x + eVec q x) :
    ∑ e ∈ E, c e = 1 := by
  have hsum : ∑ x : Fin n, ∑ e ∈ E, c e * edgeVec e x = ∑ x : Fin n, (eVec p x + eVec q x) :=
    Finset.sum_congr rfl (fun x _ => hc x)
  rw [Finset.sum_comm] at hsum
  have hlhs : ∑ e ∈ E, ∑ x : Fin n, c e * edgeVec e x = 2 * ∑ e ∈ E, c e := by
    calc ∑ e ∈ E, ∑ x : Fin n, c e * edgeVec e x
        = ∑ e ∈ E, c e * ∑ x : Fin n, edgeVec e x := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [← Finset.mul_sum]
      _ = ∑ e ∈ E, c e * 2 := by
          refine Finset.sum_congr rfl (fun e _ => by rw [sum_edgeVec])
      _ = 2 * ∑ e ∈ E, c e := by
          rw [← Finset.sum_mul]; ring
  have hrhs : ∑ x : Fin n, (eVec p x + eVec q x) = 2 := by
    rw [Finset.sum_add_distrib, sum_eVec, sum_eVec]
    norm_num
  omega

/-- Every solution of the static Yukawa balance equation has odd `L¹` norm `∑ |c e|`. -/
theorem parity_odd_l1 (E : Finset (Fin n × Fin n)) (p q : Fin n) (c : Fin n × Fin n → ℤ)
    (hc : ∀ x : Fin n, ∑ e ∈ E, c e * edgeVec e x = eVec p x + eVec q x) :
    Odd (∑ e ∈ E, (c e).natAbs) := by
  have h1 := parity_sum_c E p q c hc
  have hdiff : ∃ K : ℤ, (∑ e ∈ E, ((c e).natAbs : ℤ)) - ∑ e ∈ E, c e = 2 * K := by
    have hterm : ∀ e ∈ E, ∃ k : ℤ, ((c e).natAbs : ℤ) - c e = 2 * k := fun e _ => int_natAbs_sub_even (c e)
    choose kf hkf using hterm
    refine ⟨∑ e ∈ E.attach, kf e.1 e.2, ?_⟩
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc ∑ e ∈ E, (((c e).natAbs : ℤ) - c e)
        = ∑ e ∈ E.attach, (((c e.1).natAbs : ℤ) - c e.1) := by
          symm; exact Finset.sum_attach E (fun e => ((c e).natAbs : ℤ) - c e)
      _ = ∑ e ∈ E.attach, 2 * kf e.1 e.2 :=
          Finset.sum_congr rfl (fun e _ => hkf e.1 e.2)
  rcases hdiff with ⟨K, hK⟩
  have heq : (∑ e ∈ E, (c e).natAbs : ℤ) = 2 * K + 1 := by omega
  have hcast : ((∑ e ∈ E, (c e).natAbs : ℕ) : ℤ) = (∑ e ∈ E, ((c e).natAbs : ℤ)) := by
    push_cast; rfl
  have hmod : (∑ e ∈ E, (c e).natAbs) % 2 = 1 := by omega
  exact Nat.odd_iff.mpr hmod

inductive IsWalk (E : Finset (Fin n × Fin n)) : Fin n → Fin n → List (Fin n × Fin n) → Prop where
  | nil (v : Fin n) : IsWalk E v v []
  | cons {u v q : Fin n} {steps : List (Fin n × Fin n)} :
      hasEdge E u v → IsWalk E v q steps → IsWalk E u q ((u, v) :: steps)

lemma isWalk_mem_undir {E : Finset (Fin n × Fin n)} {p q : Fin n} {steps : List (Fin n × Fin n)}
    (hw : IsWalk E p q steps) : ∀ s ∈ steps, undirEdge s.1 s.2 ∈ E := by
  induction hw with
  | nil _ => intro _ hs; cases hs
  | cons h_uv _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hasEdge_undirEdge_mem h_uv
    · exact ih s hs'

def altCoeff (s : ℤ) : List (Fin n × Fin n) → Fin n × Fin n → ℤ
  | [], _ => 0
  | (u, v) :: rest, e => (if undirEdge u v = e then s else 0) + altCoeff (-s) rest e

lemma altCoeff_eval (E : Finset (Fin n × Fin n)) {p q : Fin n} {steps : List (Fin n × Fin n)}
    (hw : IsWalk E p q steps) (s : ℤ) (x : Fin n) :
    ∑ e ∈ E, altCoeff s steps e * edgeVec e x =
      s * (eVec p x + if steps.length % 2 = 0 then -eVec q x else eVec q x) := by
  induction hw generalizing s with
  | nil v =>
    simp [altCoeff]
  | @cons u v q steps huv hw_rest ih =>
    have hmem : undirEdge u v ∈ E := hasEdge_undirEdge_mem huv
    simp only [altCoeff, add_mul, Finset.sum_add_distrib]
    have hfirst : ∑ e ∈ E, (if undirEdge u v = e then s else 0) * edgeVec e x =
        s * (eVec u x + eVec v x) := by
      rw [Finset.sum_eq_single (undirEdge u v)]
      · simp [edgeVec_undirEdge]
      · intro e _ hne
        have hne' : undirEdge u v ≠ e := Ne.symm hne
        simp [hne']
      · intro hnot; exact absurd hmem hnot
    rw [hfirst, ih (-s)]
    simp only [List.length_cons]
    by_cases hev : steps.length % 2 = 0
    · have hodd : (steps.length + 1) % 2 ≠ 0 := by omega
      simp [hev, hodd]; ring
    · have hmod : steps.length % 2 = 1 := by omega
      have hev2 : (steps.length + 1) % 2 = 0 := by omega
      simp [hev, hev2]; ring

lemma altCoeff_natAbs_le (E : Finset (Fin n × Fin n)) (s : ℤ) (hs : s.natAbs = 1)
    (steps : List (Fin n × Fin n)) :
    ∑ e ∈ E, (altCoeff s steps e).natAbs ≤ steps.length := by
  induction steps generalizing s with
  | nil => simp [altCoeff]
  | cons st rest ih =>
    rcases st with ⟨u, v⟩
    have ih' := ih (-s) (by simpa using hs)
    have hstep : ∑ e ∈ E, (if undirEdge u v = e then s else 0).natAbs ≤ 1 := by
      by_cases hmem : undirEdge u v ∈ E
      · rw [Finset.sum_eq_single (undirEdge u v)]
        · simp [hs]
        · intro e _ hne; have hne' : undirEdge u v ≠ e := Ne.symm hne; simp [hne']
        · intro hnot; exact absurd hmem hnot
      · have h0 : ∀ e ∈ E, (if undirEdge u v = e then s else 0).natAbs = 0 := by
          intro e he
          have hne : undirEdge u v ≠ e := fun h => hmem (h ▸ he)
          simp [hne]
        simp [Finset.sum_congr rfl h0]
    have htri : ∑ e ∈ E, (altCoeff s ((u, v) :: rest) e).natAbs ≤
        ∑ e ∈ E, ((if undirEdge u v = e then s else 0).natAbs + (altCoeff (-s) rest e).natAbs) := by
      refine Finset.sum_le_sum (fun e _ => ?_)
      simpa [altCoeff] using Int.natAbs_add_le (if undirEdge u v = e then s else 0) (altCoeff (-s) rest e)
    rw [Finset.sum_add_distrib] at htri
    simp only [List.length_cons]
    omega

lemma altCoeff_support_zero (s : ℤ) (steps : List (Fin n × Fin n)) (e : Fin n × Fin n)
    (hnot : ∀ st ∈ steps, undirEdge st.1 st.2 ≠ e) :
    altCoeff s steps e = 0 := by
  induction steps generalizing s with
  | nil => rfl
  | cons st rest ih =>
    rcases st with ⟨u, v⟩
    have h1 : undirEdge u v ≠ e := hnot (u, v) List.mem_cons_self
    have h2 : altCoeff (-s) rest e = 0 := ih (-s) (fun x hx => hnot x (List.mem_cons_of_mem _ hx))
    simp [altCoeff, h1, h2]

/-- Upper bound: every odd walk of length `L` from `p` to `q` yields an alternating `±1`
    combination of L¹ weight at most `L` solving the static balance equation. -/
theorem walk_to_coeffs (E : Finset (Fin n × Fin n)) {p q : Fin n} {steps : List (Fin n × Fin n)}
    (hw : IsWalk E p q steps) (hodd : steps.length % 2 = 1) :
    ∃ c : Fin n × Fin n → ℤ,
      (∀ x : Fin n, ∑ e ∈ E, c e * edgeVec e x = eVec p x + eVec q x) ∧
      ∑ e ∈ E, (c e).natAbs ≤ steps.length ∧
      (∀ e, c e ≠ 0 → ∃ st ∈ steps, undirEdge st.1 st.2 = e) := by
  refine ⟨altCoeff 1 steps, ?_, ?_, ?_⟩
  · intro x
    rw [altCoeff_eval E hw 1 x]
    have hne : steps.length % 2 ≠ 0 := by omega
    simp [hne]
  · exact altCoeff_natAbs_le E 1 rfl steps
  · intro e hne
    by_contra hnone
    push Not at hnone
    exact hne (altCoeff_support_zero 1 steps e hnone)

/-! ## Lower bound by greedy red/blue multigraph trail induction -/

def wt (E : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℕ) : ℕ :=
  ∑ e ∈ E, f e

def deg (E : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℕ) (x : Fin n) : ℕ :=
  ∑ e ∈ E, f e * ((if x = e.1 then 1 else 0) + (if x = e.2 then 1 else 0))

lemma deg_cast (E : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℕ) (x : Fin n) :
    (deg E f x : ℤ) = ∑ e ∈ E, (f e : ℤ) * edgeVec e x := by
  simp only [deg, edgeVec, eVec]
  push_cast
  rfl

lemma deg_update_sub (E : Finset (Fin n × Fin n))
    (f : Fin n × Fin n → ℕ) {e₀ : Fin n × Fin n} (he₀ : e₀ ∈ E) (hf0 : 0 < f e₀) (x : Fin n) :
    (deg E (Function.update f e₀ (f e₀ - 1)) x : ℤ) =
      (deg E f x : ℤ) - edgeVec e₀ x := by
  rw [deg_cast, deg_cast]
  have hsum_eq : ∑ e ∈ E, ((Function.update f e₀ (f e₀ - 1) e : ℤ) * edgeVec e x) =
      ∑ e ∈ E, ((f e : ℤ) * edgeVec e x - (if e = e₀ then edgeVec e₀ x else 0)) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : e = e₀
    · subst h
      simp only [Function.update_self, ↓reduceIte]
      have hsub : ((f e - 1 : ℕ) : ℤ) = (f e : ℤ) - 1 := by omega
      rw [hsub]; ring
    · simp [h]
  rw [hsum_eq, Finset.sum_sub_distrib]
  have hsingle : ∑ e ∈ E, (if e = e₀ then edgeVec e₀ x else 0) = edgeVec e₀ x := by
    rw [Finset.sum_eq_single e₀]
    · simp
    · intro e _ hne; simp [hne]
    · intro hnot; exact absurd he₀ hnot
  rw [hsingle]

lemma wt_update_sub (E : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℕ)
    {e₀ : Fin n × Fin n} (he₀ : e₀ ∈ E) (hf0 : 0 < f e₀) :
    wt E (Function.update f e₀ (f e₀ - 1)) + 1 = wt E f := by
  have hsum : ∑ e ∈ E, Function.update f e₀ (f e₀ - 1) e + 1 = ∑ e ∈ E, f e := by
    have hrewrite : ∀ e ∈ E, Function.update f e₀ (f e₀ - 1) e = f e - (if e = e₀ then 1 else 0) := by
      intro e _
      by_cases h : e = e₀
      · subst h; simp [Function.update_self]
      · simp [h]
    calc ∑ e ∈ E, Function.update f e₀ (f e₀ - 1) e + 1
        = ∑ e ∈ E, (f e - (if e = e₀ then 1 else 0)) + 1 := by
          rw [Finset.sum_congr rfl hrewrite]
      _ = ∑ e ∈ E.erase e₀, (f e - 0) + (f e₀ - 1) + 1 := by
          rw [← Finset.add_sum_erase E _ he₀]
          have h1 : ∀ e ∈ E.erase e₀, f e - (if e = e₀ then 1 else 0) = f e - 0 := by
            intro e he
            have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
            simp [hne]
          rw [Finset.sum_congr rfl h1]
          simp only [↓reduceIte]; omega
      _ = ∑ e ∈ E.erase e₀, f e + f e₀ := by
          simp only [Nat.sub_zero]; omega
      _ = ∑ e ∈ E, f e := by
          rw [add_comm, Finset.add_sum_erase E f he₀]
  simpa [wt] using hsum

lemma exists_incident_edge (E : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℕ) (cur : Fin n)
    (hpos : 0 < deg E f cur) :
    ∃ e ∈ E, 0 < f e ∧ (cur = e.1 ∨ cur = e.2) := by
  unfold deg at hpos
  obtain ⟨e, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  refine ⟨e, he, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hterm)
  · by_contra hno
    push Not at hno
    simp [hno.1, hno.2] at hterm

lemma step_from_edge (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    {e : Fin n × Fin n} (he : e ∈ E) {cur : Fin n} (hinc : cur = e.1 ∨ cur = e.2) :
    let nxt := if cur = e.1 then e.2 else e.1
    hasEdge E cur nxt ∧ undirEdge cur nxt = e ∧
      (∀ x, edgeVec e x = eVec cur x + eVec nxt x) := by
  have hlt : e.1 < e.2 := hE e he
  rcases hinc with h1 | h2
  · subst h1
    dsimp only
    simp only [↓reduceIte]
    refine ⟨Or.inl ⟨hlt, he⟩, ?_, ?_⟩
    · simp [undirEdge, hlt]
    · intro x; rfl
  · subst h2
    have hne : e.2 ≠ e.1 := ne_of_gt hlt
    dsimp only
    simp only [hne, ↓reduceIte]
    refine ⟨Or.inr ⟨hlt, he⟩, ?_, ?_⟩
    · have hnot : ¬ e.2 < e.1 := not_lt_of_gt hlt
      simp [undirEdge, hnot]
    · intro x; simp [edgeVec, add_comm]

theorem trail_induction (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) :
    ∀ (N : ℕ) (needRed : Bool) (red blue : Fin n × Fin n → ℕ) (cur q : Fin n),
      wt E red + wt E blue ≤ N →
      (∀ x : Fin n, (deg E red x : ℤ) - (deg E blue x : ℤ) =
        if needRed then eVec cur x + eVec q x else eVec q x - eVec cur x) →
      ∃ steps : List (Fin n × Fin n),
        IsWalk E cur q steps ∧
        steps.length ≤ wt E red + wt E blue ∧
        steps.length % 2 = (if needRed then 1 else 0) ∧
        (∀ st ∈ steps, 0 < red (undirEdge st.1 st.2) + blue (undirEdge st.1 st.2)) := by
  intro N
  induction N with
  | zero =>
    intro needRed red blue cur q hwt hbal
    have hred0 : wt E red = 0 := by omega
    have hblue0 : wt E blue = 0 := by omega
    have hdeg_r0 : ∀ x, deg E red x = 0 := by
      intro x; unfold deg
      have hterm0 : ∀ e ∈ E, red e * ((if x = e.1 then 1 else 0) + (if x = e.2 then 1 else 0)) = 0 := by
        intro e he
        have : red e = 0 := Finset.sum_eq_zero_iff.mp hred0 e he
        simp [this]
      exact Finset.sum_eq_zero hterm0
    have hdeg_b0 : ∀ x, deg E blue x = 0 := by
      intro x; unfold deg
      have hterm0 : ∀ e ∈ E, blue e * ((if x = e.1 then 1 else 0) + (if x = e.2 then 1 else 0)) = 0 := by
        intro e he
        have : blue e = 0 := Finset.sum_eq_zero_iff.mp hblue0 e he
        simp [this]
      exact Finset.sum_eq_zero hterm0
    cases needRed with
    | true =>
      have hcur := hbal cur
      simp [hdeg_r0 cur, hdeg_b0 cur, eVec] at hcur
      split_ifs at hcur <;> omega
    | false =>
      have hcur : cur = q := by
        by_contra hne
        have h := hbal cur
        rw [hdeg_r0 cur, hdeg_b0 cur] at h
        simp [eVec, hne] at h
      subst hcur
      exact ⟨[], IsWalk.nil cur, Nat.zero_le _, rfl, fun _ hs => by cases hs⟩
  | succ N ih =>
    intro needRed red blue cur q hwt hbal
    cases needRed with
    | false =>
      by_cases hcq : cur = q
      · subst hcq
        exact ⟨[], IsWalk.nil cur, Nat.zero_le _, rfl, fun _ hs => by cases hs⟩
      · have hcur := hbal cur
        simp only [Bool.false_eq_true, ↓reduceIte, eVec, hcq] at hcur
        have hblue_pos : 0 < deg E blue cur := by omega
        obtain ⟨e, he, hbe, hinc⟩ := exists_incident_edge E blue cur hblue_pos
        obtain ⟨hw_edge, hundir, hedge_vec⟩ := step_from_edge E hE he hinc
        let nxt := if cur = e.1 then e.2 else e.1
        let blue' := Function.update blue e (blue e - 1)
        have hwt_b' : wt E blue' + 1 = wt E blue := wt_update_sub E blue he hbe
        have hwt' : wt E red + wt E blue' ≤ N := by omega
        have hbal' : ∀ x : Fin n, (deg E red x : ℤ) - (deg E blue' x : ℤ) = eVec nxt x + eVec q x := by
          intro x
          change (deg E red x : ℤ) - (deg E (Function.update blue e (blue e - 1)) x : ℤ) = _
          rw [deg_update_sub E blue he hbe x, hedge_vec x]
          have hx := hbal x
          simp only [Bool.false_eq_true, ↓reduceIte] at hx
          change _ = eVec (if cur = e.1 then e.2 else e.1) x + eVec q x
          omega
        obtain ⟨rest, hw_rest, hlen_rest, hmod_rest, hsupp_rest⟩ :=
          ih true red blue' nxt q hwt' (by simpa using hbal')
        refine ⟨(cur, nxt) :: rest, IsWalk.cons hw_edge hw_rest, ?_, ?_, ?_⟩
        · rw [List.length_cons]; omega
        · have hm : rest.length % 2 = 1 := by simpa using hmod_rest
          simp [List.length_cons]
          omega
        · intro st hst
          rcases List.mem_cons.mp hst with rfl | hst'
          · rw [hundir]; omega
          · have hs' := hsupp_rest st hst'
            dsimp only [blue'] at hs'
            by_cases hEq : undirEdge st.1 st.2 = e
            · rw [hEq]; omega
            · rw [Function.update_of_ne hEq] at hs'; exact hs'
    | true =>
      have hcur := hbal cur
      simp only [↓reduceIte, eVec] at hcur
      have hred_pos : 0 < deg E red cur := by
        split_ifs at hcur <;> omega
      obtain ⟨e, he, hre, hinc⟩ := exists_incident_edge E red cur hred_pos
      obtain ⟨hw_edge, hundir, hedge_vec⟩ := step_from_edge E hE he hinc
      let nxt := if cur = e.1 then e.2 else e.1
      let red' := Function.update red e (red e - 1)
      have hwt_r' : wt E red' + 1 = wt E red := wt_update_sub E red he hre
      have hwt' : wt E red' + wt E blue ≤ N := by omega
      have hbal' : ∀ x : Fin n, (deg E red' x : ℤ) - (deg E blue x : ℤ) = eVec q x - eVec nxt x := by
        intro x
        change (deg E (Function.update red e (red e - 1)) x : ℤ) - (deg E blue x : ℤ) = _
        rw [deg_update_sub E red he hre x, hedge_vec x]
        have hx := hbal x
        simp only [↓reduceIte] at hx
        change _ = eVec q x - eVec (if cur = e.1 then e.2 else e.1) x
        omega
      obtain ⟨rest, hw_rest, hlen_rest, hmod_rest, hsupp_rest⟩ :=
        ih false red' blue nxt q hwt' (by simpa using hbal')
      refine ⟨(cur, nxt) :: rest, IsWalk.cons hw_edge hw_rest, ?_, ?_, ?_⟩
      · rw [List.length_cons]; omega
      · have hm : rest.length % 2 = 0 := by simpa using hmod_rest
        simp [List.length_cons]
        omega
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hst'
        · rw [hundir]; omega
        · have hs' := hsupp_rest st hst'
          dsimp only [red'] at hs'
          by_cases hEq : undirEdge st.1 st.2 = e
          · rw [hEq]; omega
          · rw [Function.update_of_ne hEq] at hs'; exact hs'

/-- Lower bound: any integer solution `c` of the Yukawa balance equation yields an odd walk
    from `p` to `q` in `supp c` of length at most `∑ |c e|`. -/
theorem coeffs_to_odd_walk (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (p q : Fin n) (c : Fin n × Fin n → ℤ)
    (hc : ∀ x : Fin n, ∑ e ∈ E, c e * edgeVec e x = eVec p x + eVec q x) :
    ∃ steps : List (Fin n × Fin n),
      IsWalk E p q steps ∧
      steps.length % 2 = 1 ∧
      steps.length ≤ ∑ e ∈ E, (c e).natAbs ∧
      (∀ st ∈ steps, c (undirEdge st.1 st.2) ≠ 0) := by
  let red : Fin n × Fin n → ℕ := fun e => if 0 ≤ c e then (c e).natAbs else 0
  let blue : Fin n × Fin n → ℕ := fun e => if c e < 0 then (c e).natAbs else 0
  have hrb_sub : ∀ e, (red e : ℤ) - (blue e : ℤ) = c e := by
    intro e
    dsimp only [red, blue]
    by_cases h : 0 ≤ c e
    · have hnot : ¬ c e < 0 := not_lt_of_ge h
      simp [h, hnot, Int.natAbs_of_nonneg h]
    · have hlt : c e < 0 := lt_of_not_ge h
      have hle : c e ≤ 0 := le_of_lt hlt
      simp [h, hlt, Int.ofNat_natAbs_of_nonpos hle]
  have hrb_add : ∀ e, red e + blue e = (c e).natAbs := by
    intro e
    dsimp only [red, blue]
    by_cases h : 0 ≤ c e
    · have hnot : ¬ c e < 0 := not_lt_of_ge h
      simp [h, hnot]
    · have hlt : c e < 0 := lt_of_not_ge h
      simp [h, hlt]
  have hwt_eq : wt E red + wt E blue = ∑ e ∈ E, (c e).natAbs := by
    simp only [wt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => hrb_add e)
  have hbal : ∀ x : Fin n, (deg E red x : ℤ) - (deg E blue x : ℤ) = eVec p x + eVec q x := by
    intro x
    rw [deg_cast, deg_cast, ← Finset.sum_sub_distrib]
    have hs : ∑ e ∈ E, ((red e : ℤ) * edgeVec e x - (blue e : ℤ) * edgeVec e x) =
        ∑ e ∈ E, c e * edgeVec e x := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← sub_mul, hrb_sub e]
    rw [hs, hc x]
  obtain ⟨steps, hw, hlen, hmod, hsupp⟩ :=
    trail_induction E hE (wt E red + wt E blue) true red blue p q (le_refl _) (by simpa using hbal)
  refine ⟨steps, hw, by simpa using hmod, hwt_eq ▸ hlen, ?_⟩
  intro st hst hc0
  have hpos := hsupp st hst
  rw [hrb_add] at hpos
  simp [hc0] at hpos

/-- Exact graph-theoretic equivalence: the minimum L¹ norm of a solution `∑ c e (e_u + e_v) = e_p + e_q`
    exists iff an odd walk from `p` to `q` exists, and any minimal L¹ norm equals the shortest
    odd-walk length. -/
theorem min_l1_eq_min_odd_walk (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (p q : Fin n) :
    (∀ k : ℕ, (∃ c : Fin n × Fin n → ℤ,
        (∀ x, ∑ e ∈ E, c e * edgeVec e x = eVec p x + eVec q x) ∧ ∑ e ∈ E, (c e).natAbs ≤ k) ↔
      (∃ steps : List (Fin n × Fin n),
        IsWalk E p q steps ∧ steps.length % 2 = 1 ∧ steps.length ≤ k)) := by
  intro k
  constructor
  · rintro ⟨c, hc, hle⟩
    obtain ⟨steps, hw, hodd, hlen, _⟩ := coeffs_to_odd_walk E hE p q c hc
    exact ⟨steps, hw, hodd, le_trans hlen hle⟩
  · rintro ⟨steps, hw, hodd, hlen⟩
    obtain ⟨c, hc, hnorm, _⟩ := walk_to_coeffs E hw hodd
    exact ⟨c, hc, le_trans hnorm hlen⟩

end GeneralGraph

/-! ## Concrete `Fin 5` (`triPlusTail`) verification of rungs 1, 3, 5, 7 -/

def triPlusTail : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (0, 2), (1, 2), (2, 3), (3, 4)}

lemma triPlusTail_ordered : ∀ e ∈ triPlusTail, e.1 < e.2 := by
  decide

private def cRung1 : Fin 5 × Fin 5 → ℤ
  | (3, 4) => 1
  | _ => 0

private def cRung3 : Fin 5 × Fin 5 → ℤ
  | (2, 3) => 1
  | (1, 2) => -1
  | (0, 1) => 1
  | _ => 0

private def cRung5 : Fin 5 × Fin 5 → ℤ
  | (2, 3) => 2
  | (0, 2) => -1
  | (1, 2) => -1
  | (0, 1) => 1
  | _ => 0

private def cRung7 : Fin 5 × Fin 5 → ℤ
  | (3, 4) => 2
  | (2, 3) => -2
  | (0, 2) => 1
  | (1, 2) => 1
  | (0, 1) => -1
  | _ => 0

theorem triPlusTail_rung_1 :
    (∀ x : Fin 5, ∑ e ∈ triPlusTail, cRung1 e * edgeVec e x = eVec 3 x + eVec 4 x) ∧
    ∑ e ∈ triPlusTail, (cRung1 e).natAbs = 1 := by
  decide +kernel

theorem triPlusTail_rung_3 :
    (∀ x : Fin 5, ∑ e ∈ triPlusTail, cRung3 e * edgeVec e x = eVec 3 x + eVec 0 x) ∧
    ∑ e ∈ triPlusTail, (cRung3 e).natAbs = 3 := by
  decide +kernel

theorem triPlusTail_rung_5 :
    (∀ x : Fin 5, ∑ e ∈ triPlusTail, cRung5 e * edgeVec e x = eVec 3 x + eVec 3 x) ∧
    ∑ e ∈ triPlusTail, (cRung5 e).natAbs = 5 := by
  decide +kernel

theorem triPlusTail_rung_7 :
    (∀ x : Fin 5, ∑ e ∈ triPlusTail, cRung7 e * edgeVec e x = eVec 4 x + eVec 4 x) ∧
    ∑ e ∈ triPlusTail, (cRung7 e).natAbs = 7 := by
  decide +kernel

theorem triPlusTail_walk_rung_7 :
    ∃ steps : List (Fin 5 × Fin 5),
      IsWalk triPlusTail 4 4 steps ∧ steps.length % 2 = 1 ∧ steps.length ≤ 7 := by
  obtain ⟨steps, hw, hodd, hlen, _⟩ :=
    coeffs_to_odd_walk triPlusTail triPlusTail_ordered 4 4 cRung7 triPlusTail_rung_7.1
  exact ⟨steps, hw, hodd, le_trans hlen (le_of_eq triPlusTail_rung_7.2)⟩

#print axioms parity_sum_c
#print axioms parity_odd_l1
#print axioms walk_to_coeffs
#print axioms trail_induction
#print axioms coeffs_to_odd_walk
#print axioms min_l1_eq_min_odd_walk
#print axioms triPlusTail_rung_1
#print axioms triPlusTail_rung_3
#print axioms triPlusTail_rung_5
#print axioms triPlusTail_rung_7
#print axioms triPlusTail_walk_rung_7

end Physics.SpaceTime.TheRungIsAnOddWalk
