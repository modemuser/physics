import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# Empty ticks of a ring

**Records:** CRY-1235
**Shows:**
- `rings_partition_rl`: the `23` `W`-rings close (`W^L *ᵥ s = s`), have lengths summing to `240`, are pairwise disjoint (`Nodup`), and cover `ThreeAndFamilies.rl`.
- `abs_g_le_one_off_theta`: for every ring not containing `±theta`, every root `a` on that ring has `-1 ≤ g a ∧ g a ≤ 1`, and `|g a| = 2` occurs only on the two length-`30` rings holding `±theta`.
- `ms_formula_on_all_rings`: for every ring `(s, L)` in `seeds23`, the ring mean square of `g(a) = pair (W *ᵥ a) theta` equals `msQ s = f(s)^2 / 900 + |P_2 s|^2 / 2 + |P_3 s|^2 / 3 + |P_5 s|^2 / 5` (using only the rational total `P_5 = P5_30 / 30`).
- `empty_ticks_of_ring`: for every ring `(s, L)` in `seeds23`, `emptyCount R = L * (1 - msQ s) + 3 * [R holds ±theta]`.
- `theta_five_plane_equidistribution`: `pair theta (P5_30 *ᵥ theta) = 24` (`|P_5 θ|^2 = 4/5`) and `∑_{k < 30} eps5 (k % 5) * pair theta ((W^k) *ᵥ theta) = 0`, showing `θ` splits `2/5 + 2/5` across the two five-planes without needing `ℚ(√5)`.
**Does not show:**
- `E8Storeys.E8`, `Roof.pair`, `ThreeAndFamilies.rl` (`240` E8 roots).
- `TickIsThreeClocks.W`, `theta`, `b`, `P2_30`, `P3_30`, `P5_30` (outward reflection order).
- `seeds23`: the `23` ring seeds and lengths `(seed, L)` (certified to close and partition `rl`).
- Spectral decomposition of `P_5` into the two individual five-planes over `ℚ(√5)`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.EmptyTicksOfARing

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta b P2_30 P3_30 P5_30)

set_option maxHeartbeats 4000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

private lemma mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

def pair8 (u v : Vec8) : ℤ :=
  ∑ i : Fin 8, u i * (E8 i 0 * v 0 + E8 i 1 * v 1 + E8 i 2 * v 2 + E8 i 3 * v 3 +
                      E8 i 4 * v 4 + E8 i 5 * v 5 + E8 i 6 * v 6 + E8 i 7 * v 7)

private lemma pair_eq_pair8 (u v : Vec8) : pair u v = pair8 u v := by
  simp only [pair, pair8]
  apply Finset.sum_congr rfl; intro i _
  congr 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

def g (a : Vec8) : ℤ := pair (W *ᵥ a) theta
def gFast (a : Vec8) : ℤ := pair8 (mulVec8 W a) theta

private lemma g_eq_gFast (a : Vec8) : g a = gFast a := by
  simp only [g, gFast, mulVec8_eq, pair_eq_pair8]

def seeds23 : List (Vec8 × ℕ) := [
  (![-1, -2, -2, -3, -2, -2, -1, -1], 2),
  (![-1, -1, -2, -2, -1, -1, -1, 0], 3),
  (![1, 1, 2, 2, 1, 1, 1, 0], 3),
  (![-1, -1, -2, -2, -2, -1, 0, 0], 5),
  (![0, -1, -1, -1, -1, 0, 0, 0], 5),
  (![0, 0, 0, -1, 0, 0, 0, 0], 5),
  (![0, 0, 0, 1, 0, 0, 0, 0], 5),
  (![0, 1, 1, 1, 1, 0, 0, 0], 5),
  (![1, 1, 2, 2, 2, 1, 0, 0], 5),
  (![0, 0, 0, -1, -1, 0, 0, 0], 6),
  (![0, 0, 0, 1, 1, 0, 0, 0], 6),
  (![-1, -2, -2, -3, -2, -1, 0, 0], 10),
  (![-1, -1, -1, -1, -1, -1, 0, 0], 10),
  (![0, -1, 0, 0, 0, 0, 0, 0], 10),
  (![0, 1, 0, 0, 0, 0, 0, 0], 10),
  (![-1, -1, -2, -2, -1, 0, 0, 0], 15),
  (![-1, -1, -1, -1, -1, 0, 0, 0], 15),
  (![-1, 0, -1, 0, 0, 0, 0, 0], 15),
  (![-1, 0, 0, 0, 0, 0, 0, 0], 15),
  (![1, 0, 0, 0, 0, 0, 0, 0], 15),
  (![1, 0, 1, 0, 0, 0, 0, 0], 15),
  (![-1, -1, -1, -1, 0, 0, 0, 0], 30),
  (![0, -1, -1, -1, 0, 0, 0, 0], 30)
]

def ringOf (p : Vec8 × ℕ) : List Vec8 := List.iterate (mulVec8 W) p.1 p.2
def allRings : List (List Vec8) := seeds23.map ringOf

def packVec (v : Vec8) : ℤ :=
  v 0 + 100 * (v 1 + 100 * (v 2 + 100 * (v 3 + 100 * (v 4 + 100 * (v 5 + 100 * (v 6 + 100 * v 7))))))

def inBox20 (v : Vec8) : Bool :=
  decide ((-20 < v 0 ∧ v 0 < 20) ∧ (-20 < v 1 ∧ v 1 < 20) ∧ (-20 < v 2 ∧ v 2 < 20) ∧ (-20 < v 3 ∧ v 3 < 20) ∧
          (-20 < v 4 ∧ v 4 < 20) ∧ (-20 < v 5 ∧ v 5 < 20) ∧ (-20 < v 6 ∧ v 6 < 20) ∧ (-20 < v 7 ∧ v 7 < 20))

private lemma packVec_step {a b x y : ℤ} (ha : -20 < a ∧ a < 20) (hb : -20 < b ∧ b < 20)
    (h : a + 100 * x = b + 100 * y) : a = b ∧ x = y := by omega

private lemma packVec_inj {u v : Vec8} (hu : inBox20 u = true) (hv : inBox20 v = true)
    (h : packVec u = packVec v) : u = v := by
  simp only [inBox20, decide_eq_true_eq] at hu hv
  simp only [packVec] at h
  have s0 := packVec_step hu.1 hv.1 h
  have s1 := packVec_step hu.2.1 hv.2.1 s0.2
  have s2 := packVec_step hu.2.2.1 hv.2.2.1 s1.2
  have s3 := packVec_step hu.2.2.2.1 hv.2.2.2.1 s2.2
  have s4 := packVec_step hu.2.2.2.2.1 hv.2.2.2.2.1 s3.2
  have s5 := packVec_step hu.2.2.2.2.2.1 hv.2.2.2.2.2.1 s4.2
  have s6 := packVec_step hu.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 s5.2
  ext i; fin_cases i
  · exact s0.1
  · exact s1.1
  · exact s2.1
  · exact s3.1
  · exact s4.1
  · exact s5.1
  · exact s6.1
  · exact s6.2

def mergeInt : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, ys =>
    let rest := mergeInt xs
    let rec go : List ℤ → List ℤ
      | [] => x :: xs
      | y :: ys' => if x ≤ y then x :: rest (y :: ys') else y :: go ys'
    go ys

private lemma mergeInt_perm : ∀ xs ys : List ℤ, (mergeInt xs ys).Perm (xs ++ ys) := by
  intro xs; induction xs with
  | nil => intro ys; simp [mergeInt]
  | cons x xs ih =>
    intro ys; simp only [mergeInt]
    induction ys with
    | nil => simp [mergeInt.go]
    | cons y ys' ihy =>
      unfold mergeInt.go; split_ifs
      · exact List.Perm.cons x (ih (y :: ys'))
      · exact (List.Perm.cons y ihy).trans List.perm_middle.symm

def mergePairs : List (List ℤ) → List (List ℤ)
  | a :: b :: r => mergeInt a b :: mergePairs r
  | xs => xs

private lemma mergePairs_perm (b : List (List ℤ)) :
    (mergePairs b).flatten.Perm b.flatten := by
  match b with
  | [] => simp [mergePairs]
  | [a] => simp [mergePairs]
  | a :: c :: r =>
    simp only [mergePairs, List.flatten_cons]
    exact ((mergeInt_perm a c).append (mergePairs_perm r)).trans (by rw [List.append_assoc])

def msortRounds : ℕ → List (List ℤ) → List (List ℤ)
  | 0, x => x
  | n + 1, x => msortRounds n (mergePairs x)

def sortInt (l : List ℤ) : List ℤ :=
  (msortRounds 8 (l.map fun x => [x])).flatten

private lemma flatten_map_sing (l : List ℤ) : (l.map fun x => [x]).flatten = l := by
  induction l with | nil => rfl | cons x xs ih => simp [ih]

private lemma sortInt_perm (l : List ℤ) : (sortInt l).Perm l := by
  unfold sortInt
  have h : ∀ n b, (msortRounds n b).flatten.Perm b.flatten := by
    intro n; induction n with
    | zero => intro b; exact List.Perm.refl _
    | succ k ih => intro b; exact (ih (mergePairs b)).trans (mergePairs_perm b)
  exact (h 8 _).trans (by rw [flatten_map_sing])

def isStrictSorted : List ℤ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictSorted (y :: rest)

private lemma lt_all_of_strictSorted :
    ∀ (x : ℤ) (l : List ℤ), isStrictSorted (x :: l) = true → ∀ z ∈ l, x < z := by
  intro x l; induction l generalizing x with
  | nil => intro _ z hz; cases hz
  | cons y r ih =>
    intro h z hz
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact lt_trans h.1 (ih y h.2 z hz')

private lemma nodup_of_strictSorted : ∀ l : List ℤ, isStrictSorted l = true → l.Nodup := by
  intro l h; induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.nodup_singleton a
    | cons b r =>
      have h' := h
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [List.nodup_cons]
      exact ⟨fun hmem => lt_irrefl a (lt_all_of_strictSorted a (b :: r) h a hmem), ih h'.2⟩

theorem rings_partition_rl :
    seeds23.length = 23 ∧
    allRings.flatten.length = 240 ∧
    allRings.flatten.Nodup ∧
    (∀ a, a ∈ allRings.flatten ↔ a ∈ rl) ∧
    (seeds23.all fun (s, L) => decide (mulVec8 W ((ringOf (s, L)).getD (L - 1) s) = s)) = true := by
  have harBox : (allRings.flatten.all inBox20) = true := by decide +kernel
  have hrlBox : (rl.all inBox20) = true := by decide +kernel
  have hsorted : isStrictSorted (sortInt (allRings.flatten.map packVec)) = true := by
    decide +kernel
  have hnodup : allRings.flatten.Nodup :=
    List.Nodup.of_map packVec
      ((sortInt_perm (allRings.flatten.map packVec)).nodup_iff.mp (nodup_of_strictSorted _ hsorted))
  have hsortEq : sortInt (allRings.flatten.map packVec) = sortInt (rl.map packVec) := by
    decide +kernel
  have hpermP : (allRings.flatten.map packVec).Perm (rl.map packVec) := by
    have h1 := sortInt_perm (allRings.flatten.map packVec)
    have h2 := sortInt_perm (rl.map packVec)
    rw [← hsortEq] at h2
    exact h1.symm.trans h2
  have hiff : ∀ a, a ∈ allRings.flatten ↔ a ∈ rl := by
    intro a; constructor
    · intro ha
      rcases List.mem_map.mp (hpermP.mem_iff.mp (List.mem_map_of_mem ha)) with ⟨b, hb, hbe⟩
      exact (packVec_inj (List.all_eq_true.mp hrlBox b hb) (List.all_eq_true.mp harBox a ha) hbe) ▸ hb
    · intro ha
      rcases List.mem_map.mp (hpermP.symm.mem_iff.mp (List.mem_map_of_mem ha)) with ⟨b, hb, hbe⟩
      exact (packVec_inj (List.all_eq_true.mp harBox b hb) (List.all_eq_true.mp hrlBox a ha) hbe) ▸ hb
  exact ⟨by decide, by decide +kernel, hnodup, hiff, by decide +kernel⟩

/-! ## §2 `|g| ≤ 1` off `±θ`, mean square `ms`, and empty ticks of a ring -/

def negTheta : Vec8 := fun i => -theta i

def holdsTheta (R : List Vec8) : Bool :=
  R.any fun a => decide (a = theta ∨ a = negTheta)

theorem abs_g_le_one_off_theta :
    (allRings.filter holdsTheta).length = 2 ∧
    (∀ R ∈ allRings, holdsTheta R = false → ∀ a ∈ R, -1 ≤ g a ∧ g a ≤ 1) := by
  have h2 : (allRings.filter holdsTheta).length = 2 := by decide +kernel
  have hchk : (allRings.all fun R =>
      if holdsTheta R then true
      else R.all fun a => decide (-1 ≤ gFast a ∧ gFast a ≤ 1)) = true := by decide +kernel
  refine ⟨h2, ?_⟩
  intro R hR hfalse a ha
  have hR' := List.all_eq_true.mp hchk R hR
  simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hR'
  have ha' := decide_eq_true_iff.mp (List.all_eq_true.mp hR' a ha)
  rwa [g_eq_gFast]

/-- `900 * ms(a)` in exact integers using `P2_30, P3_30, P5_30` (only the total `P5`). -/
def ms900 (a : Vec8) : ℤ :=
  (pair8 a b) ^ 2 +
  15 * pair8 a (mulVec8 P2_30 a) +
  10 * pair8 a (mulVec8 P3_30 a) +
  6 * pair8 a (mulVec8 P5_30 a)

noncomputable def msQ (a : Vec8) : ℚ :=
  ((pair a b : ℚ) ^ 2) / 900 +
  (pair a (P2_30 *ᵥ a) : ℚ) / 60 +
  (pair a (P3_30 *ᵥ a) : ℚ) / 90 +
  (pair a (P5_30 *ᵥ a) : ℚ) / 150

private lemma msQ_eq_div_900 (a : Vec8) :
    msQ a = (ms900 a : ℚ) / 900 := by
  simp only [msQ, ms900, pair_eq_pair8, mulVec8_eq]
  push_cast; ring

def emptyCount (R : List Vec8) : ℕ :=
  (R.filter fun a => g a == 0).length

def emptyCountFast (R : List Vec8) : ℕ :=
  (R.filter fun a => gFast a == 0).length

private lemma emptyCount_eq (R : List Vec8) : emptyCount R = emptyCountFast R := by
  simp only [emptyCount, emptyCountFast, g_eq_gFast]

theorem ms_formula_on_all_rings :
    ∀ p ∈ seeds23,
      let R := ringOf p
      ((R.map fun a => ((g a : ℚ) ^ 2)).sum) / (p.2 : ℚ) = msQ p.1 := by
  have hchk : (seeds23.all fun p =>
      let R := ringOf p
      decide (900 * (R.map fun a => (gFast a) ^ 2).sum = (p.2 : ℤ) * ms900 p.1)) = true := by
    decide +kernel
  have hpos : (seeds23.all fun p => decide (0 < p.2)) = true := by decide
  intro p hp
  have hz := decide_eq_true_iff.mp (List.all_eq_true.mp hchk p hp)
  have hp0 : (p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (decide_eq_true_iff.mp (List.all_eq_true.mp hpos p hp)))
  have hq : 900 * ((ringOf p).map fun a => ((g a : ℚ) ^ 2)).sum = (p.2 : ℚ) * (ms900 p.1 : ℚ) := by
    have hc := congrArg (Int.cast : ℤ → ℚ) hz
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_list_sum, List.map_map, Int.cast_mul, Int.cast_natCast] at hc
    have hmap : ((ringOf p).map fun a => ((g a : ℚ) ^ 2)) =
        ((ringOf p).map (Int.cast ∘ fun a => gFast a ^ 2)) := by
      apply List.map_congr_left; intro a _; simp [g_eq_gFast]
    rw [hmap]; exact hc
  rw [msQ_eq_div_900]
  field_simp
  linarith

theorem empty_ticks_of_ring :
    ∀ p ∈ seeds23,
      let R := ringOf p
      (emptyCount R : ℚ) = (p.2 : ℚ) * (1 - msQ p.1) + (if holdsTheta R then 3 else 0) := by
  have hchk : (seeds23.all fun p =>
      let R := ringOf p
      decide (900 * (emptyCountFast R : ℤ) =
        900 * (p.2 : ℤ) - (p.2 : ℤ) * ms900 p.1 + (if holdsTheta R then 2700 else 0))) = true := by
    decide +kernel
  intro p hp
  have hz := decide_eq_true_iff.mp (List.all_eq_true.mp hchk p hp)
  have hq : (900 : ℚ) * (emptyCount (ringOf p) : ℚ) =
      900 * (p.2 : ℚ) - (p.2 : ℚ) * (ms900 p.1 : ℚ) + (if holdsTheta (ringOf p) then 2700 else 0) := by
    rw [emptyCount_eq]
    have hc := congrArg (Int.cast : ℤ → ℚ) hz
    split_ifs at hc ⊢ <;> push_cast at hc ⊢ <;> linarith
  dsimp only
  rw [msQ_eq_div_900]
  split_ifs at hq ⊢ <;> linarith

/-! ## §3 Equidistribution of `θ` over the two five-planes (rational check) -/

def eps5 (r : ℕ) : ℤ :=
  if r == 1 || r == 4 then 1
  else if r == 2 || r == 3 then -1
  else 0

def powVec8 (M : Mat8) : ℕ → Vec8 → Vec8
  | 0, v => v
  | k + 1, v => mulVec8 M (powVec8 M k v)

private lemma powVec8_eq (M : Mat8) (k : ℕ) (v : Vec8) : (M ^ k) *ᵥ v = powVec8 M k v := by
  induction k generalizing v with
  | zero => simp [powVec8]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulVec8_eq]
    rfl

theorem theta_five_plane_equidistribution :
    pair theta (P5_30 *ᵥ theta) = 24 ∧
    ((List.range 30).map fun k => eps5 (k % 5) * pair theta ((W ^ k) *ᵥ theta)).sum = 0 := by
  have h1 : pair8 theta (mulVec8 P5_30 theta) = 24 := by decide +kernel
  have h2 : ((List.range 30).map fun k => eps5 (k % 5) * pair8 theta (powVec8 W k theta)).sum = 0 := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · simpa [pair_eq_pair8, mulVec8_eq] using h1
  · simpa [pair_eq_pair8, powVec8_eq] using h2

end Physics.Counts.EmptyTicksOfARing

#print axioms Physics.Counts.EmptyTicksOfARing.rings_partition_rl
#print axioms Physics.Counts.EmptyTicksOfARing.abs_g_le_one_off_theta
#print axioms Physics.Counts.EmptyTicksOfARing.ms_formula_on_all_rings
#print axioms Physics.Counts.EmptyTicksOfARing.empty_ticks_of_ring
#print axioms Physics.Counts.EmptyTicksOfARing.theta_five_plane_equidistribution
