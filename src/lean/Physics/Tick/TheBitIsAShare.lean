import Mathlib
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks

/-!
# The bit is a share

**Records:** CRY-1148, CRY-1184
**Shows:**
- `bit_zero_and_counts`: `g a = pair a (W⁻¹ *ᵥ theta)` on all `240` roots (`126` empty, `114` carrying; histogram `{-2: 1, -1: 56, 0: 126, 1: 56, 2: 1}`).
- `rings_partition_and_speed`: the `23` `W`-orbits close (`(W ^ L) *ᵥ s = s`), partition all `240` roots of `rl`, and satisfy the `bA` bookkeeping check `30 * (R.map g).sum = -(R.length : ℤ) * f s`.
- `three_rings_patterns`: both length-`3` rings have `[g r0, g r1, g r2]` a cyclic shift of `[1, 0, -1]` or `[-1, 0, 1]`.
- `three_bits_sum_zero`: any non-zero triple `(a, b, c)` with `a, b, c ∈ {-1, 0, 1}` and `a + b + c = 0` is a permutation of `(1, 0, -1)`.
**Does not show:**
- `E8Storeys.E8`, `Roof.pair`, `ThreeAndFamilies.rl`, `TickIsThreeClocks.W`.
- Highest closing root `theta = ![2, 3, 4, 6, 5, 4, 3, 2]`, fixed-line vector `bA`, and `23` `W`-ring seeds.
- Reading B ring comparisons (`H`, `alpha_2`), physical identification of speed with net share, or continuum walk dynamics (`B7`, `B8`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TheBitIsAShare

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W)

set_option maxHeartbeats 4000000

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
abbrev Vec8 := Fin 8 → ℤ

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

def mul8 (A B : Mat8) : Mat8 := Matrix.of fun r c =>
  A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c +
  A r 4 * B 4 c + A r 5 * B 5 c + A r 6 * B 6 c + A r 7 * B 7 c

private lemma mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

private lemma mul8_eq (A B : Mat8) : A * B = mul8 A B := by
  ext r c; simp [Matrix.mul_apply, Fin.sum_univ_succ, mul8]; ring

def pow8 (A : Mat8) : ℕ → Mat8
  | 0 => 1
  | n + 1 => mul8 A (pow8 A n)

private lemma pow8_eq (A : Mat8) (n : ℕ) : A ^ n = pow8 A n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ', ih, mul8_eq]; rfl

def pair8 (u v : Vec8) : ℤ :=
  ∑ i : Fin 8, u i * (E8 i 0 * v 0 + E8 i 1 * v 1 + E8 i 2 * v 2 + E8 i 3 * v 3 +
                      E8 i 4 * v 4 + E8 i 5 * v 5 + E8 i 6 * v 6 + E8 i 7 * v 7)

private lemma pair_eq_pair8 (u v : Vec8) : pair u v = pair8 u v := by
  simp only [pair, pair8]
  apply Finset.sum_congr rfl; intro i _
  congr 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

def theta : Vec8 := ![2, 3, 4, 6, 5, 4, 3, 2]
def bA : Vec8 := ![-3, -6, -8, -15, -10, -6, -3, -1]
def Winv : Mat8 :=
  ![![-1, 0, 1, 0, 0, 0, 0, -2],
    ![0, -1, 0, 1, 0, 0, 0, -3],
    ![-1, 0, 0, 1, 0, 0, 0, -4],
    ![-1, -1, 0, 2, 0, 0, 0, -6],
    ![0, 0, 0, 1, 0, 0, 0, -5],
    ![0, 0, 0, 0, 1, 0, 0, -4],
    ![0, 0, 0, 0, 0, 1, 0, -3],
    ![0, 0, 0, 0, 0, 0, 1, -2]]

def gBit (a : Vec8) : ℤ := pair (W *ᵥ a) theta
def gBitFast (a : Vec8) : ℤ := pair8 (mulVec8 W a) theta
def fCharge (a : Vec8) : ℤ := pair a bA
def fFast (a : Vec8) : ℤ := pair8 a bA

private lemma gBit_eq (a : Vec8) : gBit a = gBitFast a := by
  simp only [gBit, gBitFast, mulVec8_eq, pair_eq_pair8]

private lemma fCharge_eq (a : Vec8) : fCharge a = fFast a := by
  simp only [fCharge, fFast, pair_eq_pair8]

theorem bit_zero_and_counts :
    W * Winv = 1 ∧
    (∀ a ∈ rl, gBit a = pair a (Winv *ᵥ theta)) ∧
    (∀ a ∈ rl, gBit a = 0 ↔ pair a (Winv *ᵥ theta) = 0) ∧
    (rl.filter fun a => gBit a == 0).length = 126 ∧
    (rl.filter fun a => gBit a != 0).length = 114 ∧
    (rl.filter fun a => gBit a == -2).length = 1 ∧
    (rl.filter fun a => gBit a == -1).length = 56 ∧
    (rl.filter fun a => gBit a == 1).length = 56 ∧
    (rl.filter fun a => gBit a == 2).length = 1 := by
  have hw : mul8 W Winv = 1 := by decide +kernel
  have hdual : (rl.all fun a => decide (gBitFast a = pair8 a (mulVec8 Winv theta))) = true := by
    decide +kernel
  have h126 : (rl.filter fun a => gBitFast a == 0).length = 126 := by decide +kernel
  have h114 : (rl.filter fun a => gBitFast a != 0).length = 114 := by decide +kernel
  have hm2 : (rl.filter fun a => gBitFast a == -2).length = 1 := by decide +kernel
  have hm1 : (rl.filter fun a => gBitFast a == -1).length = 56 := by decide +kernel
  have hp1 : (rl.filter fun a => gBitFast a == 1).length = 56 := by decide +kernel
  have hp2 : (rl.filter fun a => gBitFast a == 2).length = 1 := by decide +kernel
  refine ⟨by rw [mul8_eq]; exact hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [gBit_eq, mulVec8_eq, pair_eq_pair8]
    exact decide_eq_true_iff.mp (List.all_eq_true.mp hdual a ha)
  · intro a ha
    have heq := (by rw [gBit_eq, mulVec8_eq, pair_eq_pair8]; exact decide_eq_true_iff.mp (List.all_eq_true.mp hdual a ha) : gBit a = pair a (Winv *ᵥ theta))
    rw [heq]
  · simp only [gBit_eq]; exact h126
  · simp only [gBit_eq]; exact h114
  · simp only [gBit_eq]; exact hm2
  · simp only [gBit_eq]; exact hm1
  · simp only [gBit_eq]; exact hp1
  · simp only [gBit_eq]; exact hp2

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
  ext i
  fin_cases i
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
  intro xs
  induction xs with
  | nil => intro ys; simp [mergeInt]
  | cons x xs ih =>
    intro ys
    simp only [mergeInt]
    induction ys with
    | nil => simp [mergeInt.go]
    | cons y ys' ihy =>
      unfold mergeInt.go
      split_ifs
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
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma sortInt_perm (l : List ℤ) : (sortInt l).Perm l := by
  unfold sortInt
  have h : ∀ n b, (msortRounds n b).flatten.Perm b.flatten := by
    intro n
    induction n with
    | zero => intro b; exact List.Perm.refl _
    | succ k ih => intro b; exact (ih (mergePairs b)).trans (mergePairs_perm b)
  exact (h 8 _).trans (by rw [flatten_map_sing])

def isStrictSorted : List ℤ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictSorted (y :: rest)

private lemma lt_all_of_strictSorted :
    ∀ (x : ℤ) (l : List ℤ), isStrictSorted (x :: l) = true → ∀ z ∈ l, x < z := by
  intro x l
  induction l generalizing x with
  | nil => intro _ z hz; cases hz
  | cons y r ih =>
    intro h z hz
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact lt_trans h.1 (ih y h.2 z hz')

private lemma nodup_of_strictSorted : ∀ l : List ℤ, isStrictSorted l = true → l.Nodup := by
  intro l h
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.nodup_singleton a
    | cons b r =>
      have h' := h
      simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [List.nodup_cons]
      exact ⟨fun hmem => lt_irrefl a (lt_all_of_strictSorted a (b :: r) h a hmem), ih h'.2⟩

theorem rings_partition_and_speed :
    seeds23.length = 23 ∧
    allRings.flatten.length = 240 ∧
    allRings.flatten.Nodup ∧
    (allRings.flatten.all fun a => rl.contains a) = true ∧
    (rl.all fun a => allRings.flatten.contains a) = true ∧
    (seeds23.all fun (s, L) =>
      let R := ringOf (s, L)
      decide (mulVec8 W (R.getD (L - 1) s) = s ∧
              30 * (R.map gBitFast).sum = -(L : ℤ) * fFast s)) = true := by
  have harBox : (allRings.flatten.all inBox20) = true := by decide +kernel
  have hrlBox : (rl.all inBox20) = true := by decide +kernel
  have hsorted : isStrictSorted (sortInt (allRings.flatten.map packVec)) = true := by
    decide +kernel
  have hndSorted : (sortInt (allRings.flatten.map packVec)).Nodup :=
    nodup_of_strictSorted _ hsorted
  have hnodup : allRings.flatten.Nodup :=
    List.Nodup.of_map packVec ((sortInt_perm (allRings.flatten.map packVec)).nodup_iff.mp hndSorted)
  have hsortEq : sortInt (allRings.flatten.map packVec) = sortInt (rl.map packVec) := by
    decide +kernel
  have hperm1 : (sortInt (allRings.flatten.map packVec)).Perm (allRings.flatten.map packVec) :=
    sortInt_perm (allRings.flatten.map packVec)
  have hperm2 : (sortInt (rl.map packVec)).Perm (rl.map packVec) :=
    sortInt_perm (rl.map packVec)
  have hpermP : (allRings.flatten.map packVec).Perm (rl.map packVec) := by
    rw [← hsortEq] at hperm2
    exact hperm1.symm.trans hperm2
  have harMem : ∀ a ∈ allRings.flatten, a ∈ rl := by
    intro a ha
    have hmem : packVec a ∈ rl.map packVec :=
      hpermP.mem_iff.mp (List.mem_map_of_mem ha)
    rcases List.mem_map.mp hmem with ⟨b, hb, hbe⟩
    have haBox := List.all_eq_true.mp harBox a ha
    have hbBox := List.all_eq_true.mp hrlBox b hb
    exact (packVec_inj hbBox haBox hbe) ▸ hb
  have hrlMem : ∀ a ∈ rl, a ∈ allRings.flatten := by
    intro a ha
    have hmem : packVec a ∈ allRings.flatten.map packVec :=
      hpermP.symm.mem_iff.mp (List.mem_map_of_mem ha)
    rcases List.mem_map.mp hmem with ⟨b, hb, hbe⟩
    have haBox := List.all_eq_true.mp hrlBox a ha
    have hbBox := List.all_eq_true.mp harBox b hb
    exact (packVec_inj hbBox haBox hbe) ▸ hb
  have h1 : (allRings.flatten.all fun a => rl.contains a) = true :=
    List.all_eq_true.mpr fun a ha => List.elem_eq_true_of_mem (harMem a ha)
  have h2 : (rl.all fun a => allRings.flatten.contains a) = true :=
    List.all_eq_true.mpr fun a ha => List.elem_eq_true_of_mem (hrlMem a ha)
  refine ⟨by decide, by decide +kernel, hnodup, h1, h2, by decide +kernel⟩

theorem three_rings_patterns :
    let rings3 := seeds23.filter fun p => p.2 == 3
    rings3.length = 2 ∧
    (rings3.all fun p =>
      let pat := (ringOf p).map gBitFast
      decide (pat = [1, 0, -1] ∨ pat = [0, -1, 1] ∨ pat = [-1, 1, 0] ∨
              pat = [-1, 0, 1] ∨ pat = [0, 1, -1] ∨ pat = [1, -1, 0])) = true := by
  refine ⟨by decide, by decide +kernel⟩

theorem three_bits_sum_zero (a b c : ℤ)
    (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hc : c = -1 ∨ c = 0 ∨ c = 1)
    (hsum : a + b + c = 0)
    (hnz : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    [a, b, c] = [1, 0, -1] ∨ [a, b, c] = [0, -1, 1] ∨ [a, b, c] = [-1, 1, 0] ∨
    [a, b, c] = [-1, 0, 1] ∨ [a, b, c] = [0, 1, -1] ∨ [a, b, c] = [1, -1, 0] := by
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl <;>
  first | omega | decide

#print axioms bit_zero_and_counts
#print axioms rings_partition_and_speed
#print axioms three_rings_patterns
#print axioms three_bits_sum_zero

end Physics.Tick.TheBitIsAShare
