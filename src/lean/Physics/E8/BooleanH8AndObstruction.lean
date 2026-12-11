import Physics.E8.Hamming8ToE8
import Mathlib

/-!
# Boolean `H_8` Forcing, Mod-2 `E_8` Automaton, `II_{4,4}` Obstruction, `32D`/`16D` Clifford Censuses, Palindromic Horizon, Nonlinear Bond Poisson, and `A_3^+` `Sym^2` Bijection (Lean Milestone 17)

**Records:** CRY-391, CRY-396, CRY-397, CRY-401, CRY-405
**Shows:**
- Proves the main results (zmod2_eq_one_of_ne_zero', zmod2_mul_self, zmod2_add_self, dotZ2_self_eq_dotZ2_allOnes, dotZ2_allOnes', allOnes_mem_of_selfDual, two_dvd_wt_of_selfDual, hammingWeight_allOnes) on the module's objects.
**Does not show:**
- Root-system and diagram statements only; does not identify roots with physical particles or introduce spacetime coordinates.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.BooleanH8AndObstruction

open Matrix Physics.Billiard.PocketLadder Physics.Stack.Weil16
  Physics.Billiard.Spinor32AndEuler Physics.Billiard.ChiralCliffordAndKasner
  Physics.E8.Hamming8ToE8

/-! ## §1 Minimal-Length Self-Dual `d_min >= 4` Forcing (`CRY-395`, Read AA) -/

/-- A binary linear code `C ≤ F_2^n` is self-dual (`C = C^⊥`) under standard mod-2 dot product. -/
def IsSelfDual {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ y : Fin n → ZMod 2, (∀ x ∈ C, dotZ2 x y = 0) ↔ y ∈ C

private lemma zmod2_eq_one_of_ne_zero' {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma dotZ2_self_eq_dotZ2_allOnes {n : ℕ} (x : Fin n → ZMod 2) :
    dotZ2 x x = dotZ2 x (allOnes n) := by
  unfold dotZ2 allOnes
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zmod2_mul_self, mul_one]

private lemma dotZ2_allOnes' {n : ℕ} (x : Fin n → ZMod 2) :
    dotZ2 x (allOnes n) = (hammingWeight x : ZMod 2) := by
  unfold dotZ2 allOnes hammingWeight binSupp
  simp only [mul_one]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i ≠ 0)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ x i ≠ 0), x i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, not_not] at hi
    exact hi.2
  rw [h0, add_zero]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), x i =
      ∑ _i ∈ Finset.univ.filter (fun i => x i ≠ 0), (1 : ZMod 2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter] at hi
    exact zmod2_eq_one_of_ne_zero' hi.2
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma allOnes_mem_of_selfDual {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hSD : IsSelfDual C) : allOnes n ∈ C := by
  rw [← hSD (allOnes n)]
  intro x hx
  rw [← dotZ2_self_eq_dotZ2_allOnes]
  exact (hSD x).mpr hx x hx

private lemma two_dvd_wt_of_selfDual {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hSD : IsSelfDual C) {x : Fin n → ZMod 2} (hx : x ∈ C) :
    2 ∣ hammingWeight x := by
  have h0 : dotZ2 x (allOnes n) = 0 := by
    rw [← dotZ2_self_eq_dotZ2_allOnes]
    exact (hSD x).mpr hx x hx
  rw [dotZ2_allOnes'] at h0
  exact (ZMod.natCast_eq_zero_iff (hammingWeight x) 2).mp h0

private lemma hammingWeight_allOnes (n : ℕ) : hammingWeight (allOnes n) = n := by
  unfold hammingWeight binSupp allOnes
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h1]

private lemma hammingWeight_le (n : ℕ) (x : Fin n → ZMod 2) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc (binSupp x).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

private lemma eq_zero_of_hammingWeight_zero {n : ℕ} {x : Fin n → ZMod 2}
    (hw : hammingWeight x = 0) : x = 0 := by
  ext i
  by_contra hne
  have hne' : x i ≠ 0 := hne
  have hmem : i ∈ binSupp x := by simp [binSupp, hne']
  have hpos : 0 < hammingWeight x := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

private lemma hammingWeight_allOnes_add {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight (allOnes n + x) = n - hammingWeight x := by
  have hsupp : binSupp (allOnes n + x) = (binSupp x)ᶜ := by
    ext i
    unfold binSupp
    rw [Finset.mem_compl, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Pi.add_apply, allOnes]
    have hxi : x i = 0 ∨ x i = 1 := by
      generalize h : x i = v
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hxi with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  unfold hammingWeight
  rw [hsupp, Finset.card_compl, Fintype.card_fin]

private lemma selfDual_two_mul_finrank {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hSD : IsSelfDual C) : 2 * Module.finrank (ZMod 2) C = n := by
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (C →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun x => dotZ2 x.1 y
          map_add' := fun a b => by
            simp only [Submodule.coe_add, dotZ2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            simp only [SetLike.val_smul, dotZ2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun y z => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, dotZ2, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          dotZ2, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hker : LinearMap.ker φ = C := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
    exact hSD y
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨p, hp⟩ := C.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype C)
    let g : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := f.comp p
    refine ⟨fun i => g (Pi.single i 1), ?_⟩
    ext ⟨x, hx⟩
    have hdecomp : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hpx : p x = ⟨x, hx⟩ := by
      have := congrArg (fun (L : C →ₗ[ZMod 2] C) => L ⟨x, hx⟩) hp
      simpa using this
    change dotZ2 x (fun i => g (Pi.single i 1)) = f ⟨x, hx⟩
    unfold dotZ2
    calc ∑ i : Fin n, x i * g (Pi.single i 1)
        = ∑ i : Fin n, g (x i • Pi.single i 1) := by
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      _ = g (∑ i : Fin n, x i • Pi.single i 1) := (map_sum g _ _).symm
      _ = g x := by rw [← hdecomp]
      _ = f ⟨x, hx⟩ := by simp [g, hpx]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker, finrank_top, Module.finrank_fin_fun] at hrk
  have hdual : Module.finrank (ZMod 2) (C →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) C := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  rw [hdual] at hrk
  omega

private lemma card_of_selfDual {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    [DecidablePred (· ∈ C)] (hSD : IsSelfDual C) :
    (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ C)).card = 2 ^ (n / 2) := by
  have hfr := selfDual_two_mul_finrank hSD
  have hnc : Nat.card C = 2 ^ (Module.finrank (ZMod 2) C) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
    simp [Nat.card_eq_fintype_card]
  have hfr2 : Module.finrank (ZMod 2) C = n / 2 := by omega
  rw [hfr2] at hnc
  have hcard : Fintype.card C = (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ C)).card := by
    rw [Fintype.card_subtype]
  rw [← hcard, ← Nat.card_eq_fintype_card, hnc]

/-- **Theorem 1 (Minimal-Length Self-Dual `d_min >= 4` Forces `n = 8` and `4 | wt(c)`, `CRY-395`):**
For EVERY block length `1 <= n <= 8`, requiring ONLY self-duality (`C = C^perp`) and
single-error-correction (`d_min >= 4`) dissolves the doubly-even axiom `4 | wt(c)` completely
and forces `n = 8` and `IsTypeII C`. (At `n = 12`, Type I `[12, 6, 4]` codes exist.) -/
theorem self_dual_dmin4_forces_n8_and_typeII (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hSD : IsSelfDual C)
    (hd4 : ∀ x ∈ C, x ≠ 0 → 4 ≤ hammingWeight x) :
    n = 8 ∧ IsTypeII C := by
  classical
  have hall : allOnes n ∈ C := allOnes_mem_of_selfDual hSD
  have hall_ne : allOnes n ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, by omega⟩
    have : (1 : ZMod 2) = 0 := h
    exact absurd this (by decide)
  have hn4 : 4 ≤ n := by
    have := hd4 (allOnes n) hall hall_ne
    rwa [hammingWeight_allOnes] at this
  have h2n : 2 ∣ n := by
    have := two_dvd_wt_of_selfDual hSD hall
    rwa [hammingWeight_allOnes] at this
  have hn8 : n = 8 := by
    by_contra hne8
    have hn6 : n ≤ 6 := by omega
    have hcard := card_of_selfDual hSD
    have hsub : Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ C) ⊆ {0, allOnes n} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hwx : 4 ≤ hammingWeight x := hd4 x hx hx0
        have hmem_c : allOnes n + x ∈ C := Submodule.add_mem C hall hx
        have hwc : hammingWeight (allOnes n + x) = n - hammingWeight x := hammingWeight_allOnes_add x
        have hwc_zero : allOnes n + x = 0 := by
          by_contra hc_ne
          have := hd4 (allOnes n + x) hmem_c hc_ne
          omega
        ext i
        have hi := congrFun hwc_zero i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        have hxi := congrArg (fun z => z + allOnes n i) hi
        rw [zero_add] at hxi
        have hlin : allOnes n i + x i + allOnes n i = x i := by
          rw [add_comm (allOnes n i) (x i), add_assoc, zmod2_add_self, add_zero]
        rw [hlin] at hxi
        exact hxi
    have hle2 : (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ C)).card ≤ 2 := by
      calc (Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ C)).card
          ≤ ({0, allOnes n} : Finset (Fin n → ZMod 2)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hge4 : 4 ≤ 2 ^ (n / 2) := by
      have hdiv : 2 ≤ n / 2 := by omega
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by norm_num) hdiv
    omega
  refine ⟨hn8, ?_, hSD⟩
  intro x hx
  have h2w : 2 ∣ hammingWeight x := two_dvd_wt_of_selfDual hSD hx
  have hle : hammingWeight x ≤ 8 := by rw [← hn8]; exact hammingWeight_le n x
  by_cases hx0 : x = 0
  · subst hx0
    have hw0 : hammingWeight (0 : Fin n → ZMod 2) = 0 := by
      unfold hammingWeight binSupp; simp
    rw [hw0]; exact dvd_zero 4
  · have hge4 : 4 ≤ hammingWeight x := hd4 x hx hx0
    have hne6 : hammingWeight x ≠ 6 := by
      intro h6
      have hmem_c : allOnes n + x ∈ C := Submodule.add_mem C hall hx
      have hwc : hammingWeight (allOnes n + x) = 2 := by
        have hadd := hammingWeight_allOnes_add x
        omega
      have hc_ne : allOnes n + x ≠ 0 := by
        intro hc0
        have hw0 : hammingWeight (allOnes n + x) = 0 := by
          rw [hc0]; unfold hammingWeight binSupp; simp
        omega
      have := hd4 (allOnes n + x) hmem_c hc_ne
      omega
    omega

/-- **Theorem 2 (`d_min >= 4` Uniqueness of `[8, 4, 4]` Extended Hamming Code `H_8`, `CRY-395`):**
Every self-dual binary code `C ≤ F_2^8` with `d_min >= 4` is `S_8`-permutation-equivalent to
`H_8`, and `H_8` itself is self-dual with `d_min >= 4`. -/
theorem self_dual_dmin4_unique_H8
    (C : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hSD : IsSelfDual C)
    (hd4 : ∀ x ∈ C, x ≠ 0 → 4 ≤ hammingWeight x) :
    (IsTypeII C ∧ ∃ σ : Equiv.Perm (Fin 8), permCode σ C = H8) ∧
    (IsSelfDual H8 ∧ ∀ x ∈ H8, x ≠ 0 → 4 ≤ hammingWeight x) := by
  have hT := (self_dual_dmin4_forces_n8_and_typeII 8 (by omega) (by omega) C hSD hd4).2
  have hH8 := H8_is_typeII_and_unique_up_to_perm
  refine ⟨⟨hT, hH8.2.2.2.2.2 C hT⟩, hH8.1.2, ?_⟩
  intro x hx hx0
  have h4 := hH8.1.1 x hx
  have hne0 : hammingWeight x ≠ 0 := fun hw0 => hx0 (eq_zero_of_hammingWeight_zero hw0)
  omega

/-! ## §2 Universal `pauliProd` Ring Bridge (Zero Brute-Force `16x16`/`32x32` Matrix `decide`) -/

/-- Symplectic form `omegaN N x y` on `N`-bit words directly from `adjCN`. -/
def omegaN (N x y : ℕ) : Bool :=
  (List.finRange N).foldl (fun acc i =>
    if x.testBit i.val then
      (List.finRange N).foldl (fun acc2 j =>
        if y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
    else acc) false

/-- Quadratic form `qN N x` on `N`-bit words directly from `adjCN`. -/
def qN (N x : ℕ) : Bool :=
  (List.finRange N).foldl (fun acc i =>
    if x.testBit i.val then
      let acc' := !acc
      (List.finRange N).foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc'
    else acc) false

/-- Ordered product of generators `T i` over a list `l` for bits set in `x`. -/
def pauliProdList {R : Type*} [Ring R] {N : ℕ} (T : Fin N → R) (x : ℕ) (l : List (Fin N)) : R :=
  l.foldl (fun acc i => if x.testBit i.val then acc * T i else acc) 1

/-- Ordered product `∏_{i < N, bit i of x = 1} T i` in increasing index order. -/
def pauliProd {R : Type*} [Ring R] {N : ℕ} (T : Fin N → R) (x : ℕ) : R :=
  pauliProdList T x (List.finRange N)

private def bSign (b : Bool) : ℤ := if b then -1 else 1

private lemma bSign_xor (a b : Bool) : bSign (xor a b) = bSign a * bSign b := by
  cases a <;> cases b <;> rfl

private lemma bSign_not (a : Bool) : bSign (!a) = -bSign a := by
  cases a <;> rfl

private lemma foldl_bool_shift {α : Type*} (p : α → Bool) (l : List α) :
    ∀ b : Bool, l.foldl (fun acc a => if p a then !acc else acc) b =
      xor b (l.foldl (fun acc a => if p a then !acc else acc) false) := by
  induction l with
  | nil => intro b; cases b <;> rfl
  | cons a as ih =>
      intro b
      simp only [List.foldl_cons]
      rw [ih, ih (if p a then !false else false)]
      cases p a <;> cases b <;>
        cases (as.foldl (fun acc x => if p x then !acc else acc) false) <;> rfl

private lemma foldl_mul_left {R : Type*} [Ring R] {N : ℕ} (T : Fin N → R) (x : ℕ)
    (l : List (Fin N)) :
    ∀ a : R, l.foldl (fun acc i => if x.testBit i.val then acc * T i else acc) a =
      a * pauliProdList T x l := by
  induction l with
  | nil => intro a; simp [pauliProdList]
  | cons i is ih =>
      intro a
      simp only [pauliProdList, List.foldl_cons]
      by_cases hx : x.testBit i.val = true
      · simp only [hx, ite_true, one_mul]
        rw [ih (a * T i), ih (T i), mul_assoc]
      · simp only [hx, Bool.false_eq_true, ite_false]
        exact ih a

private lemma pauliProdList_cons {R : Type*} [Ring R] {N : ℕ} (T : Fin N → R) (x : ℕ)
    (i : Fin N) (is : List (Fin N)) :
    pauliProdList T x (i :: is) =
      if x.testBit i.val then T i * pauliProdList T x is else pauliProdList T x is := by
  simp only [pauliProdList, List.foldl_cons]
  by_cases hx : x.testBit i.val = true
  · simp only [hx, ite_true, one_mul]
    exact foldl_mul_left T x is (T i)
  · simp only [hx, Bool.false_eq_true, ite_false]

private lemma pauliProdList_mul_T_comm {R : Type*} [Ring R] {N : ℕ} (T : Fin N → R)
    (hrel : ∀ i j : Fin N, T i * T j = bSign (adjCN i.val j.val) • (T j * T i))
    (x : ℕ) (l : List (Fin N)) (j : Fin N) :
    pauliProdList T x l * T j =
      bSign (l.foldl (fun acc i => if x.testBit i.val && adjCN i.val j.val then !acc else acc) false) •
        (T j * pauliProdList T x l) := by
  induction l with
  | nil => simp [pauliProdList, bSign]
  | cons i is ih =>
      rw [pauliProdList_cons]
      simp only [List.foldl_cons]
      by_cases hx : x.testBit i.val = true
      · simp only [hx, ite_true, Bool.true_and]
        rw [foldl_bool_shift, bSign_xor]
        calc
          (T i * pauliProdList T x is) * T j
              = T i * (pauliProdList T x is * T j) := mul_assoc _ _ _
          _ = T i * (bSign (is.foldl (fun acc k => if x.testBit k.val && adjCN k.val j.val then !acc else acc) false) •
                (T j * pauliProdList T x is)) := by rw [ih]
          _ = bSign (is.foldl (fun acc k => if x.testBit k.val && adjCN k.val j.val then !acc else acc) false) •
                ((T i * T j) * pauliProdList T x is) := by rw [mul_smul_comm, mul_assoc]
          _ = bSign (is.foldl (fun acc k => if x.testBit k.val && adjCN k.val j.val then !acc else acc) false) •
                (bSign (adjCN i.val j.val) • (T j * (T i * pauliProdList T x is))) := by
                  rw [hrel i j, smul_mul_assoc, mul_assoc]
          _ = (bSign (if adjCN i.val j.val then true else false) *
                bSign (is.foldl (fun acc k => if x.testBit k.val && adjCN k.val j.val then !acc else acc) false)) •
                (T j * (T i * pauliProdList T x is)) := by
                  rw [smul_smul, mul_comm]
                  cases adjCN i.val j.val <;> rfl
      · simp only [hx, Bool.false_eq_true, ite_false, Bool.false_and]
        exact ih

private lemma foldl_xor_step_shift {α : Type*} (g : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc a => xor acc (g a)) b = xor b (l.foldl (fun acc a => xor acc (g a)) false) := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a as ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor b (g a)), ih (g a)]
      cases b <;> cases g a <;> cases as.foldl (fun acc x => xor acc (g x)) false <;> rfl

private lemma foldl_bool_eq_xor {α : Type*} (p : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun acc a => if p a then !acc else acc) b =
      l.foldl (fun acc a => xor acc (p a)) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a as ih =>
      simp only [List.foldl_cons]
      have hs : (if p a then !b else b) = xor b (p a) := by cases p a <;> cases b <;> rfl
      rw [hs, ih]

private lemma omega_fold_inner_eq {N : ℕ} (x y : ℕ) (lx ly : List (Fin N)) (b : Bool) :
    lx.foldl (fun acc i =>
      if x.testBit i.val then
        ly.foldl (fun acc2 j =>
          if y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
      else acc) b =
    lx.foldl (fun acc i =>
      xor acc (if x.testBit i.val then
        ly.foldl (fun acc2 j => xor acc2 (y.testBit j.val && adjCN i.val j.val)) false
      else false)) b := by
  induction lx generalizing b with
  | nil => rfl
  | cons i is ih =>
      simp only [List.foldl_cons]
      have hs : (if x.testBit i.val then
            ly.foldl (fun acc2 j => if y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) b
          else b) =
          xor b (if x.testBit i.val then
            ly.foldl (fun acc2 j => xor acc2 (y.testBit j.val && adjCN i.val j.val)) false
          else false) := by
        by_cases hx : x.testBit i.val = true
        · simp only [hx, ite_true]
          rw [foldl_bool_eq_xor, foldl_xor_step_shift]
        · simp only [hx, Bool.false_eq_true, ite_false, Bool.xor_false]
      rw [hs, ih]

private lemma omega_fold_swap {N : ℕ} (x y : ℕ) (lx ly : List (Fin N)) :
    lx.foldl (fun acc i =>
      if x.testBit i.val then
        ly.foldl (fun acc2 j =>
          if y.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
      else acc) false =
    ly.foldl (fun acc j =>
      if y.testBit j.val then
        lx.foldl (fun acc2 i =>
          if x.testBit i.val && adjCN i.val j.val then !acc2 else acc2) acc
      else acc) false := by
  have hr : ly.foldl (fun acc j =>
      if y.testBit j.val then
        lx.foldl (fun acc2 i => if x.testBit i.val && adjCN i.val j.val then !acc2 else acc2) acc
      else acc) false =
      ly.foldl (fun acc j =>
        xor acc (if y.testBit j.val then
          lx.foldl (fun acc2 i => xor acc2 (x.testBit i.val && adjCN i.val j.val)) false
        else false)) false := by
    have hgen : ∀ (ly' : List (Fin N)) (b : Bool),
        ly'.foldl (fun acc j =>
          if y.testBit j.val then
            lx.foldl (fun acc2 i => if x.testBit i.val && adjCN i.val j.val then !acc2 else acc2) acc
          else acc) b =
        ly'.foldl (fun acc j =>
          xor acc (if y.testBit j.val then
            lx.foldl (fun acc2 i => xor acc2 (x.testBit i.val && adjCN i.val j.val)) false
          else false)) b := by
      intro ly'
      induction ly' with
      | nil => intro b; rfl
      | cons j js ih =>
          intro b
          simp only [List.foldl_cons]
          have hs : (if y.testBit j.val then
              lx.foldl (fun acc2 i => if x.testBit i.val && adjCN i.val j.val then !acc2 else acc2) b
            else b) =
            xor b (if y.testBit j.val then
              lx.foldl (fun acc2 i => xor acc2 (x.testBit i.val && adjCN i.val j.val)) false
            else false) := by
            by_cases hy : y.testBit j.val = true
            · simp only [hy, ite_true]
              rw [foldl_bool_eq_xor, foldl_xor_step_shift]
            · simp only [hy, Bool.false_eq_true, ite_false, Bool.xor_false]
          rw [hs, ih]
    exact hgen ly false
  rw [omega_fold_inner_eq, hr]
  have hmain : ∀ (la lb : List (Fin N)) (f : Fin N → Fin N → Bool),
      la.foldl (fun acc i => xor acc (lb.foldl (fun acc2 j => xor acc2 (f i j)) false)) false =
      lb.foldl (fun acc j => xor acc (la.foldl (fun acc2 i => xor acc2 (f i j)) false)) false := by
    intro la
    induction la with
    | nil =>
        intro lb f
        simp only [List.foldl_nil]
        induction lb with
        | nil => rfl
        | cons j js ih => simp only [List.foldl_cons, Bool.false_xor]; exact ih
    | cons i is iha =>
        intro lb f
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_step_shift, iha lb f]
        clear iha
        have hstep : ∀ (lb' : List (Fin N)) (b1 b2 : Bool),
            xor (lb'.foldl (fun acc j => xor acc (f i j)) b1)
                (lb'.foldl (fun acc j => xor acc (is.foldl (fun acc2 k => xor acc2 (f k j)) false)) b2) =
            lb'.foldl (fun acc j => xor acc (xor (f i j) (is.foldl (fun acc2 k => xor acc2 (f k j)) false))) (xor b1 b2) := by
          intro lb'
          induction lb' with
          | nil => intro b1 b2; rfl
          | cons j js ih =>
              intro b1 b2
              simp only [List.foldl_cons]
              rw [ih]
              have hcomm : xor (xor b1 (f i j)) (xor b2 (is.foldl (fun acc2 k => xor acc2 (f k j)) false)) =
                  xor (xor b1 b2) (xor (f i j) (is.foldl (fun acc2 k => xor acc2 (f k j)) false)) := by
                cases b1 <;> cases b2 <;> cases f i j <;>
                  cases is.foldl (fun acc2 k => xor acc2 (f k j)) false <;> rfl
              rw [hcomm]
        rw [hstep lb false false, Bool.false_xor]
        congr 1; funext acc j
        rw [← foldl_xor_step_shift]
  have hf := hmain lx ly (fun i j => x.testBit i.val && y.testBit j.val && adjCN i.val j.val)
  have hL : ∀ i : Fin N, (if x.testBit i.val then
        ly.foldl (fun acc2 j => xor acc2 (y.testBit j.val && adjCN i.val j.val)) false
      else false) =
      ly.foldl (fun acc2 j => xor acc2 (x.testBit i.val && y.testBit j.val && adjCN i.val j.val)) false := by
    intro i
    by_cases hx : x.testBit i.val = true
    · simp only [hx, ite_true, Bool.true_and]
    · simp only [hx, Bool.false_eq_true, ite_false, Bool.false_and]
      clear hf hr
      induction ly with
      | nil => rfl
      | cons j js ih => simp only [List.foldl_cons, Bool.false_xor]; exact ih
  have hR : ∀ j : Fin N, (if y.testBit j.val then
        lx.foldl (fun acc2 i => xor acc2 (x.testBit i.val && adjCN i.val j.val)) false
      else false) =
      lx.foldl (fun acc2 i => xor acc2 (x.testBit i.val && y.testBit j.val && adjCN i.val j.val)) false := by
    intro j
    by_cases hy : y.testBit j.val = true
    · simp only [hy, ite_true, Bool.and_true]
    · simp only [hy, Bool.false_eq_true, ite_false, Bool.and_false, Bool.false_and]
      clear hf hr hL
      induction lx with
      | nil => rfl
      | cons i is ih => simp only [List.foldl_cons, Bool.false_xor]; exact ih
  simp_rw [hL, hR]
  exact hf

private lemma pauliProd_comm_anticomm {R : Type*} [Ring R] {N : ℕ} (T : Fin N → R)
    (hrel : ∀ i j : Fin N, T i * T j = bSign (adjCN i.val j.val) • (T j * T i))
    (x y : ℕ) :
    pauliProd T x * pauliProd T y =
      (if omegaN N x y then (-1 : ℤ) else 1) • (pauliProd T y * pauliProd T x) := by
  change pauliProdList T x (List.finRange N) * pauliProdList T y (List.finRange N) =
    bSign (omegaN N x y) • (pauliProdList T y (List.finRange N) * pauliProdList T x (List.finRange N))
  unfold omegaN
  rw [omega_fold_swap]
  have hmain : ∀ ly : List (Fin N),
      pauliProdList T x (List.finRange N) * pauliProdList T y ly =
        bSign (ly.foldl (fun acc j =>
          if y.testBit j.val then
            (List.finRange N).foldl (fun acc2 i =>
              if x.testBit i.val && adjCN i.val j.val then !acc2 else acc2) acc
          else acc) false) •
          (pauliProdList T y ly * pauliProdList T x (List.finRange N)) := by
    intro ly
    induction ly with
    | nil => simp [pauliProdList, bSign]
    | cons j js ih =>
        rw [pauliProdList_cons]
        simp only [List.foldl_cons]
        by_cases hy : y.testBit j.val = true
        · simp only [hy, ite_true]
          have hshift : ∀ b : Bool,
              js.foldl (fun acc j' =>
                if y.testBit j'.val then
                  (List.finRange N).foldl (fun acc2 i =>
                    if x.testBit i.val && adjCN i.val j'.val then !acc2 else acc2) acc
                else acc) b =
              xor b (js.foldl (fun acc j' =>
                if y.testBit j'.val then
                  (List.finRange N).foldl (fun acc2 i =>
                    if x.testBit i.val && adjCN i.val j'.val then !acc2 else acc2) acc
                else acc) false) := by
            have hgen : ∀ (l : List (Fin N)) (b : Bool),
                l.foldl (fun acc j' =>
                  if y.testBit j'.val then
                    (List.finRange N).foldl (fun acc2 i =>
                      if x.testBit i.val && adjCN i.val j'.val then !acc2 else acc2) acc
                  else acc) b =
                l.foldl (fun acc j' =>
                  xor acc (if y.testBit j'.val then
                    (List.finRange N).foldl (fun acc2 i =>
                      xor acc2 (x.testBit i.val && adjCN i.val j'.val)) false
                  else false)) b := by
              intro l; induction l with
              | nil => intro b; rfl
              | cons j' js' ihj' =>
                  intro b; simp only [List.foldl_cons]
                  have hs : (if y.testBit j'.val then
                      (List.finRange N).foldl (fun acc2 i =>
                        if x.testBit i.val && adjCN i.val j'.val then !acc2 else acc2) b
                    else b) =
                    xor b (if y.testBit j'.val then
                      (List.finRange N).foldl (fun acc2 i =>
                        xor acc2 (x.testBit i.val && adjCN i.val j'.val)) false
                    else false) := by
                    by_cases hy' : y.testBit j'.val = true
                    · simp only [hy', ite_true]; rw [foldl_bool_eq_xor, foldl_xor_step_shift]
                    · simp only [hy', Bool.false_eq_true, ite_false, Bool.xor_false]
                  rw [hs, ihj']
            intro b
            rw [hgen js b, hgen js false, foldl_xor_step_shift]
          rw [hshift, bSign_xor]
          calc
            pauliProdList T x (List.finRange N) * (T j * pauliProdList T y js)
                = (pauliProdList T x (List.finRange N) * T j) * pauliProdList T y js := (mul_assoc _ _ _).symm
            _ = (bSign ((List.finRange N).foldl (fun acc i =>
                  if x.testBit i.val && adjCN i.val j.val then !acc else acc) false) •
                  (T j * pauliProdList T x (List.finRange N))) * pauliProdList T y js := by
                    rw [pauliProdList_mul_T_comm T hrel]
            _ = bSign ((List.finRange N).foldl (fun acc i =>
                  if x.testBit i.val && adjCN i.val j.val then !acc else acc) false) •
                  (T j * (pauliProdList T x (List.finRange N) * pauliProdList T y js)) := by
                    rw [smul_mul_assoc, mul_assoc]
            _ = bSign ((List.finRange N).foldl (fun acc i =>
                  if x.testBit i.val && adjCN i.val j.val then !acc else acc) false) •
                  (T j * (bSign (js.foldl (fun acc j' =>
                    if y.testBit j'.val then
                      (List.finRange N).foldl (fun acc2 i =>
                        if x.testBit i.val && adjCN i.val j'.val then !acc2 else acc2) acc
                    else acc) false) • (pauliProdList T y js * pauliProdList T x (List.finRange N)))) := by
                    rw [ih]
            _ = (bSign ((List.finRange N).foldl (fun acc i =>
                  if x.testBit i.val && adjCN i.val j.val then !acc else acc) false) *
                 bSign (js.foldl (fun acc j' =>
                  if y.testBit j'.val then
                    (List.finRange N).foldl (fun acc2 i =>
                      if x.testBit i.val && adjCN i.val j'.val then !acc2 else acc2) acc
                  else acc) false)) •
                  ((T j * pauliProdList T y js) * pauliProdList T x (List.finRange N)) := by
                    rw [mul_smul_comm, smul_smul, mul_assoc]
        · simp only [hy, Bool.false_eq_true, ite_false]
          exact ih
  exact hmain (List.finRange N)

private def qList {N : ℕ} (x : ℕ) : List (Fin N) → Bool
  | [] => false
  | i :: is =>
      if x.testBit i.val then
        xor (!(is.foldl (fun acc j => if x.testBit j.val && adjCN j.val i.val then !acc else acc) false))
          (qList x is)
      else qList x is

private lemma pauliProdList_sq_qList {R : Type*} [Ring R] {N : ℕ} (T : Fin N → R)
    (hsq : ∀ k : Fin N, T k * T k = -1)
    (hrel : ∀ i j : Fin N, T i * T j = bSign (adjCN i.val j.val) • (T j * T i))
    (x : ℕ) (l : List (Fin N)) :
    pauliProdList T x l * pauliProdList T x l = bSign (qList x l) • (1 : R) := by
  induction l with
  | nil => simp [pauliProdList, qList, bSign]
  | cons i is ih =>
      rw [pauliProdList_cons]
      simp only [qList]
      by_cases hx : x.testBit i.val = true
      · simp only [hx, ite_true]
        rw [bSign_xor, bSign_not]
        calc
          (T i * pauliProdList T x is) * (T i * pauliProdList T x is)
              = T i * (pauliProdList T x is * T i) * pauliProdList T x is := by simp only [mul_assoc]
          _ = T i * (bSign (is.foldl (fun acc j => if x.testBit j.val && adjCN j.val i.val then !acc else acc) false) •
                (T i * pauliProdList T x is)) * pauliProdList T x is := by
                  rw [pauliProdList_mul_T_comm T hrel]
          _ = bSign (is.foldl (fun acc j => if x.testBit j.val && adjCN j.val i.val then !acc else acc) false) •
                ((T i * T i) * (pauliProdList T x is * pauliProdList T x is)) := by
                  rw [mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
          _ = bSign (is.foldl (fun acc j => if x.testBit j.val && adjCN j.val i.val then !acc else acc) false) •
                ((-1 : R) * (bSign (qList x is) • (1 : R))) := by rw [hsq i, ih]
          _ = (-bSign (is.foldl (fun acc j => if x.testBit j.val && adjCN j.val i.val then !acc else acc) false) *
                bSign (qList x is)) • (1 : R) := by
                  rw [neg_mul, one_mul, smul_neg, smul_smul, ← neg_smul, ← neg_mul]
      · simp only [hx, Bool.false_eq_true, ite_false]
        exact ih

private lemma foldl_qN_inner_append {N : ℕ} (x : ℕ) (i : Fin N) (pref suf : List (Fin N))
    (hpref : ∀ j ∈ pref, ¬ i.val < j.val)
    (hsuf : ∀ j ∈ suf, i.val < j.val) (b : Bool) :
    (pref ++ i :: suf).foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) b =
      suf.foldl (fun acc2 j =>
        if x.testBit j.val && adjCN j.val i.val then !acc2 else acc2) b := by
  have hp : ∀ (p : List (Fin N)) (b : Bool), (∀ j ∈ p, ¬ i.val < j.val) →
      p.foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) b = b := by
    intro p; induction p with
    | nil => intro b _; rfl
    | cons a as ih =>
        intro b hpa
        simp only [List.foldl_cons]
        have hna : ¬ i.val < a.val := hpa a (by simp)
        simp only [hna, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
        exact ih b (fun j hj => hpa j (by simp [hj]))
  rw [List.foldl_append, hp pref b hpref, List.foldl_cons]
  simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  have hs : ∀ (s : List (Fin N)) (b : Bool), (∀ j ∈ s, i.val < j.val) →
      s.foldl (fun acc2 j =>
        if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) b =
      s.foldl (fun acc2 j =>
        if x.testBit j.val && adjCN j.val i.val then !acc2 else acc2) b := by
    intro s; induction s with
    | nil => intro b _; rfl
    | cons a as ih =>
        intro b hsa
        simp only [List.foldl_cons]
        have ha : i.val < a.val := hsa a (by simp)
        have hsym : adjCN i.val a.val = adjCN a.val i.val := adjCN_symm i.val a.val
        simp only [ha, decide_true, Bool.true_and, hsym]
        exact ih _ (fun j hj => hsa j (by simp [hj]))
  exact hs suf b hsuf

private lemma foldl_qN_eq_qList {N : ℕ} (x : ℕ) (l_full : List (Fin N)) :
    ∀ (pref suf : List (Fin N)) (b : Bool),
      l_full = pref ++ suf →
      l_full.Pairwise (fun a c => a.val < c.val) →
      suf.foldl (fun acc i =>
        if x.testBit i.val then
          l_full.foldl (fun acc2 j =>
            if i.val < j.val && x.testBit j.val && adjCN i.val j.val then !acc2 else acc2) (!acc)
        else acc) b = xor b (qList x suf) := by
  intro pref suf
  induction suf generalizing pref with
  | nil => intro b _ _; simp [qList]
  | cons i is ih =>
      intro b hEq hpw
      simp only [List.foldl_cons, qList]
      have hpw' : (pref ++ i :: is).Pairwise (fun a c => a.val < c.val) := by rwa [← hEq]
      have hrel_ps := List.pairwise_append.mp hpw'
      have hpw_cons := List.pairwise_cons.mp hrel_ps.2.1
      have hpref_not : ∀ j ∈ pref, ¬ i.val < j.val := fun j hj =>
        Nat.not_lt.mpr (Nat.le_of_lt (hrel_ps.2.2 j hj i (by simp)))
      have hsuf_lt : ∀ j ∈ is, i.val < j.val := hpw_cons.1
      have hEq_next : l_full = (pref ++ [i]) ++ is := by simp [hEq]
      by_cases hx : x.testBit i.val = true
      · simp only [hx, ite_true]
        rw [hEq, foldl_qN_inner_append x i pref is hpref_not hsuf_lt (!b), ← hEq,
          ih (pref ++ [i]) _ hEq_next hpw, foldl_bool_shift]
        cases b <;>
          cases (is.foldl (fun acc2 j => if x.testBit j.val && adjCN j.val i.val then !acc2 else acc2) false) <;>
          cases qList x is <;> rfl
      · simp only [hx, Bool.false_eq_true, ite_false]
        exact ih (pref ++ [i]) b hEq_next hpw

private lemma pauliProd_sq {R : Type*} [Ring R] {N : ℕ} (T : Fin N → R)
    (hsq : ∀ k : Fin N, T k * T k = -1)
    (hrel : ∀ i j : Fin N, T i * T j = bSign (adjCN i.val j.val) • (T j * T i))
    (x : ℕ) :
    pauliProd T x * pauliProd T x = (if qN N x then (-1 : ℤ) else 1) • (1 : R) := by
  change pauliProdList T x (List.finRange N) * pauliProdList T x (List.finRange N) =
    bSign (qN N x) • (1 : R)
  rw [pauliProdList_sq_qList T hsq hrel x (List.finRange N)]
  have hpw : (List.finRange N).Pairwise (fun a c => a.val < c.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  have hq := foldl_qN_eq_qList x (List.finRange N) [] (List.finRange N) false rfl hpw
  simp only [Bool.false_xor] at hq
  change bSign (qList x (List.finRange N)) • (1 : R) = bSign (qN N x) • (1 : R)
  unfold qN
  rw [hq]

/-- `8` `E_8` generators `hatT 0..7` in `16D` `Weil16`. -/
def hatT8 (k : Fin 8) : Matrix (Fin 16) (Fin 16) ℤ := hatT ⟨k.val, by omega⟩

private lemma kron16x2_mul' (A C : Matrix (Fin 16) (Fin 16) ℤ) (B D : Matrix (Fin 2) (Fin 2) ℤ) :
    kron16x2 A B * kron16x2 C D = kron16x2 (A * C) (B * D) := by
  ext a b
  simp only [Matrix.mul_apply, kron16x2, Matrix.of_apply]
  let e : Fin 16 × Fin 2 ≃ Fin 32 :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      left_inv := fun ⟨p, q⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hdiv : (e (k, r)).val / 2 = k.val := by dsimp [e]; omega
  have hmod : (e (k, r)).val % 2 = r.val := by dsimp [e]; omega
  simp only [hdiv, hmod]
  ring

private lemma matI2_mul_matI2 : matI2 * matI2 = matI2 := by decide
private lemma matI2_mul_matSZ : matI2 * matSZ = matSZ := by decide
private lemma matSZ_mul_matI2 : matSZ * matI2 = matSZ := by decide

private lemma finRange8_eq : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
private lemma finRange10_eq : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide

private lemma pauliProd_hatT8_18 : pauliProd hatT8 18 = PF16 := by
  have h1 : pauliProd hatT8 18 = hatT 1 * hatT 4 := by
    unfold pauliProd pauliProdList
    rw [finRange8_eq]
    simp only [List.foldl_cons, List.foldl_nil, hatT8]
    have hb : ∀ k : Fin 8, (18 : ℕ).testBit k.val = (k == 1 || k == 4) := by decide
    simp only [hb]
    norm_num
  rw [h1, ← toMat16_hatTL 1, ← toMat16_hatTL 4, ← toMat16_pf16L, ← toMat16_mul]
  exact congrArg toMat16 (by decide +kernel : matMulL (hatTL 1) (hatTL 4) = pf16L)

private lemma pauliProd_hatT8_82 : pauliProd hatT8 82 = -hatT 8 := by
  have h1 : pauliProd hatT8 82 = hatT 1 * hatT 4 * hatT 6 := by
    unfold pauliProd pauliProdList
    rw [finRange8_eq]
    simp only [List.foldl_cons, List.foldl_nil, hatT8]
    have hb : ∀ k : Fin 8, (82 : ℕ).testBit k.val = (k == 1 || k == 4 || k == 6) := by decide
    simp only [hb]
    norm_num
  rw [h1, ← toMat16_hatTL 1, ← toMat16_hatTL 4, ← toMat16_hatTL 6, ← toMat16_hatTL 8,
    ← toMat16_mul, ← toMat16_mul, ← toMat16_neg]
  exact congrArg toMat16
    (by decide +kernel : matMulL (matMulL (hatTL 1) (hatTL 4)) (hatTL 6) = matNegL (hatTL 8))

private lemma pauliProd_T32_338 : pauliProd T32 338 = Z32 := by
  have h1 : pauliProd T32 338 = T32 1 * T32 4 * T32 6 * T32 8 := by
    unfold pauliProd pauliProdList
    rw [finRange10_eq]
    simp only [List.foldl_cons, List.foldl_nil]
    have hb : ∀ k : Fin 10, (338 : ℕ).testBit k.val = (k == 1 || k == 4 || k == 6 || k == 8) := by decide
    simp only [hb]
    norm_num
  have hK := T32_eq_kron
  have hT1 : T32 1 = kron16x2 (hatT 1) matI2 := hK.1 ⟨1, by omega⟩
  have hT4 : T32 4 = kron16x2 (hatT 4) matI2 := hK.1 ⟨4, by omega⟩
  have hT6 : T32 6 = kron16x2 (hatT 6) matI2 := hK.1 ⟨6, by omega⟩
  have hT8 : T32 8 = kron16x2 (hatT 8) matSZ := hK.2.1
  have hZ : Z32 = kron16x2 (1 : Matrix (Fin 16) (Fin 16) ℤ) matSZ := hK.2.2.2
  have h14 : hatT 1 * hatT 4 = PF16 := by
    rw [← toMat16_hatTL 1, ← toMat16_hatTL 4, ← toMat16_pf16L, ← toMat16_mul]
    exact congrArg toMat16 (by decide +kernel : matMulL (hatTL 1) (hatTL 4) = pf16L)
  have h68 : hatT 6 * hatT 8 = PF16 := PF16_eq_hatT6_hatT8_and_3plus5_Cl8.1
  have hPFsq : PF16 * PF16 = 1 := PF16_comm_and_sole_mixer.1
  rw [h1, hT1, hT4, hT6, hT8, hZ, kron16x2_mul', kron16x2_mul', kron16x2_mul',
    matI2_mul_matI2, matI2_mul_matI2, matI2_mul_matSZ, h14, mul_assoc, h68, hPFsq]

/-! ## §3 Mod-2 `E_8` Automaton `(F_8, G_8, D_8)` on `F_2^8` (`CRY-395`, Read AA) -/

/-- Exact mod-2 `E_8` symplectic form `omega_8(x, y)` on `Fin 8 → ZMod 2`. -/
def omega8Z2 (x y : Fin 8 → ZMod 2) : ZMod 2 :=
  ∑ i : Fin 8, ∑ j : Fin 8, if adjCN i.val j.val then x i * y j else 0

/-- Exact mod-2 `E_8` quadratic form `q_8(x)` on `Fin 8 → ZMod 2`. -/
def q8Z2 (x : Fin 8 → ZMod 2) : ZMod 2 :=
  (∑ i : Fin 8, x i) +
    ∑ i : Fin 8, ∑ j : Fin 8, if i.val < j.val ∧ adjCN i.val j.val = true then x i * x j else 0

/-- Simple mod-2 root transvection `s_k(x) = x + omega_8(e_k, x) e_k` on `Fin 8 → ZMod 2`. -/
def s8Lin (k : Fin 8) : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun x := x + omega8Z2 (Pi.single k 1) x • Pi.single k 1
  map_add' x y := by
    have hom : omega8Z2 (Pi.single k 1) (x + y) =
        omega8Z2 (Pi.single k 1) x + omega8Z2 (Pi.single k 1) y := by
      unfold omega8Z2
      simp only [Pi.add_apply, mul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hom, add_smul]; abel
  map_smul' r x := by
    have hom : omega8Z2 (Pi.single k 1) (r • x) = r * omega8Z2 (Pi.single k 1) x := by
      unfold omega8Z2
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    simp only [RingHom.id_apply, hom, smul_add, smul_smul]

/-- Mod-2 four-half `F_8 = s_6 ∘ s_4 ∘ s_2 ∘ s_1` (0-based `{1, 2, 4, 6}`). -/
def F8Lin : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  (s8Lin 6).comp ((s8Lin 4).comp ((s8Lin 2).comp (s8Lin 1)))

/-- Mod-2 four-half `G_8 = s_7 ∘ s_5 ∘ s_3 ∘ s_0` (0-based `{0, 3, 5, 7}`). -/
def G8Lin : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  (s8Lin 7).comp ((s8Lin 5).comp ((s8Lin 3).comp (s8Lin 0)))

/-- Mod-2 full tick `D_8 = G_8 ∘ F_8` on `F_2^8`. -/
def D8Lin : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) := G8Lin.comp F8Lin

/-- Bitmask versions of `F_8`, `G_8`, `D_8` built directly from `Spinor32AndEuler.refl8F2`. -/
def F8M (x : ℕ) : ℕ := refl8F2 6 (refl8F2 4 (refl8F2 2 (refl8F2 1 x)))
def G8M (x : ℕ) : ℕ := refl8F2 7 (refl8F2 5 (refl8F2 3 (refl8F2 0 x)))
def D8M (x : ℕ) : ℕ := G8M (F8M x)

/-- Conversion from an 8-bit mask `m : ℕ` to a vector in `Fin 8 → ZMod 2`. -/
def maskToVec8 (m : ℕ) : Fin 8 → ZMod 2 := fun i => if m.testBit i.val then 1 else 0

private lemma omega8Z2_symm (x y : Fin 8 → ZMod 2) : omega8Z2 x y = omega8Z2 y x := by
  unfold omega8Z2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [adjCN_symm j.val i.val]
  split_ifs <;> ring

private lemma omega8Z2_add_left (x y z : Fin 8 → ZMod 2) :
    omega8Z2 (x + y) z = omega8Z2 x z + omega8Z2 y z := by
  unfold omega8Z2
  simp only [Pi.add_apply, add_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

private lemma omega8Z2_add_right (x y z : Fin 8 → ZMod 2) :
    omega8Z2 x (y + z) = omega8Z2 x y + omega8Z2 x z := by
  rw [omega8Z2_symm, omega8Z2_add_left, omega8Z2_symm y x, omega8Z2_symm z x]

private lemma omega8Z2_smul_left (r : ZMod 2) (x y : Fin 8 → ZMod 2) :
    omega8Z2 (r • x) y = r * omega8Z2 x y := by
  unfold omega8Z2
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

private lemma omega8Z2_smul_right (r : ZMod 2) (x y : Fin 8 → ZMod 2) :
    omega8Z2 x (r • y) = r * omega8Z2 x y := by
  rw [omega8Z2_symm, omega8Z2_smul_left, omega8Z2_symm]

private lemma omega8Z2_single_left (k : Fin 8) (y : Fin 8 → ZMod 2) :
    omega8Z2 (Pi.single k 1) y = ∑ j : Fin 8, if adjCN k.val j.val then y j else 0 := by
  unfold omega8Z2
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ => by simp
  · intro i _ hik
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hik]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma omega8Z2_single_self (k : Fin 8) :
    omega8Z2 (Pi.single k 1) (Pi.single k 1) = 0 := by
  rw [omega8Z2_single_left, Finset.sum_eq_single k]
  · have hirr : adjCN k.val k.val = false := by fin_cases k <;> decide
    simp [hirr]
  · intro j _ hjk; simp [hjk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma q8Z2_single (k : Fin 8) : q8Z2 (Pi.single k 1) = 1 := by
  unfold q8Z2
  have h1 : ∑ i : Fin 8, (Pi.single k (1 : ZMod 2) : Fin 8 → ZMod 2) i = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∑ i : Fin 8, ∑ j : Fin 8,
      (if i.val < j.val ∧ adjCN i.val j.val = true
       then (Pi.single k (1 : ZMod 2) : Fin 8 → ZMod 2) i *
            (Pi.single k (1 : ZMod 2) : Fin 8 → ZMod 2) j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i.val < j.val ∧ adjCN i.val j.val = true
    · simp only [hij]
      by_cases hi : i = k
      · subst hi
        have hjk : j ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hij.1
        simp [hjk]
      · simp [hi]
    · simp only [hij, ite_false]
  rw [h1, h2, add_zero]

private lemma q8Z2_polar (x y : Fin 8 → ZMod 2) :
    q8Z2 (x + y) = q8Z2 x + q8Z2 y + omega8Z2 x y := by
  unfold q8Z2 omega8Z2
  have hlin : (∑ i : Fin 8, (x + y) i) = (∑ i : Fin 8, x i) + (∑ i : Fin 8, y i) := by
    simp [Finset.sum_add_distrib]
  have hpair : (∑ i : Fin 8, ∑ j : Fin 8,
        if i.val < j.val ∧ adjCN i.val j.val = true then (x + y) i * (x + y) j else 0) =
      (∑ i : Fin 8, ∑ j : Fin 8, if i.val < j.val ∧ adjCN i.val j.val = true then x i * x j else 0) +
      (∑ i : Fin 8, ∑ j : Fin 8, if i.val < j.val ∧ adjCN i.val j.val = true then y i * y j else 0) +
      (∑ i : Fin 8, ∑ j : Fin 8, if i.val < j.val ∧ adjCN i.val j.val = true then x i * y j else 0) +
      (∑ i : Fin 8, ∑ j : Fin 8, if i.val < j.val ∧ adjCN i.val j.val = true then y i * x j else 0) := by
    simp only [Pi.add_apply]
    have hpt : ∀ i j : Fin 8,
        (if i.val < j.val ∧ adjCN i.val j.val = true then (x i + y i) * (x j + y j) else 0) =
        (if i.val < j.val ∧ adjCN i.val j.val = true then x i * x j else 0) +
        (if i.val < j.val ∧ adjCN i.val j.val = true then y i * y j else 0) +
        (if i.val < j.val ∧ adjCN i.val j.val = true then x i * y j else 0) +
        (if i.val < j.val ∧ adjCN i.val j.val = true then y i * x j else 0) := fun i j => by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin 8, ∑ j : Fin 8,
        if i.val < j.val ∧ adjCN i.val j.val = true then y i * x j else 0) =
      ∑ i : Fin 8, ∑ j : Fin 8,
        if j.val < i.val ∧ adjCN i.val j.val = true then x i * y j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [adjCN_symm j.val i.val]; split_ifs <;> ring
  have hcomb : (∑ i : Fin 8, ∑ j : Fin 8,
        if i.val < j.val ∧ adjCN i.val j.val = true then x i * y j else 0) +
      (∑ i : Fin 8, ∑ j : Fin 8,
        if j.val < i.val ∧ adjCN i.val j.val = true then x i * y j else 0) =
      ∑ i : Fin 8, ∑ j : Fin 8, if adjCN i.val j.val = true then x i * y j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hadj : adjCN i.val j.val = true
    · have hne : i.val ≠ j.val := by
        intro heq; have : adjCN i.val i.val = true := by rwa [← heq] at hadj
        have hirr : adjCN i.val i.val = false := by fin_cases i <;> decide
        rw [hirr] at this; exact Bool.false_ne_true this
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hngt : ¬ j.val < i.val := by omega
        simp [hadj, hlt, hngt]
      · have hnlt : ¬ i.val < j.val := by omega
        simp [hadj, hgt, hnlt]
    · simp [hadj]
  rw [hlin, hpair, hswap]
  linear_combination hcomb

private lemma q8Z2_smul (r : ZMod 2) (x : Fin 8 → ZMod 2) : q8Z2 (r • x) = r * q8Z2 x := by
  have h0 : q8Z2 (0 : Fin 8 → ZMod 2) = 0 := by unfold q8Z2; simp
  fin_cases r
  · change q8Z2 ((0 : ZMod 2) • x) = (0 : ZMod 2) * q8Z2 x
    rw [zero_smul, zero_mul, h0]
  · change q8Z2 ((1 : ZMod 2) • x) = (1 : ZMod 2) * q8Z2 x
    rw [one_smul, one_mul]

private lemma s8Lin_invol (k : Fin 8) (x : Fin 8 → ZMod 2) : s8Lin k (s8Lin k x) = x := by
  simp only [s8Lin, LinearMap.coe_mk, AddHom.coe_mk, omega8Z2_add_right, omega8Z2_smul_right,
    omega8Z2_single_self, mul_zero, add_zero, add_assoc]
  have h2 : omega8Z2 (Pi.single k 1) x • Pi.single k (1 : ZMod 2) +
      omega8Z2 (Pi.single k 1) x • Pi.single k 1 = 0 := by
    rw [← add_smul, zmod2_add_self, zero_smul]
  rw [h2, add_zero]

private lemma s8Lin_comm {i j : Fin 8} (h : adjCN i.val j.val = false) (x : Fin 8 → ZMod 2) :
    s8Lin i (s8Lin j x) = s8Lin j (s8Lin i x) := by
  have hij : omega8Z2 (Pi.single i 1) (Pi.single j 1) = 0 := by
    rw [omega8Z2_single_left, Finset.sum_eq_single j]
    · simp [h]
    · intro t _ htj; simp [htj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hji : omega8Z2 (Pi.single j 1) (Pi.single i 1) = 0 := by rw [omega8Z2_symm, hij]
  simp only [s8Lin, LinearMap.coe_mk, AddHom.coe_mk, omega8Z2_add_right, omega8Z2_smul_right,
    hij, hji, mul_zero, add_zero]
  abel

private lemma s8Lin_preserves_omega_q (k : Fin 8) (x y : Fin 8 → ZMod 2) :
    omega8Z2 (s8Lin k x) (s8Lin k y) = omega8Z2 x y ∧ q8Z2 (s8Lin k x) = q8Z2 x := by
  constructor
  · simp only [s8Lin, LinearMap.coe_mk, AddHom.coe_mk, omega8Z2_add_left, omega8Z2_add_right,
      omega8Z2_smul_left, omega8Z2_smul_right, omega8Z2_single_self, mul_zero, add_zero]
    rw [omega8Z2_symm x (Pi.single k 1)]
    have h2 : omega8Z2 (Pi.single k 1) x * omega8Z2 (Pi.single k 1) y +
        omega8Z2 (Pi.single k 1) y * omega8Z2 (Pi.single k 1) x = 0 := by
      rw [mul_comm (omega8Z2 (Pi.single k 1) y), zmod2_add_self]
    linear_combination h2
  · simp only [s8Lin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [q8Z2_polar, q8Z2_smul, q8Z2_single, mul_one, omega8Z2_smul_right, omega8Z2_symm x (Pi.single k 1),
      zmod2_mul_self, add_assoc, zmod2_add_self, add_zero]

private lemma maskToVec8_xor (a b : ℕ) : maskToVec8 (a ^^^ b) = maskToVec8 a + maskToVec8 b := by
  ext i
  simp only [maskToVec8, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

private lemma maskToVec8_one_shl (k : Fin 8) : maskToVec8 (1 <<< k.val) = Pi.single k 1 := by
  ext i
  simp only [maskToVec8, Pi.single_apply, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases hik : k = i
  · subst hik; simp
  · have hne : k.val ≠ i.val := fun h => hik (Fin.ext h)
    have hne' : i ≠ k := Ne.symm hik
    simp [hne, hne']

private lemma bool_foldl_eq_zmod2 (p : Fin 8 → Bool) :
    (if (List.finRange 8).foldl (fun acc j => if p j then !acc else acc) false then (1 : ZMod 2) else 0) =
      ∑ j : Fin 8, if p j then (1 : ZMod 2) else 0 := by
  have hgen : ∀ (l : List (Fin 8)) (b : Bool),
      (if l.foldl (fun acc j => if p j then !acc else acc) b then (1 : ZMod 2) else 0) =
        (if b then (1 : ZMod 2) else 0) + (l.map fun j => if p j then (1 : ZMod 2) else 0).sum := by
    intro l
    induction l with
    | nil => intro b; simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]; rfl
    | cons a as ih =>
        intro b
        rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        have hstep : (if (if p a then !b else b) then (1 : ZMod 2) else 0) =
            (if b then (1 : ZMod 2) else 0) + (if p a then (1 : ZMod 2) else 0) := by
          cases p a <;> cases b <;> decide
        rw [hstep]; ring
  rw [hgen (List.finRange 8) false]
  simp only [Bool.false_eq_true, ite_false, zero_add]
  change ((List.finRange 8).map (fun j => if p j then (1 : ZMod 2) else 0)).sum = _
  rw [← Fin.sum_univ_def]

private lemma s8Lin_maskToVec8 (k : Fin 8) (m : ℕ) :
    s8Lin k (maskToVec8 m) = maskToVec8 (refl8F2 k m) := by
  unfold refl8F2
  have hom : omega8Z2 (Pi.single k 1) (maskToVec8 m) =
      if (List.finRange 8).foldl (fun acc j => if m.testBit j.val && adjCN k.val j.val then !acc else acc) false
      then 1 else 0 := by
    rw [bool_foldl_eq_zmod2, omega8Z2_single_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [maskToVec8]
    cases m.testBit j.val <;> cases adjCN k.val j.val <;> decide
  simp only [s8Lin, LinearMap.coe_mk, AddHom.coe_mk, hom]
  split_ifs
  · rw [one_smul, maskToVec8_xor, maskToVec8_one_shl]
  · rw [zero_smul, add_zero]

private lemma F8Lin_maskToVec8 (m : ℕ) : F8Lin (maskToVec8 m) = maskToVec8 (F8M m) := by
  simp only [F8Lin, F8M, LinearMap.comp_apply, s8Lin_maskToVec8]

private lemma G8Lin_maskToVec8 (m : ℕ) : G8Lin (maskToVec8 m) = maskToVec8 (G8M m) := by
  simp only [G8Lin, G8M, LinearMap.comp_apply, s8Lin_maskToVec8]

private lemma D8Lin_maskToVec8 (m : ℕ) : D8Lin (maskToVec8 m) = maskToVec8 (D8M m) := by
  simp only [D8Lin, D8M, LinearMap.comp_apply, F8Lin_maskToVec8, G8Lin_maskToVec8]

private lemma D8Lin_pow_maskToVec8 (n m : ℕ) :
    (D8Lin ^ n) (maskToVec8 m) = maskToVec8 (D8M^[n] m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, D8Lin_maskToVec8, Function.iterate_succ_apply']

private lemma lin8_ext_basis (L M : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2))
    (h : ∀ k : Fin 8, L (Pi.single k 1) = M (Pi.single k 1)) : L = M := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ k : Fin 8, x k • Pi.single k (1 : ZMod 2) := by
    ext t; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, h k]

private lemma ring_char2_bezout_identities {R : Type*} [Ring R] (d : R) (h2 : ∀ x : R, x + x = 0) :
    let P1 : R := d ^ 4 + d + 1
    let P2 : R := d ^ 4 + d ^ 3 + 1
    let A : R := d ^ 3 + d + 1
    let B : R := d ^ 3 + d ^ 2
    P1 * P2 = P2 * P1 ∧
    A * P1 + B * P2 = 1 ∧
    P1 * (B * P2) = B * (P1 * P2) ∧
    P2 * (A * P1) = A * (P2 * P1) ∧
    d * P2 = P2 * d ∧
    P1 * d = d * P1 := by
  intro P1 P2 A B
  have hneg : ∀ x : R, -x = x := fun x => by
    have := h2 x
    calc -x = -x + (x + x) := by rw [this, add_zero]
      _ = (-x + x) + x := by rw [add_assoc]
      _ = x := by rw [neg_add_cancel, zero_add]
  have h2z : (2 : R) = 0 := by rw [← one_add_one_eq_two]; exact h2 1
  have hd_comm : ∀ a b : ℕ, d ^ a * d ^ b = d ^ (a + b) := fun a b => (pow_add d a b).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [P1, P2]
    noncomm_ring
  · dsimp only [A, B, P1, P2]
    have hcalc : (d ^ 3 + d + 1) * (d ^ 4 + d + 1) + (d ^ 3 + d ^ 2) * (d ^ 4 + d ^ 3 + 1) =
        1 + (2 : R) * (d ^ 7 + d ^ 6 + d ^ 5 + d ^ 4 + d ^ 3 + d ^ 2 + d) := by noncomm_ring
    rw [hcalc, h2z, zero_mul, add_zero]
  · dsimp only [P1, B, P2]; noncomm_ring
  · dsimp only [P1, A, P2]; noncomm_ring
  · dsimp only [P2]; noncomm_ring
  · dsimp only [P1]; noncomm_ring

private def maskPolyApply (cs : List ℕ) (m : ℕ) : ℕ :=
  cs.foldl (fun acc e => acc ^^^ (D8M^[e] m)) 0

private lemma maskToVec8_zero : maskToVec8 0 = 0 := by ext i; simp [maskToVec8]

private lemma D8Lin_mask_eq_of_mod256 {a b : ℕ} (h : a % 256 = b % 256) :
    maskToVec8 a = maskToVec8 b := by
  ext i
  simp only [maskToVec8]
  have ha : a.testBit i.val = (a % 2 ^ 8).testBit i.val := by
    rw [Nat.testBit_mod_two_pow]; simp [i.isLt]
  have hb : b.testBit i.val = (b % 2 ^ 8).testBit i.val := by
    rw [Nat.testBit_mod_two_pow]; simp [i.isLt]
  rw [ha, hb]
  change (if (a % 256).testBit i.val then (1 : ZMod 2) else 0) =
         (if (b % 256).testBit i.val then (1 : ZMod 2) else 0)
  rw [h]

private lemma automaton_split_and_irred
    (F G D : Module.End (ZMod 2) (Fin 8 → ZMod 2))
    (hDG : D = G * F)
    (hF2 : F * F = 1) (hG2 : G * G = 1) (hD15 : D ^ 15 = 1)
    (hP1P2 : (D ^ 4 + D + 1) * (D ^ 4 + D ^ 3 + 1) = 0)
    (hFpres : ∀ x y, omega8Z2 (F x) (F y) = omega8Z2 x y ∧ q8Z2 (F x) = q8Z2 x)
    (hGpres : ∀ x y, omega8Z2 (G x) (G y) = omega8Z2 x y ∧ q8Z2 (G x) = q8Z2 x)
    (v0 : Fin 8 → ZMod 2)
    (hv0_V1 : ((D ^ 4 + D + 1 : Module.End (ZMod 2) (Fin 8 → ZMod 2)) v0) = 0)
    (hqv0 : q8Z2 v0 = 0)
    (horb_ne0 : ∀ k : Fin 15, (D ^ k.val) v0 ≠ 0)
    (horb_inj : Function.Injective fun k : Fin 15 => (D ^ k.val) v0) :
    (let V1 := LinearMap.ker (D ^ 4 + D + 1)
     let V2 := LinearMap.ker (D ^ 4 + D ^ 3 + 1)
     IsCompl V1 V2 ∧
     Module.finrank (ZMod 2) V1 = 4 ∧
     Module.finrank (ZMod 2) V2 = 4 ∧
     (∀ x ∈ V1, q8Z2 x = 0) ∧ (∀ x ∈ V1, ∀ y ∈ V1, omega8Z2 x y = 0) ∧
     (∀ x ∈ V2, q8Z2 x = 0) ∧ (∀ x ∈ V2, ∀ y ∈ V2, omega8Z2 x y = 0) ∧
     (∀ x, F x ∈ V2 ↔ x ∈ V1) ∧ (∀ x, G x ∈ V2 ↔ x ∈ V1)) ∧
    (∀ W : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      (∀ x ∈ W, F x ∈ W) → (∀ x ∈ W, G x ∈ W) → W = ⊥ ∨ W = ⊤) := by
  let P1 : Module.End (ZMod 2) (Fin 8 → ZMod 2) := D ^ 4 + D + 1
  let P2 : Module.End (ZMod 2) (Fin 8 → ZMod 2) := D ^ 4 + D ^ 3 + 1
  let A : Module.End (ZMod 2) (Fin 8 → ZMod 2) := D ^ 3 + D + 1
  let B : Module.End (ZMod 2) (Fin 8 → ZMod 2) := D ^ 3 + D ^ 2
  have h2zero : ∀ X : Module.End (ZMod 2) (Fin 8 → ZMod 2), X + X = 0 := by
    intro X; ext x i; simp [zmod2_add_self]
  have hRingIds := ring_char2_bezout_identities D h2zero
  dsimp only at hRingIds
  rcases hRingIds with ⟨hP1P2_comm, hBez, hCommB, hCommA, hD_comm_P2, hP1_comm_D⟩
  have hP2P1 : P2 * P1 = 0 := by rw [← hP1P2_comm, hP1P2]
  have hDpres1 : ∀ x, q8Z2 (D x) = q8Z2 x := fun x => by
    rw [hDG, Module.End.mul_apply, (hGpres _ x).2, (hFpres _ x).2]
  have hDpres : ∀ n x, q8Z2 ((D ^ n) x) = q8Z2 x := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hDpres1, ih]
  let V1 := LinearMap.ker P1
  let V2 := LinearMap.ker P2
  have hCompl : IsCompl V1 V2 := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot, V1, V2, LinearMap.mem_ker]
      constructor
      · rintro ⟨h1, h2⟩
        have hx : (A * P1 + B * P2) x = (1 : Module.End (ZMod 2) (Fin 8 → ZMod 2)) x :=
          congrArg (fun L => L x) hBez
        rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply,
          h1, h2, map_zero, map_zero, add_zero] at hx
        exact hx.symm
      · intro hx; subst hx; simp
    · rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_top, iff_true]
      have hdecomp : x = (B * P2) x + (A * P1) x := by
        have hx : (A * P1 + B * P2) x = (1 : Module.End (ZMod 2) (Fin 8 → ZMod 2)) x :=
          congrArg (fun L => L x) hBez
        rw [LinearMap.add_apply, Module.End.one_apply] at hx
        rw [add_comm, hx]
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ ?_
      · change (P1 * (B * P2)) x = 0
        rw [hCommB, hP1P2, mul_zero]; rfl
      · change (P2 * (A * P1)) x = 0
        rw [hCommA, hP2P1, mul_zero]; rfl
  have hDFD : D * F * D = F := by
    calc D * F * D
          = G * (F * F) * G * F := by rw [hDG]; simp only [mul_assoc]
      _ = (G * G) * F := by rw [hF2, mul_one]
      _ = F := by rw [hG2, one_mul]
  have hD4F1 : D ^ 4 * (F * D) = D ^ 3 * F := by
    calc D ^ 4 * (F * D)
          = D ^ 3 * (D * F * D) := by
              rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one]; simp only [mul_assoc]
      _ = D ^ 3 * F := by rw [hDFD]
  have hD4F4 : D ^ 4 * (F * D ^ 4) = F := by
    have hstep : ∀ (k : ℕ), D ^ k * (F * D ^ k) = F := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          have hpowL : D ^ (k + 1) = D ^ k * D := pow_succ D k
          have hpowR : D ^ (k + 1) = D * D ^ k := pow_succ' D k
          calc D ^ (k + 1) * (F * D ^ (k + 1))
                = (D ^ k * D) * (F * (D * D ^ k)) := by
                    conv_lhs => rw [hpowL]; arg 2; arg 2; rw [← hpowL, hpowR]
            _ = D ^ k * ((D * F * D) * D ^ k) := by simp only [mul_assoc]
            _ = D ^ k * (F * D ^ k) := by rw [hDFD]
            _ = F := ih
    exact hstep 4
  have hFP1 : D ^ 4 * (F * P1) = P2 * F := by
    have h1 : D ^ 4 * (F * P1) = D ^ 4 * (F * D ^ 4) + D ^ 4 * (F * D) + D ^ 4 * F := by
      dsimp only [P1]; simp only [mul_add, mul_one]
    have h2 : P2 * F = D ^ 4 * F + D ^ 3 * F + F := by
      dsimp only [P2]; simp only [add_mul, one_mul]
    rw [h1, hD4F4, hD4F1, h2, add_comm (F + D ^ 3 * F), add_comm F (D ^ 3 * F), add_assoc]
  have hD4_inj : Function.Injective (fun u => (D ^ 4) u) := by
    intro a b hab
    have h11 := congrArg (fun u => (D ^ 11) u) hab
    have hcomp : ∀ u, (D ^ 11) ((D ^ 4) u) = u := fun u => by
      rw [← Module.End.mul_apply, ← pow_add, show 11 + 4 = 15 by rfl, hD15, Module.End.one_apply]
    rwa [hcomp, hcomp] at h11
  have hF_inj : Function.Injective F := by
    intro a b hab
    have h := congrArg F hab
    have hf : ∀ u, F (F u) = u := fun u => congrArg (fun L => L u) hF2
    rwa [hf, hf] at h
  have hFswap : ∀ x, F x ∈ V2 ↔ x ∈ V1 := by
    intro x
    simp only [V1, V2, LinearMap.mem_ker]
    constructor
    · intro h2
      have h0 : (D ^ 4) (F (P1 x)) = 0 := by
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, mul_assoc, hFP1, Module.End.mul_apply]
        exact h2
      apply hF_inj; apply hD4_inj; simpa using h0
    · intro h1
      rw [← Module.End.mul_apply, ← hFP1, Module.End.mul_apply, Module.End.mul_apply,
        h1, map_zero, map_zero]
  have hD_inj : Function.Injective D := by
    intro a b hab
    have h14 := congrArg (fun u => (D ^ 14) u) hab
    have hcomp : ∀ u, (D ^ 14) (D u) = u := fun u => by
      rw [← Module.End.mul_apply, ← pow_succ, hD15, Module.End.one_apply]
    rwa [hcomp, hcomp] at h14
  have hGeq : G = D * F := by
    rw [hDG, mul_assoc, hF2, mul_one]
  have hGswap : ∀ x, G x ∈ V2 ↔ x ∈ V1 := by
    intro x
    rw [hGeq]
    change P2 (D (F x)) = 0 ↔ x ∈ V1
    have hDP : P2 (D (F x)) = D (P2 (F x)) := by
      change (P2 * D) (F x) = (D * P2) (F x)
      rw [hD_comm_P2]
    rw [hDP]
    constructor
    · intro h0
      exact (hFswap x).mp (hD_inj (by simpa using h0))
    · intro h1
      have h2 : P2 (F x) = 0 := (hFswap x).mpr h1
      rw [h2, map_zero]
  have hfin_eq : Module.finrank (ZMod 2) V1 = Module.finrank (ZMod 2) V2 := by
    let e12 : V1 ≃ₗ[ZMod 2] V2 :=
      { toFun := fun x => ⟨F x.1, (hFswap x.1).mpr x.2⟩
        map_add' := fun a b => Subtype.ext (map_add F a.1 b.1)
        map_smul' := fun r a => Subtype.ext (map_smul F r a.1)
        invFun := fun y => ⟨F y.1, (hFswap (F y.1)).mp (by
          have hFF : F (F y.1) = y.1 := congrArg (fun L => L y.1) hF2
          rw [hFF]; exact y.2)⟩
        left_inv := fun a => Subtype.ext (congrArg (fun L => L a.1) hF2)
        right_inv := fun b => Subtype.ext (congrArg (fun L => L b.1) hF2) }
    exact e12.finrank_eq
  have hfin_sum : Module.finrank (ZMod 2) V1 + Module.finrank (ZMod 2) V2 = 8 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq V1 V2
    rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at hs
    exact hs.symm
  have hfr1 : Module.finrank (ZMod 2) V1 = 4 := by omega
  have hfr2 : Module.finrank (ZMod 2) V2 = 4 := by omega
  have hDpow_comm_P1 : ∀ k : ℕ, P1 * D ^ k = D ^ k * P1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hP1_comm_D, ← mul_assoc]
  have hDpow_V1 : ∀ k : ℕ, (D ^ k) v0 ∈ V1 := by
    intro k
    change (P1 * D ^ k) v0 = 0
    rw [hDpow_comm_P1]
    change (D ^ k) (P1 v0) = 0
    rw [hv0_V1, map_zero]
  let orb : Fin 15 → V1 := fun k => ⟨(D ^ k.val) v0, hDpow_V1 k.val⟩
  have horb_ne0' : ∀ k : Fin 15, orb k ≠ 0 := fun k hk => horb_ne0 k (congrArg Subtype.val hk)
  have horb_inj' : Function.Injective orb := fun a b hab => horb_inj (congrArg Subtype.val hab)
  have horb_surj : ∀ x ∈ V1, x ≠ 0 → ∃ k : Fin 15, x = (D ^ k.val) v0 := by
    classical
    have hcardV1 : Fintype.card V1 = 16 := by
      have hnc : Nat.card V1 = 2 ^ (Module.finrank (ZMod 2) V1) := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
        simp [Nat.card_eq_fintype_card]
      rw [hfr1] at hnc
      rw [← Nat.card_eq_fintype_card, hnc]
      norm_num
    have hsub : Finset.univ.image orb ⊆ Finset.univ.erase (0 : V1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨horb_ne0' k, Finset.mem_univ _⟩
    have hcard_eq : (Finset.univ.erase (0 : V1)).card ≤ (Finset.univ.image orb).card := by
      rw [Finset.card_image_of_injective _ horb_inj', Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardV1]
    have heq : Finset.univ.image orb = Finset.univ.erase (0 : V1) :=
      Finset.eq_of_subset_of_card_le hsub hcard_eq
    intro x hx hx0
    have hmem : (⟨x, hx⟩ : V1) ∈ Finset.univ.image orb := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨fun h => hx0 (congrArg Subtype.val h), Finset.mem_univ _⟩
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    exact ⟨k, (congrArg Subtype.val hk).symm⟩
  have hV1_q : ∀ x ∈ V1, q8Z2 x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; unfold q8Z2; simp
    · rcases horb_surj x hx hx0 with ⟨k, rfl⟩
      rw [hDpres, hqv0]
  have hV1_om : ∀ x ∈ V1, ∀ y ∈ V1, omega8Z2 x y = 0 := by
    intro x hx y hy
    have hxy := hV1_q (x + y) (Submodule.add_mem V1 hx hy)
    rw [q8Z2_polar, hV1_q x hx, hV1_q y hy, zero_add, zero_add] at hxy
    exact hxy
  have hV2_q : ∀ x ∈ V2, q8Z2 x = 0 := by
    intro x hx
    have hfx : F x ∈ V1 := (hFswap (F x)).mp (by
      have hFF : F (F x) = x := congrArg (fun L => L x) hF2
      rw [hFF]; exact hx)
    rw [← (hFpres x x).2]
    exact hV1_q _ hfx
  have hV2_om : ∀ x ∈ V2, ∀ y ∈ V2, omega8Z2 x y = 0 := by
    intro x hx y hy
    have hxy := hV2_q (x + y) (Submodule.add_mem V2 hx hy)
    rw [q8Z2_polar, hV2_q x hx, hV2_q y hy, zero_add, zero_add] at hxy
    exact hxy
  have hirred : ∀ W : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      (∀ x ∈ W, F x ∈ W) → (∀ x ∈ W, G x ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hWF hWG
    by_cases hWbot : W = ⊥
    · exact Or.inl hWbot
    · right
      have hWD : ∀ x ∈ W, D x ∈ W := fun x hx => by
        rw [hDG, Module.End.mul_apply]
        exact hWG _ (hWF x hx)
      have hWDpow : ∀ (k : ℕ) {x}, x ∈ W → (D ^ k) x ∈ W := by
        intro k; induction k with
        | zero => intro x hx; exact hx
        | succ k ih =>
            intro x hx
            rw [pow_succ', Module.End.mul_apply]
            exact hWD _ (ih hx)
      have hBP2_W : ∀ x ∈ W, (B * P2) x ∈ W := fun x hx => by
        dsimp only [B, P2]
        simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]
        have hp2 : (D ^ 4) x + (D ^ 3) x + x ∈ W :=
          Submodule.add_mem W (Submodule.add_mem W (hWDpow 4 hx) (hWDpow 3 hx)) hx
        exact Submodule.add_mem W (hWDpow 3 hp2) (hWDpow 2 hp2)
      have hAP1_W : ∀ x ∈ W, (A * P1) x ∈ W := fun x hx => by
        dsimp only [A, P1]
        simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]
        have hp1 : (D ^ 4) x + D x + x ∈ W :=
          Submodule.add_mem W (Submodule.add_mem W (hWDpow 4 hx) (hWD x hx)) hx
        exact Submodule.add_mem W (Submodule.add_mem W (hWDpow 3 hp1) (hWD _ hp1)) hp1
      obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
        by_contra h
        apply hWbot
        ext x; simp only [Submodule.mem_bot]
        exact ⟨fun hx => by by_contra hx0; exact h ⟨x, hx, hx0⟩,
               fun hx => by subst hx; exact Submodule.zero_mem W⟩
      let w1 := (B * P2) w
      let w2 := (A * P1) w
      have hw1_W : w1 ∈ W := hBP2_W w hwW
      have hw2_W : w2 ∈ W := hAP1_W w hwW
      have hw1_V1 : w1 ∈ V1 := by
        change (P1 * (B * P2)) w = 0
        rw [hCommB, hP1P2, mul_zero]; rfl
      have hw2_V2 : w2 ∈ V2 := by
        change (P2 * (A * P1)) w = 0
        rw [hCommA, hP2P1, mul_zero]; rfl
      have hw_sum : w = w1 + w2 := by
        have hx : (A * P1 + B * P2) w = (1 : Module.End (ZMod 2) (Fin 8 → ZMod 2)) w :=
          congrArg (fun L => L w) hBez
        rw [LinearMap.add_apply, Module.End.one_apply] at hx
        rw [add_comm, hx]
      have hu_ex : ∃ u ∈ V1, u ∈ W ∧ u ≠ 0 := by
        by_cases h1 : w1 ≠ 0
        · exact ⟨w1, hw1_V1, hw1_W, h1⟩
        · have h1' : w1 = 0 := Classical.not_not.mp h1
          have h2 : w2 ≠ 0 := by intro h2; apply hw0; rw [hw_sum, h1', h2, add_zero]
          refine ⟨F w2, ?_, hWF w2 hw2_W, ?_⟩
          · exact (hFswap (F w2)).mp (by
              have hFF : F (F w2) = w2 := congrArg (fun L => L w2) hF2
              rw [hFF]; exact hw2_V2)
          · intro h0; apply h2
            have hFF : F (F w2) = w2 := congrArg (fun L => L w2) hF2
            rw [← hFF, h0, map_zero]
      rcases hu_ex with ⟨u, huV1, huW, hu0⟩
      rcases horb_surj u huV1 hu0 with ⟨k, rfl⟩
      have hv0_W : v0 ∈ W := by
        have hstep := hWDpow (15 - k.val) huW
        have hpow : (D ^ (15 - k.val)) ((D ^ k.val) v0) = v0 := by
          rw [← Module.End.mul_apply, ← pow_add, show 15 - k.val + k.val = 15 by omega,
            hD15, Module.End.one_apply]
        rwa [hpow] at hstep
      have hV1_le : V1 ≤ W := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0; exact Submodule.zero_mem W
        · rcases horb_surj x hx hx0 with ⟨j, rfl⟩
          exact hWDpow j.val hv0_W
      have hV2_le : V2 ≤ W := by
        intro y hy
        have hfy : F y ∈ V1 := (hFswap (F y)).mp (by
          have hFF : F (F y) = y := congrArg (fun L => L y) hF2
          rw [hFF]; exact hy)
        have hWfy : F (F y) ∈ W := hWF _ (hV1_le hfy)
        rwa [show F (F y) = y from congrArg (fun L => L y) hF2] at hWfy
      rw [eq_top_iff, ← hCompl.sup_eq_top]
      exact sup_le hV1_le hV2_le
  exact ⟨⟨hCompl, hfr1, hfr2, hV1_q, hV1_om, hV2_q, hV2_om, hFswap, hGswap⟩, hirred⟩

/-- **Theorem 3 (Mod-2 `E_8` Automaton `(F_8, G_8, D_8)` on `F_2^8`, `CRY-395`):**
1. `F_8^2 = I`, `G_8^2 = I`, and `D_8 = G_8 * F_8` has exact order `15` (`D_8^15 = I`, `D_8^3 ≠ I`, `D_8^5 ≠ I`).
2. `F_8` and `G_8` preserve both `omega_8` and `q_8` identically on all of `F_2^8`.
3. `F_2^8 = V_1 ⊕ V_2` splits into two `4`-dimensional totally `q_8`-singular (`omega_8`-isotropic)
   `D_8`-invariant subspaces swapped by `F_8` and `G_8`.
4. `(F_8, G_8)` is irreducible on `F_2^8`: ZERO nontrivial common invariant subspaces exist. -/
theorem mod2_E8_automaton_order15_lagrangian_irred :
    F8Lin * F8Lin = 1 ∧
    G8Lin * G8Lin = 1 ∧
    D8Lin ^ 15 = 1 ∧ D8Lin ^ 3 ≠ 1 ∧ D8Lin ^ 5 ≠ 1 ∧
    (∀ x y, omega8Z2 (F8Lin x) (F8Lin y) = omega8Z2 x y ∧ q8Z2 (F8Lin x) = q8Z2 x) ∧
    (∀ x y, omega8Z2 (G8Lin x) (G8Lin y) = omega8Z2 x y ∧ q8Z2 (G8Lin x) = q8Z2 x) ∧
    (let V1 := LinearMap.ker (D8Lin ^ 4 + D8Lin + 1)
     let V2 := LinearMap.ker (D8Lin ^ 4 + D8Lin ^ 3 + 1)
     IsCompl V1 V2 ∧
     Module.finrank (ZMod 2) V1 = 4 ∧
     Module.finrank (ZMod 2) V2 = 4 ∧
     (∀ x ∈ V1, q8Z2 x = 0) ∧ (∀ x ∈ V1, ∀ y ∈ V1, omega8Z2 x y = 0) ∧
     (∀ x ∈ V2, q8Z2 x = 0) ∧ (∀ x ∈ V2, ∀ y ∈ V2, omega8Z2 x y = 0) ∧
     (∀ x, F8Lin x ∈ V2 ↔ x ∈ V1) ∧ (∀ x, G8Lin x ∈ V2 ↔ x ∈ V1)) ∧
    (∀ W : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      (∀ x ∈ W, F8Lin x ∈ W) → (∀ x ∈ W, G8Lin x ∈ W) → W = ⊥ ∨ W = ⊤) := by
  have hF2 : F8Lin * F8Lin = 1 := by
    apply lin8_ext_basis; intro k
    have hchk : ((List.finRange 8).all fun i => F8M (F8M (1 <<< i.val)) == 1 <<< i.val) = true := by
      decide +kernel
    rw [List.all_eq_true] at hchk
    have hk := beq_iff_eq.mp (hchk k (List.mem_finRange k))
    change F8Lin (F8Lin (Pi.single k 1)) = Pi.single k 1
    rw [← maskToVec8_one_shl, F8Lin_maskToVec8, F8Lin_maskToVec8, hk]
  have hG2 : G8Lin * G8Lin = 1 := by
    apply lin8_ext_basis; intro k
    have hchk : ((List.finRange 8).all fun i => G8M (G8M (1 <<< i.val)) == 1 <<< i.val) = true := by
      decide +kernel
    rw [List.all_eq_true] at hchk
    have hk := beq_iff_eq.mp (hchk k (List.mem_finRange k))
    change G8Lin (G8Lin (Pi.single k 1)) = Pi.single k 1
    rw [← maskToVec8_one_shl, G8Lin_maskToVec8, G8Lin_maskToVec8, hk]
  have hD15 : D8Lin ^ 15 = 1 := by
    apply lin8_ext_basis; intro k
    have hchk : ((List.finRange 8).all fun i => D8M^[15] (1 <<< i.val) == 1 <<< i.val) = true := by
      decide +kernel
    rw [List.all_eq_true] at hchk
    have hk := beq_iff_eq.mp (hchk k (List.mem_finRange k))
    rw [← maskToVec8_one_shl, D8Lin_pow_maskToVec8, hk]; rfl
  have hD3 : D8Lin ^ 3 ≠ 1 := by
    intro h
    have h0 := congrArg (fun L => L (maskToVec8 1)) h
    rw [D8Lin_pow_maskToVec8] at h0
    have h1 := congrFun h0 ⟨2, by omega⟩
    have hval : D8M^[3] 1 = 253 := by decide +kernel
    rw [hval] at h1
    change (if (253 : ℕ).testBit 2 then (1 : ZMod 2) else 0) = (if (1 : ℕ).testBit 2 then 1 else 0) at h1
    exact absurd h1 (by decide)
  have hD5 : D8Lin ^ 5 ≠ 1 := by
    intro h
    have h0 := congrArg (fun L => L (maskToVec8 1)) h
    rw [D8Lin_pow_maskToVec8] at h0
    have h1 := congrFun h0 ⟨2, by omega⟩
    have hval : D8M^[5] 1 = 39 := by decide +kernel
    rw [hval] at h1
    change (if (39 : ℕ).testBit 2 then (1 : ZMod 2) else 0) = (if (1 : ℕ).testBit 2 then 1 else 0) at h1
    exact absurd h1 (by decide)
  have hFpres : ∀ x y, omega8Z2 (F8Lin x) (F8Lin y) = omega8Z2 x y ∧ q8Z2 (F8Lin x) = q8Z2 x := by
    intro x y
    simp only [F8Lin, LinearMap.comp_apply]
    exact ⟨by rw [(s8Lin_preserves_omega_q 6 _ _).1, (s8Lin_preserves_omega_q 4 _ _).1,
                 (s8Lin_preserves_omega_q 2 _ _).1, (s8Lin_preserves_omega_q 1 _ _).1],
           by rw [(s8Lin_preserves_omega_q 6 _ x).2, (s8Lin_preserves_omega_q 4 _ x).2,
                 (s8Lin_preserves_omega_q 2 _ x).2, (s8Lin_preserves_omega_q 1 _ x).2]⟩
  have hGpres : ∀ x y, omega8Z2 (G8Lin x) (G8Lin y) = omega8Z2 x y ∧ q8Z2 (G8Lin x) = q8Z2 x := by
    intro x y
    simp only [G8Lin, LinearMap.comp_apply]
    exact ⟨by rw [(s8Lin_preserves_omega_q 7 _ _).1, (s8Lin_preserves_omega_q 5 _ _).1,
                 (s8Lin_preserves_omega_q 3 _ _).1, (s8Lin_preserves_omega_q 0 _ _).1],
           by rw [(s8Lin_preserves_omega_q 7 _ x).2, (s8Lin_preserves_omega_q 5 _ x).2,
                 (s8Lin_preserves_omega_q 3 _ x).2, (s8Lin_preserves_omega_q 0 _ x).2]⟩
  have hP1P2 : (D8Lin ^ 4 + D8Lin + 1) * (D8Lin ^ 4 + D8Lin ^ 3 + 1) = 0 := by
    apply lin8_ext_basis; intro k
    have hchk : ((List.finRange 8).all fun i =>
        let m := 1 <<< i.val
        let t := D8M^[4] m ^^^ D8M^[3] m ^^^ m
        ((D8M^[4] t ^^^ D8M t ^^^ t) == 0)) = true := by decide +kernel
    rw [List.all_eq_true] at hchk
    have hk := beq_iff_eq.mp (hchk k (List.mem_finRange k))
    rw [← maskToVec8_one_shl]
    have hstep1 : ((D8Lin ^ 4 + D8Lin ^ 3 + 1 : Module.End (ZMod 2) (Fin 8 → ZMod 2))
        (maskToVec8 (1 <<< k.val))) =
        maskToVec8 (D8M^[4] (1 <<< k.val) ^^^ D8M^[3] (1 <<< k.val) ^^^ (1 <<< k.val)) := by
      simp only [LinearMap.add_apply, Module.End.one_apply, D8Lin_pow_maskToVec8, maskToVec8_xor]
    rw [Module.End.mul_apply, hstep1]
    simp only [LinearMap.add_apply, Module.End.one_apply, D8Lin_pow_maskToVec8, D8Lin_maskToVec8,
      ← maskToVec8_xor]
    have hfin : maskToVec8 ((D8M^[4] (D8M^[4] (1 <<< k.val) ^^^ D8M^[3] (1 <<< k.val) ^^^ 1 <<< k.val) ^^^
        D8M (D8M^[4] (1 <<< k.val) ^^^ D8M^[3] (1 <<< k.val) ^^^ 1 <<< k.val)) ^^^
        (D8M^[4] (1 <<< k.val) ^^^ D8M^[3] (1 <<< k.val) ^^^ 1 <<< k.val)) = 0 := by
      rw [hk, maskToVec8_zero]
    exact hfin
  have hv0_V1 : ((D8Lin ^ 4 + D8Lin + 1 : Module.End (ZMod 2) (Fin 8 → ZMod 2))
      (maskToVec8 21)) = 0 := by
    simp only [LinearMap.add_apply, Module.End.one_apply, D8Lin_pow_maskToVec8, D8Lin_maskToVec8,
      ← maskToVec8_xor]
    have h0 : (D8M^[4] 21 ^^^ D8M 21 ^^^ 21) % 256 = 0 % 256 := by decide +kernel
    rw [D8Lin_mask_eq_of_mod256 h0, maskToVec8_zero]
  have hqv0 : q8Z2 (maskToVec8 21) = 0 := by decide +kernel
  have hmask_ne : ∀ a b : ℕ, (a % 256 != b % 256) = true → maskToVec8 a ≠ maskToVec8 b := by
    intro a b hne heq
    have hmod : a % 256 = b % 256 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 8
      · have hti := congrFun heq ⟨i, hi⟩
        simp only [maskToVec8] at hti
        have ha : (a % 2 ^ 8).testBit i = a.testBit i := by rw [Nat.testBit_mod_two_pow]; simp [hi]
        have hb : (b % 2 ^ 8).testBit i = b.testBit i := by rw [Nat.testBit_mod_two_pow]; simp [hi]
        change (a % 2 ^ 8).testBit i = (b % 2 ^ 8).testBit i
        rw [ha, hb]
        cases hta : a.testBit i <;> cases htb : b.testBit i <;> simp [hta, htb] at hti <;> rfl
      · have ha : (a % 2 ^ 8).testBit i = false := by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        have hb : (b % 2 ^ 8).testBit i = false := by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        exact ha.trans hb.symm
    simp [hmod] at hne
  have horb_chk : ((List.finRange 15).all fun a =>
      (D8M^[a.val] 21 % 256 != 0) &&
      (List.finRange 15).all fun b => (a == b) || (D8M^[a.val] 21 % 256 != D8M^[b.val] 21 % 256)) = true := by
    decide +kernel
  have horb_ne0 : ∀ k : Fin 15, (D8Lin ^ k.val) (maskToVec8 21) ≠ 0 := by
    intro k hk
    rw [List.all_eq_true] at horb_chk
    have ha := Bool.and_eq_true_iff.mp (horb_chk k (List.mem_finRange k))
    rw [D8Lin_pow_maskToVec8, ← maskToVec8_zero] at hk
    exact hmask_ne _ 0 ha.1 hk
  have horb_inj : Function.Injective fun k : Fin 15 => (D8Lin ^ k.val) (maskToVec8 21) := by
    intro a b hab
    by_contra hne
    rw [List.all_eq_true] at horb_chk
    have ha := Bool.and_eq_true_iff.mp (horb_chk a (List.mem_finRange a))
    rw [List.all_eq_true] at ha
    have hb := Bool.or_eq_true_iff.mp (ha.2 b (List.mem_finRange b))
    rcases hb with heq | hdiff
    · exact hne (beq_iff_eq.mp heq)
    · dsimp only at hab
      rw [D8Lin_pow_maskToVec8, D8Lin_pow_maskToVec8] at hab
      exact hmask_ne _ _ hdiff hab
  have hmain := automaton_split_and_irred F8Lin G8Lin D8Lin rfl hF2 hG2 hD15 hP1P2 hFpres hGpres
    (maskToVec8 21) hv0_V1 hqv0 horb_ne0 horb_inj
  exact ⟨hF2, hG2, hD15, hD3, hD5, hFpres, hGpres, hmain.1, hmain.2⟩

/-! ## §4 Indefinite `II_{4,4} = U^4` Mod-2 Isometry Obstruction (`CRY-395`, Read AA) -/

/-- Gram matrix of the indefinite even unimodular lattice `II_{4,4} = U^4` (`4` hyperbolic planes). -/
def G_U4 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if i.val ^^^ 1 = j.val then 1 else 0

/-- Diagonalizing congruence matrix `P_U4` (`P_U4ᵀ * G_U4 * P_U4 = diag(2, -2, 2, -2, 2, -2, 2, -2)`). -/
def P_U4 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then (if i.val % 2 = 1 ∧ j.val % 2 = 1 then -1 else 1) else 0

/-- Exact mod-2 symplectic form on `U^4 / 2 U^4 = F_2^8`. -/
def omegaU4Z2 (x y : Fin 8 → ZMod 2) : ZMod 2 :=
  ∑ b : Fin 4, (x ⟨2 * b.val, by omega⟩ * y ⟨2 * b.val + 1, by omega⟩ +
                x ⟨2 * b.val + 1, by omega⟩ * y ⟨2 * b.val, by omega⟩)

/-- Exact mod-2 quadratic form `q_{U^4}(x) = (1/2) xᵀ G_{U^4} x mod 2` on `F_2^8`. -/
def qU4Z2 (x : Fin 8 → ZMod 2) : ZMod 2 :=
  ∑ b : Fin 4, x ⟨2 * b.val, by omega⟩ * x ⟨2 * b.val + 1, by omega⟩

/-- Explicit column masks of the `GL(8, F_2)` isometry `T : (U^4/2U^4) → (E_8/2E_8)` and its inverse. -/
def T_U4_cols : Fin 8 → ℕ := ![3, 6, 18, 34, 76, 78, 130, 208]
def T_U4_inv_cols : Fin 8 → ℕ := ![49, 48, 50, 230, 52, 56, 196, 112]

private def T_U4_lin : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun x := ∑ k : Fin 8, x k • maskToVec8 (T_U4_cols k)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

private def T_U4_inv_lin : (Fin 8 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun y := ∑ k : Fin 8, y k • maskToVec8 (T_U4_inv_cols k)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

private def applyColsMask (cols : Fin 8 → ℕ) (m : ℕ) : ℕ :=
  (List.finRange 8).foldl (fun acc k => if m.testBit k.val then acc ^^^ cols k else acc) 0

private lemma T_U4_lin_maskToVec8 (m : ℕ) :
    T_U4_lin (maskToVec8 m) = maskToVec8 (applyColsMask T_U4_cols m) := by
  have hgen : ∀ (l : List (Fin 8)) (acc : ℕ),
      maskToVec8 (l.foldl (fun a k => if m.testBit k.val then a ^^^ T_U4_cols k else a) acc) =
        maskToVec8 acc + (l.map fun k => maskToVec8 m k • maskToVec8 (T_U4_cols k)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons k ks ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        by_cases hb : m.testBit k.val = true
        · simp only [hb, ite_true, maskToVec8, one_smul, maskToVec8_xor]; abel
        · simp only [hb, Bool.false_eq_true, ite_false, maskToVec8, zero_smul]; abel
  have h := hgen (List.finRange 8) 0
  rw [maskToVec8_zero, zero_add] at h
  change (∑ k : Fin 8, maskToVec8 m k • maskToVec8 (T_U4_cols k)) =
    maskToVec8 (applyColsMask T_U4_cols m)
  rw [Fin.sum_univ_def]
  exact h.symm

private lemma T_U4_inv_lin_maskToVec8 (m : ℕ) :
    T_U4_inv_lin (maskToVec8 m) = maskToVec8 (applyColsMask T_U4_inv_cols m) := by
  have hgen : ∀ (l : List (Fin 8)) (acc : ℕ),
      maskToVec8 (l.foldl (fun a k => if m.testBit k.val then a ^^^ T_U4_inv_cols k else a) acc) =
        maskToVec8 acc + (l.map fun k => maskToVec8 m k • maskToVec8 (T_U4_inv_cols k)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons k ks ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        by_cases hb : m.testBit k.val = true
        · simp only [hb, ite_true, maskToVec8, one_smul, maskToVec8_xor]; abel
        · simp only [hb, Bool.false_eq_true, ite_false, maskToVec8, zero_smul]; abel
  have h := hgen (List.finRange 8) 0
  rw [maskToVec8_zero, zero_add] at h
  change (∑ k : Fin 8, maskToVec8 m k • maskToVec8 (T_U4_inv_cols k)) =
    maskToVec8 (applyColsMask T_U4_inv_cols m)
  rw [Fin.sum_univ_def]
  exact h.symm

private lemma T_U4_left_inv : T_U4_inv_lin.comp T_U4_lin = LinearMap.id := by
  apply lin8_ext_basis; intro k
  have hchk : ((List.finRange 8).all fun i =>
      applyColsMask T_U4_inv_cols (applyColsMask T_U4_cols (1 <<< i.val)) == 1 <<< i.val) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hk := beq_iff_eq.mp (hchk k (List.mem_finRange k))
  change T_U4_inv_lin (T_U4_lin (Pi.single k 1)) = Pi.single k 1
  rw [← maskToVec8_one_shl, T_U4_lin_maskToVec8, T_U4_inv_lin_maskToVec8, hk]

private lemma T_U4_right_inv : T_U4_lin.comp T_U4_inv_lin = LinearMap.id := by
  apply lin8_ext_basis; intro k
  have hchk : ((List.finRange 8).all fun i =>
      applyColsMask T_U4_cols (applyColsMask T_U4_inv_cols (1 <<< i.val)) == 1 <<< i.val) = true := by
    decide +kernel
  rw [List.all_eq_true] at hchk
  have hk := beq_iff_eq.mp (hchk k (List.mem_finRange k))
  change T_U4_lin (T_U4_inv_lin (Pi.single k 1)) = Pi.single k 1
  rw [← maskToVec8_one_shl, T_U4_inv_lin_maskToVec8, T_U4_lin_maskToVec8, hk]

/-- Explicit `GL(8, F_2)` linear equivalence `(U^4 / 2U^4) ≃ (E_8 / 2E_8)`. -/
def T_U4_to_E8 : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  LinearEquiv.ofLinearMap T_U4_lin T_U4_inv_lin T_U4_right_inv T_U4_left_inv

private lemma omega8Z2_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Fin 8 → ZMod 2))
    (y : Fin 8 → ZMod 2) :
    omega8Z2 (∑ i ∈ s, f i) y = ∑ i ∈ s, omega8Z2 (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold omega8Z2; simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, omega8Z2_add_left, ih, Finset.sum_insert ha]

private lemma omega8Z2_sum_right {ι : Type*} (s : Finset ι) (x : Fin 8 → ZMod 2)
    (f : ι → (Fin 8 → ZMod 2)) :
    omega8Z2 x (∑ i ∈ s, f i) = ∑ i ∈ s, omega8Z2 x (f i) := by
  rw [omega8Z2_symm, omega8Z2_sum_left]
  refine Finset.sum_congr rfl fun i _ => omega8Z2_symm _ _

private lemma q8Z2_sum_list (l : List (Fin 8)) (f : Fin 8 → (Fin 8 → ZMod 2)) :
    l.Pairwise (fun a b => a.val < b.val) →
    q8Z2 (l.map f).sum =
      (l.map fun i => q8Z2 (f i)).sum +
        (l.map fun i => (l.map fun j => if i.val < j.val then omega8Z2 (f i) (f j) else 0).sum).sum := by
  induction l with
  | nil => intro _; unfold q8Z2; simp
  | cons a as ih =>
      intro hpw
      have hpc := List.pairwise_cons.mp hpw
      simp only [List.map_cons, List.sum_cons]
      rw [q8Z2_polar, ih hpc.2]
      have hnaa : ¬ a.val < a.val := Nat.lt_irrefl _
      have hrow_a : (as.map fun j => if a.val < j.val then omega8Z2 (f a) (f j) else 0).sum =
          omega8Z2 (f a) (as.map f).sum := by
        have hlt : ∀ j ∈ as, (if a.val < j.val then omega8Z2 (f a) (f j) else 0) = omega8Z2 (f a) (f j) := by
          intro j hj; simp [hpc.1 j hj]
        rw [List.map_congr_left hlt]
        clear hlt hpc hpw ih
        induction as with
        | nil => unfold omega8Z2; simp
        | cons b bs ih2 => simp only [List.map_cons, List.sum_cons, omega8Z2_add_right, ih2]
      have hcol_a : ∀ i ∈ as, (if i.val < a.val then omega8Z2 (f i) (f a) else 0) = 0 := by
        intro i hi
        have hlt : a.val < i.val := hpc.1 i hi
        have hnot : ¬ i.val < a.val := by omega
        simp [hnot]
      have htail : (as.map fun i =>
          (if i.val < a.val then omega8Z2 (f i) (f a) else 0) +
            (as.map fun j => if i.val < j.val then omega8Z2 (f i) (f j) else 0).sum).sum =
          (as.map fun i => (as.map fun j => if i.val < j.val then omega8Z2 (f i) (f j) else 0).sum).sum := by
        congr 1
        refine List.map_congr_left fun i hi => ?_
        rw [hcol_a i hi, zero_add]
      rw [ite_eq_right_iff.mpr (fun h => (hnaa h).elim), zero_add, hrow_a, htail]
      ring

private lemma omegaU4Z2_eq_sum (x y : Fin 8 → ZMod 2) :
    omegaU4Z2 x y = ∑ i : Fin 8, ∑ j : Fin 8,
      if i.val ^^^ 1 = j.val then x i * y j else 0 := by
  unfold omegaU4Z2
  have h1 : ∀ i : Fin 8, (∑ j : Fin 8, if i.val ^^^ 1 = j.val then x i * y j else 0) =
      x i * y ⟨i.val ^^^ 1, by fin_cases i <;> decide⟩ := by
    intro i
    rw [Finset.sum_eq_single ⟨i.val ^^^ 1, by fin_cases i <;> decide⟩]
    · simp
    · intro j _ hne
      have : i.val ^^^ 1 ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [h1]
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four]
  change (x 0 * y 1 + x 1 * y 0) + (x 2 * y 3 + x 3 * y 2) +
      (x 4 * y 5 + x 5 * y 4) + (x 6 * y 7 + x 7 * y 6) =
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 +
      x 4 * y 5 + x 5 * y 4 + x 6 * y 7 + x 7 * y 6
  ring

private lemma qU4Z2_eq_sum (x : Fin 8 → ZMod 2) :
    qU4Z2 x = ∑ i : Fin 8, ∑ j : Fin 8,
      if i.val < j.val ∧ i.val ^^^ 1 = j.val then x i * x j else 0 := by
  unfold qU4Z2
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four]
  simp

/-- **Theorem 4 (Explicit `GL(8, F_2)` Isometry `U^4 / 2U^4 ~= E_8 / 2E_8`, `CRY-395`):**
1. The indefinite even unimodular parent lattice `II_{4,4} = U^4` (`G_U4`) is symmetric, even,
   unimodular (`G_U4.det = 1`), and has signature `(4, 0, 4)` (`P_U4ᵀ * G_U4 * P_U4 = diag(2, -2, ...)`).
2. `T_U4_to_E8 ∈ GL(8, F_2)` maps `(F_2^8, omega_{U^4}, q_{U^4})` isometrically onto
   `(F_2^8, omega_8, q_8)` for ALL `x, y : Fin 8 → ZMod 2`.
Hence pure `{0, 1}` bits cannot distinguish positive-definite `E_8` from indefinite `II_{4,4}`. -/
theorem U4_II44_isometric_mod2_to_E8 :
    G_U4ᵀ = G_U4 ∧
    (∀ i : Fin 8, 2 ∣ G_U4 i i) ∧
    G_U4.det = 1 ∧
    P_U4ᵀ * G_U4 * P_U4 = Matrix.diagonal ![2, -2, 2, -2, 2, -2, 2, -2] ∧
    (∀ x y : Fin 8 → ZMod 2,
      omega8Z2 (T_U4_to_E8 x) (T_U4_to_E8 y) = omegaU4Z2 x y ∧
      q8Z2 (T_U4_to_E8 x) = qU4Z2 x) := by
  have hsym : G_U4ᵀ = G_U4 := by decide
  have heven : ∀ i : Fin 8, 2 ∣ G_U4 i i := by intro i; fin_cases i <;> decide
  have hdet : G_U4.det = 1 := by
    let σU4 : Equiv.Perm (Fin 8) :=
      Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7
    have hperm : G_U4 = σU4.permMatrix ℤ := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    rw [hperm, Matrix.det_permutation]
    decide
  have hsig : P_U4ᵀ * G_U4 * P_U4 = Matrix.diagonal ![2, -2, 2, -2, 2, -2, 2, -2] := by
    decide +kernel
  have hbasis_om : ∀ i j : Fin 8,
      omega8Z2 (maskToVec8 (T_U4_cols i)) (maskToVec8 (T_U4_cols j)) =
        if i.val ^^^ 1 = j.val then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hbasis_q : ∀ i : Fin 8, q8Z2 (maskToVec8 (T_U4_cols i)) = 0 := by
    intro i; fin_cases i <;> decide
  have hisom : ∀ x y : Fin 8 → ZMod 2,
      omega8Z2 (T_U4_to_E8 x) (T_U4_to_E8 y) = omegaU4Z2 x y ∧
      q8Z2 (T_U4_to_E8 x) = qU4Z2 x := by
    intro x y
    constructor
    · change omega8Z2 (∑ i : Fin 8, x i • maskToVec8 (T_U4_cols i))
        (∑ j : Fin 8, y j • maskToVec8 (T_U4_cols j)) = omegaU4Z2 x y
      rw [omega8Z2_sum_left, omegaU4Z2_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [omega8Z2_sum_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [omega8Z2_smul_left, omega8Z2_smul_right, hbasis_om i j]
      split_ifs <;> ring
    · change q8Z2 (∑ i : Fin 8, x i • maskToVec8 (T_U4_cols i)) = qU4Z2 x
      rw [Fin.sum_univ_def]
      have hpw : (List.finRange 8).Pairwise (fun a b => a.val < b.val) := by
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
      rw [q8Z2_sum_list (List.finRange 8) (fun i => x i • maskToVec8 (T_U4_cols i)) hpw]
      have h1 : ((List.finRange 8).map fun i => q8Z2 (x i • maskToVec8 (T_U4_cols i))).sum = 0 := by
        rw [← Fin.sum_univ_def]
        refine Finset.sum_eq_zero fun i _ => by rw [q8Z2_smul, hbasis_q i, mul_zero]
      rw [h1, zero_add]
      have h2 : ((List.finRange 8).map fun i =>
          ((List.finRange 8).map fun j =>
            if i.val < j.val then omega8Z2 (x i • maskToVec8 (T_U4_cols i)) (x j • maskToVec8 (T_U4_cols j))
            else 0).sum).sum =
          ∑ i : Fin 8, ∑ j : Fin 8, if i.val < j.val ∧ i.val ^^^ 1 = j.val then x i * x j else 0 := by
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hlt : i.val < j.val
        · simp only [hlt, ite_true, true_and, omega8Z2_smul_left, omega8Z2_smul_right, hbasis_om i j]
          split_ifs <;> ring
        · simp [hlt]
      rw [h2, ← qU4Z2_eq_sum]
  exact ⟨hsym, heven, hdet, hsig, hisom⟩

/-! ## §5 `32D` `E_{10}` `Comm(E_6) ∩ H_{10}` `Cl(3,1)` Obstruction & `Z32` Cliques (`CRY-396`, Read AB) -/

/-- Check whether `x` (10-bit mask in `H_{10} / {±I}`) commutes with all `6` simple generators of `E_6`. -/
def isCommE6 (x : ℕ) : Bool :=
  (List.finRange 6).all fun k => !omega10 (1 <<< k.val) x

/-- Explicit `4`-element `F_2` basis of `Comm(E_6) ∩ H_{10}`: `{82, 128, 256, 512}`. -/
def e6PerpBasis : Fin 4 → ℕ := ![82, 128, 256, 512]

/-- Map a `4`-bit index `m : Fin 16` to its `10`-bit mask in `span_{F_2} {82, 128, 256, 512}`. -/
def e6PerpMask (m : Fin 16) : ℕ :=
  (if m.val.testBit 0 then 82 else 0) ^^^
  (if m.val.testBit 1 then 128 else 0) ^^^
  (if m.val.testBit 2 then 256 else 0) ^^^
  (if m.val.testBit 3 then 512 else 0)

/-- Number of symmetric generators (`q10 = false`) in a `4`-tuple of `Comm(E_6)` indices. -/
def cl4Type (a b c d : Fin 16) : ℕ :=
  (if !q10 (e6PerpMask a) then 1 else 0) +
  (if !q10 (e6PerpMask b) then 1 else 0) +
  (if !q10 (e6PerpMask c) then 1 else 0) +
  (if !q10 (e6PerpMask d) then 1 else 0)

/-- Predicate for a strictly ordered anticommuting `4`-clique in `(Comm(E_6) ∩ H_{10}) \ {0}`. -/
def isCl4Clique (a b c d : Fin 16) : Bool :=
  (a != 0) && (a.val < b.val) && (b.val < c.val) && (c.val < d.val) &&
  omega10 (e6PerpMask a) (e6PerpMask b) &&
  omega10 (e6PerpMask a) (e6PerpMask c) &&
  omega10 (e6PerpMask a) (e6PerpMask d) &&
  omega10 (e6PerpMask b) (e6PerpMask c) &&
  omega10 (e6PerpMask b) (e6PerpMask d) &&
  omega10 (e6PerpMask c) (e6PerpMask d)

/-- Fast ordered enumeration of all `C(15, 4) = 1,365` candidate `4`-tuples in `Fin 16`, filtered to `30` cliques. -/
def cl4CliquesList : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  ((List.finRange 16).filter (· != 0)).flatMap fun a =>
    ((List.finRange 16).filter fun b => a.val < b.val && omega10 (e6PerpMask a) (e6PerpMask b)).flatMap fun b =>
      ((List.finRange 16).filter fun c => b.val < c.val &&
          omega10 (e6PerpMask a) (e6PerpMask c) && omega10 (e6PerpMask b) (e6PerpMask c)).flatMap fun c =>
        ((List.finRange 16).filter fun d => c.val < d.val &&
            omega10 (e6PerpMask a) (e6PerpMask d) && omega10 (e6PerpMask b) (e6PerpMask d) &&
            omega10 (e6PerpMask c) (e6PerpMask d)).map fun d => (a, b, c, d)

private lemma omegaN_eq_omega10 : omegaN 10 = omega10 := rfl
private lemma qN_eq_q10 : qN 10 = q10 := rfl

private lemma omega10_single_xor (k : Fin 6) (x y : ℕ) :
    omega10 (1 <<< k.val) (x ^^^ y) = xor (omega10 (1 <<< k.val) x) (omega10 (1 <<< k.val) y) := by
  unfold omega10
  have hsingle : ∀ z : ℕ,
      (List.finRange 10).foldl (fun acc i =>
        if (1 <<< k.val).testBit i.val then
          (List.finRange 10).foldl (fun acc2 j =>
            if z.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
        else acc) false =
      (List.finRange 10).foldl (fun acc2 j =>
        if z.testBit j.val && adjCN k.val j.val then !acc2 else acc2) false := by
    intro z
    have hgen : ∀ (l : List (Fin 10)) (b : Bool),
        l.Nodup →
        l.foldl (fun acc i =>
          if (1 <<< k.val).testBit i.val then
            (List.finRange 10).foldl (fun acc2 j =>
              if z.testBit j.val && adjCN i.val j.val then !acc2 else acc2) acc
          else acc) b =
        if ⟨k.val, by omega⟩ ∈ l then
          (List.finRange 10).foldl (fun acc2 j =>
            if z.testBit j.val && adjCN k.val j.val then !acc2 else acc2) b
        else b := by
      intro l; induction l with
      | nil => intro b _; simp
      | cons a as ih =>
          intro b hnd
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.foldl_cons, List.mem_cons]
          have hbit : (1 <<< k.val).testBit a.val = decide (a = ⟨k.val, by omega⟩) := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            by_cases h : a = ⟨k.val, by omega⟩
            · subst h; simp
            · have hne : k.val ≠ a.val := fun heq => h (Fin.ext heq.symm)
              simp [h, hne]
          rw [hbit]
          by_cases ha : a = ⟨k.val, by omega⟩
          · subst ha
            simp only [decide_true, ite_true, true_or]
            rw [ih _ hnd'.2, ite_eq_right_iff.mpr (fun h => (hnd'.1 h).elim)]
          · have hne' : (⟨k.val, by omega⟩ : Fin 10) ≠ a := Ne.symm ha
            simp only [ha, hne', decide_false, Bool.false_eq_true, ite_false, false_or]
            exact ih b hnd'.2
    have := hgen (List.finRange 10) false (List.nodup_finRange 10)
    simpa [List.mem_finRange] using this
  rw [hsingle (x ^^^ y), hsingle x, hsingle y]
  have hfold_xor : ∀ (l : List (Fin 10)) (b1 b2 : Bool),
      l.foldl (fun acc j => if (x ^^^ y).testBit j.val && adjCN k.val j.val then !acc else acc) (xor b1 b2) =
        xor (l.foldl (fun acc j => if x.testBit j.val && adjCN k.val j.val then !acc else acc) b1)
            (l.foldl (fun acc j => if y.testBit j.val && adjCN k.val j.val then !acc else acc) b2) := by
    intro l; induction l with
    | nil => intro b1 b2; rfl
    | cons j js ih =>
        intro b1 b2
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        have hstep : (if (x ^^^ y).testBit j.val && adjCN k.val j.val
            then !(xor b1 b2) else xor b1 b2) =
            xor (if x.testBit j.val && adjCN k.val j.val then !b1 else b1)
                (if y.testBit j.val && adjCN k.val j.val then !b2 else b2) := by
          rw [Nat.testBit_xor]
          cases x.testBit j.val <;> cases y.testBit j.val <;> cases adjCN k.val j.val <;>
            cases b1 <;> cases b2 <;> rfl
        rw [hstep, ih]
  exact hfold_xor (List.finRange 10) false false

private lemma isCommE6_e6PerpMask (m : Fin 16) : isCommE6 (e6PerpMask m) = true := by
  fin_cases m <;> decide

private lemma isCommE6_xor_e6PerpMask (x : ℕ) (m : Fin 16) :
    isCommE6 (x ^^^ e6PerpMask m) = isCommE6 x := by
  unfold isCommE6
  have hm := isCommE6_e6PerpMask m
  unfold isCommE6 at hm
  rw [List.all_eq_true] at hm
  suffices ∀ l : List (Fin 6),
      (∀ k ∈ l, !omega10 (1 <<< k.val) (e6PerpMask m) = true) →
      l.all (fun k => !omega10 (1 <<< k.val) (x ^^^ e6PerpMask m)) =
      l.all (fun k => !omega10 (1 <<< k.val) x) by
    exact this (List.finRange 6) hm
  intro l hl
  induction l with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.all_cons]
      have hk := hl k (by simp)
      have hkom : omega10 (1 <<< k.val) (e6PerpMask m) = false := by
        cases h : omega10 (1 <<< k.val) (e6PerpMask m) <;> simp [h] at hk ⊢
      rw [omega10_single_xor, hkom, Bool.xor_false, ih (fun a ha => hl a (by simp [ha]))]

private lemma e6PerpMask_hi_bits (m : Fin 16) (i : ℕ) (hi : 6 ≤ i) :
    (e6PerpMask m).testBit i = m.val.testBit (i - 6) := by
  have hi4 : i < 10 ∨ 10 ≤ i := Nat.lt_or_ge i 10
  rcases hi4 with hlt | hge
  · have hcases : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> fin_cases m <;> decide
  · have hm : e6PerpMask m < 2 ^ 10 := by fin_cases m <;> decide
    have h1 : (e6PerpMask m).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hge))
    have hmlt : m.val < 2 ^ 4 := m.isLt
    have h2 : m.val.testBit (i - 6) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (by omega)))
    rw [h1, h2]

private lemma cl4Cliques_eq_toFinset :
    ((Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16 × Fin 16)).filter
      fun t => isCl4Clique t.1 t.2.1 t.2.2.1 t.2.2.2) = cl4CliquesList.toFinset := by
  ext ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, cl4CliquesList,
    List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_finRange, isCl4Clique,
    Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨a, h.1.1.1.1.1.1.1.1.1, b, ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩,
      c, ⟨⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.2⟩, h.1.1.2⟩,
      d, ⟨⟨⟨h.1.1.1.1.1.1.2, h.1.1.1.2⟩, h.1.2⟩, h.2⟩, rfl, rfl, rfl, rfl⟩
  · rintro ⟨a', ha, b', hb, c', hc, d', hd, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb.1⟩, hc.1.1⟩, hd.1.1.1⟩, hb.2⟩, hc.1.2⟩, hd.1.1.2⟩, hc.2⟩, hd.1.2⟩, hd.2⟩

/-- **Theorem 5 (`32D` `E_{10}` `Comm(E_6) ∩ H_{10}` `Cl(3,1)` Obstruction & `Z_{32} = prod(4)` Cliques, `CRY-396`):**
On the exact `F_2^{10}` model of `H_{10} / {±I}` (proven faithful to `T32 0..9` and `Z32 = pauliProd T32 338`):
1. `Comm(E_6) ∩ H_{10}` equals `span_{F_2} {82, 128, 256, 512}` (`15` nontrivial cosets: `5` sym, `10` skew).
2. Its `30` `4`-cliques split as `5 Cl(4,0)`, **`0 Cl(3,1)`**, `20 Cl(1,3)`, and `5 Cl(0,4)`.
3. Exactly `1` `Cl(0,4)` clique (`[512, 768, 896, 978]`) and `1` `Cl(4,0)` clique (`[594, 640, 722, 850]`)
   have product `Z32` (`338`), with `Z32` commuting with `<E_6>` and anticommuting with all `4` generators. -/
theorem E10_CommE6_no_Cl31_and_Z32_prod_Cl04_Cl40 :
    (∀ x y : ℕ, pauliProd T32 x * pauliProd T32 y =
      (if omega10 x y then (-1 : ℤ) else 1) • (pauliProd T32 y * pauliProd T32 x)) ∧
    (∀ x : ℕ, pauliProd T32 x * pauliProd T32 x =
      (if q10 x then (-1 : ℤ) else 1) • (1 : Matrix (Fin 32) (Fin 32) ℤ)) ∧
    pauliProd T32 338 = Z32 ∧
    (∀ x : Fin 1024, isCommE6 x.val = true ↔ ∃ m : Fin 16, e6PerpMask m = x.val) ∧
    (Finset.univ.filter fun m : Fin 16 => m ≠ 0 ∧ !q10 (e6PerpMask m)).card = 5 ∧
    (Finset.univ.filter fun m : Fin 16 => m ≠ 0 ∧ q10 (e6PerpMask m)).card = 10 ∧
    (let cliques := (Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16 × Fin 16)).filter
        fun t => isCl4Clique t.1 t.2.1 t.2.2.1 t.2.2.2
     cliques.card = 30 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 4).card = 5 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 3).card = 0 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 1).card = 20 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 0).card = 5 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 ∧
       (e6PerpMask t.1 ^^^ e6PerpMask t.2.1 ^^^ e6PerpMask t.2.2.1 ^^^ e6PerpMask t.2.2.2 = 338)).card = 1 ∧
     (cliques.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 4 ∧
       (e6PerpMask t.1 ^^^ e6PerpMask t.2.1 ^^^ e6PerpMask t.2.2.1 ^^^ e6PerpMask t.2.2.2 = 338)).card = 1 ∧
     (isCommE6 338 = true ∧
      ∀ g ∈ [512, 768, 896, 978, 594, 640, 722, 850], omega10 g 338 = true)) := by
  have hT32sq : ∀ k : Fin 10, T32 k * T32 k = -1 := fun k => (T32_skew_sq_and_edges.1 k).2
  have hT32rel : ∀ i j : Fin 10, T32 i * T32 j = bSign (adjCN i.val j.val) • (T32 j * T32 i) :=
    fun i j => T32_skew_sq_and_edges.2 i j
  have hPcomm : ∀ x y : ℕ, pauliProd T32 x * pauliProd T32 y =
      (if omega10 x y then (-1 : ℤ) else 1) • (pauliProd T32 y * pauliProd T32 x) :=
    fun x y => pauliProd_comm_anticomm T32 hT32rel x y
  have hPsq : ∀ x : ℕ, pauliProd T32 x * pauliProd T32 x =
      (if q10 x then (-1 : ℤ) else 1) • (1 : Matrix (Fin 32) (Fin 32) ℤ) :=
    fun x => pauliProd_sq T32 hT32sq hT32rel x
  have hcomm64 : ∀ y : Fin 64, isCommE6 y.val = true → y.val = 0 := by decide +kernel
  have hCommE6_iff : ∀ x : Fin 1024, isCommE6 x.val = true ↔ ∃ m : Fin 16, e6PerpMask m = x.val := by
    intro x
    constructor
    · intro hx
      let m : Fin 16 := ⟨x.val / 64, by omega⟩
      let y : ℕ := x.val ^^^ e6PerpMask m
      have hy_lt : y < 64 := by
        have hbits : ∀ i, 6 ≤ i → y.testBit i = false := by
          intro i hi
          simp only [y, Nat.testBit_xor, e6PerpMask_hi_bits m i hi]
          have hxm : x.val.testBit i = m.val.testBit (i - 6) := by
            have hdiv : m.val = x.val >>> 6 := by simp [m, Nat.shiftRight_eq_div_pow]
            rw [hdiv, Nat.testBit_shiftRight, show 6 + (i - 6) = i by omega]
          rw [hxm, Bool.xor_self]
        by_contra hge
        have hge' : 64 ≤ y := Nat.le_of_not_lt hge
        have hpos : y ≠ 0 := by omega
        have htop : 6 ≤ Nat.log2 y := by
          have h2 : 2 ^ 6 ≤ y := by norm_num at *; exact hge'
          exact (Nat.le_log2 hpos).mpr h2
        have htb : y.testBit (Nat.log2 y) = true := Nat.testBit_log2 hpos
        rw [hbits (Nat.log2 y) htop] at htb
        exact Bool.false_ne_true htb
      have hy_comm : isCommE6 y = true := by
        rw [show y = x.val ^^^ e6PerpMask m from rfl, isCommE6_xor_e6PerpMask]; exact hx
      have hy0 : y = 0 := hcomm64 ⟨y, hy_lt⟩ hy_comm
      refine ⟨m, ?_⟩
      have heq : e6PerpMask m = x.val := by
        calc e6PerpMask m = (x.val ^^^ e6PerpMask m) ^^^ x.val := by
              rw [Nat.xor_comm x.val (e6PerpMask m), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          _ = 0 ^^^ x.val := by rw [← show y = x.val ^^^ e6PerpMask m from rfl, hy0]
          _ = x.val := Nat.zero_xor _
      exact heq
    · rintro ⟨m, hm⟩
      rw [← hm]
      exact isCommE6_e6PerpMask m
  have hsym5 : (Finset.univ.filter fun m : Fin 16 => m ≠ 0 ∧ !q10 (e6PerpMask m)).card = 5 := by
    decide +kernel
  have hskew10 : (Finset.univ.filter fun m : Fin 16 => m ≠ 0 ∧ q10 (e6PerpMask m)).card = 10 := by
    decide +kernel
  have hnodup : cl4CliquesList.Nodup := by decide +kernel
  have hfilt_card : ∀ (p : Fin 16 × Fin 16 × Fin 16 × Fin 16 → Bool),
      (cl4CliquesList.toFinset.filter fun t => p t = true).card = (cl4CliquesList.filter p).length := by
    intro p
    rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hnodup.filter p)]
  refine ⟨hPcomm, hPsq, pauliProd_T32_338, hCommE6_iff, hsym5, hskew10, ?_⟩
  dsimp only
  rw [cl4Cliques_eq_toFinset]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup]; decide +kernel
  · rw [show (cl4CliquesList.toFinset.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 4) =
      (cl4CliquesList.toFinset.filter fun t => (cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 == 4) = true) from by
      ext t; simp, hfilt_card]; decide +kernel
  · rw [show (cl4CliquesList.toFinset.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 3) =
      (cl4CliquesList.toFinset.filter fun t => (cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 == 3) = true) from by
      ext t; simp, hfilt_card]; decide +kernel
  · rw [show (cl4CliquesList.toFinset.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 1) =
      (cl4CliquesList.toFinset.filter fun t => (cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 == 1) = true) from by
      ext t; simp, hfilt_card]; decide +kernel
  · rw [show (cl4CliquesList.toFinset.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 0) =
      (cl4CliquesList.toFinset.filter fun t => (cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 == 0) = true) from by
      ext t; simp, hfilt_card]; decide +kernel
  · rw [show (cl4CliquesList.toFinset.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 ∧
      e6PerpMask t.1 ^^^ e6PerpMask t.2.1 ^^^ e6PerpMask t.2.2.1 ^^^ e6PerpMask t.2.2.2 = 338) =
      (cl4CliquesList.toFinset.filter fun t => ((cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 == 0) &&
      (e6PerpMask t.1 ^^^ e6PerpMask t.2.1 ^^^ e6PerpMask t.2.2.1 ^^^ e6PerpMask t.2.2.2 == 338)) = true) from by
      ext t; simp, hfilt_card]; decide +kernel
  · rw [show (cl4CliquesList.toFinset.filter fun t => cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 = 4 ∧
      e6PerpMask t.1 ^^^ e6PerpMask t.2.1 ^^^ e6PerpMask t.2.2.1 ^^^ e6PerpMask t.2.2.2 = 338) =
      (cl4CliquesList.toFinset.filter fun t => ((cl4Type t.1 t.2.1 t.2.2.1 t.2.2.2 == 4) &&
      (e6PerpMask t.1 ^^^ e6PerpMask t.2.1 ^^^ e6PerpMask t.2.2.1 ^^^ e6PerpMask t.2.2.2 == 338)) = true) from by
      ext t; simp, hfilt_card]; decide +kernel
  · decide +kernel

/-! ## §6 `16D` `A_3`-Commuting `PF16`-Graded `3+5` `Cl(8)` `hatT_5` Census (`CRY-396`, Read AB) -/

/-- Exact `8`-bit symplectic form `omega_8` on `<hatT 0..7> / {±I}`. -/
def omega8M (x y : ℕ) : Bool := omegaN 8 x y

/-- All `135` nontrivial symmetric involutions (`q_8(x) = false`, `x != 0`) in `F_2^8`. -/
def symAll8 : List ℕ := (List.range 256).filter fun x => x != 0 && !q8 x

/-- All `64` symmetric involutions anticommuting with `PF16` (`mask = 18`). -/
def cl3Cands8 : List ℕ := symAll8.filter fun x => omega8M x 18

/-- All `11` symmetric involutions commuting with `PF16` (`18`) and `A_3 = {64, 128, 82}`. -/
def cl5A3Cands8 : List ℕ :=
  symAll8.filter fun x => !omega8M x 18 && !omega8M x 64 && !omega8M x 128 && !omega8M x 82

/-- Structurally recursive list step for building anticommuting cliques (kernel-reducible). -/
def cliquesStep8 (sub : List ℕ → List (List ℕ)) : List ℕ → List (List ℕ)
  | [] => []
  | a :: rest => (sub (rest.filter fun b => omega8M a b)).map (a :: ·) ++ cliquesStep8 sub rest

/-- Strictly ordered anticommuting `k`-cliques inside a candidate mask list under `omega8M`. -/
def cliquesK8 : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, l => cliquesStep8 (cliquesK8 k) l

/-- All `64` `A_3`-commuting `PF16`-graded `3+5` `Cl(8)` bases `(c3, c5)` in `<hatT 0..7> / {±I}`. -/
def bases35A3 : List (List ℕ × List ℕ) :=
  (cliquesK8 5 cl5A3Cands8).flatMap fun c5 =>
    let rem3 := cl3Cands8.filter fun a => c5.all fun b => omega8M a b
    (cliquesK8 3 rem3).map fun c3 => (c3, c5)

/-- `(comm_in_3(hatT_5), comm_in_5(hatT_5))` split for `hatT 5` (`mask = 32`). -/
def hatT5Split (p : List ℕ × List ℕ) : ℕ × ℕ :=
  ((p.1.filter fun x => !omega8M x 32).length, (p.2.filter fun x => !omega8M x 32).length)

/-- Direct boolean verification that `(c3, c5)` is a valid `A_3`-commuting `PF16`-graded `3+5` `Cl(8)` basis. -/
def isValidPF16Basis35A3 (p : List ℕ × List ℕ) : Bool :=
  let all8 := p.1 ++ p.2
  (p.1.length == 3) && (p.2.length == 5) &&
  (all8.all fun x => x != 0 && x < 256 && !q8 x) &&
  (p.1.all fun x => omega8M x 18) &&
  (p.2.all fun x => !omega8M x 18 && !omega8M x 64 && !omega8M x 128 && !omega8M x 82) &&
  (all8.all fun a => all8.all fun b => (a == b) || omega8M a b)

private lemma qN_eq_q8 : qN 8 = q8 := rfl

/-- **Theorem 6 (`16D` `A_3`-Commuting `PF16`-Graded `3+5` `Cl(8)` Census for `hatT_5`, `CRY-396`):**
On `(F_2^8, omega_8, q_8)` representing `<hatT 0..7> / {±I}` (proven faithful via `pauliProd hatT8`,
with `pauliProd hatT8 18 = PF16` and `pauliProd hatT8 82 = -hatT 8`):
1. `135` symmetric involutions (`64` anticommuting with `PF16`; `11` commuting with `PF16` and `A_3`).
2. `64` `A_3`-commuting `PF16`-graded `3+5` `Cl(8)` bases (all validated by `isValidPF16Basis35A3`).
   (Without the `A_3`-commuting filter on `c5`, `<hatT 0..7>` has `3,584` total bases, `56` of type `(3,0)`.)
3. Exact `hatT_5` commutation census: `(2,4):15, (3,4):5, (1,2):30, (0,2):10, (2,0):3, (3,0):1`.
4. Unique `A_3`-commuting `(3,0)` basis: `([114, 160, 242], [17, 20, 21, 25, 27])`. -/
theorem PF16_3plus5_Cl8_A3_comm_hatT5_census :
    (∀ x y : ℕ, pauliProd hatT8 x * pauliProd hatT8 y =
      (if omega8M x y then (-1 : ℤ) else 1) • (pauliProd hatT8 y * pauliProd hatT8 x)) ∧
    (∀ x : ℕ, pauliProd hatT8 x * pauliProd hatT8 x =
      (if q8 x then (-1 : ℤ) else 1) • (1 : Matrix (Fin 16) (Fin 16) ℤ)) ∧
    pauliProd hatT8 18 = PF16 ∧
    pauliProd hatT8 82 = -hatT 8 ∧
    symAll8.length = 135 ∧ cl3Cands8.length = 64 ∧ cl5A3Cands8.length = 11 ∧
    bases35A3.length = 64 ∧
    bases35A3.all isValidPF16Basis35A3 = true ∧
    (bases35A3.filter fun b => hatT5Split b == (2, 4)).length = 15 ∧
    (bases35A3.filter fun b => hatT5Split b == (3, 4)).length = 5 ∧
    (bases35A3.filter fun b => hatT5Split b == (1, 2)).length = 30 ∧
    (bases35A3.filter fun b => hatT5Split b == (0, 2)).length = 10 ∧
    (bases35A3.filter fun b => hatT5Split b == (2, 0)).length = 3 ∧
    (bases35A3.filter fun b => hatT5Split b == (3, 0)).length = 1 ∧
    bases35A3.filter (fun b => hatT5Split b == (3, 0)) = [([114, 160, 242], [17, 20, 21, 25, 27])] := by
  have h8sq : ∀ k : Fin 8, hatT8 k * hatT8 k = -1 := fun k => (hatT_skew_and_sq ⟨k.val, by omega⟩).2
  have hadj8 : ∀ i j : Fin 8, adj9 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = adjCN i.val j.val := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have h8rel : ∀ i j : Fin 8, hatT8 i * hatT8 j = bSign (adjCN i.val j.val) • (hatT8 j * hatT8 i) := by
    intro i j
    have h := hatT_comm_anticomm ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    rw [hadj8 i j] at h
    exact h
  refine ⟨fun x y => pauliProd_comm_anticomm hatT8 h8rel x y,
          fun x => pauliProd_sq hatT8 h8sq h8rel x,
          pauliProd_hatT8_18, pauliProd_hatT8_82, ?_⟩
  decide +kernel

/-! ## §7 Universal Palindromic Strong-Field Horizon Identity (`CRY-397`, Read AC) -/

/-- **Theorem 7 (Universal Palindromic Strong-Field Horizon Identity + Counterexample, `CRY-397`):**
1. Over ANY associative ring `R`, for `G : R` with `G * G = -1` and ANY list `L : List Rˣ`
   satisfying `∀ X ∈ L, G * (X : R) * (-G) = ((X⁻¹ : Rˣ) : R)`:
     `(-G) * (L.map Units.val).prod * G * (L.reverse.map Units.val).prod = 1`.
2. Explicit `2 x 2` integer non-commuting counterexample showing palindromic equals `1` while
   non-palindromic fails (`≠ 1`), explaining Trial #14's `49.4%` non-palindromic `3D` escape. -/
theorem palindromic_strong_field_horizon_identity :
    (∀ {R : Type*} [Ring R] (G : R) (L : List Rˣ),
      G * G = -1 →
      (∀ X ∈ L, G * (X : R) * (-G) = ((X⁻¹ : Rˣ) : R)) →
      (-G) * (L.map Units.val).prod * G * (L.reverse.map Units.val).prod = 1) ∧
    (let G2 : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, 0]]
     let X0 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![1, 2]]
     let X1 : Matrix (Fin 2) (Fin 2) ℤ := ![![2, 1], ![1, 1]]
     G2 * G2 = -1 ∧
     X0 * X1 ≠ X1 * X0 ∧
     (-G2) * (X0 * X1) * G2 * (X1 * X0) = 1 ∧
     (-G2) * (X0 * X1) * G2 * (X0 * X1) ≠ 1) := by
  constructor
  · intro R _ G L hG2 hconj
    have hGG : (-G) * G = 1 := by rw [neg_mul, hG2, neg_neg]
    have hinv : ∀ X ∈ L, (-G) * (X : R) * G = ((X⁻¹ : Rˣ) : R) := fun X hX => by
      have h := hconj X hX
      simpa [neg_mul, mul_neg] using h
    induction L with
    | nil => simpa using hGG
    | cons X rest ih =>
        have hX : (-G) * (X : R) * G = ((X⁻¹ : Rˣ) : R) := hinv X (by simp)
        have hrest : (-G) * (rest.map Units.val).prod * G * (rest.reverse.map Units.val).prod = 1 :=
          ih (fun Y hY => hconj Y (by simp [hY])) (fun Y hY => hinv Y (by simp [hY]))
        simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
          List.map_nil, List.prod_nil, mul_one]
        calc (-G) * ((X : R) * (rest.map Units.val).prod) * G *
              ((rest.reverse.map Units.val).prod * (X : R))
              = ((-G) * (X : R) * G) *
                  (((-G) * (rest.map Units.val).prod * G * (rest.reverse.map Units.val).prod) * (X : R)) := by
                  have hGmG : G * (-G) = 1 := by rw [mul_neg, hG2, neg_neg]
                  simp only [mul_assoc]
                  rw [← mul_assoc G (-G), hGmG, one_mul]
          _ = ((X⁻¹ : Rˣ) : R) * (1 * (X : R)) := by rw [hX, hrest]
          _ = 1 := by rw [one_mul, Units.inv_mul]
  · decide

/-! ## §8 Universal Exact Discrete Nonlinear Bond-Weight Poisson Identity (`CRY-397`, Read AC) -/

/-- **Theorem 8 (Universal Exact Discrete Nonlinear Bond-Weight Poisson Identity, `CRY-397`):**
Over ANY commutative ring `R`, for any neighborhood function `nbrs : V → Finset V`
(and over ANY field `K` for any finite `SimpleGraph V`), with `eta(x, y) = 1 - halfAlpha*(U x + U y)`
and `V(u) = U u - halfAlpha * (U u)^2`, the discrete bond-weighted divergence equals the exact
linear Laplacian of `V`: `∑ y ∈ nbrs x, eta(x, y) * (U y - U x) = ∑ y ∈ nbrs x, (V y - V x)`. -/
theorem discrete_nonlinear_bond_poisson_identity :
    (∀ {R V : Type*} [CommRing R] (nbrs : V → Finset V) (U : V → R) (halfAlpha : R) (x : V),
      (∑ y ∈ nbrs x, (1 - halfAlpha * (U x + U y)) * (U y - U x)) =
        ∑ y ∈ nbrs x, ((U y - halfAlpha * (U y) ^ 2) - (U x - halfAlpha * (U x) ^ 2))) ∧
    (∀ {K V : Type*} [Field K] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (U : V → K) (alpha : K) (x : V),
      (∑ y ∈ G.neighborFinset x, (1 - (alpha / 2) * (U x + U y)) * (U y - U x)) =
        ∑ y ∈ G.neighborFinset x, ((U y - (alpha / 2) * (U y) ^ 2) - (U x - (alpha / 2) * (U x) ^ 2))) := by
  constructor
  · intro R V _ nbrs U halfAlpha x
    exact Finset.sum_congr rfl fun y _ => by ring
  · intro K V _ _ G _ U alpha x
    exact Finset.sum_congr rfl fun y _ => by ring

/-! ## §9 Exact `A_3^+` Outer-Product Bijection to `Sym^2(ℚ^3)` & Zero Quadrupole (`CRY-397`, Read AC) -/

/-- The `6` positive roots of `A_3` in `ℤ^3`. -/
def a3PosRoots : Fin 6 → (Fin 3 → ℤ)
  | 0 => ![1, 1, 0]
  | 1 => ![1, -1, 0]
  | 2 => ![1, 0, 1]
  | 3 => ![1, 0, -1]
  | 4 => ![0, 1, 1]
  | 5 => ![0, 1, -1]

/-- Exact `6 x 6` outer-product matrix `(v_0^2, v_1^2, v_2^2, v_0 v_1, v_0 v_2, v_1 v_2)` for `A_3^+`. -/
def M6_A3Pos : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun r c =>
    let v := a3PosRoots r
    match c with
    | 0 => v 0 * v 0
    | 1 => v 1 * v 1
    | 2 => v 2 * v 2
    | 3 => v 0 * v 1
    | 4 => v 0 * v 2
    | 5 => v 1 * v 2

/-- Scaled exact integer inverse `4 * M6_A3Pos⁻¹`. -/
def M6_inv4 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![ 1,  1,  1,  1, -1, -1],
    ![ 1,  1, -1, -1,  1,  1],
    ![-1, -1,  1,  1,  1,  1],
    ![ 2, -2,  0,  0,  0,  0],
    ![ 0,  0,  2, -2,  0,  0],
    ![ 0,  0,  0,  0,  2, -2]]

private def p6Perm : Equiv.Perm (Fin 6) :=
  Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3

private def L6_A3 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1,  0, 0, 0, 0, 0],
    ![1,  1, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0],
    ![1,  0, 0, 1, 0, 0],
    ![1,  1, 0, 0, 1, 0],
    ![0, -1, 1, 0, 0, 1]]

private def U6_A3 : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![1,  1, 0,  1,  0,  0],
    ![0, -1, 1, -1,  1,  0],
    ![0,  0, 2, -1,  1,  1],
    ![0,  0, 0, -2,  0,  0],
    ![0,  0, 0,  0, -2,  0],
    ![0,  0, 0,  0,  0, -2]]

/-- **Theorem 9 (Exact `A_3^+` Outer-Product Bijection to `Sym^2(ℚ^3)` & Zero Scalar Quadrupole, `CRY-397`):**
1. `M6_A3Pos.det = -16` (via integer permutation-LU factorization, avoiding `S_6` expansion), with
   explicit rational inverse `(1 / 4 : ℚ) • M6_inv4.map Int.cast`.
2. `∑ r : Fin 6, ((a3PosRoots r 0)^2 - (a3PosRoots r 1)^2) = 0` and
   `∑ r : Fin 6, a3PosRoots r i * a3PosRoots r j = if i = j then 4 else 0`, certifying zero
   traceless quadrupole coupling of any isotropic scalar stub on `A_3`. -/
theorem A3_pos_outer_product_Sym2_bijection_and_zero_quadrupole :
    M6_A3Pos.det = -16 ∧
    (let M6Q := M6_A3Pos.map (Int.cast : ℤ → ℚ)
     let invQ : Matrix (Fin 6) (Fin 6) ℚ := (1 / 4 : ℚ) • M6_inv4.map (Int.cast : ℤ → ℚ)
     M6Q * invQ = 1 ∧ invQ * M6Q = 1) ∧
    (∑ r : Fin 6, ((a3PosRoots r 0) ^ 2 - (a3PosRoots r 1) ^ 2)) = 0 ∧
    (∀ i j : Fin 3, (∑ r : Fin 6, a3PosRoots r i * a3PosRoots r j) = if i = j then 4 else 0) := by
  have hdet : M6_A3Pos.det = -16 := by
    have hLU : M6_A3Pos.submatrix p6Perm id = L6_A3 * U6_A3 := by decide
    have hLtri : L6_A3ᵀ.BlockTriangular id := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [L6_A3] <;> decide
    have hUtri : U6_A3.BlockTriangular id := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [U6_A3]
    have hLdet : L6_A3.det = 1 := by
      rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLtri]; decide
    have hUdet : U6_A3.det = 16 := by
      rw [Matrix.det_of_isUpperTriangular hUtri]; decide
    have hPdet : (M6_A3Pos.submatrix p6Perm id).det = Equiv.Perm.sign p6Perm * M6_A3Pos.det :=
      Matrix.det_permute p6Perm M6_A3Pos
    have hsign : (Equiv.Perm.sign p6Perm : ℤ) = -1 := by decide
    rw [hLU, Matrix.det_mul, hLdet, hUdet, hsign] at hPdet
    omega
  have hmulR : M6_A3Pos * M6_inv4 = (4 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide
  have hmulL : M6_inv4 * M6_A3Pos = (4 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide
  have hmap_mul : ∀ A B : Matrix (Fin 6) (Fin 6) ℤ,
      A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) = (A * B).map (Int.cast : ℤ → ℚ) := by
    intro A B
    ext i j
    simp [Matrix.mul_apply, Matrix.map_apply]
  have hinvQ :
      let M6Q := M6_A3Pos.map (Int.cast : ℤ → ℚ)
      let invQ : Matrix (Fin 6) (Fin 6) ℚ := (1 / 4 : ℚ) • M6_inv4.map (Int.cast : ℤ → ℚ)
      M6Q * invQ = 1 ∧ invQ * M6Q = 1 := by
    dsimp only
    constructor
    · rw [Matrix.mul_smul, hmap_mul, hmulR]
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
    · rw [Matrix.smul_mul, hmap_mul, hmulL]
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> norm_num
  have hquad : (∑ r : Fin 6, ((a3PosRoots r 0) ^ 2 - (a3PosRoots r 1) ^ 2)) = 0 := by decide
  have hiso : ∀ i j : Fin 3,
      (∑ r : Fin 6, a3PosRoots r i * a3PosRoots r j) = if i = j then 4 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  exact ⟨hdet, hinvQ, hquad, hiso⟩

end Physics.E8.BooleanH8AndObstruction

