import Mathlib
import Physics.SpaceTime.Core
import Physics.Particles.Copy1GaugeAlgebra

/-!
# `Cl(10)` Fermionic CAR, Pauli Exclusion, and Bosonic/Fermionic Harmonic Oscillator

**Records:** CRY-162, CRY-172, CRY-426, CRY-432
**Shows:**
- Proves the main results (intCast_mat_mul', intCast_mat_add', intCast_mat_one', intCast_mat_zero', copy1OccCode_eq_lit, copy1OccCode_even, even_odd_cards, flipBit32_invol) on the module's objects.
**Does not show:**
- 1 Dec 2026: audit (.md): a textbook statement proven on hand-written objects (hand-written Jordan-Wigner operators on a 5-mode Fock space); kept as a top-down target, not earned on the E8 construction.
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/SpaceTime/PauliAndOscillator] is a top-down target specification (continuum GR/QFT/thermo template or put-in FCC12/DwellFlip lattice model), NOT a bottom-up derivation from.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.PauliAndOscillator

open Matrix BigOperators
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
  Physics.Stack.Weil16 Physics.E8.Hamming8ToE8
  Physics.Particles.GaugeAnomaliesAndChirality
  Physics.Particles.E10126AndE11E12GravityLine
  Physics.SpaceTime.E12ParityAndS1WaveBridge
  Physics.Stack.RecurrenceAndLadder
  Physics.SpaceTime.Core
  Physics.Particles.Copy1GaugeAlgebra

/-! ## Local Integer-Matrix Cast Helpers -/

private lemma intCast_mat_mul' {R : Type*} [CommRing R] {l m n : Type*} [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) := by
  ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private lemma intCast_mat_add' {R : Type*} [CommRing R] {m n : Type*}
    (A B : Matrix m n ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) := by
  ext i j; simp

private lemma intCast_mat_one' {R : Type*} [CommRing R] {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℤ).map (Int.cast : ℤ → R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

private lemma intCast_mat_zero' {R : Type*} [CommRing R] {m n : Type*} :
    (0 : Matrix m n ℤ).map (Int.cast : ℤ → R) = 0 := by
  ext i j; simp

/-! ## §3 `Cl(10)` Fermionic CAR, Pauli Exclusion, Mode Projections, and `EdgeAxes.copy1` Bijection (`CRY-162`) -/

/-- `5`-mode fermion number `popcount5 a ∈ {0..5}` for basis index `a : Fin 32`. -/
def popcount5 (a : Fin 32) : ℕ :=
  (List.finRange 5).countP fun k => a.val.testBit k.val

/-- Even fermion-number parity (`popcount5 a % 2 == 0`), matching the `SO(10)` `16` spinor. -/
def isEven32 (a : Fin 32) : Bool := popcount5 a % 2 == 0

/-- Even-parity `16`-state sector `Even32` (`popcount5 % 2 = 0`, isomorphic to `EdgeAxes.copy1`). -/
abbrev Even32 := { a : Fin 32 // isEven32 a = true }

/-- Odd-parity `16`-state conjugate Weyl sector `Odd32` (`popcount5 % 2 = 1`, `16bar`). -/
abbrev Odd32 := { a : Fin 32 // isEven32 a = false }

/-- `D_5` Cartan spinor occupation bit `k ∈ Fin 5` (`2 * v_k = +1`, canonical `plus_set` grading `1 + 10 + 5bar` with `0 = nu_R^c`) extracted directly from an `E_8` root `r ∈ EdgeAxes.copy1`. -/
def copy1OccBit (r : Fin 8 → ℤ) (k : Fin 5) : Bool :=
  match k with
  | 0 => r 0 == 1
  | 1 => r 2 - r 0 == 1
  | 2 => r 3 - r 2 == 1
  | 3 => r 1 - r 3 + r 4 == 1
  | 4 => r 4 - r 1 == 1

/-- Explicit `Fin 32` occupation-number code assigned to `copy1Root i` (`i : Fin 16`). -/
def copy1OccCode (i : Fin 16) : Fin 32 :=
  let r := copy1Root i
  ⟨(if copy1OccBit r 0 then 1 else 0) + (if copy1OccBit r 1 then 2 else 0) +
   (if copy1OccBit r 2 then 4 else 0) + (if copy1OccBit r 3 then 8 else 0) +
   (if copy1OccBit r 4 then 16 else 0), by
     repeat' split_ifs <;> omega⟩

private def copy1CodesLit : Fin 16 → Fin 32 :=
  ![0, 24, 20, 18, 12, 10, 17, 6, 9, 30, 5, 29, 3, 27, 23, 15]

private lemma copy1OccCode_eq_lit (i : Fin 16) : copy1OccCode i = copy1CodesLit i := by
  fin_cases i <;> decide +kernel

private lemma copy1OccCode_even (i : Fin 16) : isEven32 (copy1OccCode i) = true := by
  rw [copy1OccCode_eq_lit i]
  fin_cases i <;> decide

/-- Explicit `D_5` Cartan spinor bijection `EdgeAxes.copy1` (`Fin 16`) `≃ Even32`. -/
def copy1EvenEquiv : Fin 16 ≃ Even32 where
  toFun i := ⟨copy1OccCode i, copy1OccCode_even i⟩
  invFun e := ((List.finRange 16).find? fun i => copy1CodesLit i == e.1).getD 0
  left_inv i := by
    dsimp only
    rw [copy1OccCode_eq_lit i]
    fin_cases i <;> decide
  right_inv e := by
    apply Subtype.ext
    dsimp only
    rw [copy1OccCode_eq_lit]
    rcases e with ⟨a, ha⟩
    revert a ha
    decide +kernel

private lemma even_odd_cards : Fintype.card Even32 = 16 ∧ Fintype.card Odd32 = 16 := by
  have he : Fintype.card Even32 = (Finset.univ.filter fun a : Fin 32 => isEven32 a = true).card :=
    Fintype.card_subtype _
  have ho : Fintype.card Odd32 = (Finset.univ.filter fun a : Fin 32 => isEven32 a = false).card :=
    Fintype.card_subtype _
  rw [he, ho]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- XOR parity of bits `< k` in `a : Fin 32` for the `5`-mode Jordan-Wigner sign. -/
def jwParityBelow (k : Fin 5) (a : Fin 32) : Bool :=
  (List.finRange 5).foldl (fun acc j => if j.val < k.val then xor acc (a.val.testBit j.val) else acc) false

/-- Jordan-Wigner fermionic sign `(-1)^{∑_{j < k} n_j} ∈ {+1, -1}` on `Fin 32`. -/
def jwSgn32 (k : Fin 5) (a : Fin 32) : ℤ :=
  if jwParityBelow k a then -1 else 1

/-- Basis state index obtained by toggling occupation bit `k : Fin 5` in `b : Fin 32`. -/
def flipBit32 (k : Fin 5) (b : Fin 32) : Fin 32 :=
  ⟨b.val ^^^ (1 <<< k.val), by
    have hb : b.val < 2 ^ 5 := b.isLt
    have hk : 1 <<< k.val < 2 ^ 5 := by fin_cases k <;> decide
    exact Nat.xor_lt_two_pow hb hk⟩

/-- Integer `32 x 32` Jordan-Wigner fermionic creation matrix `c_k^†` for mode `k : Fin 5`. -/
def cDag32Z (k : Fin 5) : Matrix (Fin 32) (Fin 32) ℤ :=
  Matrix.of fun a b => if !b.val.testBit k.val && a == flipBit32 k b then jwSgn32 k b else 0

/-- Integer `32 x 32` Jordan-Wigner fermionic annihilation matrix `c_k = (c_k^†)^T` for mode `k : Fin 5`. -/
def cAnn32Z (k : Fin 5) : Matrix (Fin 32) (Fin 32) ℤ :=
  (cDag32Z k)ᵀ

/-- Complex `32 x 32` fermionic creation operator `c_k^†` over `ℂ^{32}`. -/
def cDag32 (k : Fin 5) : Matrix (Fin 32) (Fin 32) ℂ :=
  (cDag32Z k).map (Int.cast : ℤ → ℂ)

/-- Complex `32 x 32` fermionic annihilation operator `c_k` over `ℂ^{32}`. -/
def cAnn32 (k : Fin 5) : Matrix (Fin 32) (Fin 32) ℂ :=
  (cAnn32Z k).map (Int.cast : ℤ → ℂ)

/-- General single-particle mode creation operator `C^†(v) = ∑ k, v_k c_k^†`. -/
def modeDag32 (v : Fin 5 → ℂ) : Matrix (Fin 32) (Fin 32) ℂ :=
  ∑ k : Fin 5, v k • cDag32 k

/-- Fermion number projection `N_k = c_k^† c_k` for mode `k : Fin 5`. -/
def numOp32 (k : Fin 5) : Matrix (Fin 32) (Fin 32) ℂ :=
  cDag32 k * cAnn32 k

/-- Total fermion number operator `N_tot = ∑ k, N_k` on `ℂ^{32}`. -/
def numTot32 : Matrix (Fin 32) (Fin 32) ℂ :=
  ∑ k : Fin 5, numOp32 k

/-- Fermion number parity operator `(-1)^{N_tot}` splitting `ℂ^{32}` into `Even32 ⊕ Odd32`. -/
def parity32 : Matrix (Fin 32) (Fin 32) ℂ :=
  Matrix.diagonal fun a : Fin 32 => if isEven32 a then (1 : ℂ) else -1

private lemma flipBit32_invol (k : Fin 5) (b : Fin 32) : flipBit32 k (flipBit32 k b) = b := by
  revert b; fin_cases k <;> decide

private lemma flipBit32_comm (i j : Fin 5) (b : Fin 32) :
    flipBit32 i (flipBit32 j b) = flipBit32 j (flipBit32 i b) := by
  revert b; fin_cases i <;> fin_cases j <;> decide

private lemma testBit_flipBit32 (i j : Fin 5) (b : Fin 32) :
    (flipBit32 j b).val.testBit i.val = xor (decide (i = j)) (b.val.testBit i.val) := by
  revert b; fin_cases i <;> fin_cases j <;> decide

private lemma jwSgn32_sq (k : Fin 5) (b : Fin 32) : jwSgn32 k b * jwSgn32 k b = 1 := by
  unfold jwSgn32; cases jwParityBelow k b <;> decide

private lemma jwSgn32_flip_self (k : Fin 5) (b : Fin 32) :
    jwSgn32 k (flipBit32 k b) = jwSgn32 k b := by
  revert b; fin_cases k <;> decide

private lemma jwSgn32_flip_diff (i j : Fin 5) (hij : i ≠ j) (b : Fin 32) :
    jwSgn32 i (flipBit32 j b) = if j.val < i.val then -jwSgn32 i b else jwSgn32 i b := by
  revert b
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private lemma cDag32Z_apply_col (k : Fin 5) (a b : Fin 32) :
    cDag32Z k a b = if a = flipBit32 k b ∧ b.val.testBit k.val = false then jwSgn32 k b else 0 := by
  unfold cDag32Z
  by_cases h1 : a = flipBit32 k b <;> by_cases h2 : b.val.testBit k.val = true <;>
    simp [h1, h2]

private lemma cAnn32Z_apply_col (k : Fin 5) (a b : Fin 32) :
    cAnn32Z k a b = if a = flipBit32 k b ∧ b.val.testBit k.val = true then jwSgn32 k (flipBit32 k b) else 0 := by
  unfold cAnn32Z
  rw [Matrix.transpose_apply, cDag32Z_apply_col]
  have hiff : (b = flipBit32 k a ∧ a.val.testBit k.val = false) ↔
      (a = flipBit32 k b ∧ b.val.testBit k.val = true) := by
    constructor
    · rintro ⟨rfl, ha⟩
      refine ⟨(flipBit32_invol k a).symm, ?_⟩
      simp [testBit_flipBit32, ha]
    · rintro ⟨rfl, hb⟩
      refine ⟨(flipBit32_invol k b).symm, ?_⟩
      simp [testBit_flipBit32, hb]
  by_cases h1 : b = flipBit32 k a ∧ a.val.testBit k.val = false
  · have h2 := hiff.mp h1
    rw [if_pos h1, if_pos h2, h2.1]
  · have h2 : ¬ (a = flipBit32 k b ∧ b.val.testBit k.val = true) := fun h => h1 (hiff.mpr h)
    rw [if_neg h1, if_neg h2]

private lemma cDag32Z_mul_apply (i j : Fin 5) (a b : Fin 32) :
    (cDag32Z i * cDag32Z j) a b = cDag32Z i a (flipBit32 j b) * cDag32Z j (flipBit32 j b) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipBit32 j b)]
  · intro c _ hc
    rw [cDag32Z_apply_col j c b]
    simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma cAnn32Z_mul_apply_left (i : Fin 5) (B : Matrix (Fin 32) (Fin 32) ℤ) (a b : Fin 32) :
    (B * cAnn32Z i) a b = B a (flipBit32 i b) * cAnn32Z i (flipBit32 i b) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipBit32 i b)]
  · intro c _ hc
    rw [cAnn32Z_apply_col i c b]
    simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma cDag32Z_mul_left_apply (j : Fin 5) (A : Matrix (Fin 32) (Fin 32) ℤ) (a b : Fin 32) :
    (A * cDag32Z j) a b = A a (flipBit32 j b) * cDag32Z j (flipBit32 j b) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipBit32 j b)]
  · intro c _ hc
    rw [cDag32Z_apply_col j c b]
    simp [hc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma cDag32Z_anticomm (i j : Fin 5) :
    cDag32Z i * cDag32Z j + cDag32Z j * cDag32Z i = 0 := by
  ext a b
  rw [Matrix.add_apply, Matrix.zero_apply, cDag32Z_mul_apply, cDag32Z_mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [cDag32Z_apply_col i a (flipBit32 i b), cDag32Z_apply_col i (flipBit32 i b) b]
    by_cases hb : b.val.testBit i.val = false
    · have hf : (flipBit32 i b).val.testBit i.val = true := by
        simp [testBit_flipBit32, hb]
      simp [hf]
    · simp [hb]
  · rw [cDag32Z_apply_col i a (flipBit32 j b), cDag32Z_apply_col j (flipBit32 j b) b,
      cDag32Z_apply_col j a (flipBit32 i b), cDag32Z_apply_col i (flipBit32 i b) b]
    have hbi_eq : (flipBit32 j b).val.testBit i.val = b.val.testBit i.val := by
      rw [testBit_flipBit32]; simp [hij]
    have hbj_eq : (flipBit32 i b).val.testBit j.val = b.val.testBit j.val := by
      rw [testBit_flipBit32]; simp [Ne.symm hij]
    rw [hbi_eq, hbj_eq, flipBit32_comm j i b]
    by_cases ha : a = flipBit32 i (flipBit32 j b) <;>
      by_cases hi : b.val.testBit i.val = false <;>
      by_cases hj : b.val.testBit j.val = false
    · simp only [ha, hi, hj, and_self, ↓reduceIte]
      rw [jwSgn32_flip_diff i j hij b, jwSgn32_flip_diff j i (Ne.symm hij) b]
      have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
      split_ifs <;> first | omega | ring
    all_goals simp [ha, hi, hj]

private lemma cAnn32Z_anticomm (i j : Fin 5) :
    cAnn32Z i * cAnn32Z j + cAnn32Z j * cAnn32Z i = 0 := by
  have h := congrArg Matrix.transpose (cDag32Z_anticomm j i)
  simpa only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero, cAnn32Z] using h

private lemma cAnn_cDag_CAR_Z (i j : Fin 5) :
    cAnn32Z i * cDag32Z j + cDag32Z j * cAnn32Z i = if i = j then 1 else 0 := by
  ext a b
  rw [Matrix.add_apply, cDag32Z_mul_left_apply, cAnn32Z_mul_apply_left]
  by_cases hij : i = j
  · subst hij
    rw [cAnn32Z_apply_col i a (flipBit32 i b), cDag32Z_apply_col i (flipBit32 i b) b,
      cDag32Z_apply_col i a (flipBit32 i b), cAnn32Z_apply_col i (flipBit32 i b) b,
      flipBit32_invol i b, jwSgn32_flip_self i b]
    have htf : (flipBit32 i b).val.testBit i.val = !b.val.testBit i.val := by
      rw [testBit_flipBit32]; simp
    rw [htf]
    by_cases hab : a = b <;> by_cases hb : b.val.testBit i.val = true
    · subst hab; simp [hb, jwSgn32_sq]
    · subst hab; simp [hb, jwSgn32_sq]
    · simp [hab]
    · simp [hab]
  · simp only [hij, ↓reduceIte, Matrix.zero_apply]
    rw [cAnn32Z_apply_col i a (flipBit32 j b), cDag32Z_apply_col j (flipBit32 j b) b,
      cDag32Z_apply_col j a (flipBit32 i b), cAnn32Z_apply_col i (flipBit32 i b) b]
    have hbi_eq : (flipBit32 j b).val.testBit i.val = b.val.testBit i.val := by
      rw [testBit_flipBit32]; simp [hij]
    have hbj_eq : (flipBit32 i b).val.testBit j.val = b.val.testBit j.val := by
      rw [testBit_flipBit32]; simp [Ne.symm hij]
    rw [hbi_eq, hbj_eq, flipBit32_comm j i b, jwSgn32_flip_self i (flipBit32 j b),
      jwSgn32_flip_self i b]
    by_cases ha : a = flipBit32 i (flipBit32 j b) <;>
      by_cases hi : b.val.testBit i.val = true <;>
      by_cases hj : b.val.testBit j.val = false
    · simp only [ha, hi, hj, and_self, ↓reduceIte]
      rw [jwSgn32_flip_diff i j hij b, jwSgn32_flip_diff j i (Ne.symm hij) b]
      have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
      split_ifs <;> first | omega | ring
    all_goals simp [ha, hi, hj]

private lemma numOp32_eq_diag (k : Fin 5) :
    numOp32 k = Matrix.diagonal fun a : Fin 32 => if a.val.testBit k.val then (1 : ℂ) else 0 := by
  have hZ : cDag32Z k * cAnn32Z k =
      Matrix.diagonal fun a : Fin 32 => if a.val.testBit k.val then (1 : ℤ) else 0 := by
    ext a b
    rw [cAnn32Z_mul_apply_left, cDag32Z_apply_col k a (flipBit32 k b),
      cAnn32Z_apply_col k (flipBit32 k b) b, flipBit32_invol, jwSgn32_flip_self]
    have htb : (flipBit32 k b).val.testBit k.val = !b.val.testBit k.val := by
      rw [testBit_flipBit32]; simp
    by_cases hab : a = b <;> by_cases hb : b.val.testBit k.val = true
    · subst hab; simp [htb, hb, jwSgn32_sq]
    · subst hab; simp [htb, hb]
    · simp [hab, Matrix.diagonal_apply]
    · simp [hab, Matrix.diagonal_apply]
  unfold numOp32 cDag32 cAnn32
  rw [← intCast_mat_mul', hZ]
  ext a b
  by_cases hab : a = b <;> by_cases hb : b.val.testBit k.val = true <;>
    simp [hab, hb, Matrix.diagonal_apply]

private lemma parity32_anticomm_cDag (k : Fin 5) :
    parity32 * cDag32 k = -(cDag32 k * parity32) := by
  have hpop : ∀ b : Fin 32, isEven32 (flipBit32 k b) = !isEven32 b := by
    intro b; revert b; fin_cases k <;> decide
  ext a b
  simp only [parity32, cDag32, Matrix.mul_apply, Matrix.neg_apply, Matrix.diagonal_apply,
    Matrix.map_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [cDag32Z_apply_col]
  by_cases hcond : a = flipBit32 k b ∧ b.val.testBit k.val = false
  · rcases hcond with ⟨rfl, hb⟩
    simp only [hb, and_self, ↓reduceIte, hpop b]
    cases isEven32 b <;> simp
  · simp [hcond]

/-- **Headline Theorem 3 (`CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor`, `CRY-162`, `shape, not a result`):**
1. Constructs the `5`-mode (`Cl(10)`) Jordan-Wigner fermionic operators `cDag32 k`, `cAnn32 k` (`k : Fin 5`)
   on `Fin 32 → ℂ` directly from `ℤ`, proving the full canonical anticommutation relations (CAR) in `O(1)`
   without `32 x 32` matrix enumeration: `{c_i, c_j†} = δ_{ij} I`, `{c_i†, c_j†} = 0`, `{c_i, c_j} = 0`,
   and `(c_k†)^H = c_k`.
2. Deduces full **Pauli exclusion**:
   - Every arbitrary single-particle mode `v : Fin 5 → ℂ` satisfies `(modeDag32 v) * (modeDag32 v) = 0`,
     and `modeDag32 u * modeDag32 v = -(modeDag32 v * modeDag32 u)` for all `u, v : Fin 5 → ℂ`.
   - Every mode occupation operator `N_k = c_k^† c_k` is an orthogonal projection (`N_k^H = N_k`,
     `N_k * N_k = N_k`), mutually commuting (`N_i * N_j = N_j * N_i`), with spectrum strictly `{0, 1}`
     and `0 <= expVal (N_k) ψ <= cNormSq ψ` for every state `ψ : Fin 32 → ℂ`.
3. Binds the `16` even-parity (`popcount5 % 2 = 0`) Fock basis states `Even32` in explicit bijection
   `copy1EvenEquiv : Fin 16 ≃ Even32` with the `16` certified `E_8` roots of `EdgeAxes.copy1` via their
   exact `D_5` Cartan spinor occupation codes (`1 + 10 + 5 = 16` states, `{0, 2, 4}` occupied modes),
   with `parity32 = (-1)^{N_tot}` splitting `ℂ^{32}` orthogonally into `16` even (`copy1`) + `16` odd (`16bar`). -/
theorem CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor :
    ((∀ k : Fin 5, (cDag32 k)ᴴ = cAnn32 k) ∧
      (∀ i j : Fin 5, cAnn32 i * cDag32 j + cDag32 j * cAnn32 i = if i = j then 1 else 0) ∧
      (∀ i j : Fin 5, cDag32 i * cDag32 j + cDag32 j * cDag32 i = 0) ∧
      (∀ i j : Fin 5, cAnn32 i * cAnn32 j + cAnn32 j * cAnn32 i = 0)) ∧
    ((∀ u v : Fin 5 → ℂ, modeDag32 u * modeDag32 v = -(modeDag32 v * modeDag32 u)) ∧
      (∀ v : Fin 5 → ℂ, modeDag32 v * modeDag32 v = 0) ∧
      (∀ k : Fin 5, (numOp32 k)ᴴ = numOp32 k ∧ numOp32 k * numOp32 k = numOp32 k) ∧
      (∀ i j : Fin 5, numOp32 i * numOp32 j = numOp32 j * numOp32 i) ∧
      (∀ (k : Fin 5) (lam : ℂ) (ψ : Fin 32 → ℂ),
        ψ ≠ 0 → numOp32 k *ᵥ ψ = lam • ψ → lam = 0 ∨ lam = 1) ∧
      (∀ (k : Fin 5) (ψ : Fin 32 → ℂ),
        0 ≤ expVal (numOp32 k) ψ ∧ expVal (numOp32 k) ψ ≤ cNormSq ψ)) ∧
    ((Fintype.card Even32 = 16 ∧ Fintype.card Odd32 = 16) ∧
      (∀ i : Fin 16, isEven32 (copy1EvenEquiv i).1 = true ∧ popcount5 (copy1EvenEquiv i).1 % 2 = 0) ∧
      Function.Bijective (fun i : Fin 16 => copy1EvenEquiv i) ∧
      (∀ a : Fin 32, numTot32 *ᵥ Pi.single a 1 = ((popcount5 a : ℕ) : ℂ) • Pi.single a 1) ∧
      (∀ a : Fin 32, parity32 *ᵥ Pi.single a 1 = ((-1 : ℂ) ^ popcount5 a) • Pi.single a 1) ∧
      (parity32ᴴ = parity32 ∧ parity32 * parity32 = 1) ∧
      (∀ k : Fin 5, parity32 * numOp32 k = numOp32 k * parity32 ∧
        parity32 * cDag32 k = -(cDag32 k * parity32) ∧
        parity32 * cAnn32 k = -(cAnn32 k * parity32)) ∧
      (let P_even := (1 / 2 : ℂ) • (1 + parity32)
       let P_odd := (1 / 2 : ℂ) • (1 - parity32)
       P_even * P_even = P_even ∧ P_odd * P_odd = P_odd ∧
       P_even * P_odd = 0 ∧ P_even + P_odd = 1 ∧
       Matrix.trace P_even = 16 ∧ Matrix.trace P_odd = 16)) := by
  have hAdj : ∀ k : Fin 5, (cDag32 k)ᴴ = cAnn32 k := by
    intro k; ext a b; simp [cDag32, cAnn32, cAnn32Z]
  have hCAR1 : ∀ i j : Fin 5, cAnn32 i * cDag32 j + cDag32 j * cAnn32 i = if i = j then 1 else 0 := by
    intro i j
    unfold cAnn32 cDag32
    rw [← intCast_mat_mul', ← intCast_mat_mul', ← intCast_mat_add', cAnn_cDag_CAR_Z]
    split_ifs with hij
    · rw [intCast_mat_one']
    · rw [intCast_mat_zero']
  have hCAR2 : ∀ i j : Fin 5, cDag32 i * cDag32 j + cDag32 j * cDag32 i = 0 := by
    intro i j
    unfold cDag32
    rw [← intCast_mat_mul', ← intCast_mat_mul', ← intCast_mat_add', cDag32Z_anticomm, intCast_mat_zero']
  have hCAR3 : ∀ i j : Fin 5, cAnn32 i * cAnn32 j + cAnn32 j * cAnn32 i = 0 := by
    intro i j
    unfold cAnn32
    rw [← intCast_mat_mul', ← intCast_mat_mul', ← intCast_mat_add', cAnn32Z_anticomm, intCast_mat_zero']
  have hAntiMode : ∀ u v : Fin 5 → ℂ, modeDag32 u * modeDag32 v + modeDag32 v * modeDag32 u = 0 := by
    intro u v
    unfold modeDag32
    have hexp : ∀ a b : Fin 5 → ℂ,
        (∑ i : Fin 5, a i • cDag32 i) * (∑ j : Fin 5, b j • cDag32 j) =
          ∑ i : Fin 5, ∑ j : Fin 5, (a i * b j) • (cDag32 i * cDag32 j) := by
      intro a b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hexp u v, hexp v u]
    calc (∑ i : Fin 5, ∑ j : Fin 5, (u i * v j) • (cDag32 i * cDag32 j)) +
          ∑ j : Fin 5, ∑ i : Fin 5, (v j * u i) • (cDag32 j * cDag32 i)
        = (∑ i : Fin 5, ∑ j : Fin 5, (u i * v j) • (cDag32 i * cDag32 j)) +
            ∑ i : Fin 5, ∑ j : Fin 5, (u i * v j) • (cDag32 j * cDag32 i) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm (v j) (u i)]
      _ = ∑ i : Fin 5, ∑ j : Fin 5, (u i * v j) • (cDag32 i * cDag32 j + cDag32 j * cDag32 i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => (smul_add _ _ _).symm
      _ = 0 := by simp [hCAR2]
  have hModeAnti : ∀ u v : Fin 5 → ℂ, modeDag32 u * modeDag32 v = -(modeDag32 v * modeDag32 u) :=
    fun u v => eq_neg_of_add_eq_zero_left (hAntiMode u v)
  have hPauli : ∀ v : Fin 5 → ℂ, modeDag32 v * modeDag32 v = 0 := by
    intro v
    have h := hAntiMode v v
    have h2 : (2 : ℂ) • (modeDag32 v * modeDag32 v) = 0 := by
      rw [two_smul]; exact h
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hNumDiag := numOp32_eq_diag
  have hParDag := parity32_anticomm_cDag
  have hParHerm : parity32ᴴ = parity32 := by
    ext a b
    by_cases hab : a = b <;> [subst hab; skip]
    · simp only [Matrix.conjTranspose_apply, parity32, Matrix.diagonal_apply, ↓reduceIte]
      cases isEven32 a <;> simp
    · simp [parity32, Matrix.diagonal_apply, hab, Ne.symm hab]
  have hParSq : parity32 * parity32 = 1 := by
    ext a b
    by_cases hab : a = b <;> [subst hab; skip]
    · simp only [parity32, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply_eq]
      cases isEven32 a <;> simp
    · simp [parity32, Matrix.mul_apply, Matrix.diagonal_apply, hab, Matrix.one_apply_ne hab]
  refine ⟨⟨hAdj, hCAR1, hCAR2, hCAR3⟩, ⟨hModeAnti, hPauli, ?_, ?_, ?_, ?_⟩,
      ⟨even_odd_cards, ?_, copy1EvenEquiv.bijective, ?_, ?_, ⟨hParHerm, hParSq⟩, ?_, ?_⟩⟩
  · intro k
    rw [hNumDiag k]
    constructor
    · ext a b
      by_cases hab : a = b <;> [subst hab; skip]
      · simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, ↓reduceIte]
        cases a.val.testBit k.val <;> simp
      · simp [Matrix.diagonal_apply, hab, Ne.symm hab]
    · ext a b
      by_cases hab : a = b <;> [subst hab; skip]
      · simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        cases a.val.testBit k.val <;> simp
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, hab]
  · intro i j
    rw [hNumDiag i, hNumDiag j]
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b <;> [subst hab; skip]
    · simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases a.val.testBit i.val <;> cases a.val.testBit j.val <;> simp
    · simp [hab]
  · intro k lam ψ hne heig
    have hex : ∃ a : Fin 32, ψ a ≠ 0 := by
      by_contra h; apply hne; ext a; by_contra ha; exact h ⟨a, ha⟩
    obtain ⟨a, ha⟩ := hex
    have hcomp := congrFun heig a
    rw [hNumDiag k, Matrix.mulVec_diagonal] at hcomp
    simp only [Pi.smul_apply, smul_eq_mul] at hcomp
    by_cases hbit : a.val.testBit k.val = true
    · simp only [hbit, ↓reduceIte, one_mul] at hcomp
      right; exact (mul_eq_right₀ ha).mp hcomp.symm
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, zero_mul] at hcomp
      left; exact (mul_eq_zero.mp hcomp.symm).resolve_right ha
  · intro k ψ
    have hexp : expVal (numOp32 k) ψ = ∑ a : Fin 32, if a.val.testBit k.val then ‖ψ a‖ ^ 2 else 0 := by
      unfold expVal cInner
      rw [hNumDiag k, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_diagonal]
      by_cases hb : a.val.testBit k.val = true
      · simp [hb, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      · simp [hb]
    rw [hexp]
    refine ⟨Finset.sum_nonneg fun a _ => by split_ifs <;> positivity, ?_⟩
    unfold cNormSq
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  · intro i
    refine ⟨(copy1EvenEquiv i).2, ?_⟩
    have he := (copy1EvenEquiv i).2
    simpa [isEven32] using he
  · intro a
    have hcnt : ∀ b : Fin 32, popcount5 b = ∑ k : Fin 5, if b.val.testBit k.val then 1 else 0 := by
      decide
    unfold numTot32
    rw [Matrix.sum_mulVec]
    ext b
    simp only [Finset.sum_apply, hNumDiag, Matrix.mulVec_diagonal]
    by_cases hba : b = a
    · subst hba
      simp only [Pi.single_eq_same, mul_one, Pi.smul_apply, smul_eq_mul,
        hcnt b, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    · simp [Pi.single_eq_of_ne hba]
  · intro a
    have hall : ∀ b : Fin 32, (if isEven32 b then (1 : ℤ) else -1) = (-1 : ℤ) ^ popcount5 b := by
      decide
    ext b
    rw [parity32, Matrix.mulVec_diagonal]
    by_cases hba : b = a
    · subst hba
      have hpow : (if isEven32 b then (1 : ℂ) else -1) = (-1 : ℂ) ^ popcount5 b := by
        have h1 : (if isEven32 b then (1 : ℂ) else -1) =
            ((if isEven32 b then (1 : ℤ) else -1 : ℤ) : ℂ) := by
          cases isEven32 b <;> simp
        rw [h1, hall b]
        push_cast; rfl
      simp [Pi.single_eq_same, hpow]
    · simp [Pi.single_eq_of_ne hba]
  · intro k
    have hPN : parity32 * numOp32 k = numOp32 k * parity32 := by
      rw [hNumDiag k]
      ext a b
      by_cases hab : a = b <;> [subst hab; skip]
      · simp [parity32, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
      · simp [parity32, Matrix.mul_apply, Matrix.diagonal_apply, hab]
    have hPA : parity32 * cAnn32 k = -(cAnn32 k * parity32) := by
      have h := congrArg Matrix.conjTranspose (hParDag k)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
        hParHerm, hAdj k] at h
      calc parity32 * cAnn32 k
          = -(-(parity32 * cAnn32 k)) := (neg_neg _).symm
        _ = -(cAnn32 k * parity32) := by rw [← h]
    exact ⟨hPN, hParDag k, hPA⟩
  · intro P_even P_odd
    have hPe2 : P_even * P_even = P_even := by
      dsimp only [P_even]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_one, Matrix.one_mul, hParSq]
      module
    have hPo2 : P_odd * P_odd = P_odd := by
      dsimp only [P_odd]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.one_mul, hParSq]
      module
    have hPeo : P_even * P_odd = 0 := by
      dsimp only [P_even, P_odd]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.one_mul, hParSq]
      module
    have hsum : P_even + P_odd = 1 := by
      dsimp only [P_even, P_odd]
      rw [← smul_add]
      ext a b; by_cases hab : a = b
      · subst hab; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.one_apply_eq, smul_eq_mul]; ring
      · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.one_apply_ne hab, smul_eq_mul]; ring
    have htr_par : Matrix.trace parity32 = 0 := by
      have htrZ : (∑ a : Fin 32, if isEven32 a then (1 : ℤ) else -1) = 0 := by decide
      have htrC : Matrix.trace parity32 =
          ((∑ a : Fin 32, if isEven32 a then (1 : ℤ) else -1 : ℤ) : ℂ) := by
        simp only [parity32, Matrix.trace, Matrix.diag, Matrix.diagonal_apply, Int.cast_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        cases isEven32 a <;> simp
      rw [htrC, htrZ, Int.cast_zero]
    have htr1 : Matrix.trace (1 : Matrix (Fin 32) (Fin 32) ℂ) = 32 := by
      rw [Matrix.trace_one, Fintype.card_fin]; norm_num
    have htrPe : Matrix.trace P_even = 16 := by
      dsimp only [P_even]
      rw [Matrix.trace_smul, Matrix.trace_add, htr1, htr_par, add_zero, smul_eq_mul]
      norm_num
    have htrPo : Matrix.trace P_odd = 16 := by
      dsimp only [P_odd]
      rw [Matrix.trace_smul, Matrix.trace_sub, htr1, htr_par, sub_zero, smul_eq_mul]
      norm_num
    exact ⟨hPe2, hPo2, hPeo, hsum, htrPe, htrPo⟩


/-! ## §4 Bosonic Harmonic Oscillator on `ℕ → ℂ` and `Cl(10)` Fermionic Oscillator (`CRY-172` / `QUA-134`) -/

/-- Canonical Fock basis ket `|n⟩ = Pi.single n 1` on `ℕ → ℂ`. -/
def fockKet (n : ℕ) : ℕ → ℂ :=
  Pi.single n (1 : ℂ)

/-- Bosonic annihilation operator `(a ψ)(n) = √(n + 1) ψ(n + 1)` on `ℕ → ℂ`. -/
noncomputable def aOp (ψ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ (n + 1)

/-- Bosonic creation operator `(a† ψ)(0) = 0`, `(a† ψ)(n + 1) = √(n + 1) ψ(n)` on `ℕ → ℂ`. -/
noncomputable def aDagOp (ψ : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * ψ n

/-- Bosonic number operator `(N ψ)(n) = n ψ(n)` on `ℕ → ℂ`. -/
def numOpHO (ψ : ℕ → ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) * ψ n

/-- Dimensionless harmonic position quadrature `X = (1 / √2) (a + a†)` on `ℕ → ℂ`. -/
noncomputable def xOpHO (ψ : ℕ → ℂ) : ℕ → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (aOp ψ + aDagOp ψ)

/-- Dimensionless harmonic momentum quadrature `P = (i / √2) (a† - a)` on `ℕ → ℂ`. -/
noncomputable def pOpHO (ψ : ℕ → ℂ) : ℕ → ℂ :=
  ((Complex.I / (Real.sqrt 2 : ℂ)) : ℂ) • (aDagOp ψ - aOp ψ)

/-- Harmonic oscillator Hamiltonian `(H_HO ω ψ)(n) = ω (n + 1/2) ψ(n)` on `ℕ → ℂ`. -/
noncomputable def H_HO (ω : ℝ) (ψ : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((ω * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * ψ n

/-- Truncated Fock inner product over the first `M` modes `∑ k < M, star (u k) * v k`. -/
def fockInnerN (M : ℕ) (u v : ℕ → ℂ) : ℂ :=
  ∑ k : Fin M, star (u k.val) * v k.val

/-- Clean-crystal `Cl(10)` `32D` `5`-mode fermionic harmonic oscillator
`H_ferm32 ω = ∑ k : Fin 5, ω • (numOp32 k - (1 / 2) • 1)`. -/
noncomputable def H_ferm32 (ω : ℝ) : Matrix (Fin 32) (Fin 32) ℂ :=
  ∑ k : Fin 5, (ω : ℂ) • (numOp32 k - (1 / 2 : ℂ) • 1)

private lemma aOp_linear (a b : ℂ) (u v : ℕ → ℂ) :
    aOp (a • u + b • v) = a • aOp u + b • aOp v := by
  funext n; unfold aOp; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma aDagOp_linear (a b : ℂ) (u v : ℕ → ℂ) :
    aDagOp (a • u + b • v) = a • aDagOp u + b • aDagOp v := by
  funext n; cases n <;> simp [aDagOp, smul_eq_mul] <;> ring

private lemma aOp_aDagOp_laws (ω : ℝ) (ψ : ℕ → ℂ) :
    aDagOp (aOp ψ) = numOpHO ψ ∧
    aOp (aDagOp ψ) = numOpHO ψ + ψ ∧
    aOp (aDagOp ψ) - aDagOp (aOp ψ) = ψ ∧
    xOpHO (pOpHO ψ) - pOpHO (xOpHO ψ) = Complex.I • ψ ∧
    H_HO ω ψ = (ω : ℂ) • (aDagOp (aOp ψ) + (1 / 2 : ℂ) • ψ) ∧
    ((ω / 2 : ℝ) : ℂ) • (xOpHO (xOpHO ψ) + pOpHO (pOpHO ψ)) = H_HO ω ψ := by
  have hNa : aDagOp (aOp ψ) = numOpHO ψ := by
    funext n
    cases n with
    | zero => simp [aDagOp, numOpHO]
    | succ n =>
        dsimp only [aDagOp, aOp, numOpHO]
        rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        push_cast; rfl
  have haN : aOp (aDagOp ψ) = numOpHO ψ + ψ := by
    funext n
    unfold aOp aDagOp numOpHO
    rw [Pi.add_apply, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  have hccr : aOp (aDagOp ψ) - aDagOp (aOp ψ) = ψ := by
    rw [haN, hNa, add_sub_cancel_left]
  have hs2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / 2 := by
    rw [one_div, Complex.ofReal_inv, div_eq_mul_inv, mul_comm Complex.I, ← mul_assoc,
      ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hs2sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hp2sq : (Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [div_mul_div_comm, Complex.I_mul_I, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hxp : xOpHO (pOpHO ψ) - pOpHO (xOpHO ψ) = Complex.I • ψ := by
    have ha_l : ∀ (c : ℂ) (u v : ℕ → ℂ), aOp (c • (u - v)) = c • aOp u + (-c) • aOp v := by
      intro c u v
      have h := aOp_linear c (-c) u v
      rw [show c • u + (-c) • v = c • (u - v) by funext n; simp [smul_eq_mul]; ring] at h
      exact h
    have had_l : ∀ (c : ℂ) (u v : ℕ → ℂ), aDagOp (c • (u - v)) = c • aDagOp u + (-c) • aDagOp v := by
      intro c u v
      have h := aDagOp_linear c (-c) u v
      rw [show c • u + (-c) • v = c • (u - v) by funext n; simp [smul_eq_mul]; ring] at h
      exact h
    have ha_p : ∀ (c : ℂ) (u v : ℕ → ℂ), aOp (c • (u + v)) = c • aOp u + c • aOp v := by
      intro c u v; rw [smul_add]; exact aOp_linear c c u v
    have had_p : ∀ (c : ℂ) (u v : ℕ → ℂ), aDagOp (c • (u + v)) = c • aDagOp u + c • aDagOp v := by
      intro c u v; rw [smul_add]; exact aDagOp_linear c c u v
    funext n
    unfold xOpHO pOpHO
    rw [ha_l, had_l, ha_p, had_p]
    have hc := congrFun hccr n
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
    linear_combination (Complex.I : ℂ) * hc +
      (2 * (aOp (aDagOp ψ) n - aDagOp (aOp ψ) n)) * (hs2 - Complex.I / 2)
  have hH_fac : H_HO ω ψ = (ω : ℂ) • (aDagOp (aOp ψ) + (1 / 2 : ℂ) • ψ) := by
    rw [hNa]
    funext n
    simp only [H_HO, numOpHO, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast; ring
  have hH_xp : ((ω / 2 : ℝ) : ℂ) • (xOpHO (xOpHO ψ) + pOpHO (pOpHO ψ)) = H_HO ω ψ := by
    have ha_l : ∀ (c : ℂ) (u v : ℕ → ℂ), aOp (c • (u - v)) = c • aOp u + (-c) • aOp v := by
      intro c u v
      have h := aOp_linear c (-c) u v
      rw [show c • u + (-c) • v = c • (u - v) by funext n; simp [smul_eq_mul]; ring] at h
      exact h
    have had_l : ∀ (c : ℂ) (u v : ℕ → ℂ), aDagOp (c • (u - v)) = c • aDagOp u + (-c) • aDagOp v := by
      intro c u v
      have h := aDagOp_linear c (-c) u v
      rw [show c • u + (-c) • v = c • (u - v) by funext n; simp [smul_eq_mul]; ring] at h
      exact h
    have ha_p : ∀ (c : ℂ) (u v : ℕ → ℂ), aOp (c • (u + v)) = c • aOp u + c • aOp v := by
      intro c u v; rw [smul_add]; exact aOp_linear c c u v
    have had_p : ∀ (c : ℂ) (u v : ℕ → ℂ), aDagOp (c • (u + v)) = c • aDagOp u + c • aDagOp v := by
      intro c u v; rw [smul_add]; exact aDagOp_linear c c u v
    rw [hH_fac]
    funext n
    unfold xOpHO pOpHO
    rw [ha_p, had_p, ha_l, had_l]
    have hsum_aa : aOp (aDagOp ψ) n + aDagOp (aOp ψ) n = 2 * aDagOp (aOp ψ) n + ψ n := by
      have hc := congrFun hccr n
      simp only [Pi.sub_apply] at hc
      linear_combination hc
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hsum_aa ⊢
    rw [show ((ω / 2 : ℝ) : ℂ) = (ω : ℂ) / 2 by push_cast; ring]
    linear_combination ((ω : ℂ) / 2) * hsum_aa +
      ((ω : ℂ) / 2 * (aOp (aOp ψ) n + aOp (aDagOp ψ) n + aDagOp (aOp ψ) n + aDagOp (aDagOp ψ) n)) *
        (hs2sq - 1 / 2) +
      ((ω : ℂ) / 2 * (aDagOp (aDagOp ψ) n - aDagOp (aOp ψ) n - aOp (aDagOp ψ) n + aOp (aOp ψ) n)) *
        (hp2sq + 1 / 2)
  exact ⟨hNa, haN, hccr, hxp, hH_fac, hH_xp⟩

private lemma fockKet_ladder_and_ground (ω : ℝ) :
    (aOp (fockKet 0) = 0) ∧
    (∀ n : ℕ, aOp (fockKet (n + 1)) = ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • fockKet n) ∧
    (∀ n : ℕ, aDagOp (fockKet n) = ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • fockKet (n + 1)) ∧
    (∀ n : ℕ, numOpHO (fockKet n) = (n : ℂ) • fockKet n) ∧
    (∀ n : ℕ, H_HO ω (fockKet n) = ((ω * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • fockKet n) ∧
    (∀ M : ℕ, 3 ≤ M →
      fockInnerN M (fockKet 0) (fockKet 0) = 1 ∧
      fockInnerN M (fockKet 0) (xOpHO (fockKet 0)) = 0 ∧
      fockInnerN M (fockKet 0) (pOpHO (fockKet 0)) = 0 ∧
      fockInnerN M (fockKet 0) (xOpHO (xOpHO (fockKet 0))) = (1 / 2 : ℂ) ∧
      fockInnerN M (fockKet 0) (pOpHO (pOpHO (fockKet 0))) = (1 / 2 : ℂ)) := by
  have ha0 : aOp (fockKet 0) = 0 := by
    funext m; simp [aOp, fockKet, Pi.single_eq_of_ne (Nat.succ_ne_zero m)]
  have haS : ∀ n : ℕ, aOp (fockKet (n + 1)) = ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • fockKet n := by
    intro n; funext m
    by_cases hmn : m = n
    · subst hmn; simp [aOp, fockKet, Pi.single_eq_same]
    · have hne : m + 1 ≠ n + 1 := by omega
      simp [aOp, fockKet, Pi.single_eq_of_ne hmn, Pi.single_eq_of_ne hne]
  have had : ∀ n : ℕ, aDagOp (fockKet n) = ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • fockKet (n + 1) := by
    intro n; funext m
    cases m with
    | zero => simp [aDagOp, fockKet, Pi.single_eq_of_ne (Nat.zero_ne_add_one n)]
    | succ m =>
        by_cases hmn : m = n
        · subst hmn; simp [aDagOp, fockKet, Pi.single_eq_same]
        · have hne : m + 1 ≠ n + 1 := by omega
          simp [aDagOp, fockKet, Pi.single_eq_of_ne hmn, Pi.single_eq_of_ne hne]
  have hnum : ∀ n : ℕ, numOpHO (fockKet n) = (n : ℂ) • fockKet n := by
    intro n; funext m
    by_cases hmn : m = n
    · subst hmn; simp [numOpHO, fockKet, Pi.single_eq_same]
    · simp [numOpHO, fockKet, Pi.single_eq_of_ne hmn]
  have hH : ∀ n : ℕ, H_HO ω (fockKet n) = ((ω * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • fockKet n := by
    intro n; funext m
    by_cases hmn : m = n
    · subst hmn; simp [H_HO, fockKet, Pi.single_eq_same]
    · simp [H_HO, fockKet, Pi.single_eq_of_ne hmn]
  have hgr : ∀ M : ℕ, 3 ≤ M →
      fockInnerN M (fockKet 0) (fockKet 0) = 1 ∧
      fockInnerN M (fockKet 0) (xOpHO (fockKet 0)) = 0 ∧
      fockInnerN M (fockKet 0) (pOpHO (fockKet 0)) = 0 ∧
      fockInnerN M (fockKet 0) (xOpHO (xOpHO (fockKet 0))) = (1 / 2 : ℂ) ∧
      fockInnerN M (fockKet 0) (pOpHO (pOpHO (fockKet 0))) = (1 / 2 : ℂ) := by
    intro M hM
    have h0eval : ∀ v : ℕ → ℂ, fockInnerN M (fockKet 0) v = v 0 := by
      intro v
      unfold fockInnerN
      let k0 : Fin M := ⟨0, by omega⟩
      rw [Finset.sum_eq_single k0]
      · simp [k0, fockKet, Pi.single_eq_same]
      · intro k _ hk
        have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [fockKet, Pi.single_eq_of_ne hne]
      · intro hm; exact absurd (Finset.mem_univ k0) hm
    have hx0 : xOpHO (fockKet 0) = ((1 / Real.sqrt 2 : ℝ) : ℂ) • fockKet 1 := by
      unfold xOpHO; rw [ha0, zero_add, had 0]; simp
    have hp0 : pOpHO (fockKet 0) = (Complex.I / (Real.sqrt 2 : ℂ)) • fockKet 1 := by
      unfold pOpHO; rw [ha0, sub_zero, had 0]; simp
    have hs2sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hx20 : (xOpHO (xOpHO (fockKet 0))) 0 = (1 / 2 : ℂ) := by
      rw [hx0]; unfold xOpHO
      have ha_s : aOp (((1 / Real.sqrt 2 : ℝ) : ℂ) • fockKet 1) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • aOp (fockKet 1) := by
        simpa using aOp_linear ((1 / Real.sqrt 2 : ℝ) : ℂ) 0 (fockKet 1) 0
      have had_s : aDagOp (((1 / Real.sqrt 2 : ℝ) : ℂ) • fockKet 1) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • aDagOp (fockKet 1) := by
        simpa using aDagOp_linear ((1 / Real.sqrt 2 : ℝ) : ℂ) 0 (fockKet 1) 0
      rw [ha_s, had_s, haS 0, had 1]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, fockKet, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 2), mul_zero, add_zero, Nat.cast_add,
        Nat.cast_zero, Nat.cast_one, zero_add, Real.sqrt_one, Complex.ofReal_one, mul_one]
      exact hs2sq
    have hp20 : (pOpHO (pOpHO (fockKet 0))) 0 = (1 / 2 : ℂ) := by
      rw [hp0]; unfold pOpHO
      have ha_s : aOp ((Complex.I / (Real.sqrt 2 : ℂ)) • fockKet 1) =
          (Complex.I / (Real.sqrt 2 : ℂ)) • aOp (fockKet 1) := by
        simpa using aOp_linear (Complex.I / (Real.sqrt 2 : ℂ)) 0 (fockKet 1) 0
      have had_s : aDagOp ((Complex.I / (Real.sqrt 2 : ℂ)) • fockKet 1) =
          (Complex.I / (Real.sqrt 2 : ℂ)) • aDagOp (fockKet 1) := by
        simpa using aDagOp_linear (Complex.I / (Real.sqrt 2 : ℂ)) 0 (fockKet 1) 0
      rw [ha_s, had_s, haS 0, had 1]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, fockKet, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : ℕ) ≠ 2), mul_zero, zero_sub, Nat.cast_add,
        Nat.cast_zero, Nat.cast_one, zero_add, Real.sqrt_one, Complex.ofReal_one, mul_one]
      calc (Complex.I / (Real.sqrt 2 : ℂ)) * -(Complex.I / (Real.sqrt 2 : ℂ))
          = -(Complex.I * Complex.I) / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by ring
        _ = 1 / 2 := by
            rw [Complex.I_mul_I, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
            norm_num
    rw [h0eval, h0eval, h0eval, h0eval, h0eval]
    refine ⟨by simp [fockKet, Pi.single_eq_same], ?_, ?_, hx20, hp20⟩
    · rw [hx0]; simp [fockKet, Pi.single_eq_of_ne]
    · rw [hp0]; simp [fockKet, Pi.single_eq_of_ne]
  exact ⟨ha0, haS, had, hnum, hH, hgr⟩

private lemma ferm32_oscillator_laws (ω : ℝ) :
    H_ferm32 ω = (ω : ℂ) • (numTot32 - (5 / 2 : ℂ) • 1) ∧
    (H_ferm32 ω)ᴴ = H_ferm32 ω ∧
    (∀ k : Fin 5, H_ferm32 ω * cDag32 k - cDag32 k * H_ferm32 ω = (ω : ℂ) • cDag32 k) ∧
    (∀ k : Fin 5, H_ferm32 ω * cAnn32 k - cAnn32 k * H_ferm32 ω = (-(ω : ℂ)) • cAnn32 k) ∧
    (∀ i : Fin 16,
      H_ferm32 ω *ᵥ Pi.single (copy1EvenEquiv i).1 1 =
        ((ω * ((popcount5 (copy1EvenEquiv i).1 : ℝ) - 5 / 2) : ℝ) : ℂ) •
          Pi.single (copy1EvenEquiv i).1 1) ∧
    (∀ i : Fin 16,
      popcount5 (copy1EvenEquiv i).1 = 0 ∨
      popcount5 (copy1EvenEquiv i).1 = 2 ∨
      popcount5 (copy1EvenEquiv i).1 = 4) ∧
    (Finset.univ.filter fun i : Fin 16 => popcount5 (copy1EvenEquiv i).1 = 0).card = 1 ∧
    (Finset.univ.filter fun i : Fin 16 => popcount5 (copy1EvenEquiv i).1 = 2).card = 10 ∧
    (Finset.univ.filter fun i : Fin 16 => popcount5 (copy1EvenEquiv i).1 = 4).card = 5 := by
  have hP := CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor
  obtain ⟨hAdj, hCAR1, hCAR2, _⟩ := hP.1
  have hNumH := fun k => (hP.2.1.2.2.1 k).1
  have hHeq : H_ferm32 ω = (ω : ℂ) • (numTot32 - (5 / 2 : ℂ) • 1) := by
    unfold H_ferm32 numTot32
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2; norm_num
  have hHh : (H_ferm32 ω)ᴴ = H_ferm32 ω := by
    unfold H_ferm32
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hNumH k]
    have hs1 : star (ω : ℂ) = (ω : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs2 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hs1, hs2]
  have hcomm_num_dag : ∀ j k : Fin 5,
      numOp32 j * cDag32 k - cDag32 k * numOp32 j = if j = k then cDag32 k else 0 := by
    intro j k
    unfold numOp32
    have h1 : cAnn32 j * cDag32 k = (if j = k then 1 else 0) - cDag32 k * cAnn32 j :=
      eq_sub_of_add_eq (hCAR1 j k)
    have h2 : cDag32 j * cDag32 k = -(cDag32 k * cDag32 j) :=
      eq_neg_of_add_eq_zero_left (hCAR2 j k)
    rw [Matrix.mul_assoc, h1, Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.neg_mul, sub_neg_eq_add,
      Matrix.mul_assoc]
    split_ifs with hjk
    · subst hjk; rw [Matrix.mul_one, add_sub_cancel_right]
    · rw [Matrix.mul_zero, zero_add, sub_self]
  have hcomm_dag : ∀ k : Fin 5, H_ferm32 ω * cDag32 k - cDag32 k * H_ferm32 ω = (ω : ℂ) • cDag32 k := by
    intro k
    rw [hHeq, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have hsub : (numTot32 * cDag32 k - (5 / 2 : ℂ) • cDag32 k) -
        (cDag32 k * numTot32 - (5 / 2 : ℂ) • cDag32 k) = numTot32 * cDag32 k - cDag32 k * numTot32 := by
      abel
    rw [hsub]
    unfold numTot32
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [hcomm_num_dag]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hcomm_ann : ∀ k : Fin 5, H_ferm32 ω * cAnn32 k - cAnn32 k * H_ferm32 ω = (-(ω : ℂ)) • cAnn32 k := by
    intro k
    have hd := congrArg Matrix.conjTranspose (hcomm_dag k)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, hHh, hAdj k] at hd
    have hs : star (ω : ℂ) = (ω : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    rw [hs] at hd
    calc H_ferm32 ω * cAnn32 k - cAnn32 k * H_ferm32 ω
        = -(cAnn32 k * H_ferm32 ω - H_ferm32 ω * cAnn32 k) := by abel
      _ = -((ω : ℂ) • cAnn32 k) := by rw [hd]
      _ = (-(ω : ℂ)) • cAnn32 k := by rw [neg_smul]
  have heig : ∀ i : Fin 16,
      H_ferm32 ω *ᵥ Pi.single (copy1EvenEquiv i).1 1 =
        ((ω * ((popcount5 (copy1EvenEquiv i).1 : ℝ) - 5 / 2) : ℝ) : ℂ) •
          Pi.single (copy1EvenEquiv i).1 1 := by
    intro i
    rw [hHeq, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hP.2.2.2.2.2.1 (copy1EvenEquiv i).1, ← sub_smul, smul_smul]
    congr 1; push_cast; ring
  have heven_vals : ∀ e : Even32, popcount5 e.1 = 0 ∨ popcount5 e.1 = 2 ∨ popcount5 e.1 = 4 := by
    rintro ⟨a, ha⟩
    have hcheck : ∀ x : Fin 32, isEven32 x = true →
        popcount5 x = 0 ∨ popcount5 x = 2 ∨ popcount5 x = 4 := by decide
    exact hcheck a ha
  have hcard_eq : ∀ p : ℕ,
      (Finset.univ.filter fun i : Fin 16 => popcount5 (copy1EvenEquiv i).1 = p).card =
      (Finset.univ.filter fun e : Even32 => popcount5 e.1 = p).card := by
    intro p
    refine Finset.card_bij (fun i _ => copy1EvenEquiv i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i1 _ i2 _ h; exact copy1EvenEquiv.injective h
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨copy1EvenEquiv.symm e, by simp [he], by simp⟩
  have hc0 : (Finset.univ.filter fun e : Even32 => popcount5 e.1 = 0).card = 1 := by
    have h : (Finset.univ.filter fun e : Even32 => popcount5 e.1 = 0).card =
        (Finset.univ.filter fun a : Fin 32 => isEven32 a = true ∧ popcount5 a = 0).card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨e.2, he⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ⟨⟨a, ha.1⟩, ha.2, rfl⟩)
    rw [h]; decide
  have hc2 : (Finset.univ.filter fun e : Even32 => popcount5 e.1 = 2).card = 10 := by
    have h : (Finset.univ.filter fun e : Even32 => popcount5 e.1 = 2).card =
        (Finset.univ.filter fun a : Fin 32 => isEven32 a = true ∧ popcount5 a = 2).card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨e.2, he⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ⟨⟨a, ha.1⟩, ha.2, rfl⟩)
    rw [h]; decide
  have hc4 : (Finset.univ.filter fun e : Even32 => popcount5 e.1 = 4).card = 5 := by
    have h : (Finset.univ.filter fun e : Even32 => popcount5 e.1 = 4).card =
        (Finset.univ.filter fun a : Fin 32 => isEven32 a = true ∧ popcount5 a = 4).card := by
      refine Finset.card_bij (fun e _ => e.1) (fun e he => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨e.2, he⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact ⟨⟨a, ha.1⟩, ha.2, rfl⟩)
    rw [h]; decide
  exact ⟨hHeq, hHh, hcomm_dag, hcomm_ann, heig, fun i => heven_vals (copy1EvenEquiv i),
    (hcard_eq 0).trans hc0, (hcard_eq 2).trans hc2, (hcard_eq 4).trans hc4⟩

/-- **Headline Theorem 4 (`CleanCrystal_HarmonicOscillator_BosonicFockLadder_And_Cl10FermionicOscillator`, `CRY-172` / `QUA-134`, `shape, not a result`):**
1. **Unbounded Bosonic Harmonic Oscillator on `ℕ → ℂ`:**
   - Exact canonical commutation relations `[aOp, aDagOp] = id` and `[xOpHO, pOpHO] = i • id`.
   - Exact operator factorizations `H_HO ω ψ = ω • (aDagOp (aOp ψ) + (1/2) • ψ)` and
     `(ω / 2) • (xOpHO^2 + pOpHO^2) = H_HO ω`.
   - Exact Fock ladder action on `fockKet n`: `aOp (fockKet 0) = 0`, `aOp (fockKet (n + 1)) = √(n+1) fockKet n`,
     `aDagOp (fockKet n) = √(n+1) fockKet (n + 1)`, and `H_HO ω (fockKet n) = ω(n + 1/2) • fockKet n`
     for ALL `n : ℕ` (constant spacing `ω`, positive zero-point energy `ω / 2 > 0` for `ω > 0`).
   - Exact ground-state Heisenberg saturation (`M ≥ 3`): `⟨X⟩ = 0`, `⟨P⟩ = 0`, `⟨X^2⟩ = 1/2`, `⟨P^2⟩ = 1/2`,
     with `ΔX^2 * ΔP^2 = 1/4`.
2. **Clean-Crystal `Cl(10)` `32D` `5`-Mode Fermionic Harmonic Oscillator (`EdgeAxes.copy1`):**
   - `H_ferm32 ω = ω • (numTot32 - (5/2) • 1)` is Hermitian and satisfies exact ladder commutators
     `[H_ferm32 ω, cDag32 k] = ω • cDag32 k` and `[H_ferm32 ω, cAnn32 k] = (-ω) • cAnn32 k` for all `k : Fin 5`.
   - On the `16` `copy1` even-parity states `copy1EvenEquiv i`, `H_ferm32 ω` has exact quantized levels
     `ω * (popcount5 - 5/2)` taking values `{-5ω/2, -ω/2, +3ω/2}` with degeneracies `1 + 10 + 5 = 16`. -/
theorem CleanCrystal_HarmonicOscillator_BosonicFockLadder_And_Cl10FermionicOscillator :
    (∀ (ω : ℝ) (ψ : ℕ → ℂ),
      aDagOp (aOp ψ) = numOpHO ψ ∧
      aOp (aDagOp ψ) = numOpHO ψ + ψ ∧
      aOp (aDagOp ψ) - aDagOp (aOp ψ) = ψ ∧
      xOpHO (pOpHO ψ) - pOpHO (xOpHO ψ) = Complex.I • ψ ∧
      H_HO ω ψ = (ω : ℂ) • (aDagOp (aOp ψ) + (1 / 2 : ℂ) • ψ) ∧
      ((ω / 2 : ℝ) : ℂ) • (xOpHO (xOpHO ψ) + pOpHO (pOpHO ψ)) = H_HO ω ψ) ∧
    (∀ ω : ℝ,
      aOp (fockKet 0) = 0 ∧
      (∀ n : ℕ, aOp (fockKet (n + 1)) = ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • fockKet n) ∧
      (∀ n : ℕ, aDagOp (fockKet n) = ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • fockKet (n + 1)) ∧
      (∀ n : ℕ, H_HO ω (fockKet n) = ((ω * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) • fockKet n) ∧
      (∀ n : ℕ, ω * (((n + 1 : ℕ) : ℝ) + 1 / 2) - ω * ((n : ℝ) + 1 / 2) = ω) ∧
      (0 < ω → 0 < ω * ((0 : ℝ) + 1 / 2)) ∧
      (∀ M : ℕ, 3 ≤ M →
        fockInnerN M (fockKet 0) (fockKet 0) = 1 ∧
        fockInnerN M (fockKet 0) (xOpHO (fockKet 0)) = 0 ∧
        fockInnerN M (fockKet 0) (pOpHO (fockKet 0)) = 0 ∧
        fockInnerN M (fockKet 0) (xOpHO (xOpHO (fockKet 0))) = (1 / 2 : ℂ) ∧
        fockInnerN M (fockKet 0) (pOpHO (pOpHO (fockKet 0))) = (1 / 2 : ℂ) ∧
        ((fockInnerN M (fockKet 0) (xOpHO (xOpHO (fockKet 0)))).re -
          ((fockInnerN M (fockKet 0) (xOpHO (fockKet 0))).re) ^ 2) *
        ((fockInnerN M (fockKet 0) (pOpHO (pOpHO (fockKet 0)))).re -
          ((fockInnerN M (fockKet 0) (pOpHO (fockKet 0))).re) ^ 2) = (1 / 4 : ℝ))) ∧
    (∀ ω : ℝ,
      H_ferm32 ω = (ω : ℂ) • (numTot32 - (5 / 2 : ℂ) • 1) ∧
      (H_ferm32 ω)ᴴ = H_ferm32 ω ∧
      (∀ k : Fin 5, H_ferm32 ω * cDag32 k - cDag32 k * H_ferm32 ω = (ω : ℂ) • cDag32 k) ∧
      (∀ k : Fin 5, H_ferm32 ω * cAnn32 k - cAnn32 k * H_ferm32 ω = (-(ω : ℂ)) • cAnn32 k) ∧
      (∀ i : Fin 16,
        H_ferm32 ω *ᵥ Pi.single (copy1EvenEquiv i).1 1 =
          ((ω * ((popcount5 (copy1EvenEquiv i).1 : ℝ) - 5 / 2) : ℝ) : ℂ) •
            Pi.single (copy1EvenEquiv i).1 1) ∧
      (∀ i : Fin 16,
        popcount5 (copy1EvenEquiv i).1 = 0 ∨
        popcount5 (copy1EvenEquiv i).1 = 2 ∨
        popcount5 (copy1EvenEquiv i).1 = 4) ∧
      (Finset.univ.filter fun i : Fin 16 => popcount5 (copy1EvenEquiv i).1 = 0).card = 1 ∧
      (Finset.univ.filter fun i : Fin 16 => popcount5 (copy1EvenEquiv i).1 = 2).card = 10 ∧
      (Finset.univ.filter fun i : Fin 16 => popcount5 (copy1EvenEquiv i).1 = 4).card = 5) := by
  refine ⟨fun ω ψ => aOp_aDagOp_laws ω ψ, fun ω => ?_, ferm32_oscillator_laws⟩
  obtain ⟨ha0, haS, had, _, hH, hgr⟩ := fockKet_ladder_and_ground ω
  refine ⟨ha0, haS, had, hH, fun n => by push_cast; ring, fun hω => by linarith, fun M hM => ?_⟩
  obtain ⟨h1, hx, hp, hx2, hp2⟩ := hgr M hM
  refine ⟨h1, hx, hp, hx2, hp2, ?_⟩
  rw [hx, hp, hx2, hp2]
  norm_num


/-! ## Axiom check -/

#print axioms CleanCrystal_PauliExclusion_Cl10_CAR_On_Copy1_Spinor
#print axioms CleanCrystal_HarmonicOscillator_BosonicFockLadder_And_Cl10FermionicOscillator

end Physics.SpaceTime.PauliAndOscillator
