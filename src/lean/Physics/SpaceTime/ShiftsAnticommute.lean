import Mathlib
import Physics.E8.Basic

/-!
# The shifts come from the lattice and anticommute

**Records:** CRY-1021
**Shows:**
- `eps_cocycle`, `eps_commutator`: `ε(x, y) := (-1)^{B(x, y)}` satisfies the exact 2-cocycle identity `ε(x, y) ε(x + y, z) = ε(x, y + z) ε(y, z)` and commutator law `ε(x, y) ε(y, x) = (-1)^{⟨x, y⟩_{E12}}` for all `x, y, z : Fin 12 → ℤ`.
- `links_gram`, `links_anticommute`: `⟨n_i, n_j⟩ = 0` (`i = j`) and `-1` (`i ≠ j`), so `ε(n_i, n_j) = -ε(n_j, n_i)` (`i ≠ j`), i.e., `{e^{n_i}, e^{n_j}} = 0`.
- `links_commute_E8`: for every `j : Fin 4` and EVERY `λ : Fin 8 → ℤ`, `⟨n_j, ext8 λ⟩ = 0`, hence `ε(n_j, ext8 λ) = ε(ext8 λ, n_j)` (`[e^{n_j}, e^λ] = 0`).
- `Group GL32`, `GL32_card`, `GL32_gens_relations`: explicit `32`-element `Group` `GL32` mod `2L` (`Fintype.card GL32 = 32`) whose four generators obey `shiftGen i * shiftGen i = 1` and `shiftGen i * shiftGen j = negOne * shiftGen j * shiftGen i` (`i ≠ j`).
**Does not show:**
- `E12` Cartan matrix (Bourbaki `1..8` with linear tail `8–9–10–11–12`) and link vectors `n_1..n_4` spanning `E8^⊥` inside `E12`.
- Explicit homomorphism between `(L, eps)` mod `2L` and `GL32` (`bLink` uses the `i < j` parity convention, matching `B_eps (link j) (link i) mod 2`), and formal generation of `GL32` by `shiftGen`.
- Explicit operator algebra on `ℂ[E8 + L]` (`{e^{n_i}, e^{n_j}} = 0` and `[e^{n_j}, e^λ] = 0` are stated via the cocycle `eps`).
- Clifford isomorphism `ℝ[GL32] / ⟨negOne + 1⟩ ≅ M₂(ℍ)` over matrices (checked numerically in `D1`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ShiftsAnticommute

open Matrix

private def c12Adj (i j : Fin 12) : Bool :=
  (i.1 == 0 && j.1 == 2) || (i.1 == 1 && j.1 == 3) || (Nat.ble 2 i.1 && i.1 + 1 == j.1)

/-- Cartan matrix of `E12` in Bourbaki simple-root order `1..12` (0-indexed `0..11`). -/
def C12 : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if i == j then 2
    else if c12Adj i j || c12Adj j i then -1
    else 0

/-- Bilinear form `B(x, y)` with `B(x, y) + B(y, x) = x ⬝ᵥ (C12 *ᵥ y)` as integers. -/
def B_eps (x y : Fin 12 → ℤ) : ℤ :=
  ∑ i : Fin 12, (x i * y i + ∑ j : Fin 12, if j < i then C12 i j * x i * y j else 0)

/-- Frenkel–Kac–Segal 2-cocycle `ε(x, y) ∈ {+1, -1}` on `ℤ¹²`. -/
def eps (x y : Fin 12 → ℤ) : ℤ :=
  if B_eps x y % 2 = 0 then 1 else -1

private lemma B_eps_add_left (x y z : Fin 12 → ℤ) :
    B_eps (x + y) z = B_eps x z + B_eps y z := by
  simp only [B_eps, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner :
      (∑ j : Fin 12, if j < i then C12 i j * (x i + y i) * z j else 0) =
      (∑ j : Fin 12, if j < i then C12 i j * x i * z j else 0) +
      (∑ j : Fin 12, if j < i then C12 i j * y i * z j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hinner]
  ring

private lemma B_eps_add_right (x y z : Fin 12 → ℤ) :
    B_eps x (y + z) = B_eps x y + B_eps x z := by
  simp only [B_eps, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner :
      (∑ j : Fin 12, if j < i then C12 i j * x i * (y j + z j) else 0) =
      (∑ j : Fin 12, if j < i then C12 i j * x i * y j else 0) +
      (∑ j : Fin 12, if j < i then C12 i j * x i * z j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hinner]
  ring

private lemma sign_mul_parity {a b k : ℤ} (h : (a + b) % 2 = k % 2) :
    (if a % 2 = 0 then (1 : ℤ) else -1) * (if b % 2 = 0 then 1 else -1) =
    (if k % 2 = 0 then 1 else -1) := by
  have ha := Int.emod_two_eq_zero_or_one a
  have hb := Int.emod_two_eq_zero_or_one b
  have hk := Int.emod_two_eq_zero_or_one k
  rw [Int.add_emod] at h
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hk with hk | hk <;>
    simp [ha, hb, hk] at h ⊢

/-- Exact 2-cocycle identity `ε(x, y) ε(x + y, z) = ε(x, y + z) ε(y, z)` on `ℤ¹²`. -/
theorem eps_cocycle (x y z : Fin 12 → ℤ) :
    eps x y * eps (x + y) z = eps x (y + z) * eps y z := by
  have heq : B_eps x y + B_eps (x + y) z = B_eps x (y + z) + B_eps y z := by
    rw [B_eps_add_left, B_eps_add_right]; ring
  have hmod : (B_eps x y + B_eps (x + y) z) % 2 =
      (B_eps x (y + z) + B_eps y z) % 2 := congrArg (· % 2) heq
  simp only [eps]
  have h1 := sign_mul_parity (a := B_eps x y) (b := B_eps (x + y) z)
    (k := B_eps x (y + z) + B_eps y z) hmod
  have h2 := sign_mul_parity (a := B_eps x (y + z)) (b := B_eps y z)
    (k := B_eps x (y + z) + B_eps y z) rfl
  exact h1.trans h2.symm

private lemma C12_symm (i j : Fin 12) : C12 i j = C12 j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [C12, Matrix.of_apply, beq_iff_eq, hij, Ne.symm hij, ↓reduceIte, Bool.or_comm]

private lemma C12_diag (i : Fin 12) : C12 i i = 2 := by
  simp [C12]

/-- Exact symmetry relation `B(x, y) + B(y, x) = ⟨x, y⟩_{E12}`. -/
theorem B_eps_symm_eq_ip (x y : Fin 12 → ℤ) :
    B_eps x y + B_eps y x = x ⬝ᵥ (C12 *ᵥ y) := by
  simp only [B_eps, dotProduct, Matrix.mulVec]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin 12, ∑ j : Fin 12, if j < i then C12 i j * y i * x j else 0) =
      ∑ i : Fin 12, ∑ j : Fin 12, if i < j then C12 j i * y j * x i else 0 :=
    Finset.sum_comm
  have hdiag : (∑ i : Fin 12, (x i * y i + y i * x i)) =
      ∑ i : Fin 12, ∑ j : Fin 12, if i = j then x i * y i + y i * x i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hlhs :
      (∑ i : Fin 12, x i * y i) + (∑ i : Fin 12, ∑ j : Fin 12, if j < i then C12 i j * x i * y j else 0) +
      ((∑ i : Fin 12, y i * x i) + (∑ i : Fin 12, ∑ j : Fin 12, if j < i then C12 i j * y i * x j else 0)) =
      ∑ i : Fin 12, ∑ j : Fin 12,
        ((if i = j then x i * y i + y i * x i else 0) +
         ((if j < i then C12 i j * x i * y j else 0) +
          (if i < j then C12 j i * y j * x i else 0))) := by
    have hxy : (∑ i : Fin 12, x i * y i) + (∑ i : Fin 12, y i * x i) =
        ∑ i : Fin 12, (x i * y i + y i * x i) := (Finset.sum_add_distrib).symm
    calc
      (∑ i : Fin 12, x i * y i) +
          (∑ i : Fin 12, ∑ j : Fin 12, if j < i then C12 i j * x i * y j else 0) +
          ((∑ i : Fin 12, y i * x i) +
          (∑ i : Fin 12, ∑ j : Fin 12, if j < i then C12 i j * y i * x j else 0))
          = ((∑ i : Fin 12, x i * y i) + (∑ i : Fin 12, y i * x i)) +
            ((∑ i : Fin 12, ∑ j : Fin 12, if j < i then C12 i j * x i * y j else 0) +
             (∑ i : Fin 12, ∑ j : Fin 12, if i < j then C12 j i * y j * x i else 0)) := by
              rw [hswap]; ring
      _ = (∑ i : Fin 12, ∑ j : Fin 12, if i = j then x i * y i + y i * x i else 0) +
            (∑ i : Fin 12, ∑ j : Fin 12,
              ((if j < i then C12 i j * x i * y j else 0) +
               (if i < j then C12 j i * y j * x i else 0))) := by
              rw [hxy, hdiag, ← Finset.sum_add_distrib]
              refine congrArg _ (Finset.sum_congr rfl fun i _ =>
                (Finset.sum_add_distrib).symm)
      _ = ∑ i : Fin 12, ∑ j : Fin 12,
            ((if i = j then x i * y i + y i * x i else 0) +
             ((if j < i then C12 i j * x i * y j else 0) +
              (if i < j then C12 j i * y j * x i else 0))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
  rw [hlhs]
  have hrhs : (∑ i : Fin 12, x i * ∑ j : Fin 12, C12 i j * y j) =
      ∑ i : Fin 12, ∑ j : Fin 12, C12 i j * x i * y j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hne : i ≠ j := ne_of_lt hij
    have hnot : ¬ j < i := not_lt.mpr (le_of_lt hij)
    simp only [hne, ↓reduceIte, hnot, hij, C12_symm j i]
    ring
  · have hnot : ¬ i < i := lt_irrefl i
    simp only [↓reduceIte, hnot, C12_diag i]
    ring
  · have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ i < j := not_lt.mpr (le_of_lt hij)
    simp only [hne, ↓reduceIte, hij, hnot]
    ring

/-- Commutator identity `ε(x, y) ε(y, x) = (-1)^{⟨x, y⟩_{E12}}`. -/
theorem eps_commutator (x y : Fin 12 → ℤ) :
    eps x y * eps y x = if (x ⬝ᵥ (C12 *ᵥ y)) % 2 = 0 then 1 else -1 := by
  have hs := congrArg (· % 2) (B_eps_symm_eq_ip x y)
  simp only [eps]
  exact sign_mul_parity hs

/-- The four null links `n₁, n₂, n₃, n₄` spanning `L = E8^⊥` inside `E12`. -/
def link (j : Fin 4) (i : Fin 12) : ℤ :=
  match i.1 with
  | 0 => -2
  | 1 => -3
  | 2 => -4
  | 3 => -6
  | 4 => -5
  | 5 => -4
  | 6 => -3
  | 7 => -2
  | 8 => -1
  | 9 => if 1 ≤ j.1 then -1 else 0
  | 10 => if 2 ≤ j.1 then -1 else 0
  | 11 => if 3 ≤ j.1 then -1 else 0
  | _ => 0

/-- Embed any E8 vector `λ : Fin 8 → ℤ` into `E12` (zero on nodes `9..12`). -/
def ext8 (v : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => if h : i.1 < 8 then v ⟨i.1, h⟩ else 0

theorem links_gram (i j : Fin 4) :
    link i ⬝ᵥ (C12 *ᵥ link j) = if i = j then 0 else -1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Link shifts along distinct links anticommute: `ε(nᵢ, nⱼ) = -ε(nⱼ, nᵢ)` (`{e^{nᵢ}, e^{nⱼ}} = 0`). -/
theorem links_anticommute (i j : Fin 4) (hij : i ≠ j) :
    eps (link i) (link j) = -eps (link j) (link i) := by
  have hc := eps_commutator (link i) (link j)
  rw [links_gram i j] at hc
  simp only [hij, ↓reduceIte] at hc
  have hval : (if (-1 : ℤ) % 2 = 0 then (1 : ℤ) else -1) = -1 := by decide
  rw [hval] at hc
  have he1 : eps (link i) (link j) = 1 ∨ eps (link i) (link j) = -1 := by
    simp only [eps]; split_ifs <;> simp
  rcases he1 with h | h <;> rw [h] at hc ⊢ <;> omega

private lemma sum_fin12 (f : Fin 12 → ℤ) :
    (∑ i : Fin 12, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- Every link `nⱼ` is orthogonal to every E8 vector `ext8 λ`, so `[e^{nⱼ}, e^λ] = 0`. -/
theorem links_commute_E8 (j : Fin 4) (v : Fin 8 → ℤ) :
    link j ⬝ᵥ (C12 *ᵥ ext8 v) = 0 ∧
    eps (link j) (ext8 v) = eps (ext8 v) (link j) := by
  have horth : link j ⬝ᵥ (C12 *ᵥ ext8 v) = 0 := by
    fin_cases j <;>
    · simp only [dotProduct, Matrix.mulVec, sum_fin12, link, ext8, C12, c12Adj, Matrix.of_apply,
        Fin.isValue, Nat.ble_eq, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true]
      norm_num
      ring
  refine ⟨horth, ?_⟩
  have hc := eps_commutator (link j) (ext8 v)
  rw [horth] at hc
  simp only [eps] at hc ⊢
  split_ifs at hc <;> omega

/-- Parity of `B_eps` on link vectors modulo `2L`: `false` = `+1`, `true` = `-1`. -/
def bLink (u0 u1 u2 v1 v2 v3 : Bool) : Bool :=
  xor (u0 && v1) (xor (u0 && v2) (xor (u0 && v3)
  (xor (u1 && v2) (xor (u1 && v3) (u2 && v3)))))

private lemma bLink_xor_left (a0 a1 a2 b0 b1 b2 c1 c2 c3 : Bool) :
    bLink (xor a0 b0) (xor a1 b1) (xor a2 b2) c1 c2 c3 =
    xor (bLink a0 a1 a2 c1 c2 c3) (bLink b0 b1 b2 c1 c2 c3) := by
  simp only [bLink]
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;>
  cases c1 <;> cases c2 <;> cases c3 <;> rfl

private lemma bLink_xor_right (a0 a1 a2 b1 b2 b3 c1 c2 c3 : Bool) :
    bLink a0 a1 a2 (xor b1 c1) (xor b2 c2) (xor b3 c3) =
    xor (bLink a0 a1 a2 b1 b2 b3) (bLink a0 a1 a2 c1 c2 c3) := by
  simp only [bLink]
  cases a0 <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  cases c1 <;> cases c2 <;> cases c3 <;> rfl

/-- Explicit `32`-element link-shift group `G_L = L / 2L` extended by `{+1, -1}`. -/
@[ext]
structure GL32 where
  sign : Bool
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  deriving DecidableEq, Fintype

instance : Group GL32 where
  one := ⟨false, false, false, false, false⟩
  mul a b :=
    ⟨xor a.sign (xor b.sign (bLink a.b0 a.b1 a.b2 b.b1 b.b2 b.b3)),
     xor a.b0 b.b0, xor a.b1 b.b1, xor a.b2 b.b2, xor a.b3 b.b3⟩
  inv a :=
    ⟨xor a.sign (bLink a.b0 a.b1 a.b2 a.b1 a.b2 a.b3), a.b0, a.b1, a.b2, a.b3⟩
  mul_assoc a b c := by
    ext
    · change xor (xor a.sign (xor b.sign (bLink a.b0 a.b1 a.b2 b.b1 b.b2 b.b3)))
          (xor c.sign (bLink (xor a.b0 b.b0) (xor a.b1 b.b1) (xor a.b2 b.b2) c.b1 c.b2 c.b3)) =
        xor a.sign (xor (xor b.sign (xor c.sign (bLink b.b0 b.b1 b.b2 c.b1 c.b2 c.b3)))
          (bLink a.b0 a.b1 a.b2 (xor b.b1 c.b1) (xor b.b2 c.b2) (xor b.b3 c.b3)))
      rw [bLink_xor_left, bLink_xor_right]
      cases a.sign <;> cases b.sign <;> cases c.sign <;>
      cases bLink a.b0 a.b1 a.b2 b.b1 b.b2 b.b3 <;>
      cases bLink b.b0 b.b1 b.b2 c.b1 c.b2 c.b3 <;>
      cases bLink a.b0 a.b1 a.b2 c.b1 c.b2 c.b3 <;> rfl
    · exact Bool.xor_assoc a.b0 b.b0 c.b0
    · exact Bool.xor_assoc a.b1 b.b1 c.b1
    · exact Bool.xor_assoc a.b2 b.b2 c.b2
    · exact Bool.xor_assoc a.b3 b.b3 c.b3
  one_mul a := by
    ext
    · change xor false (xor a.sign (bLink false false false a.b1 a.b2 a.b3)) = a.sign
      simp [bLink]
    · exact Bool.false_xor a.b0
    · exact Bool.false_xor a.b1
    · exact Bool.false_xor a.b2
    · exact Bool.false_xor a.b3
  mul_one a := by
    ext
    · change xor a.sign (xor false (bLink a.b0 a.b1 a.b2 false false false)) = a.sign
      simp [bLink]
    · exact Bool.xor_false a.b0
    · exact Bool.xor_false a.b1
    · exact Bool.xor_false a.b2
    · exact Bool.xor_false a.b3
  inv_mul_cancel a := by
    ext
    · change xor (xor a.sign (bLink a.b0 a.b1 a.b2 a.b1 a.b2 a.b3))
          (xor a.sign (bLink a.b0 a.b1 a.b2 a.b1 a.b2 a.b3)) = false
      exact Bool.xor_self _
    · exact Bool.xor_self a.b0
    · exact Bool.xor_self a.b1
    · exact Bool.xor_self a.b2
    · exact Bool.xor_self a.b3

def negOne : GL32 := ⟨true, false, false, false, false⟩

def shiftGen : Fin 4 → GL32
  | 0 => ⟨false, true, false, false, false⟩
  | 1 => ⟨false, false, true, false, false⟩
  | 2 => ⟨false, false, false, true, false⟩
  | 3 => ⟨false, false, false, false, true⟩

theorem GL32_card : Fintype.card GL32 = 32 := by decide

theorem GL32_gens_relations (i j : Fin 4) :
    negOne * negOne = 1 ∧
    shiftGen i * shiftGen i = 1 ∧
    (i ≠ j → shiftGen i * shiftGen j = negOne * shiftGen j * shiftGen i) := by
  refine ⟨by decide, ?_, ?_⟩
  · fin_cases i <;> decide
  · intro hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> decide

/-- The first `8 × 8` block of `C12` coincides with `Physics.E8.Basic.E8`. -/
theorem C12_E8_eq_basic :
    (Matrix.of fun i j : Fin 8 => C12 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) =
      Physics.E8.Basic.E8 := by
  decide

/-- `C12` restricted along `ext8` equals the `Physics.E8.Basic.E8` bilinear form. -/
theorem ext8_pairing_eq_basic (u v : Fin 8 → ℤ) :
    ext8 u ⬝ᵥ (C12 *ᵥ ext8 v) = u ⬝ᵥ (Physics.E8.Basic.E8 *ᵥ v) := by
  have hC : ∀ i j : Fin 8, C12 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = Physics.E8.Basic.E8 i j :=
    fun i j => congrFun (congrFun C12_E8_eq_basic i) j
  have h12 : ∀ f : Fin 12 → ℤ,
      (∑ i : Fin 12, f i) = (∑ i : Fin 8, f ⟨i.1, by omega⟩) +
        (f 8 + f 9 + f 10 + f 11) := by
    intro f; rw [sum_fin12, Fin.sum_univ_eight]
    change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + (f 8 + f 9 + f 10 + f 11)
    ring
  have hzu : ∀ k : Fin 12, 8 ≤ k.1 → ext8 u k = 0 := fun k hk => by
    simp [ext8, show ¬ k.1 < 8 by omega]
  have hzv : ∀ k : Fin 12, 8 ≤ k.1 → ext8 v k = 0 := fun k hk => by
    simp [ext8, show ¬ k.1 < 8 by omega]
  simp only [dotProduct, Matrix.mulVec]
  rw [h12]
  simp only [hzu 8 (by decide), hzu 9 (by decide), hzu 10 (by decide), hzu 11 (by decide),
    zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ext8 u ⟨i.1, by omega⟩ = u i := by simp [ext8, i.2]
  rw [hi]; congr 1
  rw [h12]
  simp only [hzv 8 (by decide), hzv 9 (by decide), hzv 10 (by decide), hzv 11 (by decide),
    mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : ext8 v ⟨j.1, by omega⟩ = v j := by simp [ext8, j.2]
  rw [hj, hC i j]

#print axioms eps_cocycle
#print axioms B_eps_symm_eq_ip
#print axioms eps_commutator
#print axioms links_gram
#print axioms links_anticommute
#print axioms links_commute_E8
#print axioms GL32_card
#print axioms GL32_gens_relations

end Physics.SpaceTime.ShiftsAnticommute
