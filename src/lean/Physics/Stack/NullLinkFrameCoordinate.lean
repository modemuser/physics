import Mathlib
import Physics.SpaceTime.ComplementSpannedByLinks

/-!
# Null-link frame coordinate at E₁₂ and Fourier partner

**Records:** CRY-924
**Shows:**
- Shown (`#print axioms`: standard `[propext, Classical.choice, Quot.sound]` only; no `sorry`, no `axiom`, no `native_decide`).**
- `embed8` and `e12Decomp`: embedding `e : Fin 8 → ℤ` on `E8idx` gives `linkCoeffs (embed8 e) = 0`, and `embed8 e - ∑ k, c k • FourNullLinks.n k` has `linkCoeffs` entry `-c j` (`e12Decomp_linkCoords`).
- `embedAffineE8_linkCoords`: along a single link `j`, `embed8 e - m • FourNullLinks.n j` has `linkCoeffs` equal to `Pi.single j (-m)` (entry `-m` at `j`, `0` elsewhere).
- `pair_n_embed8`, `pair_n_e12Decomp`, and `pairE12Q_dualFrameCovector`: pairing against `FourNullLinks.n j` vanishes on `embed8 e` and gives `(∑ k, c k) - c j` on `e12Decomp e c`, while pairing against `(3 • nQ j - ∑ k, nQ k) / 3` recovers `-c j = linkCoeffs (e12Decomp e c) j` directly.
- `frame_fourier_shift`: shifting `m` (or `c j`) by `±1` multiplies `exp (I * ∑ k, p k * linkCoeffs _ k)` by `exp (∓ I * p j)`.
**Does not show:**
- The `E₁₂` Cartan matrix `FourNullLinks.G`, four null links `FourNullLinks.n`, `E₈` indices `E8idx`, and unique `E8Perp` link-coordinate functional `ComplementSpannedByLinks.linkCoeffs`.
- Any dynamical wave equation or physical identification of `E₁₂` or Fourier momentum `p`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.NullLinkFrameCoordinate

open Matrix
open Physics.SpaceTime.FourNullLinks (G n E8idx pair n_orth_E8 links_gram)
open Physics.SpaceTime.ComplementSpannedByLinks (linkCoeffs E8Gram)

/-! ## §1 Embedding `E₈` on `E8idx` and link-coordinate extraction -/

/-- Inverse index lookup on `Fin 12`: sends `E8idx m` back to `some m`, and tail `7..10` to `none`. -/
def tailOrE8 (i : Fin 12) : Option (Fin 8) :=
  if i = 0 then some 0
  else if i = 1 then some 1
  else if i = 2 then some 2
  else if i = 3 then some 3
  else if i = 4 then some 4
  else if i = 5 then some 5
  else if i = 6 then some 6
  else if i = 11 then some 7
  else none

/-- Embed `e : Fin 8 → ℤ` into `E₁₂` at `E8idx`, with `0` on tail `7..10`. -/
def embed8 (e : Fin 8 → ℤ) : Fin 12 → ℤ :=
  fun i => match tailOrE8 i with
    | some m => e m
    | none => 0

theorem embed8_tail (e : Fin 8 → ℤ) :
    embed8 e 7 = 0 ∧ embed8 e 8 = 0 ∧ embed8 e 9 = 0 ∧ embed8 e 10 = 0 := by
  simp [embed8, tailOrE8]

theorem embed8_E8idx (e : Fin 8 → ℤ) (m : Fin 8) : embed8 e (E8idx m) = e m := by
  fin_cases m <;> rfl

theorem linkCoeffs_embed8 (e : Fin 8 → ℤ) : linkCoeffs (embed8 e) = 0 := by
  obtain ⟨h7, h8, h9, h10⟩ := embed8_tail e
  funext j
  fin_cases j <;> simp [linkCoeffs, h7, h8, h9, h10]

/-- Vector `embed8 e - ∑ k, c k • n k` in `E₁₂`. -/
def e12Decomp (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) : Fin 12 → ℤ :=
  embed8 e - ∑ k : Fin 4, c k • n k

/-- Single-link affine `E₈` shift `embed8 e - m • n j`. -/
def embedAffineE8 (j : Fin 4) (e : Fin 8 → ℤ) (m : ℤ) : Fin 12 → ℤ :=
  embed8 e - m • n j

private lemma n_tail_vals :
    (n 0 7 = 1 ∧ n 0 8 = 0 ∧ n 0 9 = 0 ∧ n 0 10 = 0) ∧
    (n 1 7 = 1 ∧ n 1 8 = 1 ∧ n 1 9 = 0 ∧ n 1 10 = 0) ∧
    (n 2 7 = 1 ∧ n 2 8 = 1 ∧ n 2 9 = 1 ∧ n 2 10 = 0) ∧
    (n 3 7 = 1 ∧ n 3 8 = 1 ∧ n 3 9 = 1 ∧ n 3 10 = 1) := by
  decide

private lemma e12Decomp_at7 (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    e12Decomp e c 7 = -(c 0 + c 1 + c 2 + c 3) := by
  have he7 : embed8 e 7 = 0 := (embed8_tail e).1
  have hn := n_tail_vals
  simp [e12Decomp, Fin.sum_univ_four, he7, hn.1.1, hn.2.1.1, hn.2.2.1.1, hn.2.2.2.1]

private lemma e12Decomp_at8 (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    e12Decomp e c 8 = -(c 1 + c 2 + c 3) := by
  have he8 : embed8 e 8 = 0 := (embed8_tail e).2.1
  have hn := n_tail_vals
  simp [e12Decomp, Fin.sum_univ_four, he8, hn.1.2.1, hn.2.1.2.1, hn.2.2.1.2.1, hn.2.2.2.2.1]

private lemma e12Decomp_at9 (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    e12Decomp e c 9 = -(c 2 + c 3) := by
  have he9 : embed8 e 9 = 0 := (embed8_tail e).2.2.1
  have hn := n_tail_vals
  simp [e12Decomp, Fin.sum_univ_four, he9,
    hn.1.2.2.1, hn.2.1.2.2.1, hn.2.2.1.2.2.1, hn.2.2.2.2.2.1]

private lemma e12Decomp_at10 (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    e12Decomp e c 10 = -(c 3) := by
  have he10 : embed8 e 10 = 0 := (embed8_tail e).2.2.2
  have hn := n_tail_vals
  simp [e12Decomp, Fin.sum_univ_four, he10,
    hn.1.2.2.2, hn.2.1.2.2.2, hn.2.2.1.2.2.2, hn.2.2.2.2.2.2]

theorem e12Decomp_linkCoords (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) (j : Fin 4) :
    linkCoeffs (e12Decomp e c) j = -(c j) := by
  fin_cases j
  · simp [linkCoeffs, e12Decomp_at7, e12Decomp_at8]
  · simp [linkCoeffs, e12Decomp_at8, e12Decomp_at9]
  · simp [linkCoeffs, e12Decomp_at9, e12Decomp_at10]
  · simp [linkCoeffs, e12Decomp_at10]

theorem embedAffineE8_linkCoords (j : Fin 4) (e : Fin 8 → ℤ) (m : ℤ) (k : Fin 4) :
    linkCoeffs (embedAffineE8 j e m) k = (Pi.single j (-m) : Fin 4 → ℤ) k := by
  have heq : embedAffineE8 j e m = e12Decomp e (Pi.single j m) := by
    unfold embedAffineE8 e12Decomp
    have hs : (∑ l : Fin 4, (Pi.single j m : Fin 4 → ℤ) l • n l) = m • n j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hs]
  rw [heq, e12Decomp_linkCoords]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-! ## §2 `pair` with `n j` and rational dual-frame covector -/

private lemma G_symm : Gᵀ = G := by decide +kernel

private lemma pair_symm (u v : Fin 12 → ℤ) : pair u v = pair v u := by
  unfold pair
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G_symm, dotProduct_comm]

theorem pair_n_embed8 (j : Fin 4) (e : Fin 8 → ℤ) : pair (n j) (embed8 e) = 0 := by
  rw [pair_symm]
  unfold pair dotProduct
  have hsplit : ∀ f : Fin 12 → ℤ,
      (∑ i : Fin 12, f i) = (∑ m : Fin 8, f (E8idx m)) + (f 7 + f 8 + f 9 + f 10) := by
    intro f; simp [Fin.sum_univ_succ, E8idx]; ring
  rw [hsplit]
  obtain ⟨he7, he8, he9, he10⟩ := embed8_tail e
  simp only [he7, he8, he9, he10, zero_mul, add_zero]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [n_orth_E8 j m, mul_zero]

theorem pair_n_e12Decomp (j : Fin 4) (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) :
    pair (n j) (e12Decomp e c) = (∑ k : Fin 4, c k) - c j := by
  have h1 : pair (n j) (e12Decomp e c) =
      pair (n j) (embed8 e) - ∑ k : Fin 4, c k * pair (n j) (n k) := by
    unfold pair e12Decomp
    rw [Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_sum, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [h1, pair_n_embed8, zero_sub]
  have hterm : ∀ k : Fin 4, c k * pair (n j) (n k) =
      -(c k) + (if k = j then c j else 0) := by
    intro k
    rw [links_gram]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Ne.symm hkj, hkj]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ j]
  simp [Finset.sum_neg_distrib]
  ring

/-- Over `ℚ`, pairing against `(3 • n j - ∑_k n k) / 3` recovers `-c j = linkCoeffs (e12Decomp e c) j` directly. -/
theorem pairE12Q_dualFrameCovector (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) (j : Fin 4) :
    (3 * (pair (n j) (e12Decomp e c) : ℚ) -
        ∑ k : Fin 4, (pair (n k) (e12Decomp e c) : ℚ)) / 3 =
      ((linkCoeffs (e12Decomp e c) j : ℤ) : ℚ) := by
  have hp : ∀ k : Fin 4,
      (pair (n k) (e12Decomp e c) : ℚ) = (∑ l : Fin 4, (c l : ℚ)) - (c k : ℚ) := by
    intro k
    have := congrArg (Int.cast : ℤ → ℚ) (pair_n_e12Decomp k e c)
    simpa using this
  simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [e12Decomp_linkCoords]
  push_cast
  ring

/-! ## §3 Fourier factor under frame shift `c ↦ c ± Pi.single j 1` -/

/-- Link-Fourier phase `exp (I * ∑ k, p k * linkCoeffs v k)`. -/
noncomputable def frameFourier (p : Fin 4 → ℝ) (v : Fin 12 → ℤ) : ℂ :=
  Complex.exp (Complex.I * ∑ k : Fin 4, (p k : ℂ) * ((linkCoeffs v k : ℤ) : ℂ))

theorem frame_fourier_shift (p : Fin 4 → ℝ) (e : Fin 8 → ℤ) (c : Fin 4 → ℤ) (j : Fin 4) :
    frameFourier p (e12Decomp e (c + Pi.single j (1 : ℤ))) =
      Complex.exp (-Complex.I * (p j : ℂ)) * frameFourier p (e12Decomp e c) ∧
    frameFourier p (e12Decomp e (c - Pi.single j (1 : ℤ))) =
      Complex.exp (Complex.I * (p j : ℂ)) * frameFourier p (e12Decomp e c) := by
  have hsum_add :
      (∑ k : Fin 4, (p k : ℂ) * ((linkCoeffs (e12Decomp e (c + Pi.single j 1)) k : ℤ) : ℂ)) =
        (∑ k : Fin 4, (p k : ℂ) * ((linkCoeffs (e12Decomp e c) k : ℤ) : ℂ)) - (p j : ℂ) := by
    have hpt : ∀ k : Fin 4,
        ((linkCoeffs (e12Decomp e (c + Pi.single j 1)) k : ℤ) : ℂ) =
          ((linkCoeffs (e12Decomp e c) k : ℤ) : ℂ) - if k = j then (1 : ℂ) else 0 := by
      intro k
      rw [e12Decomp_linkCoords, e12Decomp_linkCoords, Pi.add_apply]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib]
    have hs : (∑ k : Fin 4, (p k : ℂ) * (if k = j then (1 : ℂ) else 0)) = (p j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hs]
  have hsum_sub :
      (∑ k : Fin 4, (p k : ℂ) * ((linkCoeffs (e12Decomp e (c - Pi.single j 1)) k : ℤ) : ℂ)) =
        (∑ k : Fin 4, (p k : ℂ) * ((linkCoeffs (e12Decomp e c) k : ℤ) : ℂ)) + (p j : ℂ) := by
    have hpt : ∀ k : Fin 4,
        ((linkCoeffs (e12Decomp e (c - Pi.single j 1)) k : ℤ) : ℂ) =
          ((linkCoeffs (e12Decomp e c) k : ℤ) : ℂ) + if k = j then (1 : ℂ) else 0 := by
      intro k
      rw [e12Decomp_linkCoords, e12Decomp_linkCoords, Pi.sub_apply]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have hs : (∑ k : Fin 4, (p k : ℂ) * (if k = j then (1 : ℂ) else 0)) = (p j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hs]
  constructor
  · unfold frameFourier
    rw [hsum_add, mul_sub, ← Complex.exp_add]
    congr 1; ring
  · unfold frameFourier
    rw [hsum_sub, mul_add, ← Complex.exp_add]
    congr 1; ring

#print axioms embed8_E8idx
#print axioms linkCoeffs_embed8
#print axioms e12Decomp_linkCoords
#print axioms embedAffineE8_linkCoords
#print axioms pair_n_embed8
#print axioms pair_n_e12Decomp
#print axioms pairE12Q_dualFrameCovector
#print axioms frame_fourier_shift

end Physics.Stack.NullLinkFrameCoordinate
