import Mathlib
import Physics.SpaceTime.RowOfSeven
import Physics.SpaceTime.LatticeIsASum

/-!
# Label norm is proper time

**Records:** CRY-989
**Shows:**
- `links_sum_pair`: `pair12B (∑ i, a i • nLink i) (∑ j, b j • nLink j) = -(∑ i, a i) * (∑ j, b j) + ∑ j, a j * b j`.
- `label_plus_links_pair` (general bilinear meeting identity): `⟨λ + ∑ a_i n_i, μ + ∑ b_j n_j⟩ = ⟨λ, μ⟩ - (∑ a_i)(∑ b_j) + ∑ a_i b_i`.
- `label plus links norm` (quadratic norm identity): `⟨λ + ∑ a_j n_j, λ + ∑ a_j n_j⟩ = ⟨λ, λ⟩ - 2 (a_0 a_1 + a_0 a_2 + a_0 a_3 + a_1 a_2 + a_1 a_3 + a_2 a_3)`.
- Corollaries from run 1806:
- `norm single link shift`: moving along one link `m n_j` leaves `⟨λ, λ⟩` invariant.
**Does not show:**
- E12 Cartan matrix and Bourbaki node order (`RowOfSeven.G12`, `RowOfSeven.nLink`).
- Weyl reduction root-membership classification (computed in Python, run 1806 / `B2`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.LabelNormIsProperTime

open Matrix
open Physics.SpaceTime.RowOfSeven (G12 pair12B nLink nLink_gram)
open Physics.SpaceTime.LatticeIsASum (embed8Z e8_orth_link_sum)

/-- Bilinear `ℤ`-pairing on the E8 sublattice `Fin 8 → ℤ`. -/
def pair8Z (lam mu : Fin 8 → ℤ) : ℤ :=
  pair12B (embed8Z lam) (embed8Z mu)

theorem pair12B_symm_Z (x y : Fin 12 → ℤ) : pair12B x y = pair12B y x := by
  unfold pair12B
  calc x ⬝ᵥ (G12 *ᵥ y)
      = (x ᵥ* G12) ⬝ᵥ y := Matrix.dotProduct_mulVec x G12 y
    _ = (G12ᵀ *ᵥ x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
    _ = (G12 *ᵥ x) ⬝ᵥ y := by rw [Physics.SpaceTime.RowOfSeven.G12_symm]
    _ = y ⬝ᵥ (G12 *ᵥ x) := dotProduct_comm _ _

theorem pair12B_add_left_Z (x y z : Fin 12 → ℤ) :
    pair12B (x + y) z = pair12B x z + pair12B y z := by
  simp [pair12B, add_dotProduct]

theorem pair12B_add_right_Z (x y z : Fin 12 → ℤ) :
    pair12B x (y + z) = pair12B x y + pair12B x z := by
  simp [pair12B, Matrix.mulVec_add, dotProduct_add]

theorem links_sum_pair (a b : Fin 4 → ℤ) :
    pair12B (∑ i : Fin 4, a i • nLink i) (∑ j : Fin 4, b j • nLink j) =
      -(∑ i : Fin 4, a i) * (∑ j : Fin 4, b j) + ∑ j : Fin 4, a j * b j := by
  simp only [pair12B, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  have hg : ∀ i j : Fin 4, (nLink i) ⬝ᵥ (G12 *ᵥ nLink j) = if i = j then 0 else -1 :=
    nLink_gram
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul]
  rw [hg 0 0, hg 0 1, hg 0 2, hg 0 3,
      hg 1 0, hg 1 1, hg 1 2, hg 1 3,
      hg 2 0, hg 2 1, hg 2 2, hg 2 3,
      hg 3 0, hg 3 1, hg 3 2, hg 3 3]
  simp only [↓reduceIte, show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 0 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
  ring

/-- **(1) Bilinear meeting identity for `E8 ⊕ L`:**
`⟨λ + ∑ a_i n_i, μ + ∑ b_j n_j⟩ = ⟨λ, μ⟩ - (∑ a_i)(∑ b_j) + ∑ a_i b_i`. -/
theorem label_plus_links_pair (lam mu : Fin 8 → ℤ) (a b : Fin 4 → ℤ) :
    pair12B (embed8Z lam + ∑ i : Fin 4, a i • nLink i)
            (embed8Z mu + ∑ j : Fin 4, b j • nLink j) =
      pair8Z lam mu - (∑ i : Fin 4, a i) * (∑ j : Fin 4, b j) + ∑ j : Fin 4, a j * b j := by
  rw [pair12B_add_left_Z, pair12B_add_right_Z, pair12B_add_right_Z]
  have ho1 : pair12B (embed8Z lam) (∑ j : Fin 4, b j • nLink j) = 0 := e8_orth_link_sum lam b
  have ho2 : pair12B (∑ i : Fin 4, a i • nLink i) (embed8Z mu) = 0 := by
    rw [pair12B_symm_Z]; exact e8_orth_link_sum mu a
  rw [ho1, ho2, links_sum_pair]
  unfold pair8Z
  ring

/-- **(2) Main quadratic identity (`QUEUE.md A8`):**
`⟨λ + ∑ a_j n_j, λ + ∑ a_j n_j⟩ = ⟨λ, λ⟩ - 2 ∑_{i < j} a_i a_j`. -/
theorem label_plus_links_norm (lam : Fin 8 → ℤ) (a : Fin 4 → ℤ) :
    pair12B (embed8Z lam + ∑ j : Fin 4, a j • nLink j)
            (embed8Z lam + ∑ j : Fin 4, a j • nLink j) =
      pair8Z lam lam -
        2 * (a 0 * a 1 + a 0 * a 2 + a 0 * a 3 + a 1 * a 2 + a 1 * a 3 + a 2 * a 3) := by
  rw [label_plus_links_pair lam lam a a]
  simp only [Fin.sum_univ_four]
  ring

/-- **(3a) Single link invariance (run 1806):** `⟨λ + m n_j, λ + m n_j⟩ = ⟨λ, λ⟩`. -/
theorem norm_single_link_shift (lam : Fin 8 → ℤ) (j : Fin 4) (m : ℤ) :
    pair12B (embed8Z lam + m • nLink j) (embed8Z lam + m • nLink j) = pair8Z lam lam := by
  have hs : m • nLink j = ∑ i : Fin 4, (if i = j then m else 0) • nLink i := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hs, label_plus_links_norm]
  fin_cases j <;> simp <;> ring

private def twoCoeffs (a b : ℤ) (i k : Fin 4) : Fin 4 → ℤ := fun r =>
  if r = i then a else if r = k then b else 0

private theorem sum_two_ite {M : Type*} [AddCommMonoid M] {i k : Fin 4} (hik : i ≠ k) (v w : M) :
    (∑ r : Fin 4, if r = i then v else if r = k then w else 0) = v + w := by
  have heq : (fun r : Fin 4 => if r = i then v else if r = k then w else 0) =
      fun r : Fin 4 => (if r = i then v else 0) + (if r = k then w else 0) := by
    funext r
    by_cases hri : r = i
    · subst hri; simp [hik]
    · simp [hri]
  simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem two_link_norm_general (lam : Fin 8 → ℤ) {i k : Fin 4} (hik : i ≠ k) (a b : ℤ) :
    pair12B (embed8Z lam + (a • nLink i + b • nLink k))
            (embed8Z lam + (a • nLink i + b • nLink k)) = pair8Z lam lam - 2 * a * b := by
  let c := twoCoeffs a b i k
  have hvec : (∑ r : Fin 4, c r • nLink r) = a • nLink i + b • nLink k := by
    have heq : (fun r : Fin 4 => c r • nLink r) =
        fun r => if r = i then a • nLink i else if r = k then b • nLink k else 0 := by
      funext r
      by_cases hri : r = i
      · subst hri; simp [c, twoCoeffs]
      · by_cases hrk : r = k
        · subst hrk; simp [c, twoCoeffs, hri]
        · simp [c, twoCoeffs, hri, hrk]
    rw [heq]
    exact sum_two_ite hik (a • nLink i) (b • nLink k)
  have hsum : ∑ r : Fin 4, c r = a + b := sum_two_ite hik a b
  have hsq : ∑ r : Fin 4, c r * c r = a * a + b * b := by
    have heq : (fun r : Fin 4 => c r * c r) =
        fun r => if r = i then a * a else if r = k then b * b else 0 := by
      funext r
      by_cases hri : r = i
      · subst hri; simp [c, twoCoeffs]
      · by_cases hrk : r = k
        · subst hrk; simp [c, twoCoeffs, hri]
        · simp [c, twoCoeffs, hri, hrk]
    rw [heq]
    exact sum_two_ite hik (a * a) (b * b)
  rw [← hvec, label_plus_links_pair lam lam c c, hsum, hsq]
  ring

/-- **(3b) Two-link sum `s (n_i + n_k)` (`i ≠ k`, run 1806):** norm drops by `2 s²`. -/
theorem norm_two_links_sum (lam : Fin 8 → ℤ) {i k : Fin 4} (hik : i ≠ k) (s : ℤ) :
    pair12B (embed8Z lam + s • (nLink i + nLink k))
            (embed8Z lam + s • (nLink i + nLink k)) = pair8Z lam lam - 2 * s * s := by
  rw [smul_add, two_link_norm_general lam hik s s]

/-- **(3c) Two-link step `s (n_i - n_k)` (`i ≠ k`, run 1806):** norm rises by `2 s²`. -/
theorem norm_two_links_step (lam : Fin 8 → ℤ) {i k : Fin 4} (hik : i ≠ k) (s : ℤ) :
    pair12B (embed8Z lam + s • (nLink i - nLink k))
            (embed8Z lam + s • (nLink i - nLink k)) = pair8Z lam lam + 2 * s * s := by
  have hs : s • (nLink i - nLink k) = s • nLink i + (-s) • nLink k := by module
  rw [hs, two_link_norm_general lam hik s (-s)]
  ring

/-- **(3d) Mass-shell / real-root balance on any two links `{i, k}` (`i ≠ k`, run 1806):**
`⟨λ + a n_i + b n_k, λ + a n_i + b n_k⟩ = 2 ↔ ⟨λ, λ⟩ - 2 = 2 a b`. -/
theorem two_link_mass_shell (lam : Fin 8 → ℤ) {i k : Fin 4} (hik : i ≠ k) (a b : ℤ) :
    pair12B (embed8Z lam + (a • nLink i + b • nLink k))
            (embed8Z lam + (a • nLink i + b • nLink k)) = 2 ↔
      pair8Z lam lam - 2 = 2 * a * b := by
  rw [two_link_norm_general lam hik a b]
  constructor <;> intro h <;> linarith

#print axioms links_sum_pair
#print axioms label_plus_links_pair
#print axioms label_plus_links_norm
#print axioms norm_single_link_shift
#print axioms norm_two_links_sum
#print axioms norm_two_links_step
#print axioms two_link_mass_shell

end Physics.SpaceTime.LabelNormIsProperTime
