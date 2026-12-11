import Physics.E8.Basic
import Physics.SpaceTime.FourNullLinks

/-!
# The E8-orthogonal complement in E12 is spanned by the four null links

**Records:** CRY-871
**Shows:**
- `E8Gram` and `E8GramInv`: the `8 × 8` restriction of `FourNullLinks.G` to the E8 simple-root indices `E8idx = ![0, 1, 2, 3, 4, 5, 6, 11]` and its exact integer inverse, with `E8GramInv_mul_E8Gram : E8GramInv * E8Gram = 1` by `decide +kernel`.
- `orth_E8_zero_tail_eq_zero`: any `w : Fin 12 → ℤ` orthogonal to `E8idx` with vanishing tail coordinates `w 7 = w 8 = w 9 = w 10 = 0` is `0`.
- `complement_spanned_by_links`: every `v : Fin 12 → ℤ` orthogonal to `E8idx` is a unique integer linear combination `v = ∑ j : Fin 4, a j • FourNullLinks.n j`, with explicit coefficients `linkCoeffs v = ![v 7 - v 8, v 8 - v 9, v 9 - v 10, v 10]`.
- `E8Perp`, `complementEquiv`, `complementEquiv_single`, `complement_finrank`, `complement_det`: the E8-orthogonal complement `E8Perp : Submodule ℤ (Fin 12 → ℤ)` is `ℤ`-linearly isomorphic to `Fin 4 → ℤ` (sending the standard basis `Pi.single j 1` to `FourNullLinks.n j`), has `Module.finrank ℤ E8Perp = 4`, and its link.
**Does not show:**
- That `n_1..n_4` (and their negatives) are the shortest null vectors of `E8Perp`.
- Signature `(3, 1)` of `linkGram` (proved over `ℝ` in `Reached/stage/Lorentzian Signature Of The Links.lean`).
- Why `n = 12` or any physical identification of `E8Perp` or the links.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.ComplementSpannedByLinks

open Matrix
open Physics.SpaceTime
open Physics.SpaceTime.FourNullLinks (G E8idx n_orth_E8)

/-! ## §1 Unimodular `8 × 8` E8 Gram matrix and its integer inverse -/

/-- The `8 × 8` Gram matrix of the E8 simple roots (`FourNullLinks.E8idx`) inside `FourNullLinks.G`. -/
def E8Gram : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => G (E8idx i) (E8idx j)

/-- Exact integer inverse of `E8Gram`. -/
def E8GramInv : Matrix (Fin 8) (Fin 8) ℤ := !![
  (4 : ℤ),  7, 10,  8,  6,  4, 2,  5;
  7,       14, 20, 16, 12,  8, 4, 10;
  10,      20, 30, 24, 18, 12, 6, 15;
  8,       16, 24, 20, 15, 10, 5, 12;
  6,       12, 18, 15, 12,  8, 4,  9;
  4,        8, 12, 10,  8,  6, 3,  6;
  2,        4,  6,  5,  4,  3, 2,  3;
  5,       10, 15, 12,  9,  6, 3,  8]

/-- `E8GramInv` is the exact integer inverse of `E8Gram`. -/
theorem E8GramInv_mul_E8Gram : E8GramInv * E8Gram = 1 := by
  decide +kernel

/-! ## §2 Vectors orthogonal to E8 with zero tail vanish -/

private theorem sum12_split_E8 (f : Fin 12 → ℤ) :
    (∑ i : Fin 12, f i) = (∑ m : Fin 8, f (E8idx m)) + (f 7 + f 8 + f 9 + f 10) := by
  simp [Fin.sum_univ_succ, E8idx]
  ring

private theorem e8Gram_mulVec_eq (w : Fin 12 → ℤ)
    (h7 : w 7 = 0) (h8 : w 8 = 0) (h9 : w 9 = 0) (h10 : w 10 = 0)
    (k : Fin 8) :
    (E8Gram *ᵥ (fun m => w (E8idx m))) k = (G *ᵥ w) (E8idx k) := by
  symm
  simp only [Matrix.mulVec, dotProduct, E8Gram, Matrix.of_apply]
  rw [sum12_split_E8]
  simp [h7, h8, h9, h10]

/-- Any `w : Fin 12 → ℤ` orthogonal to `E8idx` whose tail coordinates `7..10` vanish is `0`. -/
theorem orth_E8_zero_tail_eq_zero (w : Fin 12 → ℤ)
    (hw : ∀ k : Fin 8, (G *ᵥ w) (E8idx k) = 0)
    (h7 : w 7 = 0) (h8 : w 8 = 0) (h9 : w 9 = 0) (h10 : w 10 = 0) :
    w = 0 := by
  let wE8 : Fin 8 → ℤ := fun m => w (E8idx m)
  have hmul : E8Gram *ᵥ wE8 = 0 := by
    funext k
    rw [e8Gram_mulVec_eq w h7 h8 h9 h10 k, hw k]
    rfl
  have hwE8 : wE8 = 0 := by
    calc wE8 = (1 : Matrix (Fin 8) (Fin 8) ℤ) *ᵥ wE8 := (Matrix.one_mulVec wE8).symm
      _ = (E8GramInv * E8Gram) *ᵥ wE8 := by rw [E8GramInv_mul_E8Gram]
      _ = E8GramInv *ᵥ (E8Gram *ᵥ wE8) := by rw [← Matrix.mulVec_mulVec]
      _ = E8GramInv *ᵥ 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero E8GramInv
  have h_on_E8 : ∀ m : Fin 8, w (E8idx m) = 0 := fun m => congrFun hwE8 m
  funext i
  have cover : ∀ k : Fin 12, k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ ∃ m : Fin 8, E8idx m = k := by
    decide
  rcases cover i with rfl | rfl | rfl | rfl | ⟨m, rfl⟩
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h_on_E8 m

/-! ## §3 Unique spanning of `E8Perp` by the four null links -/

/-- Explicit link coordinates recovered from the tail entries `7..10` of a vector. -/
def linkCoeffs (v : Fin 12 → ℤ) : Fin 4 → ℤ :=
  ![v 7 - v 8, v 8 - v 9, v 9 - v 10, v 10]

private theorem sum_links_tail (a : Fin 4 → ℤ) :
    (∑ j : Fin 4, a j • FourNullLinks.n j) 7 = a 0 + a 1 + a 2 + a 3 ∧
    (∑ j : Fin 4, a j • FourNullLinks.n j) 8 = a 1 + a 2 + a 3 ∧
    (∑ j : Fin 4, a j • FourNullLinks.n j) 9 = a 2 + a 3 ∧
    (∑ j : Fin 4, a j • FourNullLinks.n j) 10 = a 3 := by
  simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  have hn0 : FourNullLinks.n 0 = FourNullLinks.n1 := rfl
  have hn1 : FourNullLinks.n 1 = FourNullLinks.n2 := rfl
  have hn2 : FourNullLinks.n 2 = FourNullLinks.n3 := rfl
  have hn3 : FourNullLinks.n 3 = FourNullLinks.n4 := rfl
  rw [hn0, hn1, hn2, hn3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [FourNullLinks.n1, FourNullLinks.n2, FourNullLinks.n3, FourNullLinks.n4]

/-- Every integer combination of the four links is orthogonal to `E8idx`. -/
theorem sum_links_orth_E8 (a : Fin 4 → ℤ) (k : Fin 8) :
    (G *ᵥ ∑ j : Fin 4, a j • FourNullLinks.n j) (E8idx k) = 0 := by
  rw [Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    n_orth_E8, mul_zero, Finset.sum_const_zero]

/-- Explicit reconstruction of any vector orthogonal to `E8idx` from `linkCoeffs v`. -/
theorem eq_sum_linkCoeffs (v : Fin 12 → ℤ) (hv : ∀ k : Fin 8, (G *ᵥ v) (E8idx k) = 0) :
    v = ∑ j : Fin 4, linkCoeffs v j • FourNullLinks.n j := by
  have htail := sum_links_tail (linkCoeffs v)
  have ha0 : linkCoeffs v 0 = v 7 - v 8 := rfl
  have ha1 : linkCoeffs v 1 = v 8 - v 9 := rfl
  have ha2 : linkCoeffs v 2 = v 9 - v 10 := rfl
  have ha3 : linkCoeffs v 3 = v 10 := rfl
  have hw : v - ∑ j : Fin 4, linkCoeffs v j • FourNullLinks.n j = 0 := by
    apply orth_E8_zero_tail_eq_zero
    · intro k
      rw [Matrix.mulVec_sub, Pi.sub_apply, hv k, sum_links_orth_E8, sub_zero]
    · simp only [Pi.sub_apply, htail.1, ha0, ha1, ha2, ha3]; ring
    · simp only [Pi.sub_apply, htail.2.1, ha1, ha2, ha3]; ring
    · simp only [Pi.sub_apply, htail.2.2.1, ha2, ha3]; ring
    · simp only [Pi.sub_apply, htail.2.2.2, ha3]; ring
  exact sub_eq_zero.mp hw

/-- Every integer vector in E12 orthogonal to the eight E8 simple roots is a unique integer
combination of the four null links `FourNullLinks.n 0 .. 3`. -/
theorem complement_spanned_by_links (v : Fin 12 → ℤ)
    (hv : ∀ k : Fin 8, (G *ᵥ v) (E8idx k) = 0) :
    ∃! a : Fin 4 → ℤ, v = ∑ j : Fin 4, a j • FourNullLinks.n j := by
  refine ⟨linkCoeffs v, eq_sum_linkCoeffs v hv, ?_⟩
  intro b hb
  have htail := sum_links_tail b
  have h7 : v 7 = b 0 + b 1 + b 2 + b 3 := by rw [hb, htail.1]
  have h8 : v 8 = b 1 + b 2 + b 3 := by rw [hb, htail.2.1]
  have h9 : v 9 = b 2 + b 3 := by rw [hb, htail.2.2.1]
  have h10 : v 10 = b 3 := by rw [hb, htail.2.2.2]
  have ha0 : linkCoeffs v 0 = v 7 - v 8 := rfl
  have ha1 : linkCoeffs v 1 = v 8 - v 9 := rfl
  have ha2 : linkCoeffs v 2 = v 9 - v 10 := rfl
  have ha3 : linkCoeffs v 3 = v 10 := rfl
  funext j
  fin_cases j
  · change b 0 = linkCoeffs v 0; rw [ha0]; omega
  · change b 1 = linkCoeffs v 1; rw [ha1]; omega
  · change b 2 = linkCoeffs v 2; rw [ha2]; omega
  · change b 3 = linkCoeffs v 3; rw [ha3]; omega

/-! ## §4 Submodule structure, rank 4, and determinant -3 -/

/-- The complement of E8 inside E12's lattice `ℤ^{12}`: integer vectors orthogonal to the
eight E8 simple roots (`FourNullLinks.E8idx`). -/
def E8Perp : Submodule ℤ (Fin 12 → ℤ) where
  carrier := { v : Fin 12 → ℤ | ∀ k : Fin 8, (G *ᵥ v) (E8idx k) = 0 }
  add_mem' := by
    intro u v hu hv k
    rw [Matrix.mulVec_add, Pi.add_apply, hu k, hv k, add_zero]
  zero_mem' := by
    intro k
    rw [Matrix.mulVec_zero, Pi.zero_apply]
  smul_mem' := by
    intro c v hv k
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hv k, mul_zero]

/-- Explicit `ℤ`-linear equivalence `(Fin 4 → ℤ) ≃ₗ[ℤ] E8Perp` sending `a` to
`∑ j : Fin 4, a j • FourNullLinks.n j`. -/
def complementEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] E8Perp where
  toFun a := ⟨∑ j : Fin 4, a j • FourNullLinks.n j, sum_links_orth_E8 a⟩
  invFun v := linkCoeffs v.1
  map_add' a b := by
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_add, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_four]
    ring
  map_smul' c a := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Pi.smul_apply, mul_assoc]
  left_inv a := by
    have htail := sum_links_tail a
    have ha0 : linkCoeffs (∑ j : Fin 4, a j • FourNullLinks.n j) 0 =
        (∑ j : Fin 4, a j • FourNullLinks.n j) 7 - (∑ j : Fin 4, a j • FourNullLinks.n j) 8 := rfl
    have ha1 : linkCoeffs (∑ j : Fin 4, a j • FourNullLinks.n j) 1 =
        (∑ j : Fin 4, a j • FourNullLinks.n j) 8 - (∑ j : Fin 4, a j • FourNullLinks.n j) 9 := rfl
    have ha2 : linkCoeffs (∑ j : Fin 4, a j • FourNullLinks.n j) 2 =
        (∑ j : Fin 4, a j • FourNullLinks.n j) 9 - (∑ j : Fin 4, a j • FourNullLinks.n j) 10 := rfl
    have ha3 : linkCoeffs (∑ j : Fin 4, a j • FourNullLinks.n j) 3 =
        (∑ j : Fin 4, a j • FourNullLinks.n j) 10 := rfl
    funext j
    fin_cases j
    · change linkCoeffs (∑ j : Fin 4, a j • FourNullLinks.n j) 0 = a 0
      rw [ha0, htail.1, htail.2.1]; ring
    · change linkCoeffs (∑ j : Fin 4, a j • FourNullLinks.n j) 1 = a 1
      rw [ha1, htail.2.1, htail.2.2.1]; ring
    · change linkCoeffs (∑ j : Fin 4, a j • FourNullLinks.n j) 2 = a 2
      rw [ha2, htail.2.2.1, htail.2.2.2]; ring
    · change linkCoeffs (∑ j : Fin 4, a j • FourNullLinks.n j) 3 = a 3
      rw [ha3, htail.2.2.2]
  right_inv v := Subtype.ext (eq_sum_linkCoeffs v.1 v.2).symm

/-- `complementEquiv` carries the standard basis vector `Pi.single j 1` to `FourNullLinks.n j`. -/
theorem complementEquiv_single (j : Fin 4) :
    (complementEquiv (Pi.single j (1 : ℤ)) : Fin 12 → ℤ) = FourNullLinks.n j := by
  change (∑ i : Fin 4, (Pi.single j (1 : ℤ) : Fin 4 → ℤ) i • FourNullLinks.n i) =
    FourNullLinks.n j
  fin_cases j <;> simp [Pi.single_apply]

/-- The E8-orthogonal complement in E12 has rank `4` over `ℤ`. -/
theorem complement_finrank : Module.finrank ℤ E8Perp = 4 := by
  rw [← complementEquiv.finrank_eq, Module.finrank_fin_fun]

/-- The Gram matrix of the four link generators (`FourNullLinks.linkGram`) equals the pairing
matrix of the `complementEquiv` basis and has determinant `-3`. -/
theorem complement_det : FourNullLinks.linkGram.det = -3 :=
  FourNullLinks.det_linkGram

theorem linkGram_eq_pair_complementEquiv (i j : Fin 4) :
    FourNullLinks.linkGram i j =
      FourNullLinks.pair (complementEquiv (Pi.single i 1) : Fin 12 → ℤ)
        (complementEquiv (Pi.single j 1) : Fin 12 → ℤ) := by
  rw [complementEquiv_single, complementEquiv_single]
  rfl

/-- `E8Gram` matches `Physics.E8.Basic.E8` under `FourNullLinks.bourbakiToE8idx`. -/
theorem E8Gram_submatrix_eq_basic :
    E8Gram.submatrix FourNullLinks.bourbakiToE8idx FourNullLinks.bourbakiToE8idx =
      Physics.E8.Basic.E8 :=
  FourNullLinks.G_E8_submatrix_eq_basic

/-- `E8Gram` is isomorphic as a Cartan matrix to `Physics.E8.Basic.E8`. -/
theorem E8Gram_iso_basic :
    Physics.E8.Basic.Iso E8Gram Physics.E8.Basic.E8 :=
  FourNullLinks.G_E8_iso_basic

/-- In Bourbaki order, `E8GramInv` is the exact integer inverse of `Physics.E8.Basic.E8`. -/
theorem E8GramInv_mul_basic_E8 :
    E8GramInv.submatrix FourNullLinks.bourbakiToE8idx FourNullLinks.bourbakiToE8idx *
      Physics.E8.Basic.E8 = 1 := by
  decide +kernel

end Physics.SpaceTime.ComplementSpannedByLinks
