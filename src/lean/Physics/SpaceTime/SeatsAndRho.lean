import Mathlib
import Physics.SpaceTime.RowOfSeven

/-!
# The row of `d + 4` seats and `ρ = w - d τ₄`

**Records:** CRY-983
**Shows:**
- **General `d` (`E_{d+9}`, covering `d = 1..7`):** given an orthonormal row `E : Fin (d + 4) → V` and `ρ : V` orthogonal to every `E a` with `⟨ρ, ρ⟩ = -d`, for any `(d + 1)`-subset `S ⊆ Fin (d + 4)`, the vectors `n_{S,a} = (∑ b ∈ S, E b) + ρ - E a` (`a ∈ S`) have Gram matrix `δ_{ab} - 1` (`1 - J`), are orthogonal to.
- **Concrete `d = 3` (`E12` via `RowOfSeven`):**
- `RowOfSeven.E` is orthonormal on `7` seats; `RowOfSeven.nu = wLinkQ - 3 • τ₄` is orthogonal to `E_1..E_7` with `⟨nu, nu⟩ = -3` and `τ₄ = E_4 + E_5 + E_6 + E_7 + nu`.
- There are `35` four-element subsets `S ⊆ Fin 7` (`row_cuts_card`), and for every such `S` and `a, c ∈ S`, `linkVec S a = (∑ b ∈ S, E b) + nu - E a` satisfies `pairQ12B (linkVec S a) (linkVec S c) = (if a = c then 1 else 0) - 1` (`1 - J`), matching `RowOfSeven.nLinkQ` on `{3, 4, 5, 6}`, and is orthogonal to `∑ b, E b +.
**Does not show:**
- E12 Cartan matrix and Bourbaki node order (`RowOfSeven.G12`, `RowOfSeven.E`, `RowOfSeven.nu`).
- Explicit embeddings of `E10..E16` Cartan matrices for `d ≠ 3` (the general theorem assumes the orthonormal `(d + 4)`-row and orthogonal `ρ` of norm `-d`).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.SeatsAndRho

open Physics.SpaceTime.FourCopiesAndFourLinks (tau)
open Physics.SpaceTime.RowOfSeven

section GeneralD

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Helper: pairing a sum over orthonormal vectors `E` with `E a` (`a ∈ S`) gives `1`. -/
theorem sum_pair_seat (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) {n : ℕ} (E : Fin n → V)
    (hE : ∀ x y, B (E x) (E y) = if x = y then 1 else 0)
    (S : Finset (Fin n)) {a : Fin n} (ha : a ∈ S) :
    B (∑ b ∈ S, E b) (E a) = 1 := by
  rw [map_sum, LinearMap.sum_apply]
  trans ∑ b ∈ S, (if b = a then (1 : ℚ) else 0)
  · exact Finset.sum_congr rfl fun b _ => hE b a
  · simp [ha]

/-- Helper: pairing `E a` (`a ∈ S`) with a sum over orthonormal vectors `E` gives `1`. -/
theorem seat_pair_sum (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) {n : ℕ} (E : Fin n → V)
    (hE : ∀ x y, B (E x) (E y) = if x = y then 1 else 0)
    (S : Finset (Fin n)) {a : Fin n} (ha : a ∈ S) :
    B (E a) (∑ b ∈ S, E b) = 1 := by
  rw [map_sum]
  trans ∑ b ∈ S, (if a = b then (1 : ℚ) else 0)
  · exact Finset.sum_congr rfl fun b _ => hE a b
  · simp [ha]

/-- Helper: pairing the sum `∑ b ∈ S, E b` with itself equals `(S.card : ℚ)`. -/
theorem sum_pair_sum (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) {n : ℕ} (E : Fin n → V)
    (hE : ∀ x y, B (E x) (E y) = if x = y then 1 else 0)
    (S : Finset (Fin n)) :
    B (∑ b ∈ S, E b) (∑ b ∈ S, E b) = (S.card : ℚ) := by
  rw [map_sum]
  trans ∑ b ∈ S, (1 : ℚ)
  · exact Finset.sum_congr rfl fun b hb => sum_pair_seat B E hE S hb
  · simp

/-- General `d` identity (`d = 1..7`, `E10..E16`): if `E : Fin (d + 4) → V` is orthonormal
and `rho` is orthogonal to every `E b` with `B rho rho = -(d : ℚ)`, then for any
`(d + 1)`-subset `S`, `n_{S,a} = (∑ b ∈ S, E b) + rho - E a` has Gram matrix `1 - J`
(`δ_{ac} - 1`). -/
theorem gram_links_general (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (d : ℕ) (E : Fin (d + 4) → V) (rho : V)
    (hE : ∀ x y, B (E x) (E y) = if x = y then 1 else 0)
    (hOrthL : ∀ x, B rho (E x) = 0)
    (hOrthR : ∀ x, B (E x) rho = 0)
    (hNorm : B rho rho = -(d : ℚ))
    (S : Finset (Fin (d + 4))) (hCard : S.card = d + 1)
    {a c : Fin (d + 4)} (ha : a ∈ S) (hc : c ∈ S) :
    B ((∑ b ∈ S, E b) + rho - E a) ((∑ b ∈ S, E b) + rho - E c) =
      (if a = c then (1 : ℚ) else 0) - 1 := by
  let v := ∑ b ∈ S, E b
  have hvv : B v v = (d : ℚ) + 1 := by
    change B (∑ b ∈ S, E b) (∑ b ∈ S, E b) = (d : ℚ) + 1
    rw [sum_pair_sum B E hE S, hCard]
    push_cast
    ring
  have hvc : B v (E c) = 1 := sum_pair_seat B E hE S hc
  have hav : B (E a) v = 1 := seat_pair_sum B E hE S ha
  have hvr : B v rho = 0 := by
    change B (∑ b ∈ S, E b) rho = 0
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun b _ => hOrthR b
  have hrv : B rho v = 0 := by
    change B rho (∑ b ∈ S, E b) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun b _ => hOrthL b
  change B (v + rho - E a) (v + rho - E c) = _
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  rw [hvv, hvr, hvc, hrv, hNorm, hOrthL c, hav, hOrthR a, hE a c]
  ring

/-- General `d`: `rho = w_S - d • τ_{4,S}` where `τ_{4,S} = (∑ b ∈ S, E b) + rho` and
`w_S = ∑ a ∈ S, (τ_{4,S} - E a)` for any `(d + 1)`-subset `S`. -/
theorem rho_eq_w_sub_d_tau4 (d : ℕ) (E : Fin (d + 4) → V) (rho : V)
    (S : Finset (Fin (d + 4))) (hCard : S.card = d + 1) :
    let tau4S := (∑ b ∈ S, E b) + rho
    let wS := ∑ a ∈ S, (tau4S - E a)
    rho = wS - (d : ℚ) • tau4S := by
  intro tau4S wS
  have hw : wS = (d + 1 : ℚ) • tau4S - ∑ a ∈ S, E a := by
    dsimp [wS]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ S.card, hCard]
    push_cast
    rfl
  rw [hw]
  dsimp [tau4S]
  have h1 : (d + 1 : ℚ) • ((∑ b ∈ S, E b) + rho) - ∑ a ∈ S, E a -
      (d : ℚ) • ((∑ b ∈ S, E b) + rho) =
      ((d + 1 : ℚ) - (d : ℚ)) • ((∑ b ∈ S, E b) + rho) - ∑ a ∈ S, E a := by
    rw [sub_smul]; abel
  rw [h1]
  have hdiff : (d + 1 : ℚ) - (d : ℚ) = 1 := by ring
  rw [hdiff, one_smul]
  abel

/-- General `d`: every link `n_{S,a}` (`a ∈ S`, `S.card = d + 1`) is orthogonal to `(∑ b, E b) + rho`. -/
theorem link_orth_sum_row_add_rho (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (d : ℕ) (E : Fin (d + 4) → V)
    (rho : V)
    (hE : ∀ x y, B (E x) (E y) = if x = y then 1 else 0)
    (hOrthL : ∀ x, B rho (E x) = 0)
    (hOrthR : ∀ x, B (E x) rho = 0)
    (hNorm : B rho rho = -(d : ℚ))
    (S : Finset (Fin (d + 4))) (hCard : S.card = d + 1)
    {a : Fin (d + 4)} (ha : a ∈ S) :
    B ((∑ b ∈ S, E b) + rho - E a) ((∑ b : Fin (d + 4), E b) + rho) = 0 := by
  have h1 : B (∑ b ∈ S, E b) (∑ b : Fin (d + 4), E b) = (d : ℚ) + 1 := by
    conv_lhs => arg 1; rw [map_sum]
    rw [LinearMap.sum_apply]
    trans ∑ b ∈ S, (1 : ℚ)
    · exact Finset.sum_congr rfl fun b _ => seat_pair_sum B E hE Finset.univ (Finset.mem_univ b)
    · simp [hCard]
  have h2 : B (∑ b ∈ S, E b) rho = 0 := by
    rw [map_sum, LinearMap.sum_apply]; exact Finset.sum_eq_zero fun b _ => hOrthR b
  have h3 : B rho (∑ b : Fin (d + 4), E b) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun b _ => hOrthL b
  have h4 : B (E a) (∑ b : Fin (d + 4), E b) = 1 :=
    seat_pair_sum B E hE Finset.univ (Finset.mem_univ a)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  rw [h1, h2, h3, hNorm, h4, hOrthR a]
  ring

end GeneralD

section E12Case

/-- Bilinear-form wrapper for `RowOfSeven.pairQ12B`. -/
def pairBilin : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 12 → ℚ) →ₗ[ℚ] ℚ where
  toFun x :=
    { toFun := fun y => pairQ12B x y
      map_add' := fun y z => pairQ12B_add_right x y z
      map_smul' := fun c y => pairQ12B_smul_right c x y }
  map_add' x y := LinearMap.ext fun z => pairQ12B_add_left x y z
  map_smul' c x := LinearMap.ext fun z => pairQ12B_smul_left c x z

@[simp]
theorem pairBilin_apply (x y : Fin 12 → ℚ) : pairBilin x y = pairQ12B x y := rfl

/-- The link vector `n_{S,a} = (∑ b ∈ S, E b) + nu - E a` in E12 for any `S ⊆ Fin 7`. -/
def linkVec (S : Finset (Fin 7)) (a : Fin 7) : Fin 12 → ℚ :=
  (∑ b ∈ S, E b) + nu - E a

/-- Concrete count at `d = 3`: there are `35` four-element subsets of the `7` seats. -/
theorem row_cuts_card : (Finset.univ.powersetCard 4 : Finset (Finset (Fin 7))).card = 35 := by
  rw [Finset.card_powersetCard, Finset.card_fin]
  decide

/-- Concrete `d = 3` summary of the `RowOfSeven` identities: orthonormal `7`-seat row,
`nu = wLinkQ - 3 • tau₄` orthogonal to `E` with norm `-3`, and `tau₄ = E_4 + E_5 + E_6 + E_7 + nu`. -/
theorem e12_row_and_rho :
    (∀ a b : Fin 7, pairQ12B (E a) (E b) = if a = b then 1 else 0) ∧
    (nu = wLinkQ - (3 : ℚ) • embed8 (tau 3)) ∧
    (∀ a : Fin 7, pairQ12B nu (E a) = 0) ∧
    (pairQ12B nu nu = -3) ∧
    (embed8 (tau 3) = E 3 + E 4 + E 5 + E 6 + nu) :=
  ⟨E_orthonormal, rfl, nu_orth_E, nu_norm, tau4_eq_E4_7_add_nu⟩

/-- Concrete `d = 3` Gram matrix: for any `4`-element subset `S ⊆ Fin 7`, `linkVec S` has
Gram matrix `δ_{ac} - 1` (`1 - J`). -/
theorem e12_cut_gram (S : Finset (Fin 7)) (hCard : S.card = 4)
    {a c : Fin 7} (ha : a ∈ S) (hc : c ∈ S) :
    pairQ12B (linkVec S a) (linkVec S c) = (if a = c then 1 else 0) - 1 := by
  change pairBilin (linkVec S a) (linkVec S c) = _
  unfold linkVec
  exact gram_links_general pairBilin 3 E nu
    (fun x y => E_orthonormal x y)
    (fun x => nu_orth_E x)
    (fun x => by rw [pairBilin_apply, pairQ12B_symm]; exact nu_orth_E x)
    nu_norm S hCard ha hc

/-- Our standard `4`-subset `{3, 4, 5, 6}` reproduces `RowOfSeven.nLinkQ 0..3`. -/
theorem std_cut_eq_nLinkQ (j : Fin 4) :
    linkVec {3, 4, 5, 6} ⟨3 + j.val, by omega⟩ = nLinkQ j := by
  unfold linkVec
  have hsum : ∑ b ∈ ({3, 4, 5, 6} : Finset (Fin 7)), E b = E 3 + E 4 + E 5 + E 6 := by
    decide +kernel
  rw [hsum, ← tau4_eq_E4_7_add_nu, ← nLink_eq_tau4_sub_E j]

/-- Every link `linkVec S a` (`S.card = 4`, `a ∈ S`) is orthogonal to `2 u = (∑ b, E b) + nu`. -/
theorem e12_all_links_orth_two_u (S : Finset (Fin 7)) (hCard : S.card = 4)
    {a : Fin 7} (ha : a ∈ S) :
    pairQ12B (linkVec S a) ((∑ b : Fin 7, E b) + nu) = 0 := by
  change pairBilin (linkVec S a) ((∑ b : Fin 7, E b) + nu) = 0
  unfold linkVec
  exact link_orth_sum_row_add_rho pairBilin 3 E nu
    (fun x y => E_orthonormal x y)
    (fun x => nu_orth_E x)
    (fun x => by rw [pairBilin_apply, pairQ12B_symm]; exact nu_orth_E x)
    nu_norm S hCard ha

#print axioms gram_links_general
#print axioms rho_eq_w_sub_d_tau4
#print axioms e12_cut_gram
#print axioms e12_all_links_orth_two_u

end E12Case

end Physics.SpaceTime.SeatsAndRho
