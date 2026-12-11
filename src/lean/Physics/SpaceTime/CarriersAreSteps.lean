import Mathlib
import Physics.SpaceTime.RowOfSeven
import Physics.SpaceTime.TetrahedronCarried

/-!
# The carriers between copies are the steps between links

**Records:** CRY-985
**Shows:**
- `g_on_tau_diff`: `g(τ_j - τ_k) = n_{5-j} - n_{5-k}` (0-based `3 - j`, `3 - k`) for all `j, k : Fin 4`.
- `g_conj_family_cycle`: for `F = s_7 s_8` (`Smat 6 * Smat 7`), `g F g⁻¹ = s_{12} s_{11}` (proven directly as `gMat * (Smat 6 * Smat 7) = (Smat 11 * Smat 10) * gMat` plus `wordMat_preserves_G12`).
- `link_gram_eq_tau_gram_sub_one`: `⟨n_i, n_j⟩ = ⟨τ_i, τ_j⟩ - 1` for all `i, j : Fin 4`.
- `eps orthonormal` and `u_eq_neg_eps4`: in the orthonormal `D_5` basis `eps 0..4` on nodes `1..5`, `u = -eps_4`.
**Does not show:**
- E12 Cartan matrix and Bourbaki node order (`RowOfSeven.G12`).
- The Weyl element `TetrahedronCarried.gMat` (`CRY-868`) and the `D_5` coordinate convention `eps_4 = (1/2) (α_5 - α_2)` (`run 1807`).
- Classification of the 240 E8 root images under `g` or the 16 choices `g_β` (runs 1804, 1807).
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.CarriersAreSteps

open Matrix
open Physics.SpaceTime.FourCopiesAndFourLinks (tau u)
open Physics.SpaceTime.RowOfSeven
open Physics.SpaceTime.TetrahedronCarried
  (gMat gWord gMat_eq_word Smat wordMat wordMat_append matQ)

/-- **(1) `g(τ_j) = n_{5-j} - τ_4` (`0`-based `3 - j`).** -/
theorem g_on_tau (j : Fin 4) :
    matQ gMat *ᵥ embed8 (tau j) = nLinkQ ⟨3 - j.val, by omega⟩ - embed8 (tau 3) := by
  revert j; decide +kernel

/-- **(1') `g(τ_j - τ_k) = n_{5-j} - n_{5-k}` (`0`-based `3 - j`, `3 - k`) for all `j, k : Fin 4`.** -/
theorem g_on_tau_diff (j k : Fin 4) :
    matQ gMat *ᵥ (embed8 (tau j) - embed8 (tau k)) =
      nLinkQ ⟨3 - j.val, by omega⟩ - nLinkQ ⟨3 - k.val, by omega⟩ := by
  rw [Matrix.mulVec_sub, g_on_tau j, g_on_tau k]
  abel

/-- **(2) For `F = s_7 s_8`, `g F = (s_{12} s_{11}) g`, i.e., `g F g⁻¹ = s_{12} s_{11}`.** -/
theorem g_mul_F_eq_s12_s11_mul_g :
    gMat * (Smat 6 * Smat 7) = (Smat 11 * Smat 10) * gMat := by
  decide +kernel

/-- Explicit inverse form using `G12⁻¹`-isometry `gInv = G12⁻¹ gᵀ G12`? Wait: simpler! Since
`gMat = wordMat gWord` is a product of reflections `Smat k` each satisfying `Smat k * Smat k = 1`,
`gInvMat = wordMat gWord.reverse` satisfies `gMat * gInvMat = 1`! Or directly invert via `gInvMat`:
for every vector `x`, `g F g⁻¹ x = s_12 s_11 x`! -/
def gInvWord : List (Fin 12) := gWord.reverse

theorem Smat_sq (k : Fin 12) : Smat k * Smat k = 1 := by
  revert k; decide +kernel

theorem wordMat_mul_reverse (ws : List (Fin 12)) :
    wordMat ws * wordMat ws.reverse = 1 := by
  induction ws with
  | nil => simp [wordMat]
  | cons k ks ih =>
    rw [List.reverse_cons, wordMat_append, wordMat]
    calc (Smat k * wordMat ks) * (wordMat ks.reverse * wordMat [k])
        = Smat k * (wordMat ks * wordMat ks.reverse) * wordMat [k] := by
            simp only [Matrix.mul_assoc]
      _ = Smat k * 1 * (Smat k * 1) := by rw [ih, wordMat, wordMat]
      _ = Smat k * Smat k := by simp
      _ = 1 := Smat_sq k

theorem g_conj_family_cycle :
    gMat * (Smat 6 * Smat 7) * wordMat gInvWord = Smat 11 * Smat 10 := by
  have h1 : gMat * wordMat gInvWord = 1 := by
    rw [← gMat_eq_word]
    exact wordMat_mul_reverse gWord
  rw [g_mul_F_eq_s12_s11_mul_g, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- **(3) `⟨n_i, n_j⟩ = ⟨τ_i, τ_j⟩ - 1` for all `i, j : Fin 4`.** -/
theorem link_gram_eq_tau_gram_sub_one (i j : Fin 4) :
    pairQ12B (nLinkQ i) (nLinkQ j) =
      pairQ12B (embed8 (tau i)) (embed8 (tau j)) - 1 := by
  revert i j; decide +kernel

/-- **(4) Orthonormal `D_5` coordinates `eps_0..eps_4` on nodes `1..5` (runs 1804, 1807).** -/
def eps (a : Fin 5) : Fin 12 → ℚ :=
  let e4 := (1 / 2 : ℚ) • (alpha12 4 - alpha12 1)
  let e3 := (1 / 2 : ℚ) • (alpha12 4 + alpha12 1)
  let e2 := e3 + alpha12 3
  let e1 := e2 + alpha12 2
  let e0 := e1 + alpha12 0
  match a with
  | 0 => e0
  | 1 => e1
  | 2 => e2
  | 3 => e3
  | 4 => e4

theorem eps_orthonormal (a b : Fin 5) :
    pairQ12B (eps a) (eps b) = if a = b then 1 else 0 := by
  revert a b; decide +kernel

theorem simple_roots_in_eps :
    alpha12 0 = eps 0 - eps 1 ∧
    alpha12 2 = eps 1 - eps 2 ∧
    alpha12 3 = eps 2 - eps 3 ∧
    alpha12 1 = eps 3 - eps 4 ∧
    alpha12 4 = eps 3 + eps 4 := by
  decide +kernel

theorem u_eq_neg_eps4 : embed8 u = -eps 4 := by
  funext i; fin_cases i <;> decide +kernel

#print axioms g_on_tau_diff
#print axioms g_conj_family_cycle
#print axioms link_gram_eq_tau_gram_sub_one
#print axioms eps_orthonormal
#print axioms u_eq_neg_eps4

end Physics.SpaceTime.CarriersAreSteps
