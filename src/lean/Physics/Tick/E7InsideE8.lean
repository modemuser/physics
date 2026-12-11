import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.ChargeAbove

/-!
# The `E₇` root subsystem inside `E₈`

**Records:** CRY-1033
**Shows:**
- `e7Roots_card_and_decomp`: `zeroRoots` (`⟨r, γ⟩ = 0`) has `126` roots, `a1Roots` (`⟨r, γ⟩ = ±2`) has `2` roots (`±γ`), `oddRoots` (`⟨r, γ⟩` odd) has `112` roots, and `126 + 2 + 112 = 240`.
- `e7Roots_closed_refl`: for all `a, c ∈ zeroRoots`, `refR a c ∈ zeroRoots` (proved algebraically via `IsRoot E8 (refR a c)` for all `a, c` and `⟨refR a c, γ⟩ = 0`).
- `baseE7_in_e7`, `baseE7_gram_eq_E7C`, `baseE7_rank7`: explicit `7`-root base `baseE7` in `zeroRoots` whose Gram matrix equals the Bourbaki `E₇` Cartan matrix `E7C`, with `adjE7 * E7C = 2 • 1` and linear independence over `ℤ` (`rank 7`).
- `e7Roots_span_one_sign`: every `r ∈ zeroRoots` is an integer linear combination of `baseE7` with coefficients `(adjE7 *ᵥ (fun j => pair r (baseE7 j))) / 2` all of one sign (`≥ 0` or `≤ 0`).
- `weylE7_fixes_gamma`: every Weyl word `w : List (Fin 7)` in the reflections `refR (baseE7 i)` fixes `γ`.
**Does not show:**
- `E8Storeys.E8`, `ThreeAndFamilies.rl`, `ChargeAbove.BaseCert`, and `γ = (-1, -2, -2, -3, -2, -2, -1, -1)`.
- Outward order only (`DayOutFromHub.outOrder`) for the definition of `γ` as the `-1`-root of `W^15`.
- Lie-bracket identification of the `133`-dimensional centraliser algebra `e₇ ⊂ e₈` (`run 1838`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.E7InsideE8

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Particles.Families (mem_rl)
open Physics.Particles.Sixteen (pr refR)
open Physics.Tick.ChargeAbove (BaseCert base_of_cert coefs)

/-- The clock-of-two root `γ = (-1, -2, -2, -3, -2, -2, -1, -1)`. -/
def gamma : Fin 8 → ℤ := ![-1, -2, -2, -3, -2, -2, -1, -1]

/-- Covector `E8 *ᵥ γ` so `gammaCov ⬝ᵥ w = pair w gamma`. -/
def gammaCov : Fin 8 → ℤ := E8 *ᵥ gamma

def zeroRoots : List (Fin 8 → ℤ) := rl.filter fun r => decide (pair r gamma = 0)
def a1Roots : List (Fin 8 → ℤ) := rl.filter fun r => decide (pair r gamma = 2 ∨ pair r gamma = -2)
def oddRoots : List (Fin 8 → ℤ) := rl.filter fun r => decide (pair r gamma % 2 ≠ 0)

theorem e7Roots_card_and_decomp :
    zeroRoots.length = 126 ∧
    a1Roots.length = 2 ∧
    oddRoots.length = 112 ∧
    126 + 2 + 112 = 240 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

private lemma pr_eq_pair (u v : Fin 8 → ℤ) : pr u v = pair u v := rfl

private lemma pair_add_left' (u v w : Fin 8 → ℤ) :
    pair (u + v) w = pair u w + pair v w := by
  simp only [pair, add_dotProduct]

private lemma pair_smul_left' (c : ℤ) (u w : Fin 8 → ℤ) :
    pair (c • u) w = c * pair u w := by
  simp only [pair, smul_dotProduct, smul_eq_mul]

private lemma pair_comm' (u v : Fin 8 → ℤ) : pair u v = pair v u := by
  have hsym : E8ᵀ = E8 := by decide +kernel
  simp only [pair, dotProduct, Matrix.mulVec]
  calc ∑ i : Fin 8, u i * ∑ j : Fin 8, E8 i j * v j
      = ∑ i : Fin 8, ∑ j : Fin 8, u i * (E8 i j * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin 8, ∑ i : Fin 8, v j * (E8 j i * u i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hij : E8 i j = E8 j i := congrFun (congrFun hsym j) i
          rw [hij]; ring
    _ = ∑ j : Fin 8, v j * ∑ i : Fin 8, E8 j i * u i := by
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

private lemma pair_add_right' (u v w : Fin 8 → ℤ) :
    pair u (v + w) = pair u v + pair u w := by
  rw [pair_comm', pair_add_left', pair_comm' v u, pair_comm' w u]

private lemma pair_smul_right' (c : ℤ) (u w : Fin 8 → ℤ) :
    pair u (c • w) = c * pair u w := by
  rw [pair_comm', pair_smul_left', pair_comm' w u]

private lemma E8_diag_two (i : Fin 8) : E8 i i = 2 := by
  fin_cases i <;> decide

private lemma refl_E8_eq_refR (i : Fin 8) (v : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i v = refR (Pi.single i 1) v := by
  have hcol : (E8 *ᵥ v) i = pr v (Pi.single i 1) := by
    rw [pr_eq_pair, pair_comm', pair, single_dotProduct, one_mul]
  ext j
  simp only [Physics.E8.Storeys.refl, refR, hcol, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

private lemma refl_E8_invol (i : Fin 8) (v : Fin 8 → ℤ) :
    Physics.E8.Storeys.refl E8 i (Physics.E8.Storeys.refl E8 i v) = v := by
  ext j
  simp only [Physics.E8.Storeys.refl, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsi : (E8 *ᵥ Pi.single i (1 : ℤ)) i = 2 := by
    change E8 i ⬝ᵥ Pi.single i (1 : ℤ) = 2
    rw [dotProduct_single, mul_one]
    exact E8_diag_two i
  rw [hsi]
  by_cases hji : j = i
  · subst hji; simp; ring
  · simp [hji]

private lemma pr_refl_E8 (i : Fin 8) (u v : Fin 8 → ℤ) :
    pr (Physics.E8.Storeys.refl E8 i u) (Physics.E8.Storeys.refl E8 i v) = pr u v := by
  rw [pr_eq_pair, pr_eq_pair, refl_E8_eq_refR, refl_E8_eq_refR]
  have h1 : pair (Pi.single i 1) (Pi.single i 1) = 2 := by
    fin_cases i <;> decide
  have h_aux : ∀ a b : Fin 8 → ℤ,
      pair (a - pr a (Pi.single i 1) • Pi.single i 1) (b - pr b (Pi.single i 1) • Pi.single i 1) = pair a b := by
    intro a b
    rw [sub_eq_add_neg, sub_eq_add_neg, pair_add_left', pair_add_right', pair_add_right']
    have hna : ∀ x y : Fin 8 → ℤ, pair (-x) y = -pair x y := fun x y => by
      have : -x = (-1 : ℤ) • x := by simp
      rw [this, pair_smul_left']; ring
    have hnb : ∀ x y : Fin 8 → ℤ, pair x (-y) = -pair x y := fun x y => by
      have : -y = (-1 : ℤ) • y := by simp
      rw [this, pair_smul_right']; ring
    rw [hna, hnb, hnb, hna]
    simp only [pair_smul_left', pair_smul_right', pr_eq_pair]
    rw [h1, pair_comm' (Pi.single i 1) b]
    ring
  exact h_aux u v

private lemma refR_refl_E8 (i : Fin 8) (u c : Fin 8 → ℤ) :
    refR (Physics.E8.Storeys.refl E8 i u) c = Physics.E8.Storeys.refl E8 i (refR u (Physics.E8.Storeys.refl E8 i c)) := by
  have h1 : pr c (Physics.E8.Storeys.refl E8 i u) = pr (Physics.E8.Storeys.refl E8 i c) u := by
    calc pr c (Physics.E8.Storeys.refl E8 i u) = pr (Physics.E8.Storeys.refl E8 i (Physics.E8.Storeys.refl E8 i c)) (Physics.E8.Storeys.refl E8 i u) := by
          rw [refl_E8_invol]
      _ = pr (Physics.E8.Storeys.refl E8 i c) u := pr_refl_E8 i (Physics.E8.Storeys.refl E8 i c) u
  have hlin : Physics.E8.Storeys.refl E8 i (refR u (Physics.E8.Storeys.refl E8 i c)) =
      Physics.E8.Storeys.refl E8 i (Physics.E8.Storeys.refl E8 i c) - pr (Physics.E8.Storeys.refl E8 i c) u • Physics.E8.Storeys.refl E8 i u := by
    ext j
    simp only [refR, Physics.E8.Storeys.refl, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin, refl_E8_invol, refR, h1]

private theorem isRoot_refR {a c : Fin 8 → ℤ} (ha : IsRoot E8 a) (hc : IsRoot E8 c) :
    IsRoot E8 (refR a c) := by
  induction ha generalizing c with
  | simple i =>
    rw [← refl_E8_eq_refR]
    exact IsRoot.refl i hc
  | refl i hu ih =>
    rw [refR_refl_E8]
    exact IsRoot.refl i (ih (IsRoot.refl i hc))

private lemma gammaCov_dot (v : Fin 8 → ℤ) : gammaCov ⬝ᵥ v = pair v gamma := by
  rw [gammaCov, dotProduct_comm]
  rfl

private lemma mem_zeroRoots_iff (v : Fin 8 → ℤ) :
    v ∈ zeroRoots ↔ v ∈ rl ∧ pair v gamma = 0 := by
  simp [zeroRoots]

/-- `zeroRoots` is closed under reflection in any of its own members. -/
theorem e7Roots_closed_refl (a : Fin 8 → ℤ) (ha : a ∈ zeroRoots)
    (c : Fin 8 → ℤ) (hc : c ∈ zeroRoots) :
    refR a c ∈ zeroRoots := by
  rcases (mem_zeroRoots_iff a).mp ha with ⟨harl, hag⟩
  rcases (mem_zeroRoots_iff c).mp hc with ⟨hcrl, hcg⟩
  rw [mem_zeroRoots_iff]
  refine ⟨?_, ?_⟩
  · exact mem_rl.1 (isRoot_refR (mem_rl.2 harl) (mem_rl.2 hcrl))
  · unfold refR
    rw [sub_eq_add_neg, pair_add_left']
    have hn : pair (-(pr c a • a)) gamma = -(pr c a * pair a gamma) := by
      have : -(pr c a • a) = (-pr c a) • a := by simp
      rw [this, pair_smul_left']; ring
    rw [hn, hcg, hag]
    ring

/-- Explicit seven-root base of the `126`-root `E₇` subsystem in Bourbaki order. -/
def baseE7 : Fin 7 → Fin 8 → ℤ
  | 0 => ![0, 0, 0, 0, 0, 1, 1, 0]
  | 1 => ![1, 0, 0, 0, 0, 0, 0, 0]
  | 2 => ![0, 1, 0, 1, 1, 0, 0, 0]
  | 3 => ![0, 0, 1, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 1, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 1, 1, 0, 0]
  | 6 => ![0, 0, 0, 0, 0, 0, 1, 1]

/-- Bourbaki `E₇` Cartan matrix (`7 × 7`). -/
def E7C : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0;
      0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0, -1,  2]

/-- Adjugate matrix of `E7C` (`adjE7 * E7C = 2 • 1`). -/
def adjE7 : Fin 7 → Fin 7 → ℤ
  | 0 => ![4, 4, 6, 8, 6, 4, 2]
  | 1 => ![4, 7, 8, 12, 9, 6, 3]
  | 2 => ![6, 8, 12, 16, 12, 8, 4]
  | 3 => ![8, 12, 16, 24, 18, 12, 6]
  | 4 => ![6, 9, 12, 18, 15, 10, 5]
  | 5 => ![4, 6, 8, 12, 10, 8, 4]
  | 6 => ![2, 3, 4, 6, 5, 4, 3]

theorem baseE7_in_e7 (i : Fin 7) : baseE7 i ∈ zeroRoots := by
  fin_cases i <;> decide +kernel

theorem baseE7_gram_eq_E7C :
    Matrix.of (fun i j : Fin 7 => pair (baseE7 i) (baseE7 j)) = E7C := by
  decide +kernel

private theorem e7_base_cert : BaseCert gammaCov baseE7 adjE7 2 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro i k
    fin_cases i <;> fin_cases k <;> decide
  · have hall : (rl.all fun w =>
        decide (gammaCov ⬝ᵥ w = 0 →
          (∑ i : Fin 7, coefs baseE7 adjE7 2 w i • baseE7 i = w) ∧
          ((∀ i : Fin 7, 0 ≤ coefs baseE7 adjE7 2 w i) ∨
           (∀ i : Fin 7, coefs baseE7 adjE7 2 w i ≤ 0)))) = true := by
      decide +kernel
    intro w hw h0
    exact of_decide_eq_true (List.all_eq_true.mp hall w hw) h0

theorem baseE7_rank7 (c : Fin 7 → ℤ) (hc : ∑ i, c i • baseE7 i = 0) : c = 0 :=
  (base_of_cert e7_base_cert).2.1 c hc

theorem e7Roots_span_one_sign (r : Fin 8 → ℤ) (hr : r ∈ zeroRoots) :
    let c := coefs baseE7 adjE7 2 r
    (∑ i : Fin 7, c i • baseE7 i = r) ∧ ((∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)) := by
  rcases (mem_zeroRoots_iff r).mp hr with ⟨hrrl, hrg⟩
  have hcov : gammaCov ⬝ᵥ r = 0 := by rw [gammaCov_dot, hrg]
  exact (e7_base_cert.2.2.2 r hrrl hcov)

/-- Apply a Weyl word in `baseE7` reflections to a vector. -/
def applyWeylE7 : List (Fin 7) → (Fin 8 → ℤ) → (Fin 8 → ℤ)
  | [], v => v
  | i :: rest, v => refR (baseE7 i) (applyWeylE7 rest v)

theorem weylE7_fixes_gamma (w : List (Fin 7)) : applyWeylE7 w gamma = gamma := by
  induction w with
  | nil => rfl
  | cons i rest ih =>
    simp only [applyWeylE7, ih]
    have hgi : pr gamma (baseE7 i) = 0 := by
      fin_cases i <;> decide
    simp [refR, hgi]

#print axioms e7Roots_card_and_decomp
#print axioms e7Roots_closed_refl
#print axioms baseE7_in_e7
#print axioms baseE7_gram_eq_E7C
#print axioms baseE7_rank7
#print axioms e7Roots_span_one_sign
#print axioms weylE7_fixes_gamma

end Physics.Tick.E7InsideE8
