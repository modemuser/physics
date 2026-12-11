import Mathlib
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.FourMeetOnFourLinks

/-!
# Twelve From Four Perpendicular `E_8` Parts (`TwelveFromFourPerpendicular`)

**Records:** CRY-1691
**Shows:**
- Proves the main results (E8inv_mul_E8lit, E8lit_mul_E8inv, E8inv_transpose, E8lit_transpose, cartanE_top_left, cartanE_symm, pairE_symm, sum_fin_split) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.TwelveFromFourPerpendicular

open Matrix
open Physics.Billiard.Ten (E8lit)
open Physics.Particles.E10126AndE11E12GravityLine (cartanE pairE)
open Physics.E8.Roof (pair)
open Physics.Tick.CountsOfARoot (Vec8)
open Physics.SpaceTime.FourMeetOnFourLinks
  (orthFourE8 chiOnLink four_meet_on_four_links)

/-- Exact integer inverse of `E8lit` (`E_8` Cartan matrix). -/
def E8inv : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![4, 5, 7, 10, 8, 6, 4, 2],
    ![5, 8, 10, 15, 12, 9, 6, 3],
    ![7, 10, 14, 20, 16, 12, 8, 4],
    ![10, 15, 20, 30, 24, 18, 12, 6],
    ![8, 12, 16, 24, 20, 15, 10, 5],
    ![6, 9, 12, 18, 15, 12, 8, 4],
    ![4, 6, 8, 12, 10, 8, 6, 3],
    ![2, 3, 4, 6, 5, 4, 3, 2]]

lemma E8inv_mul_E8lit : E8inv * E8lit = 1 := by decide
lemma E8lit_mul_E8inv : E8lit * E8inv = 1 := by decide
lemma E8inv_transpose : E8invᵀ = E8inv := by decide
lemma E8lit_transpose : E8litᵀ = E8lit := by decide

/-- Zero-pad an `E_8` vector `u : Fin 8 → ℤ` into `Fin n → ℤ` (`8 ≤ n`). -/
def pad8 (n : ℕ) (_hn : 8 ≤ n) (u : Fin 8 → ℤ) : Fin n → ℤ :=
  fun i => if h : i.1 < 8 then u ⟨i.1, h⟩ else 0

/-- Orthogonal `E_8` projection `π_8(v) := E_8⁻¹ ( (cartanE n *ᵥ v)|_{0..7} )` for `8 ≤ n`.
    Uniquely characterized by `∀ k : Fin 8, pairE n (e_k) (pad8 (π_8 v)) = pairE n (e_k) v`. -/
def piE8 (n : ℕ) (hn : 8 ≤ n) (v : Fin n → ℤ) : Fin 8 → ℤ :=
  E8inv *ᵥ (fun k : Fin 8 => (cartanE n *ᵥ v) ⟨k.1, by omega⟩)

/-- `E_8`-orthogonal complement `w(v) := v - pad8 (piE8 v)`. -/
def wPart (n : ℕ) (hn : 8 ≤ n) (v : Fin n → ℤ) : Fin n → ℤ :=
  v - pad8 n hn (piE8 n hn v)

private lemma cartanE_top_left (n : ℕ) (hn : 8 ≤ n) (i j : Fin 8) :
    cartanE n ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = E8lit i j := by
  simp only [cartanE, Matrix.of_apply]
  have hij : i.1 < 8 ∧ j.1 < 8 := ⟨i.2, j.2⟩
  rw [dif_pos hij]

lemma cartanE_symm (n : ℕ) : (cartanE n)ᵀ = cartanE n := by
  ext i j
  simp only [Matrix.transpose_apply, cartanE, Matrix.of_apply]
  by_cases hij : i.1 < 8 ∧ j.1 < 8
  · rw [dif_pos hij, dif_pos ⟨hij.2, hij.1⟩]
    exact congrFun (congrFun E8lit_transpose ⟨j.1, hij.2⟩) ⟨i.1, hij.1⟩ |>.symm
  · have hji : ¬ (j.1 < 8 ∧ i.1 < 8) := fun h => hij ⟨h.2, h.1⟩
    rw [dif_neg hij, dif_neg hji]
    by_cases heq : i = j
    · subst heq; simp
    · simp only [heq, Ne.symm heq, ↓reduceIte]
      simp only [or_comm]

lemma pairE_symm (n : ℕ) (u v : Fin n → ℤ) : pairE n u v = pairE n v u := by
  unfold pairE
  calc u ⬝ᵥ (cartanE n *ᵥ v) = (u ᵥ* cartanE n) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec]
    _ = (u ᵥ* (cartanE n)ᵀ) ⬝ᵥ v := by rw [cartanE_symm]
    _ = (cartanE n *ᵥ u) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (cartanE n *ᵥ u) := by rw [dotProduct_comm]

private lemma sum_fin_split (n : ℕ) (hn : 8 ≤ n) (f : Fin n → ℤ) :
    (∑ i : Fin n, f i) =
    (∑ k : Fin 8, f ⟨k.1, by omega⟩) + ∑ x : Fin (n - 8), f ⟨8 + x.1, by omega⟩ := by
  have h1 : ∑ i : Fin n, f i = ∑ i : Fin (8 + (n - 8)), f ⟨i.1, by omega⟩ := by
    refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [h1, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> congr 1

lemma mulVec_pad8_top (n : ℕ) (hn : 8 ≤ n) (u : Fin 8 → ℤ) (k : Fin 8) :
    (cartanE n *ᵥ pad8 n hn u) ⟨k.1, by omega⟩ = (E8lit *ᵥ u) k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_split n hn]
  have hbot : ∑ x : Fin (n - 8), cartanE n ⟨k.1, by omega⟩ ⟨8 + x.1, by omega⟩ *
      pad8 n hn u ⟨8 + x.1, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hz : pad8 n hn u ⟨8 + x.1, by omega⟩ = 0 := by unfold pad8; rw [dite_eq_right (by dsimp; omega)]
    rw [hz, mul_zero]
  rw [hbot, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cartanE_top_left n hn k j]
  have hp : pad8 n hn u ⟨j.1, by omega⟩ = u j := by
    unfold pad8; rw [dif_pos j.2]
  rw [hp]

lemma pairE_pad8_pad8 (n : ℕ) (hn : 8 ≤ n) (u₁ u₂ : Fin 8 → ℤ) :
    pairE n (pad8 n hn u₁) (pad8 n hn u₂) = pairE 8 u₁ u₂ := by
  unfold pairE dotProduct
  rw [sum_fin_split n hn]
  have hbot : ∑ x : Fin (n - 8), pad8 n hn u₁ ⟨8 + x.1, by omega⟩ *
      (cartanE n *ᵥ pad8 n hn u₂) ⟨8 + x.1, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hz : pad8 n hn u₁ ⟨8 + x.1, by omega⟩ = 0 := by unfold pad8; rw [dite_eq_right (by dsimp; omega)]
    rw [hz, zero_mul]
  rw [hbot, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp : pad8 n hn u₁ ⟨k.1, by omega⟩ = u₁ k := by unfold pad8; rw [dif_pos k.2]
  have hE : E8lit = cartanE 8 := Matrix.ext fun i j => (cartanE_top_left 8 le_rfl i j).symm
  rw [hp, mulVec_pad8_top n hn u₂ k, hE]

/-- For every `k < 8`, `(cartanE n *ᵥ wPart n hn v) ⟨k, _⟩ = 0`:
    `wPart v` is orthogonal to the entire `E_8` subspace. -/
theorem wPart_orth_top8 (n : ℕ) (hn : 8 ≤ n) (v : Fin n → ℤ) (k : Fin 8) :
    (cartanE n *ᵥ wPart n hn v) ⟨k.1, by omega⟩ = 0 := by
  unfold wPart
  rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_pad8_top n hn (piE8 n hn v) k]
  unfold piE8
  rw [Matrix.mulVec_mulVec, E8lit_mul_E8inv, Matrix.one_mulVec]
  ring

theorem pairE_pad8_wPart (n : ℕ) (hn : 8 ≤ n) (u : Fin 8 → ℤ) (v : Fin n → ℤ) :
    pairE n (pad8 n hn u) (wPart n hn v) = 0 := by
  unfold pairE dotProduct
  rw [sum_fin_split n hn]
  have h1 : ∑ k : Fin 8, pad8 n hn u ⟨k.1, by omega⟩ *
      (cartanE n *ᵥ wPart n hn v) ⟨k.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [wPart_orth_top8 n hn v k, mul_zero]
  have h2 : ∑ x : Fin (n - 8), pad8 n hn u ⟨8 + x.1, by omega⟩ *
      (cartanE n *ᵥ wPart n hn v) ⟨8 + x.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun x _ => by
      have hz : pad8 n hn u ⟨8 + x.1, by omega⟩ = 0 := by unfold pad8; rw [dite_eq_right (by dsimp; omega)]
      rw [hz, zero_mul]
  rw [h1, h2, zero_add]

/-- Orthogonal splitting `pairE n v₁ v₂ = pairE 8 (piE8 v₁) (piE8 v₂) + pairE n (wPart v₁) (wPart v₂)`. -/
theorem pairE_split_E8 (n : ℕ) (hn : 8 ≤ n) (v₁ v₂ : Fin n → ℤ) :
    pairE n v₁ v₂ = pairE 8 (piE8 n hn v₁) (piE8 n hn v₂) +
      pairE n (wPart n hn v₁) (wPart n hn v₂) := by
  have hv₁ : v₁ = pad8 n hn (piE8 n hn v₁) + wPart n hn v₁ := by unfold wPart; ext i; simp
  have hv₂ : v₂ = pad8 n hn (piE8 n hn v₂) + wPart n hn v₂ := by unfold wPart; ext i; simp
  conv_lhs => rw [hv₁, hv₂]
  unfold pairE
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have h01 : pad8 n hn (piE8 n hn v₁) ⬝ᵥ (cartanE n *ᵥ wPart n hn v₂) = 0 :=
    pairE_pad8_wPart n hn (piE8 n hn v₁) v₂
  have h10 : wPart n hn v₁ ⬝ᵥ (cartanE n *ᵥ pad8 n hn (piE8 n hn v₂)) = 0 := by
    change pairE n (wPart n hn v₁) (pad8 n hn (piE8 n hn v₂)) = 0
    rw [pairE_symm]; exact pairE_pad8_wPart n hn (piE8 n hn v₂) v₁
  have h00 : pad8 n hn (piE8 n hn v₁) ⬝ᵥ (cartanE n *ᵥ pad8 n hn (piE8 n hn v₂)) =
      pairE 8 (piE8 n hn v₁) (piE8 n hn v₂) :=
    pairE_pad8_pad8 n hn (piE8 n hn v₁) (piE8 n hn v₂)
  unfold pairE at h00
  rw [h01, h10, h00]
  ring

/-- Evenness of `E_8`: `2 ∣ pairE 8 u u` for every integer vector `u : Fin 8 → ℤ`. -/
theorem pairE8_even (u : Fin 8 → ℤ) : Even (pairE 8 u u) := by
  have he : pairE 8 u u = 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 +
      u 4 ^ 2 + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 -
      u 0 * u 2 - u 1 * u 3 - u 2 * u 3 - u 3 * u 4 -
      u 4 * u 5 - u 5 * u 6 - u 6 * u 7) := by
    unfold pairE dotProduct Matrix.mulVec
    simp only [cartanE_top_left 8 le_rfl, Fin.sum_univ_eight, E8lit, Matrix.of_apply]
    simp only [dotProduct, Fin.sum_univ_eight, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [he, two_mul]
  exact Even.add_self _

/-- `4 × 4` Gram matrix of the `E_8`-orthogonal parts `wPart n hn (v i)`. -/
def gramW (n : ℕ) (hn : 8 ≤ n) (v : Fin 4 → (Fin n → ℤ)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => pairE n (wPart n hn (v i)) (wPart n hn (v j))

/-- **Odd determinant modulo 2:** whenever `v_0..v_3` satisfy `pairE n = 2` on diag, `-1` off-diag,
    and mutually perpendicular `piE8` parts, `(gramW n hn v).det` is odd (hence nonzero). -/
theorem gramW_det_ne_zero (n : ℕ) (hn : 8 ≤ n) (v : Fin 4 → (Fin n → ℤ))
    (hd : ∀ i, pairE n (v i) (v i) = 2)
    (ho : ∀ i j, i ≠ j → pairE n (v i) (v j) = -1)
    (horth : ∀ i j, i ≠ j → pairE 8 (piE8 n hn (v i)) (piE8 n hn (v j)) = 0) :
    (gramW n hn v).det ≠ 0 := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hmod : (gramW n hn v).map f =
      Matrix.of (fun i j : Fin 4 => if i = j then (0 : ZMod 2) else 1) := by
    ext i j
    simp only [Matrix.map_apply, gramW, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hsp := pairE_split_E8 n hn (v i) (v i)
      rw [hd i] at hsp
      have hgw : pairE n (wPart n hn (v i)) (wPart n hn (v i)) =
          2 - pairE 8 (piE8 n hn (v i)) (piE8 n hn (v i)) := by linarith
      rw [hgw]
      obtain ⟨m, hm⟩ := pairE8_even (piE8 n hn (v i))
      have hm2 : (2 : ℤ) - (m + m) = 2 * (1 - m) := by ring
      rw [hm, hm2, map_mul, show f 2 = 0 from rfl, zero_mul]
    · rw [if_neg hij]
      have hsp := pairE_split_E8 n hn (v i) (v j)
      rw [ho i j hij, horth i j hij, zero_add] at hsp
      rw [← hsp, map_neg, map_one]
      decide
  have hdet2 : ((gramW n hn v).det : ZMod 2) = 1 := by
    have hmap : f (gramW n hn v).det = ((gramW n hn v).map f).det := RingHom.map_det f _
    change f (gramW n hn v).det = 1
    rw [hmap, hmod]
    decide
  intro hz
  rw [hz, Int.cast_zero] at hdet2
  exact absurd hdet2 (by decide)

/-- **Universal impossibility for `8 ≤ n < 12`:** no 4 roots with mutual products `-1` and
    mutually orthogonal `E_8` projections exist in `E_8, E_9, E_{10}, E_{11}`. -/
theorem no_four_perpendicular_lt_12 (n : ℕ) (hn : 8 ≤ n) (hn12 : n < 12)
    (v : Fin 4 → (Fin n → ℤ))
    (hd : ∀ i, pairE n (v i) (v i) = 2)
    (ho : ∀ i j, i ≠ j → pairE n (v i) (v j) = -1)
    (horth : ∀ i j, i ≠ j → pairE 8 (piE8 n hn (v i)) (piE8 n hn (v j)) = 0) :
    False := by
  have hdetZ : (gramW n hn v).det ≠ 0 := gramW_det_ne_zero n hn v hd ho horth
  let qCast : ℤ →+* ℚ := Int.castRingHom ℚ
  let C_Q : Matrix (Fin n) (Fin n) ℚ := (cartanE n).map qCast
  let E8_Q : Matrix (Fin 8) (Fin 8) ℚ := E8lit.map qCast
  let E8inv_Q : Matrix (Fin 8) (Fin 8) ℚ := E8inv.map qCast
  have hinvQ : E8inv_Q * E8_Q = 1 := by
    rw [← Matrix.map_mul, E8inv_mul_E8lit]; ext i j; by_cases h : i = j <;> simp [h, qCast, Matrix.one_apply]
  let wQ : Fin 4 → (Fin n → ℚ) := fun j i => (wPart n hn (v j) i : ℚ)
  let botQ : (Fin n → ℚ) →ₗ[ℚ] (Fin (n - 8) → ℚ) :=
    { toFun := fun y x => y ⟨8 + x.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : (Fin 4 → ℚ) →ₗ[ℚ] (Fin (n - 8) → ℚ) :=
    Fintype.linearCombination ℚ (fun j => botQ (wQ j))
  have hrank : Module.finrank ℚ (LinearMap.ker T) > 0 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    have hle : Module.finrank ℚ (LinearMap.range T) ≤ Module.finrank ℚ (Fin (n - 8) → ℚ) :=
      Submodule.finrank_le _
    have hcod : Module.finrank ℚ (Fin (n - 8) → ℚ) = n - 8 := Module.finrank_fin_fun ℚ
    have hdom : Module.finrank ℚ (Fin 4 → ℚ) = 4 := Module.finrank_fin_fun ℚ
    omega
  have hne_bot : LinearMap.ker T ≠ ⊥ := fun h => by rw [h, finrank_bot] at hrank; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rw [LinearMap.mem_ker] at hc_mem
  let y : Fin n → ℚ := ∑ j : Fin 4, c j • wQ j
  have hy_bot : ∀ x : Fin (n - 8), y ⟨8 + x.1, by omega⟩ = 0 := by
    intro x
    have h0 := congrFun hc_mem x
    simpa [T, Fintype.linearCombination_apply, y, botQ] using h0
  have hy_top_mul : ∀ k : Fin 8, (E8_Q *ᵥ (fun j : Fin 8 => y ⟨j.1, by omega⟩)) k = 0 := by
    intro k
    have hCy : (C_Q *ᵥ y) ⟨k.1, by omega⟩ = 0 := by
      simp only [y, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hwt : (cartanE n *ᵥ wPart n hn (v j)) ⟨k.1, by omega⟩ = 0 :=
        wPart_orth_top8 n hn (v j) k
      have hwtQ : (C_Q *ᵥ wQ j) ⟨k.1, by omega⟩ = 0 := by
        simp only [C_Q, Matrix.mulVec, dotProduct, Matrix.map_apply, wQ, qCast, eq_intCast]
        exact_mod_cast hwt
      rw [hwtQ, smul_zero]
    rw [← hCy]
    simp only [Matrix.mulVec, dotProduct]
    have hs : ∀ f : Fin n → ℚ,
        (∑ i : Fin n, f i) = (∑ l : Fin 8, f ⟨l.1, by omega⟩) +
          ∑ x : Fin (n - 8), f ⟨8 + x.1, by omega⟩ := by
      intro f
      have h1 : ∑ i : Fin n, f i = ∑ i : Fin (8 + (n - 8)), f ⟨i.1, by omega⟩ := by
        refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun l _ => ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [h1, Fin.sum_univ_add]
      refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun l _ => ?_ <;> congr 1
    rw [hs]
    have hbot0 : ∑ x : Fin (n - 8), C_Q ⟨k.1, by omega⟩ ⟨8 + x.1, by omega⟩ * y ⟨8 + x.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hy_bot x, mul_zero]
    rw [hbot0, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [E8_Q, C_Q, cartanE_top_left n hn k l]
  have hy_top : ∀ k : Fin 8, y ⟨k.1, by omega⟩ = 0 := by
    have hmul0 : E8_Q *ᵥ (fun j : Fin 8 => y ⟨j.1, by omega⟩) = 0 := funext hy_top_mul
    have hres := congrArg (fun u => E8inv_Q *ᵥ u) hmul0
    rw [Matrix.mulVec_mulVec, hinvQ, Matrix.one_mulVec, Matrix.mulVec_zero] at hres
    exact congrFun hres
  have hy_zero : y = 0 := by
    ext i
    by_cases hi : i.1 < 8
    · exact hy_top ⟨i.1, hi⟩
    · have hi' : i.1 - 8 < n - 8 := by omega
      have : i = ⟨8 + (i.1 - 8), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact hy_bot ⟨i.1 - 8, hi'⟩
  -- Hence (gramW_Q *ᵥ c) i = 0 for all i
  let GwQ : Matrix (Fin 4) (Fin 4) ℚ := (gramW n hn v).map qCast
  have hGc : GwQ *ᵥ c = 0 := by
    ext i
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, GwQ, Matrix.map_apply, gramW,
      Matrix.of_apply, qCast, eq_intCast]
    have hrow : ∑ j : Fin 4, ((pairE n (wPart n hn (v i)) (wPart n hn (v j)) : ℤ) : ℚ) * c j =
        (wQ i) ⬝ᵥ (C_Q *ᵥ y) := by
      simp only [y, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpQ : ((pairE n (wPart n hn (v i)) (wPart n hn (v j)) : ℤ) : ℚ) =
          wQ i ⬝ᵥ (C_Q *ᵥ wQ j) := by
        unfold pairE
        simp only [dotProduct, Matrix.mulVec, C_Q, Matrix.map_apply, wQ, qCast, eq_intCast]
        push_cast; rfl
      rw [hpQ]; ring
    rw [hrow, hy_zero, Matrix.mulVec_zero, dotProduct_zero]
  have hAdj := congrArg (fun u => GwQ.adjugate *ᵥ u) hGc
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hAdj
  have hdetQ : GwQ.det ≠ 0 := by
    have hmap : GwQ.det = ((gramW n hn v).det : ℚ) := (RingHom.map_det qCast _).symm
    rw [hmap]
    exact_mod_cast hdetZ
  have hc0 : c = 0 := (smul_eq_zero.mp hAdj).resolve_left hdetQ
  exact hc_ne hc0

/-- Pad a `Fin 12 → ℤ` vector to `Fin n → ℤ` (`12 ≤ n`) with zeros beyond coordinate `11`. -/
def pad12 (n : ℕ) (_hn : 12 ≤ n) (u : Fin 12 → ℤ) : Fin n → ℤ :=
  fun i => if h : i.1 < 12 then u ⟨i.1, h⟩ else 0

private lemma sum_fin_split12 (n : ℕ) (hn : 12 ≤ n) (f : Fin n → ℤ) :
    (∑ i : Fin n, f i) =
    (∑ k : Fin 12, f ⟨k.1, by omega⟩) + ∑ x : Fin (n - 12), f ⟨12 + x.1, by omega⟩ := by
  have h1 : ∑ i : Fin n, f i = ∑ i : Fin (12 + (n - 12)), f ⟨i.1, by omega⟩ := by
    refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun l _ => ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  rw [h1, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> congr 1

private lemma cartanE_top12 (n : ℕ) (hn : 12 ≤ n) (i j : Fin 12) :
    cartanE n ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = cartanE 12 i j := by
  simp only [cartanE, Matrix.of_apply]
  by_cases hij : i.1 < 8 ∧ j.1 < 8
  · rw [dif_pos hij, dif_pos hij]
  · rw [dif_neg hij, dif_neg hij]
    by_cases heq : i = j
    · subst heq; simp
    · have hne : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ :=
        fun h => heq (Fin.ext (by simpa using congrArg Fin.val h))
      simp [heq, hne]

lemma pairE_pad12 (n : ℕ) (hn : 12 ≤ n) (u₁ u₂ : Fin 12 → ℤ) :
    pairE n (pad12 n hn u₁) (pad12 n hn u₂) = pairE 12 u₁ u₂ := by
  unfold pairE dotProduct
  rw [sum_fin_split12 n hn]
  have hbot : ∑ x : Fin (n - 12), pad12 n hn u₁ ⟨12 + x.1, by omega⟩ *
      (cartanE n *ᵥ pad12 n hn u₂) ⟨12 + x.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun x _ => by
      have hz : pad12 n hn u₁ ⟨12 + x.1, by omega⟩ = 0 := by unfold pad12; rw [dite_eq_right (by dsimp; omega)]
      rw [hz, zero_mul]
  rw [hbot, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp1 : pad12 n hn u₁ ⟨i.1, by omega⟩ = u₁ i := by unfold pad12; rw [dif_pos i.2]
  rw [hp1]; congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_split12 n hn]
  have hbot2 : ∑ x : Fin (n - 12), cartanE n ⟨i.1, by omega⟩ ⟨12 + x.1, by omega⟩ *
      pad12 n hn u₂ ⟨12 + x.1, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun x _ => by
      have hz : pad12 n hn u₂ ⟨12 + x.1, by omega⟩ = 0 := by unfold pad12; rw [dite_eq_right (by dsimp; omega)]
      rw [hz, mul_zero]
  rw [hbot2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp2 : pad12 n hn u₂ ⟨j.1, by omega⟩ = u₂ j := by unfold pad12; rw [dif_pos j.2]
  rw [hp2, cartanE_top12 n hn i j]

private lemma piE8_pad12_chiOnLink (n : ℕ) (hn : 12 ≤ n) (j : Fin 4) :
    piE8 n (by omega) (pad12 n hn (chiOnLink 3 j (by omega))) = orthFourE8 j := by
  have htop : ∀ k : Fin 8,
      (cartanE n *ᵥ pad12 n hn (chiOnLink 3 j (by omega))) ⟨k.1, by omega⟩ =
      (E8lit *ᵥ orthFourE8 j) k := by
    intro k
    have h12 : (cartanE n *ᵥ pad12 n hn (chiOnLink 3 j (by omega))) ⟨k.1, by omega⟩ =
        (cartanE 12 *ᵥ chiOnLink 3 j (by omega)) ⟨k.1, by omega⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_split12 n hn]
      have hbot : ∑ x : Fin (n - 12), cartanE n ⟨k.1, by omega⟩ ⟨12 + x.1, by omega⟩ *
          pad12 n hn (chiOnLink 3 j (by omega)) ⟨12 + x.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have hz : pad12 n hn (chiOnLink 3 j (by omega)) ⟨12 + x.1, by omega⟩ = 0 := by
            unfold pad12; rw [dite_eq_right (by dsimp; omega)]
          rw [hz, mul_zero]
      rw [hbot, add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hp : pad12 n hn (chiOnLink 3 j (by omega)) ⟨l.1, by omega⟩ = chiOnLink 3 j (by omega) l := by
        unfold pad12; rw [dif_pos l.2]
      rw [hp, cartanE_top12 n hn ⟨k.1, by omega⟩ l]
    rw [h12]
    have hadd : (cartanE 12 *ᵥ chiOnLink 3 j (by omega)) ⟨k.1, by omega⟩ =
        (cartanE 12 *ᵥ pad8 12 (by omega) (orthFourE8 j)) ⟨k.1, by omega⟩ +
        (cartanE 12 *ᵥ Physics.SpaceTime.SpaceTimeNullLinks.nLink 3 j) ⟨k.1, by omega⟩ := by
      have hvec : chiOnLink 3 j (by omega) =
          pad8 12 (by omega) (orthFourE8 j) +
          Physics.SpaceTime.SpaceTimeNullLinks.nLink 3 j := by
        ext i; simp [chiOnLink, pad8]
      rw [hvec, Matrix.mulVec_add, Pi.add_apply]
    rw [hadd, Physics.SpaceTime.SpaceTimeNullLinks.nLink_mulVec_E8 3 j k, add_zero]
    exact mulVec_pad8_top 12 (by omega) (orthFourE8 j) k
  unfold piE8
  have hfun : (fun k : Fin 8 =>
      (cartanE n *ᵥ pad12 n hn (chiOnLink 3 j (by omega))) ⟨k.1, by omega⟩) =
      E8lit *ᵥ orthFourE8 j := funext htop
  rw [hfun, Matrix.mulVec_mulVec, E8inv_mul_E8lit, Matrix.one_mulVec]

/-- **Main biconditional (`T1`, Queue `T1`, `CRY-1619`, `B 75`):**
    For EVERY `n ≥ 8`, four vectors of squared length `2` in `E_n` with all mutual products `-1`
    whose `E_8` parts `piE8` are mutually perpendicular exist **if and only if `12 ≤ n`**. -/
theorem twelve_from_four_perpendicular (n : ℕ) (hn : 8 ≤ n) :
    (∃ v : Fin 4 → (Fin n → ℤ),
      (∀ i, pairE n (v i) (v i) = 2) ∧
      (∀ i j, i ≠ j → pairE n (v i) (v j) = -1) ∧
      (∀ i j, i ≠ j → pairE 8 (piE8 n hn (v i)) (piE8 n hn (v j)) = 0)) ↔ 12 ≤ n := by
  constructor
  · rintro ⟨v, hd, ho, horth⟩
    by_contra hn12
    exact no_four_perpendicular_lt_12 n hn (by omega) v hd ho horth
  · intro hn12
    have hm := four_meet_on_four_links
    have horth4 : ∀ i j : Fin 4, i ≠ j → pair (orthFourE8 i) (orthFourE8 j) = 0 := fun i j hij => by
      rw [hm.2.2.1 i j, if_neg hij]
    have hE8eq : ∀ u₁ u₂ : Fin 8 → ℤ, pairE 8 u₁ u₂ = pair u₁ u₂ := by
      intro u₁ u₂; unfold pairE pair
      have he : cartanE 8 = Physics.E8.Storeys.E8 := by decide
      rw [he]
    refine ⟨fun j => pad12 n hn12 (chiOnLink 3 j (by omega)), fun i => ?_, fun i j hij => ?_,
      fun i j hij => ?_⟩
    · rw [pairE_pad12]
      have hi := hm.2.2.2.1 i i
      simpa using hi
    · rw [pairE_pad12]
      have hij' := hm.2.2.2.1 i j
      rw [if_neg hij] at hij'
      simpa using hij'
    · rw [piE8_pad12_chiOnLink, piE8_pad12_chiOnLink, hE8eq]
      exact horth4 i j hij

end Physics.SpaceTime.TwelveFromFourPerpendicular
