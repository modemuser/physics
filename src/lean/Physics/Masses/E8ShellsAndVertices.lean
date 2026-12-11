import Mathlib
import Physics.E8.Roof
import Physics.Particles.ThreeAndFamilies
import Physics.Tick.TickIsThreeClocks
import Physics.Masses.TheUpTypeTableIsTheBrackets

/-!
# E8 Icosahedral Shells, Gluon-Transport Covariance, and 5-Place Cubic Vertices

**Records:** CRY-1790
**Shows:**
- Proves the main results (c8_std_pow_thirty, c8_hub_pow_thirty, S_std_sq, S_hub_sq, S_std_trace, S_hub_trace, E8_mul_S_std_symm, E8_mul_S_hub_symm) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** RealEmbeddingSigns
-/

namespace Physics.Masses.E8ShellsAndVertices

open Physics.E8.Storeys Matrix
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (c8)
open Physics.Stack.TheStoreysWeylGroups (Vec8)
open Physics.Masses.TheUpTypeTableIsTheBrackets
  (eps sgm eps_bimult_exchange_and_cocycle eps_sq eps_neg_left eps_neg_right
   sgm_root_eq_neg_one Qp Up joinRoots joinPair)

/-! ## §1 E8 → H4 + H4' 120:120 golden shell split -/

/-- Bourbaki-order `E8` Coxeter element (integer action on simple-root coordinates). -/
def c8_std : Matrix (Fin 8) (Fin 8) ℤ := !![
  0, 1, 0, -1, 1, 0, 0, 0;
  0, 0, 1, -1, 1, 0, 0, 0;
  1, 1, 0, -1, 1, 0, 0, 0;
  0, 1, 1, -1, 1, 0, 0, 0;
  0, 1, 1, -1, 0, 1, 0, 0;
  0, 1, 1, -1, 0, 0, 1, 0;
  0, 1, 1, -1, 0, 0, 0, 1;
  0, 1, 1, -1, 0, 0, 0, 0]

/-- Golden symmetric operator `c8^3 + c8^{-3}` for `c8_std`. -/
def S_std : Matrix (Fin 8) (Fin 8) ℤ := c8_std ^ 3 + c8_std ^ 27

/-- Golden symmetric operator `c8^3 + c8^{-3}` for `TickIsThreeClocks.c8`. -/
def S_hub : Matrix (Fin 8) (Fin 8) ℤ := c8 ^ 3 + c8 ^ 27

theorem c8_std_pow_thirty : c8_std ^ 30 = 1 := by decide +kernel

theorem c8_hub_pow_thirty : c8 ^ 30 = 1 := by decide +kernel

theorem S_std_sq : S_std ^ 2 = S_std + 1 := by decide +kernel

theorem S_hub_sq : S_hub ^ 2 = S_hub + 1 := by decide +kernel

theorem S_std_trace : Matrix.trace S_std = 4 := by decide +kernel

theorem S_hub_trace : Matrix.trace S_hub = 4 := by decide +kernel

theorem E8_mul_S_std_symm : (E8 * S_std)ᵀ = E8 * S_std := by decide +kernel

theorem E8_mul_S_hub_symm : (E8 * S_hub)ᵀ = E8 * S_hub := by decide +kernel

theorem rl_length : rl.length = 240 := by decide +kernel

theorem S_std_pair_values :
    ∀ r ∈ rl, pair r (S_std *ᵥ r) = 0 ∨ pair r (S_std *ᵥ r) = 2 := by
  decide +kernel

theorem S_std_shell_120_120 :
    (rl.filter (fun r => decide (pair r (S_std *ᵥ r) = 2))).length = 120 ∧
    (rl.filter (fun r => decide (pair r (S_std *ᵥ r) = 0))).length = 120 := by
  decide +kernel

theorem S_hub_pair_values :
    ∀ r ∈ rl, pair r (S_hub *ᵥ r) = 0 ∨ pair r (S_hub *ᵥ r) = 2 := by
  decide +kernel

theorem S_hub_shell_120_120 :
    (rl.filter (fun r => decide (pair r (S_hub *ᵥ r) = 2))).length = 120 ∧
    (rl.filter (fun r => decide (pair r (S_hub *ᵥ r) = 0))).length = 120 := by
  decide +kernel

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The Galois conjugate `φbar = (1 - √5) / 2`. -/
noncomputable def phibar : ℝ := (1 - Real.sqrt 5) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phi_mul_phibar : phi * phibar = -1 := by
  unfold phi phibar
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem phibar_ne_zero : phibar ≠ 0 := by
  intro h
  have hs := phi_mul_phibar
  rw [h, mul_zero] at hs
  norm_num at hs

/-- For `P_+ = (S - φbar I) / √5`, the `H4`-projected squared norm `⟨r, P_+ r⟩ = (⟨r, S r⟩ - 2 φbar)/√5`
takes ratio `φ^2` between the `⟨r, S r⟩ = 2` shell and the `⟨r, S r⟩ = 0` shell. -/
theorem golden_shell_proj_ratio :
    ((2 - 2 * phibar) / Real.sqrt 5) / ((0 - 2 * phibar) / Real.sqrt 5) = phi ^ 2 := by
  have hsqrt : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hbar : phibar ≠ 0 := phibar_ne_zero
  have hsum : phi + phibar = 1 := by unfold phi phibar; ring
  have hmul : phi * phibar = -1 := phi_mul_phibar
  have hsq : phi ^ 2 = phi + 1 := phi_sq
  field_simp [hsqrt, hbar]
  nlinarith

/-! ## §2 Universal `SU(3)_c` Chevalley gluon-transport covariance -/

private lemma E8_transpose_eq : E8ᵀ = E8 := by decide

private lemma pair_comm (u v : Vec8) : pair u v = pair v u := by
  simp only [pair, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : E8 i j = E8 j i := congr_fun (congr_fun E8_transpose_eq j) i
  rw [hij]
  ring

/-- Attaching a gluon root `g` (`pair g g = 2`, `pair a g = -1`) transports the cubic
Chevalley vertex `eps a b * sgm (-(a + b))` covariantly to `(a + g, b - g)`. -/
theorem chevalley_gluon_transport_covariant (a b g : Vec8)
    (hg : pair g g = 2) (hag : pair a g = -1) :
    eps g a * (eps (a + g) (b - g) * sgm (-((a + g) + (b - g)))) * eps (-g) b =
      eps a b * sgm (-(a + b)) := by
  have hsum : -((a + g) + (b - g)) = -(a + b) := by abel
  have hga : pair g a = -1 := by rw [pair_comm, hag]
  have hmod : pair g a % 2 ≠ 0 := by rw [hga]; decide
  have hexch := (eps_bimult_exchange_and_cocycle.2.2.1 g a)
  simp only [hmod, ↓reduceIte] at hexch
  have h1 := eps_bimult_exchange_and_cocycle.1 a g (b - g)
  have hsub : b - g = b + (-g) := sub_eq_add_neg b g
  have h2 := eps_bimult_exchange_and_cocycle.2.1 a b (-g)
  have h3 := eps_bimult_exchange_and_cocycle.2.1 g b (-g)
  have hneg_a : eps a (-g) = eps a g := eps_neg_right a g
  have hneg_b : eps (-g) b = eps g b := eps_neg_left g b
  have hsgm_g : eps g (-g) = sgm g := rfl
  have hsgm_val : sgm g = -1 := sgm_root_eq_neg_one g hg
  have hsq_b : eps g b * eps g b = 1 := eps_sq g b
  rw [hsum, h1, hsub, h2, h3, hneg_a, hneg_b, hsgm_g, hsgm_val]
  calc
    eps g a * (eps a b * eps a g * (eps g b * -1) * sgm (-(a + b))) * eps g b
      = (eps g a * eps a g) * eps a b * (eps g b * eps g b) * -1 * sgm (-(a + b)) := by ring
    _ = (-1) * eps a b * 1 * -1 * sgm (-(a + b)) := by rw [hexch, hsq_b]
    _ = eps a b * sgm (-(a + b)) := by ring

/-! ## §3 5-place cubic vertex separation (`P_ν` vs `P_0 = (4, X)`) -/

/-- `SU(5)` 5-place weight vector of a `10`-plet state at place `p`. -/
def weight10 (p : Fin 5) : Fin 5 → ℤ := Pi.single p 1

/-- `SU(5)` 5-place weight vector of a `5bar` pair at places `{p, q}`. -/
def weight5bar (p q : Fin 5) : Fin 5 → ℤ := -(Pi.single p 1 + Pi.single q 1)

theorem weight_sum_zero_iff (p q r s : Fin 5) :
    weight10 p + weight10 q + weight5bar r s = 0 ↔
      (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  constructor
  · intro h
    have heq : (Pi.single p (1 : ℤ) : Fin 5 → ℤ) + Pi.single q 1 =
        Pi.single r 1 + Pi.single s 1 := by
      ext k
      have hk := congr_fun h k
      simp only [weight10, weight5bar, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hk ⊢
      linarith
    by_cases hpr : r = p
    · subst hpr
      have hqs : (Pi.single q (1 : ℤ) : Fin 5 → ℤ) = Pi.single s 1 := add_left_cancel heq
      have hq := congr_fun hqs q
      simp only [Pi.single_apply, ↓reduceIte] at hq
      exact Or.inl ⟨rfl, by split_ifs at hq <;> simp_all⟩
    · by_cases hps : s = p
      · subst hps
        have heq' : (Pi.single s (1 : ℤ) : Fin 5 → ℤ) + Pi.single q 1 =
            Pi.single s 1 + Pi.single r 1 := by
          rw [add_comm (Pi.single s (1 : ℤ) : Fin 5 → ℤ) (Pi.single r 1)]
          exact heq
        have hqr : (Pi.single q (1 : ℤ) : Fin 5 → ℤ) = Pi.single r 1 := add_left_cancel heq'
        have hq := congr_fun hqr q
        simp only [Pi.single_apply, ↓reduceIte] at hq
        exact Or.inr ⟨rfl, by split_ifs at hq <;> simp_all⟩
      · exfalso
        have hp := congr_fun heq p
        simp only [Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hpr), Pi.single_eq_of_ne (Ne.symm hps),
          add_zero] at hp
        have hq0 : (0 : ℤ) ≤ (Pi.single q (1 : ℤ) : Fin 5 → ℤ) p := by
          by_cases hqp : p = q <;> simp [Pi.single_apply, hqp]
        omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · ext k; simp [weight10, weight5bar]
    · ext k; simp [weight10, weight5bar]; ring

/-- Two distinct active generations `p ≠ q` in `{0, 1, 2}` (`{1, 2, 3}` in 1-based places)
couple exclusively inside `{(0,1), (0,2), (1,2)}` (`P_ν`), strictly disjoint from
`P_0 = (3, 4)` (`(4, X)`). -/
theorem active_weights_couple_only_to_Pnu (p q r s : Fin 5)
    (hp : p.val < 3) (hq : q.val < 3) (hpq : p ≠ q)
    (hsum : weight10 p + weight10 q + weight5bar r s = 0) :
    r.val < 3 ∧ s.val < 3 ∧ r ≠ s ∧ ¬ ((r = 3 ∧ s = 4) ∨ (r = 4 ∧ s = 3)) := by
  rcases (weight_sum_zero_iff p q r s).mp hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hp, hq, hpq, by omega⟩
  · exact ⟨hq, hp, hpq.symm, by omega⟩

/-- The reference pair `P_0 = (3, 4)` (`(4, X)`) couples exclusively to heavy `{3, 4}`. -/
theorem P0_weight_couples_only_to_heavy (p q : Fin 5)
    (hsum : weight10 p + weight10 q + weight5bar 3 4 = 0) :
    (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) :=
  (weight_sum_zero_iff p q 3 4).mp hsum

/-- Explicit `E8` root instantiation: using the certified roots `Qp`, `Up`, and
`joinRoots` from `TheUpTypeTableIsTheBrackets`, every active up-type pair `(p, q)` with
`p ≠ q ∈ {0, 1, 2}` has `-(Qp p + Up q)` equal to one of `joinRoots 0, 1, 4` (`P_ν`)
and never `joinRoots 9` (`P_0 = (4, X)`). -/
theorem E8_active_up_pair_in_Pnu_disjoint_P0 (p q : Fin 5)
    (hp : p.val < 3) (hq : q.val < 3) (hpq : p ≠ q) :
    -(Qp p + Up q) ∈ [joinRoots 0, joinRoots 1, joinRoots 4] ∧
      -(Qp p + Up q) ≠ joinRoots 9 := by
  fin_cases p <;> fin_cases q <;>
    first
    | exact absurd hp (by decide)
    | exact absurd hq (by decide)
    | exact absurd rfl hpq
    | decide +kernel

#print axioms S_std_shell_120_120
#print axioms S_hub_shell_120_120
#print axioms golden_shell_proj_ratio
#print axioms chevalley_gluon_transport_covariant
#print axioms active_weights_couple_only_to_Pnu
#print axioms E8_active_up_pair_in_Pnu_disjoint_P0

end Physics.Masses.E8ShellsAndVertices
