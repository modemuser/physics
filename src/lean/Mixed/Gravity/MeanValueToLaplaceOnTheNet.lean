import Mathlib
import Physics.SpaceTime.TwoTimes
import Physics.SpaceTime.KinematicsOnTheWalk
import Physics.Gravity.CountsAreWalkers
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.WaveEquationOnLinks
import Physics.SpaceTime.RuleInTimeOnLinks
import Mixed.Gravity.GravityPremisesOnTheTower

/-!
# From the model's 8-neighbour mean-value property to Laplace's equation

**Records:** CRY-750
**Shows:**
- Geometry of the model's four link space directions `WE.s` (`= TT.sv`):
- `s_eq_sv`: `WE.s = TT.sv` and `WE.xx w = fun a => TT.x (fun i => (w i : ℝ)) a`.
- `s_sum_mul`: `∑ i : Fin 4, WE.s i a * WE.s i b = if a = b then 1 else 0` (`δ^{ab}`).
- `norm s`: `‖WE.s i‖ = 1 / 2` (from `KW.link_space_step`), and `xx_step_add`, `xx_step_sub`: `WE.xx (w ± DR.e i) = WE.xx w ± WE.s i` for `w : Fin 4 → ℤ`.
- Directional derivatives and the continuum Laplacian (`secondDirDeriv`, `laplacian`, new explicit calculus definitions on `U : (Fin 3 → ℝ) → ℝ`):
**Does not show:**
- `hU : ContDiff ℝ 4 U`: `U` is four times continuously differentiable on `ℝ³`.
- `hR : 0 ≤ R`: radius bound on `|h|` for the uniform `O(h⁴)` constant `C`.
- In the stationary-counts implication: `CAW.Balance (GP.nbT n) (GP.revT n) f` and the reading hypothesis identifying `CAW.count f` at `v` and its 8 neighbours with `U` at `x` and `x ± h • WE.s i`.
- That stationary counts on a finite periodic box `Fin 4 → ZMod n` realise arbitrarily small spacings `h → 0` without taking `n → ∞` or rescaling; that a smooth `U` is generated from link counts on `ℝ³`; Poisson source terms or `E12` dynamics.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Gravity.MeanValueToLaplaceOnTheNet

open Real Filter Topology Finset Metric
open scoped Interval
open Physics.SpaceTime.TwoTimes
open Physics.SpaceTime.KinematicsOnTheWalk
open Physics.Gravity.CountsAreWalkers
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.WaveEquationOnLinks
open Physics.SpaceTime.RuleInTimeOnLinks
open Mixed.Gravity.GravityPremisesOnTheTower

namespace WE
  export Physics.SpaceTime.WaveEquationOnLinks (s xx)
end WE

namespace TT
  export Physics.SpaceTime.TwoTimes (sv x sum_s s_dot)
end TT

namespace KW
  export Physics.SpaceTime.KinematicsOnTheWalk (link_space_step)
end KW

namespace CAW
  export Physics.Gravity.CountsAreWalkers (Balance count)
end CAW

namespace GP
  export Mixed.Gravity.GravityPremisesOnTheTower (Dir nbT revT tower_mean_value)
end GP

namespace DR
  export Physics.SpaceTime.DispersionFromRule (e)
end DR

namespace RT
  export Physics.SpaceTime.RuleInTimeOnLinks (Place ei step tower_deg)
end RT

/-- Second directional derivative of `U : (Fin 3 → ℝ) → ℝ` at `x` along `v`. -/
noncomputable def secondDirDeriv (U : (Fin 3 → ℝ) → ℝ) (x v : Fin 3 → ℝ) : ℝ :=
  iteratedDeriv 2 (fun t : ℝ => U (x + t • v)) 0

/-- Continuum 3D Laplacian `∇² U = ∑ a : Fin 3, ∂_a² U`. -/
noncomputable def laplacian (U : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, deriv (fun s : ℝ => deriv (fun r : ℝ => U (Function.update x a r)) s) (x a)

/-! ### 1. Geometry of `WE.s` and `WE.xx` -/

lemma s_eq_sv : WE.s = TT.sv := rfl

lemma xx_eq_TT_x (w : Fin 4 → ℤ) :
    WE.xx w = fun a => TT.x (fun i => (w i : ℝ)) a := rfl

/-- The four link space directions resolve the 3D spatial identity: `∑ i, s_i^a s_i^b = δ^{ab}`. -/
theorem s_sum_mul (a b : Fin 3) :
    ∑ i : Fin 4, WE.s i a * WE.s i b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [WE.s, Fin.sum_univ_four] <;> norm_num

/-- Each link step vector `WE.s i` has sup-norm `1 / 2` in `Fin 3 → ℝ`. -/
lemma norm_s (i : Fin 4) : ‖WE.s i‖ = 1 / 2 := by
  rw [Pi.norm_def]
  have hstep : ∀ a : Fin 3, ‖WE.s i a‖ = (1 / 2 : ℝ) := fun a => by
    rw [Real.norm_eq_abs, s_eq_sv]
    exact KW.link_space_step i a
  have hsup : (Finset.univ : Finset (Fin 3)).sup (fun a => ‖WE.s i a‖₊) = (1 / 2 : NNReal) := by
    apply le_antisymm
    · refine Finset.sup_le (fun a _ => ?_)
      rw [← NNReal.coe_le_coe, coe_nnnorm, hstep a]
      norm_num
    · have h0 := Finset.le_sup (f := fun a : Fin 3 => ‖WE.s i a‖₊) (Finset.mem_univ (0 : Fin 3))
      rw [← NNReal.coe_le_coe] at h0 ⊢
      simpa [hstep 0] using h0
  rw [hsup]
  norm_num

/-- Stepping forward along link `i` in `ℤ⁴` shifts `WE.xx` by `+ WE.s i`. -/
theorem xx_step_add (w : Fin 4 → ℤ) (i : Fin 4) :
    WE.xx (w + DR.e i) = WE.xx w + WE.s i := by
  ext a
  simp only [WE.xx, Pi.add_apply]
  have hsum : ∀ j : Fin 4, ((w j + DR.e i j : ℤ) : ℝ) * WE.s j a =
      (w j : ℝ) * WE.s j a + (if j = i then WE.s i a else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [DR.e]; ring
    · simp [DR.e, hji]
  simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Stepping backward along link `i` in `ℤ⁴` shifts `WE.xx` by `- WE.s i`. -/
theorem xx_step_sub (w : Fin 4 → ℤ) (i : Fin 4) :
    WE.xx (w - DR.e i) = WE.xx w - WE.s i := by
  ext a
  simp only [WE.xx, Pi.sub_apply]
  have hsum : ∀ j : Fin 4, ((w j - DR.e i j : ℤ) : ℝ) * WE.s j a =
      (w j : ℝ) * WE.s j a - (if j = i then WE.s i a else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [DR.e]; ring
    · simp [DR.e, hji]
  simp_rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### 2. Iterated directional derivatives and the Laplacian -/

private lemma iteratedDeriv_add_smul {k : ℕ} {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ k U)
    (x v : Fin 3 → ℝ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => U (x + s • v)) t =
      iteratedFDeriv ℝ k U (x + t • v) (fun _ => v) := by
  induction k generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hUk : ContDiff ℝ k U := hU.of_le (by exact_mod_cast Nat.le_succ k)
    have hfun : iteratedDeriv k (fun s : ℝ => U (x + s • v)) =
        fun s : ℝ => iteratedFDeriv ℝ k U (x + s • v) (fun _ => v) :=
      funext (fun s => ih hUk s)
    rw [iteratedDeriv_succ, hfun]
    exact (hU.contDiffAt).deriv_fderiv_add_smul

private def eb (a : Fin 3) : Fin 3 → ℝ := Pi.single a 1

private lemma vec_eq_sum_eb (v : Fin 3 → ℝ) :
    v = v 0 • eb 0 + (v 1 • eb 1 + v 2 • eb 2) := by
  ext a
  fin_cases a <;> simp [eb]

private lemma bilin_expand (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Fin 3 → ℝ) ℝ)
    (v : Fin 3 → ℝ) :
    B (fun _ => v) = ∑ a : Fin 3, ∑ b : Fin 3, (v a * v b) * B ![eb a, eb b] := by
  have heq : (fun _ : Fin 2 => v) = ![v, v] := by
    ext j; fin_cases j <;> rfl
  rw [heq]
  have add0 : ∀ u₁ u₂ w : Fin 3 → ℝ, B ![u₁ + u₂, w] = B ![u₁, w] + B ![u₂, w] := by
    intro u₁ u₂ w
    have h := B.map_update_add ![0, w] 0 u₁ u₂
    have h0 : Function.update ![0, w] 0 (u₁ + u₂) = ![u₁ + u₂, w] := by
      ext j; fin_cases j <;> rfl
    have h1 : Function.update ![0, w] 0 u₁ = ![u₁, w] := by
      ext j; fin_cases j <;> rfl
    have h2 : Function.update ![0, w] 0 u₂ = ![u₂, w] := by
      ext j; fin_cases j <;> rfl
    simpa [h0, h1, h2] using h
  have smul0 : ∀ c : ℝ, ∀ u w : Fin 3 → ℝ, B ![c • u, w] = c * B ![u, w] := by
    intro c u w
    have h := B.map_update_smul ![0, w] 0 c u
    have h0 : Function.update ![0, w] 0 (c • u) = ![c • u, w] := by
      ext j; fin_cases j <;> rfl
    have h1 : Function.update ![0, w] 0 u = ![u, w] := by
      ext j; fin_cases j <;> rfl
    simpa [h0, h1] using h
  have add1 : ∀ u w₁ w₂ : Fin 3 → ℝ, B ![u, w₁ + w₂] = B ![u, w₁] + B ![u, w₂] := by
    intro u w₁ w₂
    have h := B.map_update_add ![u, 0] 1 w₁ w₂
    have h0 : Function.update ![u, 0] 1 (w₁ + w₂) = ![u, w₁ + w₂] := by
      ext j; fin_cases j <;> rfl
    have h1 : Function.update ![u, 0] 1 w₁ = ![u, w₁] := by
      ext j; fin_cases j <;> rfl
    have h2 : Function.update ![u, 0] 1 w₂ = ![u, w₂] := by
      ext j; fin_cases j <;> rfl
    simpa [h0, h1, h2] using h
  have smul1 : ∀ c : ℝ, ∀ u w : Fin 3 → ℝ, B ![u, c • w] = c * B ![u, w] := by
    intro c u w
    have h := B.map_update_smul ![u, 0] 1 c w
    have h0 : Function.update ![u, 0] 1 (c • w) = ![u, c • w] := by
      ext j; fin_cases j <;> rfl
    have h1 : Function.update ![u, 0] 1 w = ![u, w] := by
      ext j; fin_cases j <;> rfl
    simpa [h0, h1] using h
  conv_lhs => rw [vec_eq_sum_eb v]
  simp only [add0, smul0, add1, smul1, Fin.sum_univ_three]
  ring

private lemma secondDirDeriv_eb_eq_d2 {U : (Fin 3 → ℝ) → ℝ} (x : Fin 3 → ℝ) (a : Fin 3) :
    secondDirDeriv U x (eb a) =
      deriv (fun s : ℝ => deriv (fun r : ℝ => U (Function.update x a r)) s) (x a) := by
  have hupd : ∀ r : ℝ, Function.update x a r = x + (r - x a) • eb a := by
    intro r; ext j
    by_cases hja : j = a
    · subst hja; simp [eb]
    · simp [eb, Pi.single_eq_of_ne hja, Function.update_of_ne hja]
  have hfun : (fun r : ℝ => U (Function.update x a r)) =
      fun r : ℝ => (fun t : ℝ => U (x + t • eb a)) (r - x a) := by
    ext r; rw [hupd r]
  have hid2 : iteratedDeriv 2 (fun r : ℝ => U (Function.update x a r)) (x a) =
      iteratedDeriv 2 (fun t : ℝ => U (x + t • eb a)) 0 := by
    rw [hfun]
    have hc := iteratedDeriv_comp_sub_const 2 (fun t : ℝ => U (x + t • eb a)) (x a)
    have h0 := congrFun hc (x a)
    simpa [sub_self] using h0
  rw [secondDirDeriv, ← hid2]
  simp [iteratedDeriv_succ, iteratedDeriv_zero]

/-- **Sum of second directional derivatives along `WE.s` equals the continuum Laplacian.** -/
theorem sum_secondDirDeriv_eq_laplacian {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (x : Fin 3 → ℝ) :
    ∑ i : Fin 4, secondDirDeriv U x (WE.s i) = laplacian U x := by
  have hdir : ∀ v : Fin 3 → ℝ,
      secondDirDeriv U x v =
        ∑ a : Fin 3, ∑ b : Fin 3, (v a * v b) * iteratedFDeriv ℝ 2 U x ![eb a, eb b] := by
    intro v
    unfold secondDirDeriv
    rw [iteratedDeriv_add_smul hU x v 0, zero_smul, add_zero]
    exact bilin_expand (iteratedFDeriv ℝ 2 U x) v
  have hsum : ∑ i : Fin 4, secondDirDeriv U x (WE.s i) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (∑ i : Fin 4, WE.s i a * WE.s i b) * iteratedFDeriv ℝ 2 U x ![eb a, eb b] := by
    simp_rw [hdir]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_mul]
  rw [hsum]
  simp_rw [s_sum_mul]
  unfold laplacian
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← secondDirDeriv_eb_eq_d2 x a, secondDirDeriv, iteratedDeriv_add_smul hU x (eb a) 0,
    zero_smul, add_zero]
  have heq : (fun _ : Fin 2 => eb a) = ![eb a, eb a] := by
    ext j; fin_cases j <;> rfl
  rw [heq]

/-! ### 3. 1D Taylor remainder along each direction `WE.s i` -/

/-- 1D Lagrange Taylor expansion of `U(x + h s_i) + U(x - h s_i)` along `WE.s i`. -/
theorem taylor_pair_along_s {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 4 U)
    (x : Fin 3 → ℝ) (i : Fin 4) {h M : ℝ}
    (hM : ∀ y ∈ closedBall x (|h| / 2), ‖iteratedFDeriv ℝ 4 U y‖ ≤ M) :
    |U (x + h • WE.s i) + U (x - h • WE.s i) - 2 * U x -
        h ^ 2 * secondDirDeriv U x (WE.s i)| ≤ (M / 192) * h ^ 4 := by
  by_cases hh : h = 0
  · subst hh
    simp only [zero_smul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    ring_nf
    simp
  · let g : ℝ → ℝ := fun t => U (x + t • WE.s i)
    have hg : ContDiff ℝ 4 g := by
      have haff : ContDiff ℝ 4 (fun t : ℝ => x + t • WE.s i) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      exact hU.comp haff
    have hgp := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := h) (x₀ := 0) (n := 3)
      (Ne.symm hh) hg.contDiffOn
    have hgm := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := -h) (x₀ := 0) (n := 3)
      (by simp [hh]) hg.contDiffOn
    obtain ⟨tp, htp_mem, htp_eq⟩ := hgp
    obtain ⟨tm, htm_mem, htm_eq⟩ := hgm
    have hpoly : ∀ (z : ℝ) (hz : z ≠ 0),
        taylorWithinEval g 3 (Set.uIcc 0 z) 0 z =
          g 0 + z * iteratedDeriv 1 g 0 + z ^ 2 / 2 * iteratedDeriv 2 g 0 +
            z ^ 3 / 6 * iteratedDeriv 3 g 0 := by
      intro z hz
      have hu : UniqueDiffOn ℝ (Set.uIcc 0 z) := uniqueDiffOn_uIcc hz.symm
      have hmem : (0 : ℝ) ∈ Set.uIcc 0 z := Set.left_mem_uIcc
      have hid : ∀ k : ℕ, k ≤ 3 → iteratedDerivWithin k g (Set.uIcc 0 z) 0 = iteratedDeriv k g 0 := by
        intro k hk
        refine iteratedDerivWithin_eq_iteratedDeriv hu ?_ hmem
        exact (hg.of_le (by exact_mod_cast (by omega : k ≤ 4))).contDiffAt
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [sub_zero, smul_eq_mul, hid 0 (by omega), hid 1 (by omega),
        hid 2 (by omega), hid 3 (by omega), iteratedDeriv_zero]
      norm_num [Nat.factorial]
      ring
    have hrem_eq : U (x + h • WE.s i) + U (x - h • WE.s i) - 2 * U x -
          h ^ 2 * secondDirDeriv U x (WE.s i) =
        (iteratedDeriv 4 g tp + iteratedDeriv 4 g tm) * h ^ 4 / 24 := by
      have hp1 : g h = U (x + h • WE.s i) := rfl
      have hm1 : g (-h) = U (x - h • WE.s i) := by
        simp only [g, neg_smul, ← sub_eq_add_neg]
      have h0 : g 0 = U x := by simp [g]
      have hd2 : iteratedDeriv 2 g 0 = secondDirDeriv U x (WE.s i) := rfl
      rw [← hp1, ← hm1, ← h0, ← hd2]
      have e1 : g h - taylorWithinEval g 3 (Set.uIcc 0 h) 0 h =
          iteratedDeriv 4 g tp * h ^ 4 / 24 := by
        simpa [sub_zero, Nat.factorial] using htp_eq
      have e2 : g (-h) - taylorWithinEval g 3 (Set.uIcc 0 (-h)) 0 (-h) =
          iteratedDeriv 4 g tm * h ^ 4 / 24 := by
        have h4 : (-h - 0) ^ (3 + 1) = h ^ 4 := by ring
        rw [h4] at htm_eq
        simpa [Nat.factorial] using htm_eq
      rw [hpoly h hh] at e1
      rw [hpoly (-h) (neg_ne_zero.mpr hh)] at e2
      linarith
    have hbound : ∀ t ∈ Set.uIoo 0 h ∪ Set.uIoo 0 (-h), |iteratedDeriv 4 g t| ≤ M / 16 := by
      intro t ht
      have huIoo_abs : ∀ z : ℝ, t ∈ Set.uIoo 0 z → |t| ≤ |z| := fun z hz => by
        dsimp [Set.uIoo] at hz
        obtain ⟨ht1, ht2⟩ := Set.mem_Ioo.mp hz
        rw [abs_le]
        exact ⟨le_trans (le_min (neg_nonpos.mpr (abs_nonneg z)) (neg_abs_le z)) (le_of_lt ht1),
          le_trans (le_of_lt ht2) (max_le (abs_nonneg z) (le_abs_self z))⟩
      have ht_abs : |t| ≤ |h| := by
        rcases ht with ht | ht
        · exact huIoo_abs h ht
        · simpa [abs_neg] using huIoo_abs (-h) ht
      have hy_mem : x + t • WE.s i ∈ closedBall x (|h| / 2) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_s i]
        nlinarith
      have hderiv_eq : iteratedDeriv 4 g t = iteratedFDeriv ℝ 4 U (x + t • WE.s i) (fun _ => WE.s i) :=
        iteratedDeriv_add_smul hU x (WE.s i) t
      rw [hderiv_eq, ← Real.norm_eq_abs]
      calc ‖iteratedFDeriv ℝ 4 U (x + t • WE.s i) (fun _ => WE.s i)‖
          ≤ ‖iteratedFDeriv ℝ 4 U (x + t • WE.s i)‖ * ∏ _ : Fin 4, ‖WE.s i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 4 U (x + t • WE.s i)‖ * (1 / 16 : ℝ) := by
            simp [norm_s i]; norm_num
        _ ≤ M * (1 / 16 : ℝ) := by
            have := hM (x + t • WE.s i) hy_mem
            nlinarith
        _ = M / 16 := by ring
    have hp_b := hbound tp (Or.inl htp_mem)
    have hm_b := hbound tm (Or.inr htm_mem)
    rw [hrem_eq]
    have hh4 : 0 ≤ h ^ 4 := by positivity
    calc |(iteratedDeriv 4 g tp + iteratedDeriv 4 g tm) * h ^ 4 / 24|
        = |iteratedDeriv 4 g tp + iteratedDeriv 4 g tm| * (h ^ 4 / 24) := by
          rw [abs_div, abs_mul, abs_of_nonneg hh4, abs_of_pos (by norm_num : (0 : ℝ) < 24)]; ring
      _ ≤ (|iteratedDeriv 4 g tp| + |iteratedDeriv 4 g tm|) * (h ^ 4 / 24) := by
          gcongr; exact abs_add_le _ _
      _ ≤ (M / 16 + M / 16) * (h ^ 4 / 24) := by gcongr
      _ = (M / 192) * h ^ 4 := by ring

/-! ### 4. Discrete mean value on the tower's net and continuum limit -/

/-- On the tower's net `GP.nbT`, summing `count f` over the 8 directions `GP.Dir` splits into
the four pairs `v + ei n i` and `v - ei n i`. -/
lemma sum_nbT_count_eq {n : ℕ} [NeZero n] (f : RT.Place n → GP.Dir → ℝ) (v : RT.Place n) :
    ∑ c : GP.Dir, CAW.count f (GP.nbT n v c) =
      ∑ i : Fin 4, (CAW.count f (GP.nbT n v (i, true)) + CAW.count f (GP.nbT n v (i, false))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_bool]

/-- **Mean-value property to Laplace's equation on the tower's net** (CRY-188, CRY-083, CRY-069).
For any `C⁴` field `U : (Fin 3 → ℝ) → ℝ`, point `x : Fin 3 → ℝ`, and spacing bound `R ≥ 0`:
1. The sum of second directional derivatives along the tower's four space vectors `WE.s` equals
   the continuum Laplacian `laplacian U x` (via `∑ i, WE.s i a * WE.s i b = δ^{ab}`).
2. There is a uniform `C ≥ 0` (from compactness of `closedBall x (R / 2)` and the 1D Lagrange
   Taylor remainder along each `WE.s i`) such that for all `|h| ≤ R`,
   `|(1/8) ∑_i (U(x + h s_i) + U(x - h s_i)) - U(x) - (h²/8) ∑_i secondDirDeriv U x (s_i)| ≤ C h⁴`.
3. If `f : GP.Place n → GP.Dir → ℝ` is stationary on the tower's net (`CAW.Balance`), and
   `CAW.count f` agrees with `U` at `v` and its 8 neighbours `GP.nbT n v (i, ±)` at spacing
   `h ≠ 0` (`|h| ≤ R`), then `GP.tower_mean_value` implies `|laplacian U x| ≤ 8 * C * h²`.
4. As `h → 0` (`h ≠ 0`), `(8 / h²) * ((1/8) ∑_i (U(x + h s_i) + U(x - h s_i)) - U(x)) → laplacian U x`. -/
private lemma uniform_mean_est {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 4 U)
    (x : Fin 3 → ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ R →
      |(1 / 8 : ℝ) * ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) - U x -
        (h ^ 2 / 8) * ∑ i : Fin 4, secondDirDeriv U x (WE.s i)| ≤ C * h ^ 4 := by
  have hcont : Continuous (iteratedFDeriv ℝ 4 U) := hU.continuous_iteratedFDeriv'
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x (R / 2)).exists_bound_of_continuousOn hcont.continuousOn
  set M := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ y ∈ closedBall x (R / 2), ‖iteratedFDeriv ℝ 4 U y‖ ≤ M := fun y hy =>
    le_trans (hM₀ y hy) (le_max_left M₀ 0)
  refine ⟨M / 384, by positivity, fun h hh => ?_⟩
  have hMh : ∀ y ∈ closedBall x (|h| / 2), ‖iteratedFDeriv ℝ 4 U y‖ ≤ M := fun y hy =>
    hM y (closedBall_subset_closedBall (by linarith) hy)
  have hterm : ∀ i : Fin 4,
      |U (x + h • WE.s i) + U (x - h • WE.s i) - 2 * U x -
          h ^ 2 * secondDirDeriv U x (WE.s i)| ≤ (M / 192) * h ^ 4 :=
    fun i => taylor_pair_along_s hU x i hMh
  have hsplit : (1 / 8 : ℝ) * ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) - U x -
        (h ^ 2 / 8) * ∑ i : Fin 4, secondDirDeriv U x (WE.s i) =
      (1 / 8 : ℝ) * ∑ i : Fin 4,
        (U (x + h • WE.s i) + U (x - h • WE.s i) - 2 * U x -
          h ^ 2 * secondDirDeriv U x (WE.s i)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsplit, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  calc (1 / 8 : ℝ) * |∑ i : Fin 4,
          (U (x + h • WE.s i) + U (x - h • WE.s i) - 2 * U x -
            h ^ 2 * secondDirDeriv U x (WE.s i))|
      ≤ (1 / 8 : ℝ) * ∑ i : Fin 4,
          |U (x + h • WE.s i) + U (x - h • WE.s i) - 2 * U x -
            h ^ 2 * secondDirDeriv U x (WE.s i)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / 8 : ℝ) * ∑ _i : Fin 4, ((M / 192) * h ^ 4) := by
        gcongr with i _; exact hterm i
    _ = (M / 384) * h ^ 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Mean-value property to Laplace's equation on the tower's net** (CRY-188, CRY-083, CRY-069).
For any `C⁴` field `U : (Fin 3 → ℝ) → ℝ`, point `x : Fin 3 → ℝ`, and spacing bound `R ≥ 0`:
1. The sum of second directional derivatives along the tower's four space vectors `WE.s` equals
   the continuum Laplacian `laplacian U x` (via `∑ i, WE.s i a * WE.s i b = δ^{ab}`).
2. There is a uniform `C ≥ 0` (from compactness of `closedBall x (R / 2)` and the 1D Lagrange
   Taylor remainder along each `WE.s i`) such that for all `|h| ≤ R`,
   `|(1/8) ∑_i (U(x + h s_i) + U(x - h s_i)) - U(x) - (h²/8) ∑_i secondDirDeriv U x (s_i)| ≤ C h⁴`.
3. If `f : GP.Place n → GP.Dir → ℝ` is stationary on the tower's net (`CAW.Balance`), and
   `CAW.count f` agrees with `U` at `v` and its 8 neighbours `GP.nbT n v (i, ±)` at spacing
   `h ≠ 0` (`|h| ≤ R`), then `GP.tower_mean_value` implies `|laplacian U x| ≤ 8 * C * h²`.
4. As `h → 0` (`h ≠ 0`), `(8 / h²) * ((1/8) ∑_i (U(x + h s_i) + U(x - h s_i)) - U(x)) → laplacian U x`. -/
theorem mean_value_to_laplace (U : (Fin 3 → ℝ) → ℝ) (hU : ContDiff ℝ 4 U)
    (x : Fin 3 → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    (∑ i : Fin 4, secondDirDeriv U x (WE.s i) = laplacian U x) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      (∀ h : ℝ, |h| ≤ R →
        |(1 / 8 : ℝ) * ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) - U x -
          (h ^ 2 / 8) * ∑ i : Fin 4, secondDirDeriv U x (WE.s i)| ≤ C * h ^ 4) ∧
      (∀ (n : ℕ) [NeZero n] (f : RT.Place n → GP.Dir → ℝ),
        CAW.Balance (GP.nbT n) (GP.revT n) f →
        ∀ (v : RT.Place n) (h : ℝ), h ≠ 0 → |h| ≤ R →
          CAW.count f v = U x →
          (∀ i : Fin 4,
            CAW.count f (GP.nbT n v (i, true)) = U (x + h • WE.s i) ∧
            CAW.count f (GP.nbT n v (i, false)) = U (x - h • WE.s i)) →
          |laplacian U x| ≤ 8 * C * h ^ 2)) ∧
    Tendsto (fun h : ℝ =>
      (8 / h ^ 2) * ((1 / 8 : ℝ) * ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) - U x))
      (𝓝[≠] 0) (𝓝 (laplacian U x)) := by
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by norm_num)
  have hlap : ∑ i : Fin 4, secondDirDeriv U x (WE.s i) = laplacian U x :=
    sum_secondDirDeriv_eq_laplacian hU2 x
  obtain ⟨C, hC_nonneg, h_est⟩ := uniform_mean_est hU x hR
  refine ⟨hlap, ⟨C, hC_nonneg, h_est, ?_⟩, ?_⟩
  · intro n _ f hf v h hh0 hhR hcv hnb
    have hmv : 8 * CAW.count f v = ∑ c : GP.Dir, CAW.count f (GP.nbT n v c) :=
      GP.tower_mean_value n f hf v
    rw [sum_nbT_count_eq] at hmv
    have hsumU : ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) = 8 * U x := by
      have heq : ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) =
          ∑ i : Fin 4, (CAW.count f (GP.nbT n v (i, true)) + CAW.count f (GP.nbT n v (i, false))) :=
        Finset.sum_congr rfl (fun i _ => by rw [(hnb i).1, (hnb i).2])
      rw [heq, ← hmv, hcv]
    have hbound := h_est h hhR
    rw [hsumU, hlap] at hbound
    have hsimp : (1 / 8 : ℝ) * (8 * U x) - U x - (h ^ 2 / 8) * laplacian U x =
        -(h ^ 2 / 8) * laplacian U x := by ring
    rw [hsimp, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 8)] at hbound
    have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh0
    have hmul : (h ^ 2 / 8) * |laplacian U x| ≤ (h ^ 2 / 8) * (8 * C * h ^ 2) := by
      calc (h ^ 2 / 8) * |laplacian U x| ≤ C * h ^ 4 := hbound
        _ = (h ^ 2 / 8) * (8 * C * h ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul (by positivity)
  · obtain ⟨C₁, _hC₁0, h_est₁⟩ := uniform_mean_est hU x (by norm_num : (0 : ℝ) ≤ 1)
    have h_tend_zero : Tendsto (fun h : ℝ => 8 * C₁ * h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ => 8 * C₁ * h ^ 2) (𝓝 0) (𝓝 (8 * C₁ * (0 : ℝ) ^ 2)) :=
        (continuous_const.mul (continuous_id.pow 2)).continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
    have h_diff_zero : Tendsto (fun h : ℝ =>
        (8 / h ^ 2) * ((1 / 8 : ℝ) * ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) - U x) -
          laplacian U x) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' ?_ ?_ h_tend_zero
      · exact Eventually.of_forall (fun _ => norm_nonneg _)
      · have h_ball : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ∈ Metric.ball (0 : ℝ) 1 ∩ {(0 : ℝ)}ᶜ :=
          inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)) self_mem_nhdsWithin
        filter_upwards [h_ball] with h ⟨hh1, hh0⟩
        have hh1' : |h| ≤ 1 := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh1
          exact le_of_lt hh1
        have hne : h ≠ 0 := by simpa using hh0
        have hb := h_est₁ h hh1'
        rw [hlap] at hb
        have heq : (8 / h ^ 2) * ((1 / 8 : ℝ) * ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) - U x) -
              laplacian U x =
            (8 / h ^ 2) * ((1 / 8 : ℝ) * ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) - U x -
              (h ^ 2 / 8) * laplacian U x) := by
          field_simp [hne]
        rw [Real.norm_eq_abs, heq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (sq_pos_of_ne_zero hne)]
        calc (8 / h ^ 2) * |(1 / 8 : ℝ) * ∑ i : Fin 4, (U (x + h • WE.s i) + U (x - h • WE.s i)) - U x -
                (h ^ 2 / 8) * laplacian U x|
            ≤ (8 / h ^ 2) * (C₁ * h ^ 4) := by gcongr
          _ = 8 * C₁ * h ^ 2 := by field_simp [hne]
    simpa using h_diff_zero.add_const (laplacian U x)

end Mixed.Gravity.MeanValueToLaplaceOnTheNet

#print axioms Mixed.Gravity.MeanValueToLaplaceOnTheNet.mean_value_to_laplace
