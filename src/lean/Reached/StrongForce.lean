import Mathlib
import Physics.Particles.Copy1GaugeAlgebra
import Reached.DiscreteMaxwellFCC
import Physics.Particles.WeinbergAngle

/-!
# The Strong Force (`CRY-155`): `SU(3)_c` Algebra on `copy1`, Meson & Baryon Color Singlets, Asymptotic Freedom, and `FCC12` Wilson Area Law

**Records:** CRY-155, CRY-436
**Shows:**
- Proves the main results (T3c_herm_and_trace, T3c_comm, L_su3_chev_links_L_su3_and_copy1_triplets, su3_fierz_int12, su3_fierz_complex, su3_casimir_fund, C2_3x3bar_eq, su3_3x3bar_meson_casimir_and_singlet) on the module's objects.
**Does not show:**
- Demoted back to open (30 Nov 2026 honest audit): the verified Lean proof in [Physics/Particles/Copy1GaugeAlgebra, Physics/Particles/GaugeAnomaliesAndChirality, Reached/StrongForce] is a top-down target specification (continuum GR/QFT/thermo template or put-in.
**Rests on:** none (mathematics only)
-/

namespace Reached.StrongForce

open Physics.SpaceTime Physics.Particles

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair Physics.Billiard.WebMotion
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.Particles.Copy1GaugeAlgebra
open Reached.DiscreteMaxwellFCC
open Physics.Particles.StandardModelBase
open Physics.Particles.WeinbergAngle

/-! ## §5 Strong Force `SU(3)_c`: Gell-Mann Algebra, Fierz, Color Singlets (`8+1`, `6+3bar`, Unique `1` Baryon in `27`), Asymptotic Freedom, and `FCC12` Wilson Area Law (`CRY-155`, BG §3B note 5) -/

/-- Exact integer Gell-Mann skeleton matrices `T3c_raw 0..7` on `Fin 3`. -/
def T3c_raw : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | 1 => !![0, -1, 0; 1, 0, 0; 0, 0, 0]
  | 2 => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | 3 => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | 4 => !![0, 0, -1; 0, 0, 0; 1, 0, 0]
  | 5 => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | 6 => !![0, 0, 0; 0, 0, -1; 0, 1, 0]
  | 7 => !![1, 0, 0; 0, 1, 0; 0, 0, -2]

/-- Exact `3 x 3` complex Gell-Mann generators `T3c a = (1/2) λ_a` (`su3Scale` matching `Copy1GaugeAlgebra.L_su3`). -/
noncomputable def T3c (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ :=
  su3Scale a • (T3c_raw a).map (Int.cast : ℤ → ℂ)

/-- Transparent integer structure-constant numerators matching `Copy1GaugeAlgebra.f_su3`. -/
def f_su3_q2_raw (a b c : Fin 8) : ℤ :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => 2
  | 0, 3, 6 => 1 | 0, 4, 5 => -1
  | 1, 3, 5 => 1 | 1, 4, 6 => 1
  | 2, 3, 4 => 1 | 2, 5, 6 => -1
  | _, _, _ => 0

def f_su3_q2 (a b c : Fin 8) : ℤ :=
  f_su3_q2_raw a b c + f_su3_q2_raw b c a + f_su3_q2_raw c a b -
    f_su3_q2_raw b a c - f_su3_q2_raw a c b - f_su3_q2_raw c b a

def f_su3_r2_raw (a b c : Fin 8) : ℤ :=
  match a.val, b.val, c.val with
  | 3, 4, 7 => 1 | 5, 6, 7 => 1
  | _, _, _ => 0

def f_su3_r2 (a b c : Fin 8) : ℤ :=
  f_su3_r2_raw a b c + f_su3_r2_raw b c a + f_su3_r2_raw c a b -
    f_su3_r2_raw b a c - f_su3_r2_raw a c b - f_su3_r2_raw c b a

noncomputable def f_su3_exact (a b c : Fin 8) : ℝ :=
  ((f_su3_q2 a b c : ℤ) : ℝ) / 2 + ((f_su3_r2 a b c : ℤ) : ℝ) * (Real.sqrt 3 / 2)

/-- Exact Hermiticity `(T3c a)ᴴ = T3c a` and trace orthogonality `Tr(T3c a * T3c b) = (1/2) δ_{ab}`. -/
theorem T3c_herm_and_trace (a b : Fin 8) :
    (T3c a)ᴴ = T3c a ∧
    (T3c a * T3c b).trace = if a = b then (1 / 2 : ℂ) else 0 := by
  have hT_trans : ∀ k : Fin 8, (T3c_raw k)ᵀ = if k = 1 ∨ k = 4 ∨ k = 6 then -T3c_raw k else T3c_raw k := by
    decide +kernel
  have hherm : (T3c a)ᴴ = T3c a := by
    unfold T3c
    rw [Matrix.conjTranspose_smul]
    have hct : ((T3c_raw a).map (Int.cast : ℤ → ℂ))ᴴ = ((T3c_raw a)ᵀ).map (Int.cast : ℤ → ℂ) := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hct, hT_trans a]
    fin_cases a <;> simp [su3Scale] <;> ext i j <;> simp <;> ring
  have htr_z1 : ∀ x y : Fin 8, x ≠ 7 → y ≠ 7 →
      (T3c_raw x * T3c_raw y).trace =
        if x = y then (if x = 1 ∨ x = 4 ∨ x = 6 then -2 else 2) else 0 := by
    decide +kernel
  have htr_z7a : ∀ x : Fin 8, x ≠ 7 → (T3c_raw x * T3c_raw 7).trace = 0 := by decide +kernel
  have htr_z7b : ∀ y : Fin 8, y ≠ 7 → (T3c_raw 7 * T3c_raw y).trace = 0 := by decide +kernel
  have htr_z77 : (T3c_raw 7 * T3c_raw 7).trace = 6 := by decide +kernel
  refine ⟨hherm, ?_⟩
  unfold T3c
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  have hmap_mul : (T3c_raw a).map (Int.cast : ℤ → ℂ) * (T3c_raw b).map (Int.cast : ℤ → ℂ) =
      (T3c_raw a * T3c_raw b).map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [Matrix.mul_apply]
  have htrace_map : ((T3c_raw a * T3c_raw b).map (Int.cast : ℤ → ℂ)).trace =
      ((T3c_raw a * T3c_raw b).trace : ℂ) := by
    simp [Matrix.trace]
  rw [hmap_mul, htrace_map]
  have hs3sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast h3
  by_cases ha7 : a = 7 <;> by_cases hb7 : b = 7
  · subst ha7 hb7
    rw [htr_z77, if_pos rfl]
    simp only [su3Scale, smul_eq_mul]
    push_cast
    calc ((1 / (2 * (Real.sqrt 3 : ℂ))) * ((1 / (2 * (Real.sqrt 3 : ℂ))) * (6 : ℂ)))
        = 6 / (4 * ((Real.sqrt 3 : ℂ) ^ 2)) := by ring
    _ = 6 / (4 * 3) := by rw [hs3sq]
    _ = (1 / 2 : ℂ) := by norm_num
  · subst ha7
    rw [htr_z7b b hb7, if_neg (fun h => hb7 h.symm)]
    simp
  · subst hb7
    rw [htr_z7a a ha7, if_neg ha7]
    simp
  · rw [htr_z1 a b ha7 hb7]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
      fin_cases a
      · simp [su3Scale, smul_eq_mul]
      · simp [su3Scale, smul_eq_mul]; ring_nf; simp [Complex.I_sq]; norm_num
      · simp [su3Scale, smul_eq_mul]
      · simp [su3Scale, smul_eq_mul]
      · simp [su3Scale, smul_eq_mul]; ring_nf; simp [Complex.I_sq]; norm_num
      · simp [su3Scale, smul_eq_mul]
      · simp [su3Scale, smul_eq_mul]; ring_nf; simp [Complex.I_sq]; norm_num
      · exact (ha7 rfl).elim
    · rw [if_neg hab, if_neg hab]; simp

/-- Parity flag `1` for antisymmetric Gell-Mann generators (`1, 4, 6`), `0` for symmetric ones. -/
def eSign (k : Fin 8) : ℤ := if k = 1 ∨ k = 4 ∨ k = 6 then 1 else 0

/-- Complex factor `I` for antisymmetric Gell-Mann generators (`eSign k = 1`), `1` otherwise. -/
def eC (k : Fin 8) : ℂ := if eSign k = 1 then Complex.I else 1

/-- Exact `SU(3)` Lie bracket `[T3c a, T3c b] = I • ∑ c, f_su3_exact a b c • T3c c` via pure `ℤ[i]` `decide +kernel`. -/
theorem T3c_comm (a b : Fin 8) :
    T3c a * T3c b - T3c b * T3c a = Complex.I • ∑ c : Fin 8, (f_su3_exact a b c : ℂ) • T3c c := by
  let reM : Matrix (Fin 3) (Fin 3) ℤ → Matrix (Fin 3) (Fin 3) ℤ → Matrix (Fin 3) (Fin 3) ℤ := fun X Y => X * Y - Y * X
  -- Split LHS & RHS into pure integer matrices over Z[I] and check by decide +kernel!
  have hcomm_lt7 : ∀ (x y : Fin 8), x ≠ 7 → y ≠ 7 →
      ((if eSign x + eSign y = 0 then reM (T3c_raw x) (T3c_raw y)
        else if eSign x + eSign y = 2 then -reM (T3c_raw x) (T3c_raw y) else 0) =
       (∑ c : Fin 8, (if c ≠ 7 ∧ eSign c = 1 then -f_su3_q2 x y c else 0) • T3c_raw c) ∧
       (if eSign x + eSign y = 1 then reM (T3c_raw x) (T3c_raw y) else 0) =
       ((∑ c : Fin 8, (if c ≠ 7 ∧ eSign c = 0 then f_su3_q2 x y c else 0) • T3c_raw c) +
         f_su3_r2 x y 7 • T3c_raw 7)) := by
    decide +kernel
  have hcomm_7b : ∀ (y : Fin 8), y ≠ 7 →
      (if eSign y = 0 then reM (T3c_raw 7) (T3c_raw y) else 0) =
        (∑ c : Fin 8, (if c ≠ 7 ∧ eSign c = 1 then -3 * f_su3_r2 7 y c else 0) • T3c_raw c) ∧
      (if eSign y = 1 then reM (T3c_raw 7) (T3c_raw y) else 0) =
        (∑ c : Fin 8, (if c ≠ 7 ∧ eSign c = 0 then 3 * f_su3_r2 7 y c else 0) • T3c_raw c) := by
    decide +kernel
  have hanti_q : ∀ x y z : Fin 8, f_su3_q2 y x z = -f_su3_q2 x y z := by decide +kernel
  have hanti_r : ∀ x y z : Fin 8, f_su3_r2 y x z = -f_su3_r2 x y z := by decide +kernel
  have hnz_r_lt7 : ∀ x y c : Fin 8, x ≠ 7 → y ≠ 7 → c ≠ 7 → f_su3_r2 x y c = 0 := by decide +kernel
  have hnz_q_7 : ∀ y c : Fin 8, f_su3_q2 7 y c = 0 := by decide +kernel
  have hnz_r_77 : ∀ c : Fin 8, f_su3_r2 7 7 c = 0 := by decide +kernel
  have hnz_r_7c7 : ∀ y : Fin 8, f_su3_r2 7 y 7 = 0 := by decide +kernel
  have hs3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
  have hs3sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast h3
  have hscale_eq : ∀ k : Fin 8, su3Scale k = if k = 7 then (1 / (2 * ((Real.sqrt 3 : ℝ) : ℂ))) else eC k / 2 := by
    intro k
    fin_cases k <;> simp [su3Scale, eC, eSign, div_eq_mul_inv]
  have hsum_cast : ∀ (g : Fin 8 → ℤ) (M : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ),
      ((∑ c : Fin 8, g c • M c).map (Int.cast : ℤ → ℂ)) =
        ∑ c : Fin 8, (g c : ℂ) • (M c).map (Int.cast : ℤ → ℂ) := by
    intro g M
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  have hreM_cast : ∀ x y : Fin 8,
      (reM (T3c_raw x) (T3c_raw y)).map (Int.cast : ℤ → ℂ) =
        (T3c_raw x).map (Int.cast : ℤ → ℂ) * (T3c_raw y).map (Int.cast : ℤ → ℂ) -
        (T3c_raw y).map (Int.cast : ℤ → ℂ) * (T3c_raw x).map (Int.cast : ℤ → ℂ) := by
    intro x y
    ext i j
    simp only [reM, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  have h7_case : ∀ y : Fin 8, y ≠ 7 →
      T3c 7 * T3c y - T3c y * T3c 7 = Complex.I • ∑ c : Fin 8, (f_su3_exact 7 y c : ℂ) • T3c c := by
    intro y hy
    rcases hcomm_7b y hy with ⟨h0, h1⟩
    have h0C := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) h0
    have h1C := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) h1
    rw [hsum_cast] at h0C h1C
    have hLHS : T3c 7 * T3c y - T3c y * T3c 7 =
        (1 / (4 * ((Real.sqrt 3 : ℝ) : ℂ))) •
          (eC y • (reM (T3c_raw 7) (T3c_raw y)).map (Int.cast : ℤ → ℂ)) := by
      unfold T3c
      rw [hscale_eq 7, hscale_eq y, if_pos rfl, if_neg hy, hreM_cast,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hLHS]
    have hRHS : Complex.I • ∑ c : Fin 8, (f_su3_exact 7 y c : ℂ) • T3c c =
        (1 / (4 * ((Real.sqrt 3 : ℝ) : ℂ))) •
          (Complex.I • ∑ c : Fin 8, (if c ≠ 7 then (3 * f_su3_r2 7 y c : ℂ) • (eC c • (T3c_raw c).map (Int.cast : ℤ → ℂ)) else 0)) := by
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc7 : c = 7
      · subst hc7
        simp only [f_su3_exact, hnz_q_7, hnz_r_7c7, Int.cast_zero, zero_div, zero_mul, add_zero,
          Complex.ofReal_zero, zero_smul, smul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      · simp only [ne_eq, hc7, not_false_eq_true, ↓reduceIte, f_su3_exact, hnz_q_7, Int.cast_zero, zero_div, zero_add]
        unfold T3c
        rw [hscale_eq c, if_neg hc7]
        push_cast
        simp only [smul_smul]
        congr 1
        field_simp [hs3_ne]
        ring_nf
        rw [hs3sq]
        ring
    rw [hRHS]
    congr 1
    have hes : eSign y = 0 ∨ eSign y = 1 := by
      dsimp only [eSign]; split_ifs <;> simp
    rcases hes with he0 | he1
    · have hy0 : eC y = 1 := by simp [eC, he0]
      simp only [he0, ↓reduceIte] at h0C h1C
      rw [hy0, one_smul, h0C, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc7 : c = 7
      · subst hc7; simp [eSign]
      · have hce : eSign c = 0 ∨ eSign c = 1 := by dsimp only [eSign]; split_ifs <;> simp
        rcases hce with hc0 | hc1
        · have hz_c : f_su3_r2 7 y c = 0 := by
            clear h0C hLHS hRHS
            have : ∀ yy cc : Fin 8, yy ≠ 7 → cc ≠ 7 → eSign yy = 0 → eSign cc = 0 → f_su3_r2 7 yy cc = 0 := by
              decide +kernel
            exact this y c hy hc7 he0 hc0
          simp [hc0, hz_c]
        · simp only [ne_eq, hc7, not_false_eq_true, hc1, and_self, ↓reduceIte, eC]
          simp only [smul_smul]
          congr 1
          push_cast
          ring_nf
          simp [Complex.I_sq]
    · have hy1 : eC y = Complex.I := by simp [eC, he1]
      simp only [he1, ↓reduceIte] at h0C h1C
      rw [hy1, h1C, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc7 : c = 7
      · subst hc7; simp [eSign]
      · have hce : eSign c = 0 ∨ eSign c = 1 := by dsimp only [eSign]; split_ifs <;> simp
        rcases hce with hc0 | hc1
        · simp only [ne_eq, hc7, not_false_eq_true, hc0, and_self, ↓reduceIte, eC, zero_ne_one, one_smul]
          push_cast; rfl
        · have hz_c : f_su3_r2 7 y c = 0 := by
            have : ∀ yy cc : Fin 8, yy ≠ 7 → cc ≠ 7 → eSign yy = 1 → eSign cc = 1 → f_su3_r2 7 yy cc = 0 := by
              decide +kernel
            exact this y c hy hc7 he1 hc1
          simp [hc1, hz_c]
  by_cases ha7 : a = 7 <;> by_cases hb7 : b = 7
  · subst ha7 hb7
    simp [f_su3_exact, hnz_q_7, hnz_r_77]
  · subst ha7; exact h7_case b hb7
  · subst hb7
    have h7a := h7_case a ha7
    rw [← neg_sub (T3c 7 * T3c a), h7a, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← neg_smul]
    congr 1
    rw [f_su3_exact, f_su3_exact, hanti_q a 7 c, hanti_r a 7 c]
    push_cast; ring
  · rcases hcomm_lt7 a b ha7 hb7 with ⟨hre_int, him_int⟩
    have hreC := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) hre_int
    rw [hsum_cast] at hreC
    have himC : (if eSign a + eSign b = 1 then reM (T3c_raw a) (T3c_raw b) else 0).map (Int.cast : ℤ → ℂ) =
        (∑ c : Fin 8, ((if c ≠ 7 ∧ eSign c = 0 then f_su3_q2 a b c else 0 : ℤ) : ℂ) •
          (T3c_raw c).map (Int.cast : ℤ → ℂ)) +
        (f_su3_r2 a b 7 : ℂ) • (T3c_raw 7).map (Int.cast : ℤ → ℂ) := by
      ext i j
      have hij := congrFun (congrFun him_int i) j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      exact_mod_cast hij
    have h7_add : (∑ c : Fin 8,
        (if c = 7 then (f_su3_r2 a b 7 : ℂ) • (T3c_raw 7).map (Int.cast : ℤ → ℂ) else 0)) =
        (f_su3_r2 a b 7 : ℂ) • (T3c_raw 7).map (Int.cast : ℤ → ℂ) := by
      rw [Finset.sum_eq_single (7 : Fin 8) (fun c _ hc => if_neg hc) (fun h7 => (h7 (Finset.mem_univ 7)).elim),
        if_pos rfl]
    have hsumC_lt7 : Complex.I • ∑ c : Fin 8, (f_su3_exact a b c : ℂ) • T3c c =
        (1 / 4 : ℂ) • ((((∑ c : Fin 8, ((if c ≠ 7 ∧ eSign c = 1 then -f_su3_q2 a b c else 0 : ℤ) : ℂ) •
            (T3c_raw c).map (Int.cast : ℤ → ℂ))) +
          Complex.I • ((∑ c : Fin 8, ((if c ≠ 7 ∧ eSign c = 0 then f_su3_q2 a b c else 0 : ℤ) : ℂ) •
            (T3c_raw c).map (Int.cast : ℤ → ℂ)) +
            (f_su3_r2 a b 7 : ℂ) • (T3c_raw 7).map (Int.cast : ℤ → ℂ)))) := by
      rw [← h7_add, ← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc7 : c = 7
      · subst hc7
        have hq0 : f_su3_q2 a b 7 = 0 := by
          have : ∀ x y : Fin 8, x ≠ 7 → y ≠ 7 → f_su3_q2 x y 7 = 0 := by decide +kernel
          exact this a b ha7 hb7
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Int.cast_zero, zero_smul, zero_add,
          f_su3_exact, hq0, zero_div]
        unfold T3c
        rw [hscale_eq 7, if_pos rfl]
        push_cast
        simp only [smul_smul]
        congr 1
        field_simp [hs3_ne]
        ring
      · simp only [f_su3_exact, hnz_r_lt7 a b c ha7 hb7 hc7, Int.cast_zero, zero_mul, add_zero,
          ne_eq, hc7, not_false_eq_true, true_and, ↓reduceIte]
        unfold T3c
        rw [hscale_eq c, if_neg hc7]
        have hce : eSign c = 0 ∨ eSign c = 1 := by dsimp only [eSign]; split_ifs <;> simp
        rcases hce with hc0 | hc1
        · simp only [hc0, zero_ne_one, one_ne_zero, ↓reduceIte, Int.cast_zero, zero_smul, zero_add, eC, one_smul]
          simp only [smul_smul]
          congr 1; push_cast; ring
        · simp only [hc1, zero_ne_one, one_ne_zero, ↓reduceIte, Int.cast_zero, zero_smul, smul_zero, add_zero, eC]
          simp only [smul_smul]
          congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hsumC_lt7, ← hreC, ← himC]
    unfold T3c
    rw [hscale_eq a, hscale_eq b, if_neg ha7, if_neg hb7]
    have hae : eSign a = 0 ∨ eSign a = 1 := by dsimp only [eSign]; split_ifs <;> simp
    have hbe : eSign b = 0 ∨ eSign b = 1 := by dsimp only [eSign]; split_ifs <;> simp
    rcases hae with ha | ha <;> rcases hbe with hb | hb
    · simp only [ha, hb, eC]; norm_num
      rw [hreM_cast]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp only [ha, hb, eC]; norm_num
      rw [hreM_cast]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp only [ha, hb, eC]; norm_num
      rw [hreM_cast]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp only [ha, hb, eC]; norm_num
      have hneg_map : (-reM (T3c_raw a) (T3c_raw b)).map (Int.cast : ℤ → ℂ) =
          -(reM (T3c_raw a) (T3c_raw b)).map (Int.cast : ℤ → ℂ) := by
        ext p q; simp [Matrix.map_apply]
      rw [hneg_map, hreM_cast]
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring

/-! ### Linking `copy1` Quark/Lepton States to `Copy1GaugeAlgebra.L_su3` -/

/-- Exact integer `16 x 16` `SU(3)_c` color matrices constructed transparently from `chev16 (Roof.node 0)`, `chev16 (Roof.node 2)`, and `c1, c2`. -/
def chevA13_int : Matrix (Fin 16) (Fin 16) ℤ :=
  chev16 (Roof.node 0) * chev16 (Roof.node 2) - chev16 (Roof.node 2) * chev16 (Roof.node 0)

def L_chev_raw : Fin 8 → Matrix (Fin 16) (Fin 16) ℤ
  | 0 => chev16 (Roof.node 0) + (chev16 (Roof.node 0))ᵀ
  | 1 => (chev16 (Roof.node 0))ᵀ - chev16 (Roof.node 0)
  | 2 => Matrix.diagonal fun i => EdgeAxes.c1 (copy1Root i)
  | 3 => chevA13_int + chevA13_intᵀ
  | 4 => chevA13_intᵀ - chevA13_int
  | 5 => chev16 (Roof.node 2) + (chev16 (Roof.node 2))ᵀ
  | 6 => (chev16 (Roof.node 2))ᵀ - chev16 (Roof.node 2)
  | 7 => Matrix.diagonal fun i => EdgeAxes.c1 (copy1Root i) + 2 * EdgeAxes.c2 (copy1Root i)

noncomputable def L_su3_chev (a : Fin 8) : Matrix (Fin 16) (Fin 16) ℂ :=
  su3Scale a • (L_chev_raw a).map (Int.cast : ℤ → ℂ)

/-- Extracts the `3 x 3` signed block of a `16 x 16` matrix on a color triplet `(idxs, sgns)`. -/
def sub3Block {R : Type*} [Ring R] (M : Matrix (Fin 16) (Fin 16) R)
    (idxs : Fin 3 → Fin 16) (sgns : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun p q => ((sgns p : ℤ) : R) * M (idxs p) (idxs q) * ((sgns q : ℤ) : R)

def uIdx : Fin 3 → Fin 16 := ![8, 5, 4]
def dIdx : Fin 3 → Fin 16 := ![6, 3, 2]
def ucIdx : Fin 3 → Fin 16 := ![7, 10, 12]
def dcIdx : Fin 3 → Fin 16 := ![9, 11, 13]
def fundSgns : Fin 3 → ℤ := ![1, -1, 1]
def antiSgns : Fin 3 → ℤ := ![1, 1, -1]

theorem L_su3_chev_links_L_su3_and_copy1_triplets :
    (L_su3 0 = L_su3_chev 0 ∧ L_su3 3 = L_su3_chev 3 ∧ L_su3 5 = L_su3_chev 5) ∧
    (∑ a : Fin 8, L_su3 a * L_su3 a =
      Matrix.diagonal fun i => if EdgeAxes.c2Col (copy1Root i) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) ∧
    (∀ a : Fin 8,
      sub3Block (L_su3_chev a) uIdx fundSgns = T3c a ∧
      sub3Block (L_su3_chev a) dIdx fundSgns = T3c a ∧
      sub3Block (L_su3_chev a) ucIdx antiSgns = -(T3c a)ᵀ ∧
      sub3Block (L_su3_chev a) dcIdx antiSgns = -(T3c a)ᵀ) ∧
    (∀ (a : Fin 8) (i : Fin 16) (j : Fin 16),
      i ∈ ([0, 1, 14, 15] : List (Fin 16)) → L_su3_chev a i j = 0 ∧ L_su3_chev a j i = 0) := by
  have hL035 := E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras.1
  have hCas16 := E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras.2.2.2.2.2.2.2.2.2.2
  have hmatch_z : ∀ a : Fin 8,
      sub3Block (L_chev_raw a) uIdx fundSgns = T3c_raw a ∧
      sub3Block (L_chev_raw a) dIdx fundSgns = T3c_raw a ∧
      sub3Block (L_chev_raw a) ucIdx antiSgns = (if a = 1 ∨ a = 4 ∨ a = 6 then T3c_raw a else -T3c_raw a) ∧
      sub3Block (L_chev_raw a) dcIdx antiSgns = (if a = 1 ∨ a = 4 ∨ a = 6 then T3c_raw a else -T3c_raw a) := by
    decide +kernel
  have hlep_b : ((List.finRange 8).all fun a =>
      ([0, 1, 14, 15] : List (Fin 16)).all fun i =>
        (List.finRange 16).all fun j =>
          decide (L_chev_raw a i j = 0) && decide (L_chev_raw a j i = 0)) = true := by
    decide +kernel
  have hlep_z : ∀ (a : Fin 8) (i j : Fin 16),
      i ∈ ([0, 1, 14, 15] : List (Fin 16)) → L_chev_raw a i j = 0 ∧ L_chev_raw a j i = 0 := by
    intro a i j hi
    have h1 := List.all_eq_true.mp hlep_b a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 i hi
    have h3 := List.all_eq_true.mp h2 j (List.mem_finRange j)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact h3
  have hT_trans : ∀ a : Fin 8,
      -(T3c_raw a)ᵀ = if a = 1 ∨ a = 4 ∨ a = 6 then T3c_raw a else -T3c_raw a := by
    decide +kernel
  have hlift : ∀ (a : Fin 8) (idxs : Fin 3 → Fin 16) (sgns : Fin 3 → ℤ) (T : Matrix (Fin 3) (Fin 3) ℤ),
      sub3Block (L_chev_raw a) idxs sgns = T →
      sub3Block (L_su3_chev a) idxs sgns = su3Scale a • T.map (Int.cast : ℤ → ℂ) := by
    intro a idxs sgns T h
    ext p q
    have hpq := congrFun (congrFun h p) q
    simp only [sub3Block, L_su3_chev, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Int.cast_id] at hpq ⊢
    have hcast : ((sgns p : ℤ) : ℂ) * (L_chev_raw a (idxs p) (idxs q) : ℂ) * ((sgns q : ℤ) : ℂ) =
        (T p q : ℂ) := by exact_mod_cast hpq
    calc ((sgns p : ℤ) : ℂ) * (su3Scale a * (L_chev_raw a (idxs p) (idxs q) : ℂ)) * ((sgns q : ℤ) : ℂ)
        = su3Scale a * (((sgns p : ℤ) : ℂ) * (L_chev_raw a (idxs p) (idxs q) : ℂ) * ((sgns q : ℤ) : ℂ)) := by ring
    _ = su3Scale a * (T p q : ℂ) := by rw [hcast]
  refine ⟨⟨hL035.2.1, hL035.2.2.2, hL035.2.2.1⟩, hCas16, ?_, ?_⟩
  · intro a
    rcases hmatch_z a with ⟨hu, hd, huc, hdc⟩
    have huC := hlift a uIdx fundSgns (T3c_raw a) hu
    have hdC := hlift a dIdx fundSgns (T3c_raw a) hd
    have hucC := hlift a ucIdx antiSgns _ huc
    have hdcC := hlift a dcIdx antiSgns _ hdc
    have hnegT : -(T3c a)ᵀ = su3Scale a • (-(T3c_raw a)ᵀ).map (Int.cast : ℤ → ℂ) := by
      ext p q; simp [T3c, Matrix.transpose_apply]
    rw [hT_trans a] at hnegT
    exact ⟨huC, hdC, hucC.trans hnegT.symm, hdcC.trans hnegT.symm⟩
  · intro a i j hi
    rcases hlep_z a i j hi with ⟨h1, h2⟩
    simp [L_su3_chev, h1, h2]

/-! ### Exact Pure-`ℤ` Fierz Completeness, `3 x 3bar`, `3 x 3`, and `3 x 3 x 3` Color-Singlet Uniqueness -/

/-- Exact integer Fierz identity (`* 12`) verified across all `81` index tuples `(i, j, k, l) : Fin 3` by `decide +kernel`. -/
theorem su3_fierz_int12 (i j k l : Fin 3) :
    3 * (∑ a : Fin 7,
      (if a.val = 1 ∨ a.val = 4 ∨ a.val = 6 then -1 else 1) *
        T3c_raw ⟨a.val, by omega⟩ i j * T3c_raw ⟨a.val, by omega⟩ k l) +
      T3c_raw 7 i j * T3c_raw 7 k l =
    (if i = l ∧ j = k then 6 else 0) - (if i = j ∧ k = l then 2 else 0) := by
  revert i j k l
  decide +kernel

/-- Exact `SU(3)` Fierz completeness identity over `ℂ`: `∑_a (T_a)_{ij} (T_a)_{kl} = (1/2) (δ_{il} δ_{jk} - (1/3) δ_{ij} δ_{kl})`. -/
theorem su3_fierz_complex (i j k l : Fin 3) :
    (∑ a : Fin 8, T3c a i j * T3c a k l) =
      (1 / 2 : ℂ) * ((if i = l ∧ j = k then 1 else 0) - (1 / 3 : ℂ) * (if i = j ∧ k = l then 1 else 0)) := by
  have hs3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
  have hs3sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    exact_mod_cast h3
  have hf_z := su3_fierz_int12 i j k l
  have hf_c : (3 : ℂ) * (∑ a : Fin 7,
      (if a.val = 1 ∨ a.val = 4 ∨ a.val = 6 then (-1 : ℂ) else 1) *
        (T3c_raw ⟨a.val, by omega⟩ i j : ℂ) * (T3c_raw ⟨a.val, by omega⟩ k l : ℂ)) +
      (T3c_raw 7 i j : ℂ) * (T3c_raw 7 k l : ℂ) =
      (if i = l ∧ j = k then (6 : ℂ) else 0) - (if i = j ∧ k = l then (2 : ℂ) else 0) := by
    exact_mod_cast hf_z
  have hsum_split : (∑ a : Fin 8, T3c a i j * T3c a k l) =
      (∑ a : Fin 7, T3c ⟨a.val, by omega⟩ i j * T3c ⟨a.val, by omega⟩ k l) + T3c 7 i j * T3c 7 k l := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have hscale_sq : ∀ a : Fin 7,
      su3Scale ⟨a.val, by omega⟩ * su3Scale ⟨a.val, by omega⟩ =
        (1 / 4 : ℂ) * (if a.val = 1 ∨ a.val = 4 ∨ a.val = 6 then (-1 : ℂ) else 1) := by
    intro a
    fin_cases a <;> simp [su3Scale] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  rw [hsum_split]
  have hpart7 : (∑ a : Fin 7, T3c ⟨a.val, by omega⟩ i j * T3c ⟨a.val, by omega⟩ k l) =
      (1 / 4 : ℂ) * ∑ a : Fin 7,
        (if a.val = 1 ∨ a.val = 4 ∨ a.val = 6 then (-1 : ℂ) else 1) *
          (T3c_raw ⟨a.val, by omega⟩ i j : ℂ) * (T3c_raw ⟨a.val, by omega⟩ k l : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [T3c, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [show su3Scale ⟨a.val, by omega⟩ * (T3c_raw ⟨a.val, by omega⟩ i j : ℂ) *
        (su3Scale ⟨a.val, by omega⟩ * (T3c_raw ⟨a.val, by omega⟩ k l : ℂ)) =
        (su3Scale ⟨a.val, by omega⟩ * su3Scale ⟨a.val, by omega⟩) *
          (T3c_raw ⟨a.val, by omega⟩ i j : ℂ) * (T3c_raw ⟨a.val, by omega⟩ k l : ℂ) by ring,
      hscale_sq a]
    ring
  have hpart8 : T3c 7 i j * T3c 7 k l =
      (1 / 12 : ℂ) * ((T3c_raw 7 i j : ℂ) * (T3c_raw 7 k l : ℂ)) := by
    simp only [T3c, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, su3Scale]
    push_cast
    calc (1 / (2 * ((Real.sqrt 3 : ℝ) : ℂ))) * (T3c_raw 7 i j : ℂ) *
          ((1 / (2 * ((Real.sqrt 3 : ℝ) : ℂ))) * (T3c_raw 7 k l : ℂ))
        = (1 / (4 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2)) * ((T3c_raw 7 i j : ℂ) * (T3c_raw 7 k l : ℂ)) := by ring
    _ = (1 / 12 : ℂ) * ((T3c_raw 7 i j : ℂ) * (T3c_raw 7 k l : ℂ)) := by rw [hs3sq]; norm_num
  rw [hpart7, hpart8]
  calc (1 / 4 : ℂ) * (∑ a : Fin 7, _) + (1 / 12 : ℂ) * ((T3c_raw 7 i j : ℂ) * (T3c_raw 7 k l : ℂ))
      = (1 / 12 : ℂ) * ((3 : ℂ) * (∑ a : Fin 7, _) + (T3c_raw 7 i j : ℂ) * (T3c_raw 7 k l : ℂ)) := by ring
  _ = (1 / 12 : ℂ) * ((if i = l ∧ j = k then (6 : ℂ) else 0) - (if i = j ∧ k = l then (2 : ℂ) else 0)) := by rw [hf_c]
  _ = (1 / 2 : ℂ) * ((if i = l ∧ j = k then 1 else 0) - (1 / 3 : ℂ) * (if i = j ∧ k = l then 1 else 0)) := by
        split_ifs <;> norm_num

/-- Fundamental Casimir `C_2(3) = ∑_a T_a^2 = (4/3) I_3` proved directly from Fierz. -/
theorem su3_casimir_fund : (∑ a : Fin 8, T3c a * T3c a) = (4 / 3 : ℂ) • 1 := by
  ext i l
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hf : ∀ j : Fin 3, (∑ a : Fin 8, T3c a i j * T3c a j l) =
      (1 / 2 : ℂ) * ((if i = l ∧ j = j then 1 else 0) - (1 / 3 : ℂ) * (if i = j ∧ j = l then 1 else 0)) :=
    fun j => su3_fierz_complex i j j l
  simp_rw [hf]
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> norm_num

/-- `3 x 3bar` meson color action `T_a(M) = T_a M - M T_a` and exact Casimir `C_2(3 x 3bar) M = 3 M - (Tr M) I_3` (`8 + 1`). -/
noncomputable def T_3x3bar (a : Fin 8) (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  T3c a * M - M * T3c a

noncomputable def C2_3x3bar (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ a : Fin 8, T_3x3bar a (T_3x3bar a M)

noncomputable def psiMeson : Matrix (Fin 3) (Fin 3) ℂ := 1

theorem C2_3x3bar_eq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    C2_3x3bar M = (3 : ℂ) • M - M.trace • psiMeson := by
  have hsumC2 : ∀ N : Matrix (Fin 3) (Fin 3) ℂ,
      (∑ a : Fin 8, T3c a * T3c a * N) = (4 / 3 : ℂ) • N ∧
      (∑ a : Fin 8, N * T3c a * T3c a) = (4 / 3 : ℂ) • N := by
    intro N
    constructor
    · rw [← Finset.sum_mul, su3_casimir_fund, Matrix.smul_mul, Matrix.one_mul]
    · have ha : (∑ a : Fin 8, N * T3c a * T3c a) = N * ∑ a : Fin 8, T3c a * T3c a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
      rw [ha, su3_casimir_fund, Matrix.mul_smul, Matrix.mul_one]
  have hmid : (∑ a : Fin 8, T3c a * M * T3c a) = (1 / 2 : ℂ) • M.trace • 1 - (1 / 6 : ℂ) • M := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.trace]
    have hre : (∑ a : Fin 8, ∑ q : Fin 3, (∑ p : Fin 3, T3c a i p * M p q) * T3c a q j) =
        ∑ q : Fin 3, ∑ p : Fin 3, M p q * ∑ a : Fin 8, T3c a i p * T3c a q j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hre]
    simp_rw [su3_fierz_complex]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have hdecomp : C2_3x3bar M =
      (∑ a : Fin 8, T3c a * T3c a * M) + (∑ a : Fin 8, M * T3c a * T3c a) -
        (2 : ℂ) • (∑ a : Fin 8, T3c a * M * T3c a) := by
    unfold C2_3x3bar T_3x3bar
    have hexp : ∀ a : Fin 8, T3c a * (T3c a * M - M * T3c a) - (T3c a * M - M * T3c a) * T3c a =
        (T3c a * T3c a * M + M * T3c a * T3c a) - (2 : ℂ) • (T3c a * M * T3c a) := by
      intro a; ext i j
      have hm := Matrix.mul_assoc (T3c a) (T3c a) M
      have hm2 := Matrix.mul_assoc M (T3c a) (T3c a)
      have hm3 := Matrix.mul_assoc (T3c a) M (T3c a)
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_sub, Matrix.sub_mul, hm, hm2, hm3]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum]
  rw [hdecomp, (hsumC2 M).1, (hsumC2 M).2, hmid]
  ext i j
  simp only [psiMeson, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem su3_3x3bar_meson_casimir_and_singlet (M : Matrix (Fin 3) (Fin 3) ℂ) :
    C2_3x3bar M = (3 : ℂ) • M - M.trace • psiMeson ∧
    (let sing := (M.trace / 3 : ℂ) • psiMeson
     let oct := M - sing
     M = sing + oct ∧ oct.trace = 0 ∧
     C2_3x3bar sing = 0 ∧ (∀ a : Fin 8, T_3x3bar a sing = 0) ∧
     C2_3x3bar oct = (3 : ℂ) • oct) ∧
    (C2_3x3bar M = 0 ↔ ∃ c : ℂ, M = c • psiMeson) ∧
    ((∀ a : Fin 8, T_3x3bar a M = 0) ↔ ∃ c : ℂ, M = c • psiMeson) := by
  have hsing_all : ∀ c : ℂ, ∀ a : Fin 8, T_3x3bar a (c • psiMeson) = 0 := by
    intro c a
    simp [T_3x3bar, psiMeson, Matrix.mul_smul, Matrix.smul_mul]
  have hsing_c2 : ∀ c : ℂ, C2_3x3bar (c • psiMeson) = 0 := by
    intro c
    unfold C2_3x3bar
    exact Finset.sum_eq_zero fun a _ => by
      rw [hsing_all c a, T_3x3bar, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  let sing := (M.trace / 3 : ℂ) • psiMeson
  let oct := M - sing
  have hoct_tr : oct.trace = 0 := by
    dsimp only [oct, sing, psiMeson]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]
    ring
  have hoct_c2 : C2_3x3bar oct = (3 : ℂ) • oct := by
    rw [C2_3x3bar_eq oct, hoct_tr, zero_smul, sub_zero]
  refine ⟨C2_3x3bar_eq M,
    ⟨by ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring, hoct_tr, hsing_c2 _, hsing_all _, hoct_c2⟩, ?_, ?_⟩
  · constructor
    · intro h0
      rw [C2_3x3bar_eq M, sub_eq_zero] at h0
      refine ⟨M.trace / 3, ?_⟩
      calc M = (1 / 3 : ℂ) • ((3 : ℂ) • M) := by rw [smul_smul]; norm_num
      _ = (1 / 3 : ℂ) • (M.trace • psiMeson) := by rw [h0]
      _ = (M.trace / 3 : ℂ) • psiMeson := by rw [smul_smul]; ring_nf
    · rintro ⟨c, rfl⟩
      exact hsing_c2 c
  · constructor
    · intro ha
      have hc0 : C2_3x3bar M = 0 := by
        unfold C2_3x3bar
        exact Finset.sum_eq_zero fun a _ => by rw [ha a, T_3x3bar, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      rw [C2_3x3bar_eq M, sub_eq_zero] at hc0
      refine ⟨M.trace / 3, ?_⟩
      calc M = (1 / 3 : ℂ) • ((3 : ℂ) • M) := by rw [smul_smul]; norm_num
      _ = (1 / 3 : ℂ) • (M.trace • psiMeson) := by rw [hc0]
      _ = (M.trace / 3 : ℂ) • psiMeson := by rw [smul_smul]; ring_nf
    · rintro ⟨c, rfl⟩
      exact hsing_all c

/-- `3 x 3` diquark color action `T_a(M) = T_a M + M T_a^T` and exact Casimir `C_2(3 x 3) M = (7/3) M + M^T` (`6 + 3bar`). -/
noncomputable def T_3x3 (a : Fin 8) (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  T3c a * M + M * (T3c a)ᵀ

noncomputable def C2_3x3 (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ a : Fin 8, T_3x3 a (T_3x3 a M)

theorem C2_3x3_eq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    C2_3x3 M = (7 / 3 : ℂ) • M + Mᵀ := by
  have hcasT : (∑ a : Fin 8, (T3c a)ᵀ * (T3c a)ᵀ) = (4 / 3 : ℂ) • 1 := by
    have htr : (∑ a : Fin 8, (T3c a)ᵀ * (T3c a)ᵀ) = (∑ a : Fin 8, T3c a * T3c a)ᵀ := by
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun a _ => (Matrix.transpose_mul (T3c a) (T3c a)).symm
    rw [htr, su3_casimir_fund, Matrix.transpose_smul, Matrix.transpose_one]
  have hsumL : (∑ a : Fin 8, T3c a * T3c a * M) = (4 / 3 : ℂ) • M := by
    rw [← Finset.sum_mul, su3_casimir_fund, Matrix.smul_mul, Matrix.one_mul]
  have hsumR : (∑ a : Fin 8, M * (T3c a)ᵀ * (T3c a)ᵀ) = (4 / 3 : ℂ) • M := by
    have ha : (∑ a : Fin 8, M * (T3c a)ᵀ * (T3c a)ᵀ) = M * ∑ a : Fin 8, (T3c a)ᵀ * (T3c a)ᵀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
    rw [ha, hcasT, Matrix.mul_smul, Matrix.mul_one]
  have hmid : (∑ a : Fin 8, T3c a * M * (T3c a)ᵀ) = (1 / 2 : ℂ) • Mᵀ - (1 / 6 : ℂ) • M := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hre : (∑ a : Fin 8, ∑ q : Fin 3, (∑ p : Fin 3, T3c a i p * M p q) * T3c a j q) =
        ∑ q : Fin 3, ∑ p : Fin 3, M p q * ∑ a : Fin 8, T3c a i p * T3c a j q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hre]
    simp_rw [su3_fierz_complex]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
  have hdecomp : C2_3x3 M =
      (∑ a : Fin 8, T3c a * T3c a * M) + (∑ a : Fin 8, M * (T3c a)ᵀ * (T3c a)ᵀ) +
        (2 : ℂ) • (∑ a : Fin 8, T3c a * M * (T3c a)ᵀ) := by
    unfold C2_3x3 T_3x3
    have hexp : ∀ a : Fin 8, T3c a * (T3c a * M + M * (T3c a)ᵀ) + (T3c a * M + M * (T3c a)ᵀ) * (T3c a)ᵀ =
        (T3c a * T3c a * M + M * (T3c a)ᵀ * (T3c a)ᵀ) + (2 : ℂ) • (T3c a * M * (T3c a)ᵀ) := by
      intro a; ext i j
      have hm := Matrix.mul_assoc (T3c a) (T3c a) M
      have hm2 := Matrix.mul_assoc M (T3c a)ᵀ (T3c a)ᵀ
      have hm3 := Matrix.mul_assoc (T3c a) M (T3c a)ᵀ
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_add, Matrix.add_mul, hm, hm2, hm3]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.smul_sum]
  rw [hdecomp, hsumL, hsumR, hmid]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact `6 + 3bar` decomposition of `3 x 3` diquarks: eigenvalues `10/3` (symmetric `6`) and `4/3` (antisymmetric `3bar`), ZERO singlet. -/
theorem su3_3x3_diquark_casimir_and_no_singlet (M : Matrix (Fin 3) (Fin 3) ℂ) :
    C2_3x3 M = (7 / 3 : ℂ) • M + Mᵀ ∧
    (let sym6 := (1 / 2 : ℂ) • (M + Mᵀ)
     let anti3b := (1 / 2 : ℂ) • (M - Mᵀ)
     M = sym6 + anti3b ∧ sym6ᵀ = sym6 ∧ anti3bᵀ = -anti3b ∧
     C2_3x3 sym6 = (10 / 3 : ℂ) • sym6 ∧
     C2_3x3 anti3b = (4 / 3 : ℂ) • anti3b) ∧
    (C2_3x3 M = 0 → M = 0) ∧
    ((∀ a : Fin 8, T_3x3 a M = 0) → M = 0) := by
  let sym6 := (1 / 2 : ℂ) • (M + Mᵀ)
  let anti3b := (1 / 2 : ℂ) • (M - Mᵀ)
  have hsym_t : sym6ᵀ = sym6 := by
    dsimp only [sym6]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hanti_t : anti3bᵀ = -anti3b := by
    dsimp only [anti3b]
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← neg_sub M Mᵀ, smul_neg]
  have hsym_c2 : C2_3x3 sym6 = (10 / 3 : ℂ) • sym6 := by
    rw [C2_3x3_eq sym6, hsym_t]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hanti_c2 : C2_3x3 anti3b = (4 / 3 : ℂ) • anti3b := by
    rw [C2_3x3_eq anti3b, hanti_t]
    ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hzero : C2_3x3 M = 0 → M = 0 := by
    intro h0
    rw [C2_3x3_eq M] at h0
    have ht0 : (7 / 3 : ℂ) • Mᵀ + M = 0 := by
      have := congrArg Matrix.transpose h0
      rwa [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    ext i j
    have hij := congrFun (congrFun h0 i) j
    have htij := congrFun (congrFun ht0 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.zero_apply, smul_eq_mul] at hij htij
    have : (40 / 9 : ℂ) * M i j = 0 := by
      calc (40 / 9 : ℂ) * M i j = (7 / 3 : ℂ) * ((7 / 3 : ℂ) * M i j + M j i) - ((7 / 3 : ℂ) * M j i + M i j) := by ring
      _ = (7 / 3 : ℂ) * 0 - 0 := by rw [hij, htij]
      _ = 0 := by ring
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  refine ⟨C2_3x3_eq M, ⟨by ext i j; simp [sym6, anti3b]; ring, hsym_t, hanti_t, hsym_c2, hanti_c2⟩, hzero, ?_⟩
  intro ha
  apply hzero
  unfold C2_3x3
  exact Finset.sum_eq_zero fun a _ => by rw [ha a, T_3x3, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-! ### `3 x 3 x 3` (`27 = 1 + 8 + 8 + 10`) Color-Singlet Baryon Uniqueness & `S_3` Spectral Gap -/

abbrev Color3Tensor := Fin 3 × Fin 3 × Fin 3 → ℂ

def cInner27 (u v : Color3Tensor) : ℂ := ∑ x : Fin 3 × Fin 3 × Fin 3, star (u x) * v x
def cNormSq27 (u : Color3Tensor) : ℝ := ∑ x : Fin 3 × Fin 3 × Fin 3, Complex.normSq (u x)

lemma cInner27_self_cast (u : Color3Tensor) : cInner27 u u = ((cNormSq27 u : ℝ) : ℂ) := by
  simp only [cInner27, cNormSq27, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

lemma cNormSq27_eq_zero_iff (u : Color3Tensor) : cNormSq27 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext x
    have hnonneg : ∀ y : Fin 3 × Fin 3 × Fin 3, 0 ≤ Complex.normSq (u y) := fun y => Complex.normSq_nonneg _
    have hx : Complex.normSq (u x) = 0 := by
      have hle : Complex.normSq (u x) ≤ cNormSq27 u :=
        Finset.single_le_sum (fun y _ => hnonneg y) (Finset.mem_univ x)
      linarith [hnonneg x]
    exact Complex.normSq_eq_zero.mp hx
  · rintro rfl; simp [cNormSq27]

noncomputable def act3_1 (a : Fin 8) (t : Color3Tensor) : Color3Tensor
  | (i, j, k) => ∑ p : Fin 3, T3c a i p * t (p, j, k)

noncomputable def act3_2 (a : Fin 8) (t : Color3Tensor) : Color3Tensor
  | (i, j, k) => ∑ p : Fin 3, T3c a j p * t (i, p, k)

noncomputable def act3_3 (a : Fin 8) (t : Color3Tensor) : Color3Tensor
  | (i, j, k) => ∑ p : Fin 3, T3c a k p * t (i, j, p)

noncomputable def T_3x3x3 (a : Fin 8) (t : Color3Tensor) : Color3Tensor :=
  act3_1 a t + act3_2 a t + act3_3 a t

noncomputable def C2_3x3x3 (t : Color3Tensor) : Color3Tensor :=
  ∑ a : Fin 8, T_3x3x3 a (T_3x3x3 a t)

def P12 (t : Color3Tensor) : Color3Tensor | (i, j, k) => t (j, i, k)
def P23 (t : Color3Tensor) : Color3Tensor | (i, j, k) => t (i, k, j)
def P13 (t : Color3Tensor) : Color3Tensor | (i, j, k) => t (k, j, i)
def P123 (t : Color3Tensor) : Color3Tensor | (i, j, k) => t (j, k, i)
def P132 (t : Color3Tensor) : Color3Tensor | (i, j, k) => t (k, i, j)

noncomputable def PA27 (t : Color3Tensor) : Color3Tensor :=
  (1 / 6 : ℂ) • (t - P12 t - P23 t - P13 t + P123 t + P132 t)

noncomputable def PS27 (t : Color3Tensor) : Color3Tensor :=
  (1 / 6 : ℂ) • (t + P12 t + P23 t + P13 t + P123 t + P132 t)

noncomputable def PM27 (t : Color3Tensor) : Color3Tensor :=
  (1 / 3 : ℂ) • ((2 : ℂ) • t - P123 t - P132 t)

def leviCivita3 (i j k : Fin 3) : ℤ :=
  if i = 0 ∧ j = 1 ∧ k = 2 then 1
  else if i = 1 ∧ j = 2 ∧ k = 0 then 1
  else if i = 2 ∧ j = 0 ∧ k = 1 then 1
  else if i = 1 ∧ j = 0 ∧ k = 2 then -1
  else if i = 0 ∧ j = 2 ∧ k = 1 then -1
  else if i = 2 ∧ j = 1 ∧ k = 0 then -1
  else 0

def psiBaryon : Color3Tensor
  | (i, j, k) => (leviCivita3 i j k : ℂ)

lemma casimir_3_sum (i : Fin 3) (f : Fin 3 → ℂ) :
    (∑ q : Fin 3, (∑ a : Fin 8, (T3c a * T3c a) i q) * f q) = (4 / 3 : ℂ) * f i := by
  have hsum : ∀ q : Fin 3, (∑ a : Fin 8, (T3c a * T3c a) i q) = (∑ a : Fin 8, T3c a * T3c a) i q :=
    fun q => (Matrix.sum_apply i q Finset.univ (fun a => T3c a * T3c a)).symm
  simp_rw [hsum, su3_casimir_fund, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> simp [Fin.sum_univ_three]

lemma fierz_3_sum (i j : Fin 3) (f : Fin 3 → Fin 3 → ℂ) :
    (∑ p : Fin 3, ∑ q : Fin 3, (∑ a : Fin 8, T3c a i p * T3c a j q) * f p q) =
      (1 / 2 : ℂ) * f j i - (1 / 6 : ℂ) * f i j := by
  simp_rw [su3_fierz_complex]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

lemma act3_reassoc_self (T_mat : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) (f : Fin 3 → ℂ) :
    (∑ a : Fin 8, ∑ p : Fin 3, T_mat a i p * ∑ q : Fin 3, T_mat a p q * f q) =
      ∑ q : Fin 3, (∑ a : Fin 8, (T_mat a * T_mat a) i q) * f q := by
  have h1 : (∑ a : Fin 8, ∑ p : Fin 3, T_mat a i p * ∑ q : Fin 3, T_mat a p q * f q) =
      ∑ a : Fin 8, ∑ p : Fin 3, ∑ q : Fin 3, T_mat a i p * (T_mat a p q * f q) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
  rw [h1, Finset.sum_comm]
  have h2 : (∑ p : Fin 3, ∑ a : Fin 8, ∑ q : Fin 3, T_mat a i p * (T_mat a p q * f q)) =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ a : Fin 8, T_mat a i p * (T_mat a p q * f q) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring

lemma act3_reassoc_cross (T_mat : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) (f : Fin 3 → Fin 3 → ℂ) :
    (∑ a : Fin 8, ∑ p : Fin 3, T_mat a i p * ∑ q : Fin 3, T_mat a j q * f p q) =
      ∑ p : Fin 3, ∑ q : Fin 3, (∑ a : Fin 8, T_mat a i p * T_mat a j q) * f p q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Exact closed-form Casimir on `3 x 3 x 3` via Fierz completeness:
`C_2(3 x 3 x 3) t = 3 t + P_{12} t + P_{23} t + P_{13} t`. -/
theorem C2_3x3x3_eq_S3 (t : Color3Tensor) :
    C2_3x3x3 t = (3 : ℂ) • t + P12 t + P23 t + P13 t := by
  have h11 : (∑ a : Fin 8, act3_1 a (act3_1 a t)) = (4 / 3 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_1, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_self T3c i (fun q => t (q, j, k)), casimir_3_sum]
  have h22 : (∑ a : Fin 8, act3_2 a (act3_2 a t)) = (4 / 3 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_2, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_self T3c j (fun q => t (i, q, k)), casimir_3_sum]
  have h33 : (∑ a : Fin 8, act3_3 a (act3_3 a t)) = (4 / 3 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_3, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_self T3c k (fun q => t (i, j, q)), casimir_3_sum]
  have h12 : (∑ a : Fin 8, act3_1 a (act3_2 a t)) = (1 / 2 : ℂ) • P12 t - (1 / 6 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_1, act3_2, P12, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_cross T3c i j (fun p q => t (p, q, k)), fierz_3_sum]
  have h21 : (∑ a : Fin 8, act3_2 a (act3_1 a t)) = (1 / 2 : ℂ) • P12 t - (1 / 6 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_1, act3_2, P12, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_cross T3c j i (fun q p => t (p, q, k)), fierz_3_sum]
  have h13 : (∑ a : Fin 8, act3_1 a (act3_3 a t)) = (1 / 2 : ℂ) • P13 t - (1 / 6 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_1, act3_3, P13, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_cross T3c i k (fun p q => t (p, j, q)), fierz_3_sum]
  have h31 : (∑ a : Fin 8, act3_3 a (act3_1 a t)) = (1 / 2 : ℂ) • P13 t - (1 / 6 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_1, act3_3, P13, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_cross T3c k i (fun q p => t (p, j, q)), fierz_3_sum]
  have h23 : (∑ a : Fin 8, act3_2 a (act3_3 a t)) = (1 / 2 : ℂ) • P23 t - (1 / 6 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_2, act3_3, P23, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_cross T3c j k (fun p q => t (i, p, q)), fierz_3_sum]
  have h32 : (∑ a : Fin 8, act3_3 a (act3_2 a t)) = (1 / 2 : ℂ) • P23 t - (1 / 6 : ℂ) • t := by
    ext ⟨i, j, k⟩; simp only [Finset.sum_apply, act3_2, act3_3, P23, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [act3_reassoc_cross T3c k j (fun q p => t (i, p, q)), fierz_3_sum]
  have hlin : ∀ a : Fin 8, ∀ u v : Color3Tensor,
      act3_1 a (u + v) = act3_1 a u + act3_1 a v ∧
      act3_2 a (u + v) = act3_2 a u + act3_2 a v ∧
      act3_3 a (u + v) = act3_3 a u + act3_3 a v := by
    intro a u v
    refine ⟨?_, ?_, ?_⟩ <;> ext ⟨i, j, k⟩ <;>
      simp [act3_1, act3_2, act3_3, mul_add, Finset.sum_add_distrib]
  have hsum : C2_3x3x3 t =
      (∑ a : Fin 8, act3_1 a (act3_1 a t)) + (∑ a : Fin 8, act3_2 a (act3_2 a t)) +
      (∑ a : Fin 8, act3_3 a (act3_3 a t)) + (∑ a : Fin 8, act3_1 a (act3_2 a t)) +
      (∑ a : Fin 8, act3_2 a (act3_1 a t)) + (∑ a : Fin 8, act3_1 a (act3_3 a t)) +
      (∑ a : Fin 8, act3_3 a (act3_1 a t)) + (∑ a : Fin 8, act3_2 a (act3_3 a t)) +
      (∑ a : Fin 8, act3_3 a (act3_2 a t)) := by
    unfold C2_3x3x3 T_3x3x3
    have hsplit : ∀ a : Fin 8,
        act3_1 a (act3_1 a t + act3_2 a t + act3_3 a t) +
        act3_2 a (act3_1 a t + act3_2 a t + act3_3 a t) +
        act3_3 a (act3_1 a t + act3_2 a t + act3_3 a t) =
        act3_1 a (act3_1 a t) + act3_2 a (act3_2 a t) + act3_3 a (act3_3 a t) +
        act3_1 a (act3_2 a t) + act3_2 a (act3_1 a t) + act3_1 a (act3_3 a t) +
        act3_3 a (act3_1 a t) + act3_2 a (act3_3 a t) + act3_3 a (act3_2 a t) := by
      intro a
      rcases hlin a (act3_1 a t + act3_2 a t) (act3_3 a t) with ⟨h1a, h2a, h3a⟩
      rcases hlin a (act3_1 a t) (act3_2 a t) with ⟨h1b, h2b, h3b⟩
      rw [h1a, h2a, h3a, h1b, h2b, h3b]
      abel
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hsum, h11, h22, h33, h12, h21, h13, h31, h23, h32]
  ext ⟨i, j, k⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Orthogonal `S_3` decomposition on `3 x 3 x 3`: `C_2(3 x 3 x 3) t = 3 • PM27 t + 6 • PS27 t`. -/
theorem S3_proj_and_C2_3x3x3_spectral (t : Color3Tensor) :
    PA27 t + PM27 t + PS27 t = t ∧
    C2_3x3x3 t = (3 : ℂ) • PM27 t + (6 : ℂ) • PS27 t ∧
    (PA27 (PA27 t) = PA27 t ∧ PM27 (PM27 t) = PM27 t ∧ PS27 (PS27 t) = PS27 t) ∧
    (PA27 (PM27 t) = 0 ∧ PA27 (PS27 t) = 0 ∧ PM27 (PS27 t) = 0 ∧
     PM27 (PA27 t) = 0 ∧ PS27 (PA27 t) = 0 ∧ PS27 (PM27 t) = 0) ∧
    PA27 t = (cInner27 psiBaryon t / 6) • psiBaryon := by
  have hid : PA27 t + PM27 t + PS27 t = t := by
    ext ⟨i, j, k⟩
    simp [PA27, PM27, PS27, P12, P23, P13, P123, P132]; ring
  have hC2 : C2_3x3x3 t = (3 : ℂ) • PM27 t + (6 : ℂ) • PS27 t := by
    rw [C2_3x3x3_eq_S3]
    ext ⟨i, j, k⟩
    simp [PM27, PS27, P12, P23, P13, P123, P132]; ring
  have hidem : PA27 (PA27 t) = PA27 t ∧ PM27 (PM27 t) = PM27 t ∧ PS27 (PS27 t) = PS27 t := by
    refine ⟨?_, ?_, ?_⟩ <;> ext ⟨i, j, k⟩ <;>
      simp [PA27, PM27, PS27, P12, P23, P13, P123, P132] <;> ring
  have horth_op : PA27 (PM27 t) = 0 ∧ PA27 (PS27 t) = 0 ∧ PM27 (PS27 t) = 0 ∧
      PM27 (PA27 t) = 0 ∧ PS27 (PA27 t) = 0 ∧ PS27 (PM27 t) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext ⟨i, j, k⟩ <;>
      simp [PA27, PM27, PS27, P12, P23, P13, P123, P132] <;> ring
  have hPA_psi : PA27 t = (cInner27 psiBaryon t / 6) • psiBaryon := by
    ext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [PA27, P12, P23, P13, P123, P132, psiBaryon, leviCivita3, cInner27,
        Fintype.sum_prod_type, Fin.sum_univ_three] <;>
      ring
  exact ⟨hid, hC2, hidem, horth_op, hPA_psi⟩

/-- Exact self-adjointness of `T_3x3x3 a` and `PA27, PM27, PS27` on `cInner27`. -/
theorem T_3x3x3_and_S3_selfAdjoint (u v : Color3Tensor) :
    (∀ a : Fin 8, cInner27 u (T_3x3x3 a v) = cInner27 (T_3x3x3 a u) v) ∧
    (cInner27 u (C2_3x3x3 v) = ∑ a : Fin 8, cInner27 (T_3x3x3 a u) (T_3x3x3 a v)) ∧
    (cInner27 (PA27 u) v = cInner27 u (PA27 v)) ∧
    (cInner27 (PM27 u) v = cInner27 u (PM27 v)) ∧
    (cInner27 (PS27 u) v = cInner27 u (PS27 v)) := by
  have hT_herm : ∀ (a : Fin 8) (p q : Fin 3), star (T3c a q p) = T3c a p q := by
    intro a p q
    have hh := (T3c_herm_and_trace a a).1
    have hpq := congrFun (congrFun hh p) q
    simpa [Matrix.conjTranspose_apply] using hpq
  have ha1 : ∀ (a : Fin 8) (x y : Color3Tensor), cInner27 x (act3_1 a y) = cInner27 (act3_1 a x) y := by
    intro a x y
    have hL : cInner27 x (act3_1 a y) =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3, ∑ i : Fin 3,
          star (x (i, j, k)) * (T3c a i p * y (p, j, k)) := by
      simp only [cInner27, act3_1, Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_comm
    have hR : cInner27 (act3_1 a x) y =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, ∑ p : Fin 3,
          star (T3c a i p) * star (x (p, j, k)) * y (i, j, k) := by
      simp only [cInner27, act3_1, Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hT_herm a i p]; ring
  have ha2 : ∀ (a : Fin 8) (x y : Color3Tensor), cInner27 x (act3_2 a y) = cInner27 (act3_2 a x) y := by
    intro a x y
    have hL : cInner27 x (act3_2 a y) =
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3, ∑ j : Fin 3,
          star (x (i, j, k)) * (T3c a j p * y (i, p, k)) := by
      simp only [cInner27, act3_2, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_comm
    have hR : cInner27 (act3_2 a x) y =
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3,
          star (T3c a j p) * star (x (i, p, k)) * y (i, j, k) := by
      simp only [cInner27, act3_2, Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT_herm a j p]; ring
  have ha3 : ∀ (a : Fin 8) (x y : Color3Tensor), cInner27 x (act3_3 a y) = cInner27 (act3_3 a x) y := by
    intro a x y
    have hL : cInner27 x (act3_3 a y) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3, ∑ k : Fin 3,
          star (x (i, j, k)) * (T3c a k p * y (i, j, p)) := by
      simp only [cInner27, act3_3, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hR : cInner27 (act3_3 a x) y =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ p : Fin 3,
          star (T3c a k p) * star (x (i, j, p)) * y (i, j, k) := by
      simp only [cInner27, act3_3, Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hT_herm a k p]; ring
  have hadd : ∀ x w1 w2 : Color3Tensor, cInner27 x (w1 + w2) = cInner27 x w1 + cInner27 x w2 ∧
      cInner27 (w1 + w2) x = cInner27 w1 x + cInner27 w2 x := by
    intro x w1 w2
    refine ⟨?_, ?_⟩ <;> simp [cInner27, mul_add, add_mul, star_add, Finset.sum_add_distrib]
  have hT_sa : ∀ (a : Fin 8) (x y : Color3Tensor), cInner27 x (T_3x3x3 a y) = cInner27 (T_3x3x3 a x) y := by
    intro a x y
    unfold T_3x3x3
    rw [(hadd _ _ _).1, (hadd _ _ _).1, (hadd _ _ _).2, (hadd _ _ _).2, ha1 a x y, ha2 a x y, ha3 a x y]
  have hC2_sa : cInner27 u (C2_3x3x3 v) = ∑ a : Fin 8, cInner27 (T_3x3x3 a u) (T_3x3x3 a v) := by
    have hsum_in : cInner27 u (C2_3x3x3 v) = ∑ a : Fin 8, cInner27 u (T_3x3x3 a (T_3x3x3 a v)) := by
      simp only [C2_3x3x3, cInner27, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum_in]
    refine Finset.sum_congr rfl fun a _ => hT_sa a u (T_3x3x3 a v)
  have hP12 : ∀ x y : Color3Tensor, cInner27 (P12 x) y = cInner27 x (P12 y) := by
    intro x y
    simp only [cInner27, P12, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hP23 : ∀ x y : Color3Tensor, cInner27 (P23 x) y = cInner27 x (P23 y) := by
    intro x y
    simp only [cInner27, P23, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h13_comp : ∀ x : Color3Tensor, P13 x = P12 (P23 (P12 x)) := by
    intro x; ext ⟨i, j, k⟩; rfl
  have h123_comp : ∀ x : Color3Tensor, P123 x = P12 (P23 x) := by
    intro x; ext ⟨i, j, k⟩; rfl
  have h132_comp : ∀ x : Color3Tensor, P132 x = P23 (P12 x) := by
    intro x; ext ⟨i, j, k⟩; rfl
  have hP13 : cInner27 (P13 u) v = cInner27 u (P13 v) := by
    rw [h13_comp u, h13_comp v, hP12, hP23, hP12]
  have hP123 : cInner27 (P123 u) v = cInner27 u (P132 v) := by
    rw [h123_comp u, h132_comp v, hP12, hP23]
  have hP132 : cInner27 (P132 u) v = cInner27 u (P123 v) := by
    rw [h132_comp u, h123_comp v, hP23, hP12]
  have hsub : ∀ x w1 w2 : Color3Tensor, cInner27 x (w1 - w2) = cInner27 x w1 - cInner27 x w2 ∧
      cInner27 (w1 - w2) x = cInner27 w1 x - cInner27 w2 x := by
    intro x w1 w2
    refine ⟨?_, ?_⟩ <;> simp [cInner27, mul_sub, sub_mul, star_sub, Finset.sum_sub_distrib]
  have hsm : ∀ (c : ℝ) (x w : Color3Tensor),
      cInner27 x ((c : ℂ) • w) = (c : ℂ) * cInner27 x w ∧
      cInner27 ((c : ℂ) • w) x = (c : ℂ) * cInner27 w x := by
    intro c x w
    simp only [cInner27, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    refine ⟨Finset.sum_congr rfl fun z _ => by ring, Finset.sum_congr rfl fun z _ => by ring⟩
  have hPA_sa : cInner27 (PA27 u) v = cInner27 u (PA27 v) := by
    unfold PA27
    rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num, (hsm (1 / 6) v _).2, (hsm (1 / 6) u _).1]
    congr 1
    simp only [(hadd _ _ _).1, (hadd _ _ _).2, (hsub _ _ _).1, (hsub _ _ _).2,
      hP12 u v, hP23 u v, hP13, hP123, hP132]
    ring
  have hPM_sa : cInner27 (PM27 u) v = cInner27 u (PM27 v) := by
    unfold PM27
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      (hsm (1 / 3) v _).2, (hsm (1 / 3) u _).1]
    congr 1
    simp only [(hsub _ _ _).1, (hsub _ _ _).2, (hsm 2 v _).2, (hsm 2 u _).1, hP123, hP132]
    ring
  have hPS_sa : cInner27 (PS27 u) v = cInner27 u (PS27 v) := by
    unfold PS27
    rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num, (hsm (1 / 6) v _).2, (hsm (1 / 6) u _).1]
    congr 1
    simp only [(hadd _ _ _).1, (hadd _ _ _).2, hP12 u v, hP23 u v, hP13, hP123, hP132]
    ring
  exact ⟨fun a => hT_sa a u v, hC2_sa, hPA_sa, hPM_sa, hPS_sa⟩

/-- Complete `3 x 3 x 3` (`27 = 1 + 8 + 8 + 10`) color-singlet baryon theorem:
`psiBaryon = eps_{ijk}` is the UNIQUE color singlet (`C2_3x3x3 t = 0 ↔ ∀ a, T_3x3x3 a t = 0 ↔ ∃ c, t = c • psiBaryon`),
with strict Casimir gap `3 * cNormSq27 t ≤ (cInner27 t (C2_3x3x3 t)).re` on `psiBaryon^\perp`. -/
theorem su3_3x3x3_baryon_singlet_uniqueness_and_gap :
    cNormSq27 psiBaryon = 6 ∧
    (C2_3x3x3 psiBaryon = 0 ∧ ∀ a : Fin 8, T_3x3x3 a psiBaryon = 0) ∧
    (∀ t : Color3Tensor,
      (C2_3x3x3 t = 0 ↔ ∃ c : ℂ, t = c • psiBaryon) ∧
      ((∀ a : Fin 8, T_3x3x3 a t = 0) ↔ ∃ c : ℂ, t = c • psiBaryon) ∧
      (cInner27 psiBaryon t = 0 →
        3 * cNormSq27 t ≤ (cInner27 t (C2_3x3x3 t)).re ∧
        (t ≠ 0 → 0 < (cInner27 t (C2_3x3x3 t)).re))) := by
  have hnorm6 : cNormSq27 psiBaryon = 6 := by
    simp only [cNormSq27, Fintype.sum_prod_type, Fin.sum_univ_three, psiBaryon, leviCivita3]
    norm_num
  have hPA_psi : PA27 psiBaryon = psiBaryon := by
    have h6 := (S3_proj_and_C2_3x3x3_spectral psiBaryon).2.2.2.2
    have hc6 : cInner27 psiBaryon psiBaryon = 6 := by
      rw [cInner27_self_cast, hnorm6]; norm_num
    rw [hc6, div_self (by norm_num), one_smul] at h6
    exact h6
  have hC2_psi : C2_3x3x3 psiBaryon = 0 := by
    rcases S3_proj_and_C2_3x3x3_spectral psiBaryon with ⟨hid, hC2, _, horth, _⟩
    have hPM0 : PM27 psiBaryon = 0 := by rw [← hPA_psi]; exact horth.2.2.2.1
    have hPS0 : PS27 psiBaryon = 0 := by rw [← hPA_psi]; exact horth.2.2.2.2.1
    rw [hC2, hPM0, hPS0, smul_zero, smul_zero, add_zero]
  have hT_psi : ∀ a : Fin 8, T_3x3x3 a psiBaryon = 0 := by
    have hsum0 : (∑ a : Fin 8, cNormSq27 (T_3x3x3 a psiBaryon)) = 0 := by
      have hc := (T_3x3x3_and_S3_selfAdjoint psiBaryon psiBaryon).2.1
      rw [hC2_psi] at hc
      have h0 : cInner27 psiBaryon (0 : Color3Tensor) = 0 := by simp [cInner27]
      rw [h0] at hc
      have hre : (0 : ℝ) = ∑ a : Fin 8, cNormSq27 (T_3x3x3 a psiBaryon) := by
        have hcast : ((0 : ℝ) : ℂ) = ∑ a : Fin 8, ((cNormSq27 (T_3x3x3 a psiBaryon) : ℝ) : ℂ) := by
          simpa only [cInner27_self_cast, Complex.ofReal_zero] using hc
        exact_mod_cast (show ((0 : ℝ) : ℂ) = ((∑ a : Fin 8, cNormSq27 (T_3x3x3 a psiBaryon) : ℝ) : ℂ) from by
          simpa only [Complex.ofReal_sum] using hcast)
      exact hre.symm
    intro a
    have hnonneg : ∀ b : Fin 8, 0 ≤ cNormSq27 (T_3x3x3 b psiBaryon) := fun b =>
      Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
    have ha0 : cNormSq27 (T_3x3x3 a psiBaryon) = 0 := by
      have hle : cNormSq27 (T_3x3x3 a psiBaryon) ≤ ∑ b : Fin 8, cNormSq27 (T_3x3x3 b psiBaryon) :=
        Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
      linarith [hnonneg a]
    exact (cNormSq27_eq_zero_iff _).mp ha0
  have hC2_smul : ∀ (c : ℂ) (x : Color3Tensor),
      C2_3x3x3 (c • x) = c • C2_3x3x3 x ∧
      (∀ a : Fin 8, T_3x3x3 a (c • x) = c • T_3x3x3 a x) := by
    intro c x
    have hT : ∀ (a : Fin 8) (y : Color3Tensor), T_3x3x3 a (c • y) = c • T_3x3x3 a y := by
      intro a y; ext ⟨i, j, k⟩
      simp only [T_3x3x3, act3_1, act3_2, act3_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_left_comm, ← Finset.mul_sum]
      ring
    refine ⟨?_, fun a => hT a x⟩
    ext ⟨i, j, k⟩
    simp only [C2_3x3x3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hT a x, hT a (T_3x3x3 a x)]
    simp only [Pi.smul_apply, smul_eq_mul]
  refine ⟨hnorm6, ⟨hC2_psi, hT_psi⟩, fun t => ?_⟩
  have hC2_iff : C2_3x3x3 t = 0 ↔ ∃ c : ℂ, t = c • psiBaryon := by
    constructor
    · intro h0
      rcases S3_proj_and_C2_3x3x3_spectral t with ⟨hid, hC2, _, horth, hPA⟩
      rw [hC2] at h0
      have hPM0 : PM27 t = 0 := by
        have hp := congrArg PM27 h0
        have hPM_lin : ∀ a b : ℂ, ∀ u v : Color3Tensor,
            PM27 (a • u + b • v) = a • PM27 u + b • PM27 v := by
          intro a b u v; ext ⟨i, j, k⟩
          simp [PM27, P123, P132]; ring
        have hM2 := (S3_proj_and_C2_3x3x3_spectral t).2.2.1.2.1
        rw [hPM_lin, hM2, horth.2.2.1, smul_zero, add_zero] at hp
        have hPM_zero : PM27 0 = 0 := by ext ⟨i, j, k⟩; simp [PM27, P123, P132]
        rw [hPM_zero] at hp
        calc PM27 t = (1 / 3 : ℂ) • ((3 : ℂ) • PM27 t) := by rw [smul_smul]; norm_num
        _ = (1 / 3 : ℂ) • 0 := by rw [hp]
        _ = 0 := smul_zero _
      have hPS0 : PS27 t = 0 := by
        have hp := congrArg PS27 h0
        have hPS_lin : ∀ a b : ℂ, ∀ u v : Color3Tensor,
            PS27 (a • u + b • v) = a • PS27 u + b • PS27 v := by
          intro a b u v; ext ⟨i, j, k⟩
          simp [PS27, P12, P23, P13, P123, P132]; ring
        have hS2 := (S3_proj_and_C2_3x3x3_spectral t).2.2.1.2.2
        rw [hPS_lin, horth.2.2.2.2.2, hS2, smul_zero, zero_add] at hp
        have hPS_zero : PS27 0 = 0 := by ext ⟨i, j, k⟩; simp [PS27, P12, P23, P13, P123, P132]
        rw [hPS_zero] at hp
        calc PS27 t = (1 / 6 : ℂ) • ((6 : ℂ) • PS27 t) := by rw [smul_smul]; norm_num
        _ = (1 / 6 : ℂ) • 0 := by rw [hp]
        _ = 0 := smul_zero _
      refine ⟨cInner27 psiBaryon t / 6, ?_⟩
      conv_lhs => rw [← hid, hPM0, hPS0, add_zero, add_zero]
      exact hPA
    · rintro ⟨c, rfl⟩
      rw [(hC2_smul c psiBaryon).1, hC2_psi, smul_zero]
  have hT_iff : (∀ a : Fin 8, T_3x3x3 a t = 0) ↔ ∃ c : ℂ, t = c • psiBaryon := by
    constructor
    · intro ha
      apply hC2_iff.mp
      unfold C2_3x3x3
      exact Finset.sum_eq_zero fun a _ => by
        rw [ha a]
        ext ⟨i, j, k⟩; simp [T_3x3x3, act3_1, act3_2, act3_3]
    · rintro ⟨c, rfl⟩ a
      rw [(hC2_smul c psiBaryon).2 a, hT_psi a, smul_zero]
  refine ⟨hC2_iff, hT_iff, fun hperp => ?_⟩
  rcases S3_proj_and_C2_3x3x3_spectral t with ⟨hid, hC2, hidem, horth, hPA⟩
  have hPA0 : PA27 t = 0 := by rw [hPA, hperp, zero_div, zero_smul]
  have ht_ms : t = PM27 t + PS27 t := by
    conv_lhs => rw [← hid, hPA0, zero_add]
  have horth_ms : cInner27 (PM27 t) (PS27 t) = 0 := by
    rw [(T_3x3x3_and_S3_selfAdjoint _ _).2.2.2.1, horth.2.2.1]
    simp [cInner27]
  have hnorm_split : cNormSq27 t = cNormSq27 (PM27 t) + cNormSq27 (PS27 t) := by
    -- Orthogonal norm squared via cInner27
    have hs : star (cInner27 (PM27 t) (PS27 t)) = cInner27 (PS27 t) (PM27 t) := by
      simp only [cInner27, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hsm : cInner27 (PS27 t) (PM27 t) = 0 := by rw [← hs, horth_ms, star_zero]
    have hadd : ∀ w1 w2 x : Color3Tensor,
        cInner27 (w1 + w2) x = cInner27 w1 x + cInner27 w2 x ∧
        cInner27 x (w1 + w2) = cInner27 x w1 + cInner27 x w2 := by
      intro w1 w2 x; refine ⟨?_, ?_⟩ <;> simp [cInner27, add_mul, mul_add, star_add, Finset.sum_add_distrib]
    have hc : cInner27 t t = cInner27 (PM27 t) (PM27 t) + cInner27 (PS27 t) (PS27 t) := by
      conv_lhs => rw [ht_ms]
      rw [(hadd _ _ _).1, (hadd _ _ _).2, (hadd _ _ _).2, horth_ms, hsm, add_zero, zero_add]
    have hre := congrArg Complex.re hc
    simpa only [cInner27_self_cast, Complex.add_re, Complex.ofReal_re] using hre
  have hquad : (cInner27 t (C2_3x3x3 t)).re = 3 * cNormSq27 (PM27 t) + 6 * cNormSq27 (PS27 t) := by
    have hadd : ∀ w1 w2 x : Color3Tensor,
        cInner27 (w1 + w2) x = cInner27 w1 x + cInner27 w2 x ∧
        cInner27 x (w1 + w2) = cInner27 x w1 + cInner27 x w2 := by
      intro w1 w2 x; refine ⟨?_, ?_⟩ <;> simp [cInner27, add_mul, mul_add, star_add, Finset.sum_add_distrib]
    have hsm : ∀ (c : ℝ) (x w : Color3Tensor),
        cInner27 x ((c : ℂ) • w) = (c : ℂ) * cInner27 x w ∧
        cInner27 ((c : ℂ) • w) x = (c : ℂ) * cInner27 w x := by
      intro c x w
      simp only [cInner27, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      refine ⟨Finset.sum_congr rfl fun z _ => by ring, Finset.sum_congr rfl fun z _ => by ring⟩
    have hs : star (cInner27 (PM27 t) (PS27 t)) = cInner27 (PS27 t) (PM27 t) := by
      simp only [cInner27, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hsm0 : cInner27 (PS27 t) (PM27 t) = 0 := by rw [← hs, horth_ms, star_zero]
    have hc : cInner27 t (C2_3x3x3 t) =
        (3 : ℂ) * cInner27 (PM27 t) (PM27 t) + (6 : ℂ) * cInner27 (PS27 t) (PS27 t) := by
      conv_lhs => rw [hC2]; arg 1; rw [ht_ms]
      have h3c : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
      have h6c : (6 : ℂ) = ((6 : ℝ) : ℂ) := by norm_num
      simp only [(hadd _ _ _).1, (hadd _ _ _).2, h3c, h6c,
        (hsm 3 _ _).1, (hsm 6 _ _).1, horth_ms, hsm0, mul_zero, add_zero, zero_add]
    have hre := congrArg Complex.re hc
    rw [cInner27_self_cast, cInner27_self_cast] at hre
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] using hre
  have hnM : 0 ≤ cNormSq27 (PM27 t) := Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hnS : 0 ≤ cNormSq27 (PS27 t) := Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hge : 3 * cNormSq27 t ≤ (cInner27 t (C2_3x3x3 t)).re := by
    rw [hnorm_split, hquad]; linarith
  refine ⟨hge, fun hne => ?_⟩
  have hpos : 0 < cNormSq27 t := lt_of_le_of_ne
    (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)
    (fun he => hne ((cNormSq27_eq_zero_iff t).mp he.symm))
  linarith




/-! ### Asymptotic Freedom (`b0_qcd`) and `FCC12` Exact Wilson Area Law (`CRY-155`, BG §3B note 5) -/

/-- One-loop `SU(N_c)` asymptotic-freedom beta coefficient `b_0 = (11/3) N_c - (2/3) n_f`
(negative `b_3 = -b0_qcd 3 (2 * N_gen)`). -/
def b0_qcd (N_c n_f : ℚ) : ℚ := (11 : ℚ) / 3 * N_c - (2 : ℚ) / 3 * n_f

/-- Running inverse strong coupling `α_s^{-1}(μ) = α_0^{-1} + (b_0 / (2π)) log(μ / μ_0)`. -/
noncomputable def invAlphaS (a0 b0 mu mu0 : ℝ) : ℝ :=
  a0⁻¹ + (b0 / (2 * Real.pi)) * Real.log (mu / mu0)

theorem qcd_asymptotic_freedom :
    b0_qcd 3 0 = 11 ∧ b0_qcd 3 6 = 7 ∧
    beta3 3 0 = -b0_qcd 3 6 ∧
    (∀ n_f : ℚ, n_f < 33 / 2 → 0 < b0_qcd 3 n_f) ∧
    (∀ (a0 b0 mu0 mu : ℝ), 0 < b0 → 0 < mu0 → mu0 < mu →
      invAlphaS a0 b0 mu0 mu0 < invAlphaS a0 b0 mu mu0) := by
  refine ⟨by unfold b0_qcd; norm_num, by unfold b0_qcd; norm_num,
    by unfold beta3 b0_qcd; norm_num, ?_, ?_⟩
  · intro n_f hn
    unfold b0_qcd
    linarith
  · intro a0 b0 mu0 mu hb0 hmu0 hlt
    have hlog0 : Real.log (mu0 / mu0) = 0 := by rw [div_self hmu0.ne', Real.log_one]
    have hgt1 : 1 < mu / mu0 := (one_lt_div hmu0).mpr hlt
    have hlog_pos : 0 < Real.log (mu / mu0) := Real.log_pos hgt1
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hterm_pos : 0 < (b0 / (2 * Real.pi)) * Real.log (mu / mu0) :=
      mul_pos (div_pos hb0 h2pi_pos) hlog_pos
    dsimp only [invAlphaS]
    rw [hlog0, mul_zero, add_zero]
    linarith

/-- Regular planar hexagon vertices on `FCC12` around `0`: `[v0, v1, v2, v3, v4, v5, v6]`. -/
def hexVerts : Fin 7 → FCC12
  | 0 => 0
  | 1 => fccShiftVec 0
  | 2 => fccShiftVec 0 + fccShiftVec 10
  | 3 => fccShiftVec 0 + fccShiftVec 10 + fccShiftVec 6
  | 4 => fccShiftVec 0 + fccShiftVec 10 + fccShiftVec 6 + fccShiftVec 9
  | 5 => fccShiftVec 0 + fccShiftVec 10 + fccShiftVec 6 + fccShiftVec 9 + fccShiftVec 4
  | 6 => fccShiftVec 0 + fccShiftVec 10 + fccShiftVec 6 + fccShiftVec 9 + fccShiftVec 4 + fccShiftVec 0

/-- All `6` oriented `FCC12` triangles tiling the regular hexagon around `0` (all in `fccTriList`). -/
def hexTris : Fin 6 → Fin 12 × Fin 12 × Fin 12 :=
  ![(0, 10, 9), (3, 6, 4), (10, 9, 0), (6, 4, 3), (9, 0, 10), (4, 3, 6)]

/-- Concrete `FCC12` triangle-tiling Haar contraction loop counter (`SU(3)` delta-gluings on `U, U^†` slots). -/
def edgeKey (u v : ℕ) : ℕ × ℕ := if u < v then (u, v) else (v, u)

def loopEdges : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => (x :: xs).zip (xs ++ [x])

def collectLoopSlots (dag : Bool) (es : List (ℕ × ℕ)) (ns : ℕ)
    (ep ed : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let m := es.length
  let ordEs := if dag then es.reverse else es
  let indexed := (List.range m).zip ordEs
  let step := fun (acc : List ((ℕ × ℕ) × (ℕ × ℕ)) × List ((ℕ × ℕ) × (ℕ × ℕ)))
      (item : ℕ × (ℕ × ℕ)) =>
    let k := item.1
    let u := item.2.1
    let v := item.2.2
    let key := edgeKey u v
    let pairSlot := (ns + k, ns + (k + 1) % m)
    if (!dag && u < v) || (dag && v < u) then
      ((key, pairSlot) :: acc.1, acc.2)
    else
      (acc.1, (key, pairSlot) :: acc.2)
  let res := indexed.foldl step (ep, ed)
  (ns + m, res.1, res.2)

def fccTilingEdgesAndPairs (bndVerts : List ℕ) (triVerts : List (List ℕ)) :
    ℕ × ℕ × List (ℕ × ℕ) :=
  let st0 := collectLoopSlots false (loopEdges bndVerts) 0 [] []
  let stF := triVerts.foldl (fun st tv => collectLoopSlots true (loopEdges tv) st.1 st.2.1 st.2.2) st0
  let ns := stF.1
  let ep := stF.2.1
  let ed := stF.2.2
  let pairs := ep.flatMap fun p =>
    let k := p.1
    let i := p.2.1
    let j := p.2.2
    match ed.find? fun q => q.1 == k with
    | some q => [(i, q.2.2), (j, q.2.1)]
    | none => []
  (ns, ep.length, pairs)

def setBothList (val a b idx : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (if idx == a || idx == b then val else x) :: setBothList val a b (idx + 1) xs

def getDNat (xs : List ℕ) (i : ℕ) : ℕ :=
  match xs, i with
  | [], d => d
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getDNat rest k

def contractStep (pairs : List (ℕ × ℕ)) (lbl : List ℕ) : List ℕ :=
  pairs.foldl (fun l p =>
    let m := min (getDNat l p.1) (getDNat l p.2)
    setBothList m p.1 p.2 0 l) lbl

def fccHaarLoops (bndVerts : List ℕ) (triVerts : List (List ℕ)) : ℕ × ℕ × Bool :=
  let info := fccTilingEdgesAndPairs bndVerts triVerts
  let ns := info.1
  let nEdges := info.2.1
  let pairs := info.2.2
  let lbl := (List.range 5).foldl (fun l _ => contractStep pairs l) (List.range ns)
  let stable := contractStep pairs lbl == lbl
  let nLoops := ((List.range ns).zip lbl).countP fun p => p.1 == p.2
  (nEdges, nLoops, stable)

/-- Strong-coupling `SU(3)` Wilson expectation value `W(C_A) = (1 / (3 g^2))^A` (for `S_W = (beta/3) sum Re Tr(1 - U_p)`
with `beta = 6 / g^2`, plaquette factor `beta / 6 = 1 / g^2`, `BG §3B note 5`), and string tension `log(3 g^2)`. -/
noncomputable def wilsonStrong (A : ℕ) (g : ℝ) : ℝ := (1 / (3 * g ^ 2)) ^ A
noncomputable def sigmaStrong (g : ℝ) : ℝ := Real.log (3 * g ^ 2)

theorem FCC12_hexagon_wilson_area_law :
    (∀ k : Fin 6, hexTris k ∈ fccTriList ∧
      IsFccTri (hexTris k).1 (hexTris k).2.1 (hexTris k).2.2) ∧
    (fccShiftVec 10 + fccShiftVec 6 + fccShiftVec 9 + fccShiftVec 4 + fccShiftVec 0 + fccShiftVec 3 = 0) ∧
    (fccHaarLoops [0, 1, 2] [[0, 1, 2]] = (3, 3, true) ∧
     fccHaarLoops [0, 1, 2, 3] [[0, 1, 2], [0, 2, 3]] = (5, 4, true) ∧
     fccHaarLoops [0, 1, 2, 3, 4] [[0, 1, 2], [0, 2, 3], [0, 3, 4]] = (7, 5, true) ∧
     fccHaarLoops [1, 2, 3, 4, 5, 6] [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 6], [0, 6, 1]] = (12, 7, true)) ∧
    (∀ p ∈ ([(1, 3, 3), (2, 5, 4), (3, 7, 5), (6, 12, 7)] : List (ℕ × ℕ × ℕ)),
      (1 / 3 : ℚ) * (1 / 3 : ℚ) ^ p.2.1 * (3 : ℚ) ^ p.2.2 = (1 / 3 : ℚ) ^ p.1) ∧
    (∀ (A : ℕ) (g : ℝ), g ≠ 0 →
      wilsonStrong A g = Real.exp (-sigmaStrong g * (A : ℝ)) ∧
      (1 / 3 < g ^ 2 → 0 < sigmaStrong g ∧ (1 ≤ A → wilsonStrong A g < 1))) := by
  have hmem : ∀ k : Fin 6, hexTris k ∈ fccTriList := by decide +kernel
  have htri_all := CleanCrystal_DiscreteMaxwell_FCC12_SU3BondGauss_And_CurlA3_TTModes.1.1.2.1
  have hsum_hex : fccShiftVec 10 + fccShiftVec 6 + fccShiftVec 9 + fccShiftVec 4 + fccShiftVec 0 + fccShiftVec 3 = 0 := by
    apply Subtype.ext
    decide +kernel
  have hl1 : fccHaarLoops [0, 1, 2] [[0, 1, 2]] = (3, 3, true) := by decide +kernel
  have hl2 : fccHaarLoops [0, 1, 2, 3] [[0, 1, 2], [0, 2, 3]] = (5, 4, true) := by decide +kernel
  have hl3 : fccHaarLoops [0, 1, 2, 3, 4] [[0, 1, 2], [0, 2, 3], [0, 3, 4]] = (7, 5, true) := by decide +kernel
  have hl6 : fccHaarLoops [1, 2, 3, 4, 5, 6] [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 6], [0, 6, 1]] = (12, 7, true) := by decide +kernel
  have hhaar : ∀ p ∈ ([(1, 3, 3), (2, 5, 4), (3, 7, 5), (6, 12, 7)] : List (ℕ × ℕ × ℕ)),
      (1 / 3 : ℚ) * (1 / 3 : ℚ) ^ p.2.1 * (3 : ℚ) ^ p.2.2 = (1 / 3 : ℚ) ^ p.1 := by
    decide +kernel
  refine ⟨fun k => ⟨hmem k, htri_all (hexTris k) (hmem k)⟩, hsum_hex, ⟨hl1, hl2, hl3, hl6⟩, hhaar, ?_⟩
  intro A g hg
  have h3g2 : 0 < 3 * g ^ 2 := by positivity
  have hexp : wilsonStrong A g = Real.exp (-sigmaStrong g * (A : ℝ)) := by
    unfold wilsonStrong sigmaStrong
    rw [show -(Real.log (3 * g ^ 2)) * (A : ℝ) = -((A : ℝ) * Real.log (3 * g ^ 2)) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log h3g2, ← inv_pow, one_div]
  refine ⟨hexp, fun hstrong => ?_⟩
  have hgt1 : 1 < 3 * g ^ 2 := by linarith
  have hsig : 0 < sigmaStrong g := Real.log_pos hgt1
  refine ⟨hsig, fun hA => ?_⟩
  have hlt1 : 1 / (3 * g ^ 2) < 1 := (div_lt_one h3g2).mpr hgt1
  have hnonneg : 0 ≤ 1 / (3 * g ^ 2) := by positivity
  unfold wilsonStrong
  exact pow_lt_one₀ hnonneg hlt1 (by omega)

/-- **Headline Theorem 5 (`StrongForce_SU3C_ColorSinglets_AsymptoticFreedom_And_WilsonAreaLaw`, `CRY-155`, `shape, not a result`):**
Proves `3 x 3` Gell-Mann algebra `T3c`,
links `Copy1GaugeAlgebra.L_su3` and `copy1` quark/antiquark triplets (`u, d` -> `T3c`, `u^c, d^c` -> `-T3c^T`, leptons `0`),
proves Fierz completeness and `C_2(3) = 4/3`, exact color singlets on `3 x 3bar` (`8 + 1`), `3 x 3` (`6 + 3bar`, zero singlet),
and `3 x 3 x 3` (`27 = 1 + 8 + 8 + 10`, unique `psiBaryon = eps_{ijk}` singlet with `>= 3 ||t||^2` spectral gap on `psiBaryon^\perp`),
1-loop asymptotic freedom (`b0_qcd 3 0 = 11`, `b0_qcd 3 6 = 7 > 0`), and exact `FCC12` hexagon Haar Wilson area law (`BG §3B note 5`). -/
theorem StrongForce_SU3C_ColorSinglets_AsymptoticFreedom_And_WilsonAreaLaw :
    ((∀ a b : Fin 8,
        (T3c a)ᴴ = T3c a ∧
        (T3c a * T3c b).trace = (if a = b then (1 / 2 : ℂ) else 0) ∧
        T3c a * T3c b - T3c b * T3c a = Complex.I • ∑ c : Fin 8, (f_su3_exact a b c : ℂ) • T3c c) ∧
      (L_su3 0 = L_su3_chev 0 ∧ L_su3 3 = L_su3_chev 3 ∧ L_su3 5 = L_su3_chev 5) ∧
      (∑ a : Fin 8, L_su3 a * L_su3 a =
        Matrix.diagonal fun i => if EdgeAxes.c2Col (copy1Root i) = 0 then (0 : ℂ) else (4 / 3 : ℂ)) ∧
      (∀ a : Fin 8,
        sub3Block (L_su3_chev a) uIdx fundSgns = T3c a ∧
        sub3Block (L_su3_chev a) dIdx fundSgns = T3c a ∧
        sub3Block (L_su3_chev a) ucIdx antiSgns = -(T3c a)ᵀ ∧
        sub3Block (L_su3_chev a) dcIdx antiSgns = -(T3c a)ᵀ) ∧
      (∀ (a : Fin 8) (i j : Fin 16), i ∈ ([0, 1, 14, 15] : List (Fin 16)) → L_su3_chev a i j = 0 ∧ L_su3_chev a j i = 0)) ∧
    ((∀ i j k l : Fin 3,
        (∑ a : Fin 8, T3c a i j * T3c a k l) =
          (1 / 2 : ℂ) * ((if i = l ∧ j = k then 1 else 0) - (1 / 3 : ℂ) * (if i = j ∧ k = l then 1 else 0))) ∧
      (∑ a : Fin 8, T3c a * T3c a) = (4 / 3 : ℂ) • 1) ∧
    (∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      (C2_3x3bar M = (3 : ℂ) • M - M.trace • psiMeson ∧
       (C2_3x3bar M = 0 ↔ ∃ c : ℂ, M = c • psiMeson) ∧
       ((∀ a : Fin 8, T_3x3bar a M = 0) ↔ ∃ c : ℂ, M = c • psiMeson)) ∧
      (C2_3x3 M = (7 / 3 : ℂ) • M + Mᵀ ∧
       (C2_3x3 M = 0 → M = 0) ∧
       ((∀ a : Fin 8, T_3x3 a M = 0) → M = 0))) ∧
    (cNormSq27 psiBaryon = 6 ∧
      C2_3x3x3 psiBaryon = 0 ∧ (∀ a : Fin 8, T_3x3x3 a psiBaryon = 0) ∧
      (∀ t : Color3Tensor,
        (C2_3x3x3 t = 0 ↔ ∃ c : ℂ, t = c • psiBaryon) ∧
        ((∀ a : Fin 8, T_3x3x3 a t = 0) ↔ ∃ c : ℂ, t = c • psiBaryon) ∧
        (cInner27 psiBaryon t = 0 →
          3 * cNormSq27 t ≤ (cInner27 t (C2_3x3x3 t)).re ∧
          (t ≠ 0 → 0 < (cInner27 t (C2_3x3x3 t)).re)))) ∧
    ((b0_qcd 3 0 = 11 ∧ b0_qcd 3 6 = 7 ∧ beta3 3 0 = -b0_qcd 3 6 ∧
        (∀ n_f : ℚ, n_f < 33 / 2 → 0 < b0_qcd 3 n_f) ∧
        (∀ (a0 b0 mu0 mu : ℝ), 0 < b0 → 0 < mu0 → mu0 < mu →
          invAlphaS a0 b0 mu0 mu0 < invAlphaS a0 b0 mu mu0)) ∧
      ((∀ k : Fin 6, hexTris k ∈ fccTriList ∧
          IsFccTri (hexTris k).1 (hexTris k).2.1 (hexTris k).2.2) ∧
       (fccHaarLoops [0, 1, 2] [[0, 1, 2]] = (3, 3, true) ∧
        fccHaarLoops [0, 1, 2, 3] [[0, 1, 2], [0, 2, 3]] = (5, 4, true) ∧
        fccHaarLoops [0, 1, 2, 3, 4] [[0, 1, 2], [0, 2, 3], [0, 3, 4]] = (7, 5, true) ∧
        fccHaarLoops [1, 2, 3, 4, 5, 6] [[0, 1, 2], [0, 2, 3], [0, 3, 4], [0, 4, 5], [0, 5, 6], [0, 6, 1]] = (12, 7, true)) ∧
       (∀ p ∈ ([(1, 3, 3), (2, 5, 4), (3, 7, 5), (6, 12, 7)] : List (ℕ × ℕ × ℕ)),
         (1 / 3 : ℚ) * (1 / 3 : ℚ) ^ p.2.1 * (3 : ℚ) ^ p.2.2 = (1 / 3 : ℚ) ^ p.1) ∧
       (∀ (A : ℕ) (g : ℝ), g ≠ 0 →
         wilsonStrong A g = Real.exp (-sigmaStrong g * (A : ℝ)) ∧
         (1 / 3 < g ^ 2 → 0 < sigmaStrong g ∧ (1 ≤ A → wilsonStrong A g < 1))))) := by
  rcases L_su3_chev_links_L_su3_and_copy1_triplets with ⟨h035, hCas, hsub, hlep⟩
  rcases su3_3x3x3_baryon_singlet_uniqueness_and_gap with ⟨hn6, ⟨hC2b, hTb⟩, htb⟩
  rcases FCC12_hexagon_wilson_area_law with ⟨hhex, _, hfccL, hhaar, hwil⟩
  refine ⟨⟨fun a b => ⟨(T3c_herm_and_trace a b).1, (T3c_herm_and_trace a b).2, T3c_comm a b⟩,
      h035, hCas, hsub, hlep⟩,
    ⟨su3_fierz_complex, su3_casimir_fund⟩,
    fun M => ?_,
    ⟨hn6, hC2b, hTb, htb⟩,
    ⟨qcd_asymptotic_freedom, ⟨hhex, hfccL, hhaar, hwil⟩⟩⟩
  rcases su3_3x3bar_meson_casimir_and_singlet M with ⟨h1, _, h3, h4⟩
  rcases su3_3x3_diquark_casimir_and_no_singlet M with ⟨d1, _, d3, d4⟩
  exact ⟨⟨h1, h3, h4⟩, ⟨d1, d3, d4⟩⟩

/-! ## Axiom verification -/

#print axioms StrongForce_SU3C_ColorSinglets_AsymptoticFreedom_And_WilsonAreaLaw

end Reached.StrongForce
