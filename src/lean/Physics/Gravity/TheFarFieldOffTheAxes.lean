import Mathlib
import Physics.Gravity.FarFieldOfTheCounts
import Physics.Gravity.TheSteadyCountIsUnique

/-!
# The Far Field Off the Axes (`TheFarFieldOffTheAxes`)

**Records:** CRY-1857
**Shows:**
- Proves the main results (q_neg, p_abs, G_abs, q_odd_two_mul, r2_pos_of_ne_zero, exists_pos_of_r2_pos, p_odd_ray_eq_zero, p_even_ray) on the module's objects.
**Does not show:**
- Odd-step sublattices (`n = (2k+1, 2k+1, 2k+1)` along odd diagonals, or `n = (2k+1, 2k+1, 0)` where mixed parity forces `p m n = 0` and `G n = 0` identically on the bipartite BCC walk); the limit is proved along every even-step ray `(2 k d₀, 2 k d₁, 2 k d₂)` (`k ∈ ℕ`) with `d ≠ 0`.
- Does not treat `O(1/|n|³)` second-order asymptotics (`BCCGreenAsymptotics3`), step derive `q, p, G` beyond `SteadyCountsOnTheNet`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.TheFarFieldOffTheAxes

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped Topology
open Physics.Gravity.SteadyCountsOnTheNet
open Physics.Gravity.FarFieldOfTheCounts
open Physics.Gravity.TheSteadyCountIsUnique

/-! ## §1 Symmetry `q m (-k) = q m k` and ray probabilities -/

lemma q_neg (m : ℕ) (k : ℤ) : q m (-k) = q m k := by
  unfold q bn
  have hdiv : (2 ∣ ((m : ℤ) + -k)) ↔ (2 ∣ ((m : ℤ) + k)) := by omega
  by_cases hd : 2 ∣ ((m : ℤ) + k)
  · have hd' : 2 ∣ ((m : ℤ) + -k) := hdiv.mpr hd
    simp only [hd', ↓reduceIte, hd]
    set a : ℤ := ((m : ℤ) + k) / 2
    set b : ℤ := ((m : ℤ) + -k) / 2
    have hab : a + b = m := by omega
    by_cases ha0 : 0 ≤ a
    · by_cases hb0 : 0 ≤ b
      · simp only [hb0, ↓reduceIte, ha0]
        have hsum : a.toNat + b.toNat = m := by omega
        have hb_eq : b.toNat = m - a.toNat := by omega
        have ha_le : a.toNat ≤ m := by omega
        rw [hb_eq, Nat.choose_symm ha_le]
      · simp only [hb0, ↓reduceIte, ha0]
        have hgt : m < a.toNat := by omega
        rw [Nat.choose_eq_zero_of_lt hgt]
        simp
    · simp only [ha0, ↓reduceIte]
      by_cases hb0 : 0 ≤ b
      · simp only [hb0, ↓reduceIte]
        have hgt : m < b.toNat := by omega
        rw [Nat.choose_eq_zero_of_lt hgt]
        simp
      · simp only [hb0, ↓reduceIte]
  · have hd' : ¬ (2 ∣ ((m : ℤ) + -k)) := fun h => hd (hdiv.mp h)
    simp only [hd', ↓reduceIte, hd]

lemma p_abs (m : ℕ) (n : Fin 3 → ℤ) : p m (fun i => (n i).natAbs) = p m n := by
  unfold p
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  rcases le_or_gt 0 (n i) with h | h
  · have heq : ((n i).natAbs : ℤ) = n i := Int.natAbs_of_nonneg h
    rw [heq]
  · have heq : ((n i).natAbs : ℤ) = -(n i) := Int.ofNat_natAbs_of_nonpos h.le
    rw [heq, q_neg]

lemma G_abs (n : Fin 3 → ℤ) : G (fun i => ((n i).natAbs : ℤ)) = G n := by
  unfold G
  refine tsum_congr fun m => p_abs m n

lemma q_odd_two_mul (j : ℕ) (k : ℕ) : q (2 * j + 1) (2 * (k : ℤ)) = 0 := by
  unfold q
  have hnd : ¬ (2 ∣ ((2 * j + 1 : ℕ) : ℤ) + 2 * (k : ℤ)) := by omega
  simp only [hnd, ↓reduceIte]

def r2 (d : Fin 3 → ℕ) : ℕ := d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2

def rNorm (d : Fin 3 → ℕ) : ℝ := Real.sqrt (r2 d : ℝ)

def ray (d : Fin 3 → ℕ) (k : ℕ) : Fin 3 → ℤ := fun i => 2 * ((k * d i : ℕ) : ℤ)

def rayInt (d : Fin 3 → ℤ) (k : ℕ) : Fin 3 → ℤ := fun i => 2 * ((k : ℤ) * d i)

lemma r2_pos_of_ne_zero {d : Fin 3 → ℕ} (hd : ∃ i : Fin 3, 0 < d i) : 0 < r2 d := by
  rcases hd with ⟨i, hi⟩
  unfold r2
  have hi' : 0 < d i := hi
  fin_cases i
  · change 0 < d 0 at hi'
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (pow_pos hi' 2) (Nat.zero_le _))
      (Nat.zero_le _)
  · change 0 < d 1 at hi'
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Nat.zero_le _) (pow_pos hi' 2))
      (Nat.zero_le _)
  · change 0 < d 2 at hi'
    exact add_pos_of_nonneg_of_pos (Nat.zero_le _) (pow_pos hi' 2)

lemma exists_pos_of_r2_pos {d : Fin 3 → ℕ} (hr : 0 < r2 d) : ∃ i : Fin 3, 1 ≤ d i := by
  by_contra h
  push Not at h
  have h0 : d 0 = 0 := by have := h 0; omega
  have h1 : d 1 = 0 := by have := h 1; omega
  have h2 : d 2 = 0 := by have := h 2; omega
  unfold r2 at hr
  simp [h0, h1, h2] at hr

lemma p_odd_ray_eq_zero (d : Fin 3 → ℕ) (j k : ℕ) : p (2 * j + 1) (ray d k) = 0 := by
  unfold p ray
  rw [Fin.prod_univ_three]
  simp only [q_odd_two_mul, zero_mul]

lemma p_even_ray (d : Fin 3 → ℕ) (j k : ℕ) :
    p (2 * j) (ray d k) = R j (k * d 0) * R j (k * d 1) * R j (k * d 2) * a j ^ 3 := by
  unfold p ray
  rw [Fin.prod_univ_three]
  rw [q_even_two_mul_eq_R_mul_a j (k * d 0), q_even_two_mul_eq_R_mul_a j (k * d 1),
    q_even_two_mul_eq_R_mul_a j (k * d 2)]
  ring

lemma summable_p_even_ray (d : Fin 3 → ℕ) (k : ℕ) :
    Summable (fun j : ℕ => p (2 * j) (ray d k)) :=
  (visit_summable (ray d k)).comp_injective (fun _ _ h => by omega)

lemma G_ray_eq_tsum_even (d : Fin 3 → ℕ) (k : ℕ) :
    G (ray d k) = ∑' j : ℕ, p (2 * j) (ray d k) := by
  have hs := visit_summable (ray d k)
  have he := summable_p_even_ray d k
  have ho : Summable (fun j : ℕ => p (2 * j + 1) (ray d k)) :=
    hs.comp_injective (fun _ _ h => by omega)
  unfold G
  rw [← tsum_even_add_odd (f := fun m => p m (ray d k)) he ho]
  have ho0 : ∀ j : ℕ, p (2 * j + 1) (ray d k) = 0 := fun j => p_odd_ray_eq_zero d j k
  rw [tsum_congr ho0, tsum_zero, add_zero]

lemma G_ray_eq_tsum_even_succ (d : Fin 3 → ℕ) (hr : 0 < r2 d) (k : ℕ) (hk : 1 ≤ k) :
    G (ray d k) = ∑' j : ℕ, p (2 * (j + 1)) (ray d k) := by
  rw [G_ray_eq_tsum_even d k, (summable_p_even_ray d k).tsum_eq_zero_add]
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_r2_pos hr
  have h0 : p (2 * 0) (ray d k) = 0 := by
    unfold p ray
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)]
    simpa using q_even_two_mul_of_lt (j := 0) (k := k * d i₀) (by nlinarith)
  rw [h0, zero_add]

/-! ## §2 Step function `F_ray`, integral = `|ray| G`, and uniform domination by `H` -/

def F_ray (d : Fin 3 → ℕ) (k : ℕ) (u : ℝ) : ℝ :=
  if 0 < u then
    (k : ℝ) ^ 2 * (r2 d : ℝ) *
      (2 * (k : ℝ) * rNorm d * p (2 * Nat.ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u)) (ray d k))
  else 0

lemma F_ray_nonneg (d : Fin 3 → ℕ) (k : ℕ) (u : ℝ) : 0 ≤ F_ray d k u := by
  unfold F_ray
  split_ifs
  · have hp := p_nonneg (2 * Nat.ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u)) (ray d k)
    have hr : 0 ≤ rNorm d := Real.sqrt_nonneg _
    positivity
  · exact le_refl 0

lemma measurable_F_ray (d : Fin 3 → ℕ) (k : ℕ) : Measurable (F_ray d k) := by
  unfold F_ray
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine measurable_const.mul (measurable_const.mul ?_)
  have hp_meas : Measurable (fun n : ℕ => p (2 * n) (ray d k)) := measurable_from_top
  exact hp_meas.comp (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))

def S_ray (d : Fin 3 → ℕ) (k j : ℕ) : Set ℝ :=
  Ioc ((j : ℝ) / ((k : ℝ) ^ 2 * (r2 d : ℝ))) (((j + 1 : ℕ) : ℝ) / ((k : ℝ) ^ 2 * (r2 d : ℝ)))

lemma S_ray_pairwise_disjoint (d : Fin 3 → ℕ) (hr : 0 < r2 d) (k : ℕ) (hk : 1 ≤ k) :
    Pairwise (Disjoint on S_ray d k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 * (r2 d : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have : (0 : ℝ) < (r2 d : ℝ) := by exact_mod_cast hr
    positivity
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
    exact Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right hle hkpos.le)
  · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
    exact (Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right hle hkpos.le)).symm

lemma iUnion_S_ray_eq_Ioi (d : Fin 3 → ℕ) (hr : 0 < r2 d) (k : ℕ) (hk : 1 ≤ k) :
    ⋃ j : ℕ, S_ray d k j = Ioi 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 * (r2 d : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have : (0 : ℝ) < (r2 d : ℝ) := by exact_mod_cast hr
    positivity
  ext u
  simp only [mem_iUnion, S_ray, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨j, h1, _⟩
    have h0 : 0 ≤ (j : ℝ) / ((k : ℝ) ^ 2 * (r2 d : ℝ)) := by positivity
    linarith
  · intro hu
    let m : ℕ := Nat.ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u)
    have hmpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
    refine ⟨m - 1, ?_, ?_⟩
    · rw [div_lt_iff₀ hkpos, mul_comm]
      exact Nat.lt_ceil.mp (by omega : m - 1 < m)
    · rw [le_div_iff₀ hkpos, mul_comm]
      have hm1 : (m - 1 + 1 : ℕ) = m := by omega
      rw [hm1]
      exact Nat.le_ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u)

lemma F_ray_eqOn_S_ray (d : Fin 3 → ℕ) (hr : 0 < r2 d) (k j : ℕ) (hk : 1 ≤ k) {u : ℝ}
    (hu : u ∈ S_ray d k j) :
    F_ray d k u =
      (k : ℝ) ^ 2 * (r2 d : ℝ) * (2 * (k : ℝ) * rNorm d * p (2 * (j + 1)) (ray d k)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 * (r2 d : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have : (0 : ℝ) < (r2 d : ℝ) := by exact_mod_cast hr
    positivity
  rcases hu with ⟨h1, h2⟩
  have hu0 : 0 < u := by
    have : 0 ≤ (j : ℝ) / ((k : ℝ) ^ 2 * (r2 d : ℝ)) := by positivity
    linarith
  have hlt : (j : ℝ) < (k : ℝ) ^ 2 * (r2 d : ℝ) * u := by
    rw [div_lt_iff₀ hkpos] at h1
    linarith
  have hle : (k : ℝ) ^ 2 * (r2 d : ℝ) * u ≤ ((j + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hkpos] at h2
    linarith
  have hceil : Nat.ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u) = j + 1 := by
    have h1' : j < Nat.ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u) := Nat.lt_ceil.mpr hlt
    have h2' : Nat.ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u) ≤ j + 1 := Nat.ceil_le.mpr hle
    omega
  unfold F_ray
  rw [ite_eq_left_iff.mpr (fun h => absurd hu0 h), hceil]

lemma integral_F_ray_eq (d : Fin 3 → ℕ) (hr : 0 < r2 d) (k : ℕ) (hk : 1 ≤ k)
    (hFi : IntegrableOn (F_ray d k) (Ioi 0)) :
    ∫ u in Ioi 0, F_ray d k u = 2 * (k : ℝ) * rNorm d * G (ray d k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 * (r2 d : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have : (0 : ℝ) < (r2 d : ℝ) := by exact_mod_cast hr
    positivity
  have hU := iUnion_S_ray_eq_Ioi d hr k hk
  rw [← hU] at hFi ⊢
  rw [integral_iUnion (s := S_ray d k) (fun _ => measurableSet_Ioc)
    (S_ray_pairwise_disjoint d hr k hk) hFi]
  have hterm : ∀ j : ℕ,
      ∫ u in S_ray d k j, F_ray d k u =
        2 * (k : ℝ) * rNorm d * p (2 * (j + 1)) (ray d k) := by
    intro j
    rw [S_ray, setIntegral_congr_fun measurableSet_Ioc
      (fun u hu => F_ray_eqOn_S_ray d hr k j hk hu)]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]
    have hdiff : ((j + 1 : ℕ) : ℝ) / ((k : ℝ) ^ 2 * (r2 d : ℝ)) -
        (j : ℝ) / ((k : ℝ) ^ 2 * (r2 d : ℝ)) = 1 / ((k : ℝ) ^ 2 * (r2 d : ℝ)) := by
      push_cast; ring
    rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  simp_rw [hterm]
  have hs_succ : Summable (fun j : ℕ => p (2 * (j + 1)) (ray d k)) :=
    (summable_p_even_ray d k).comp_injective (fun _ _ h => by omega)
  rw [tsum_mul_left, G_ray_eq_tsum_even_succ d hr k hk]

lemma F_ray_le_H (d : Fin 3 → ℕ) (hr : 0 < r2 d) {k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (hu : u ∈ Ioi (0 : ℝ)) :
    ‖F_ray d k u‖ ≤ H u := by
  have hu0 : 0 < u := mem_Ioi.mp hu
  rw [Real.norm_of_nonneg (F_ray_nonneg d k u)]
  unfold F_ray
  rw [ite_eq_left_iff.mpr (fun h => absurd hu0 h)]
  set j : ℕ := Nat.ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u)
  have hjpos : 1 ≤ j := Nat.ceil_pos.mpr (by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hr0 : (0 : ℝ) < r2 d := by exact_mod_cast hr
    positivity)
  rw [p_even_ray]
  by_cases hjk : ∃ i : Fin 3, j < k * d i
  · obtain ⟨i, hi⟩ := hjk
    have hR0 : R j (k * d i) = 0 := by
      have hq := q_even_two_mul_of_lt hi
      rw [q_even_two_mul_eq_R_mul_a] at hq
      exact (mul_eq_zero.mp hq).resolve_right (a_pos j).ne'
    have hprod0 : R j (k * d 0) * R j (k * d 1) * R j (k * d 2) = 0 := by
      fin_cases i
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left hR0 _) _
      · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ hR0) _
      · exact mul_eq_zero_of_right _ hR0
    rw [hprod0, zero_mul, mul_zero, mul_zero]
    exact H_nonneg hu0
  · push Not at hjk
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_r2_pos hr
    have hkj₀ : k ≤ j := le_trans (by nlinarith : k ≤ k * d i₀) (hjk i₀)
    have hj2 : 2 ≤ j := le_trans hk hkj₀
    have hk_real : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hr_real : (0 : ℝ) < (r2 d : ℝ) := by exact_mod_cast hr
    have hj_real : (0 : ℝ) < (j : ℝ) := by positivity
    have hR_nonneg : ∀ i : Fin 3, 0 ≤ R j (k * d i) := fun i => by
      rw [R]; positivity
    have hR_prod_le : R j (k * d 0) * R j (k * d 1) * R j (k * d 2) ≤
        exp (-(1 / 3 : ℝ) / u) := by
      have h0 := R_le_exp (hjk 0)
      have h1 := R_le_exp (hjk 1)
      have h2 := R_le_exp (hjk 2)
      have h01 : R j (k * d 0) * R j (k * d 1) ≤
          exp (-2 * ((k * d 0 : ℕ) : ℝ) ^ 2 / (2 * (j : ℝ) + 1)) *
            exp (-2 * ((k * d 1 : ℕ) : ℝ) ^ 2 / (2 * (j : ℝ) + 1)) :=
        mul_le_mul h0 h1 (hR_nonneg 1) (exp_pos _).le
      have h012 : R j (k * d 0) * R j (k * d 1) * R j (k * d 2) ≤
          (exp (-2 * ((k * d 0 : ℕ) : ℝ) ^ 2 / (2 * (j : ℝ) + 1)) *
            exp (-2 * ((k * d 1 : ℕ) : ℝ) ^ 2 / (2 * (j : ℝ) + 1))) *
            exp (-2 * ((k * d 2 : ℕ) : ℝ) ^ 2 / (2 * (j : ℝ) + 1)) :=
        mul_le_mul h01 h2 (hR_nonneg 2) (mul_nonneg (exp_pos _).le (exp_pos _).le)
      refine h012.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine exp_le_exp.mpr ?_
      have hsum : -2 * ((k * d 0 : ℕ) : ℝ) ^ 2 / (2 * (j : ℝ) + 1) +
          -2 * ((k * d 1 : ℕ) : ℝ) ^ 2 / (2 * (j : ℝ) + 1) +
          -2 * ((k * d 2 : ℕ) : ℝ) ^ 2 / (2 * (j : ℝ) + 1) =
          -(2 * ((k : ℝ) ^ 2 * (r2 d : ℝ)) / (2 * (j : ℝ) + 1)) := by
        unfold r2
        push_cast
        ring
      rw [hsum, show -(1 / 3 : ℝ) / u = -(1 / (3 * u)) by ring, neg_le_neg_iff,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hceil_lt : (j : ℝ) - 1 < (k : ℝ) ^ 2 * (r2 d : ℝ) * u := by
        have hlt : j - 1 < j := by omega
        have := Nat.lt_ceil.mp hlt
        have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub hjpos, Nat.cast_one]
        linarith
      have hj_le_2 : (j : ℝ) ≤ 2 * ((j : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
        linarith
      have h2j1 : 2 * (j : ℝ) + 1 ≤ 3 * (j : ℝ) := by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
        linarith
      linarith
    have ha : a j ^ 3 ≤ 1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ))) := a_cube_le j hjpos
    have hRprod_nonneg : 0 ≤ R j (k * d 0) * R j (k * d 1) * R j (k * d 2) :=
      mul_nonneg (mul_nonneg (hR_nonneg 0) (hR_nonneg 1)) (hR_nonneg 2)
    have hrn_nonneg : 0 ≤ rNorm d := Real.sqrt_nonneg _
    have hFeq : (k : ℝ) ^ 2 * (r2 d : ℝ) *
        (2 * (k : ℝ) * rNorm d * (R j (k * d 0) * R j (k * d 1) * R j (k * d 2) * a j ^ 3)) =
        2 * (k : ℝ) ^ 3 * (r2 d : ℝ) * rNorm d *
          (R j (k * d 0) * R j (k * d 1) * R j (k * d 2)) * a j ^ 3 := by ring
    rw [hFeq]
    have hprod : 2 * (k : ℝ) ^ 3 * (r2 d : ℝ) * rNorm d *
        (R j (k * d 0) * R j (k * d 1) * R j (k * d 2)) * a j ^ 3 ≤
        2 * (k : ℝ) ^ 3 * (r2 d : ℝ) * rNorm d * exp (-(1 / 3 : ℝ) / u) *
          (1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ)))) := by
      have h1 := mul_le_mul_of_nonneg_left hR_prod_le (by positivity : 0 ≤ 2 * (k : ℝ) ^ 3 * (r2 d : ℝ) * rNorm d)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (a_nonneg j) 3)
      exact h2.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    refine hprod.trans ?_
    have hj_ge_u : (k : ℝ) ^ 2 * (r2 d : ℝ) * u ≤ (j : ℝ) := Nat.le_ceil _
    have hkr_le : (k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ) ≤ 1 / u := by
      rw [div_le_div_iff₀ hj_real hu0]
      linarith
    have hsqrt_le : Real.sqrt ((k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ)) ≤ Real.sqrt (1 / u) :=
      Real.sqrt_le_sqrt hkr_le
    have halg : 2 * (k : ℝ) ^ 3 * (r2 d : ℝ) * rNorm d * exp (-(1 / 3 : ℝ) / u) *
        (1 / ((2 * (j : ℝ)) * Real.sqrt (2 * (j : ℝ)))) =
        (1 / Real.sqrt 2) *
          (((k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ)) *
            Real.sqrt ((k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ))) *
          exp (-(1 / 3 : ℝ) / u) := by
      unfold rNorm
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hk_real.le, Real.sqrt_mul (by positivity)]
      have hr2sq : Real.sqrt (r2 d : ℝ) ^ 2 = (r2 d : ℝ) := Real.sq_sqrt hr_real.le
      have hne2 : Real.sqrt 2 ≠ 0 := by positivity
      have hnej : Real.sqrt (j : ℝ) ≠ 0 := by positivity
      have hner : Real.sqrt (r2 d : ℝ) ≠ 0 := by positivity
      calc 2 * (k : ℝ) ^ 3 * (r2 d : ℝ) * Real.sqrt (r2 d : ℝ) * exp (-(1 / 3 : ℝ) / u) *
          (1 / (2 * (j : ℝ) * (Real.sqrt 2 * Real.sqrt (j : ℝ))))
          = 2 * (k : ℝ) ^ 3 * (Real.sqrt (r2 d : ℝ) ^ 2) * Real.sqrt (r2 d : ℝ) *
              exp (-(1 / 3 : ℝ) / u) * (1 / (2 * (j : ℝ) * (Real.sqrt 2 * Real.sqrt (j : ℝ)))) := by
            rw [hr2sq]
        _ = (1 / Real.sqrt 2) *
              ((k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ) * ((k : ℝ) * Real.sqrt (r2 d : ℝ) / Real.sqrt (j : ℝ))) *
              exp (-(1 / 3 : ℝ) / u) := by
            rw [hr2sq]; field_simp [hne2, hnej, hner]
    rw [halg]
    have hsqrt2 : (1 : ℝ) / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hpow_le : ((k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ)) *
        Real.sqrt ((k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ)) ≤ (1 / u) * Real.sqrt (1 / u) :=
      mul_le_mul hkr_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have hrpow : (1 / u) * Real.sqrt (1 / u) = u ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hu0.le, ← Real.rpow_neg_one,
        ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]
      norm_num
    rw [H, ← hrpow]
    calc (1 / Real.sqrt 2) *
          (((k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ)) *
            Real.sqrt ((k : ℝ) ^ 2 * (r2 d : ℝ) / (j : ℝ))) * exp (-(1 / 3 : ℝ) / u)
        ≤ 1 * ((1 / u) * Real.sqrt (1 / u)) * exp (-(1 / 3 : ℝ) / u) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          exact mul_le_mul hsqrt2 hpow_le (by positivity) zero_le_one
      _ = (1 / u) * Real.sqrt (1 / u) * exp (-(1 / 3 : ℝ) / u) := by ring

/-! ## §3 Pointwise limit of `F_ray d k u` and dominated convergence -/

lemma tendsto_F_ray_atTop (d : Fin 3 → ℕ) (hr : 0 < r2 d) {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) :
    Tendsto (fun k : ℕ => F_ray d k u) atTop
      (𝓝 ((2 / (Real.pi * Real.sqrt Real.pi)) * (u ^ (-(3 / 2 : ℝ)) * exp (-1 / u)))) := by
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hr0 : (0 : ℝ) < (r2 d : ℝ) := by exact_mod_cast hr
  let j : ℕ → ℕ := fun k => Nat.ceil ((k : ℝ) ^ 2 * (r2 d : ℝ) * u)
  have hj_atTop : Tendsto j atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun M => ?_)
    have hk2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * ((r2 d : ℝ) * u)) atTop atTop :=
      hk2.atTop_mul_const (by positivity)
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hlim (M : ℝ)
    refine ⟨K, fun k hk => ?_⟩
    exact Nat.cast_le.mp ((hK k hk).trans (by
      rw [← mul_assoc]; exact Nat.le_ceil _))
  have hj_div_kr : Tendsto (fun k : ℕ => (j k : ℝ) / ((k : ℝ) ^ 2 * (r2 d : ℝ))) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ => u)
      (h := fun k : ℕ => u + 1 / ((k : ℝ) ^ 2 * (r2 d : ℝ))) tendsto_const_nhds ?_ ?_ ?_
    · have hk2 : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * (r2 d : ℝ)) atTop atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const hr0
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) ^ 2 * (r2 d : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hk2
      simpa using tendsto_const_nhds.add h0
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 * (r2 d : ℝ) := by positivity
      rw [le_div_iff₀ hkpos, mul_comm]
      exact Nat.le_ceil _
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 * (r2 d : ℝ) := by positivity
      have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ 2 * (r2 d : ℝ) * u)
      rw [div_le_iff₀ hkpos]
      have : (u + 1 / ((k : ℝ) ^ 2 * (r2 d : ℝ))) * ((k : ℝ) ^ 2 * (r2 d : ℝ)) =
          (k : ℝ) ^ 2 * (r2 d : ℝ) * u + 1 := by
        field_simp
      rw [this]
      exact hceil.le
  have hkr_div_j : Tendsto (fun k : ℕ => ((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ)) atTop (𝓝 (1 / u)) := by
    have hinv := hj_div_kr.inv₀ hu0.ne'
    simpa [one_div, inv_div] using hinv
  have h2k_le_j : ∀ i : Fin 3, ∀ᶠ k : ℕ in atTop, 2 * (k * d i) ≤ j k := by
    intro i
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * (d i : ℝ) / ((r2 d : ℝ) * u))
    filter_upwards [eventually_ge_atTop (max K 1)] with k hk
    have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
    have hkK : 2 * (d i : ℝ) / ((r2 d : ℝ) * u) < (k : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 1) hk)
    have hle : (2 * (k * d i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * (r2 d : ℝ) * u := by
      have : 2 * (d i : ℝ) < (k : ℝ) * ((r2 d : ℝ) * u) := by
        rwa [div_lt_iff₀ (by positivity)] at hkK
      have hkpos : (0 : ℝ) < k := by positivity
      push_cast
      nlinarith
    have hle' : ((2 * (k * d i) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * (r2 d : ℝ) * u := by
      simpa [Nat.cast_mul] using hle
    exact Nat.cast_le.mp (hle'.trans (Nat.le_ceil _))
  have h2k_all : ∀ᶠ k : ℕ in atTop, ∀ i : Fin 3, 2 * (k * d i) ≤ j k :=
    ((h2k_le_j 0).and ((h2k_le_j 1).and (h2k_le_j 2))).mono fun k ⟨h0, h1, h2⟩ i => by
      fin_cases i <;> assumption
  have hR_lim : Tendsto (fun k : ℕ => R (j k) (k * d 0) * R (j k) (k * d 1) * R (j k) (k * d 2))
      atTop (𝓝 (exp (-1 / u))) := by
    have h_ub : Tendsto (fun k : ℕ => exp (-2 * ((k : ℝ) ^ 2 * (r2 d : ℝ)) / (2 * (j k : ℝ) + 1)))
        atTop (𝓝 (exp (-1 / u))) := by
      have hexp : Tendsto (fun k : ℕ => -2 * ((k : ℝ) ^ 2 * (r2 d : ℝ)) / (2 * (j k : ℝ) + 1))
          atTop (𝓝 (-1 / u)) := by
        have h1 : Tendsto (fun k : ℕ => (((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ)) *
              (-(2 * (j k : ℝ)) / (2 * (j k : ℝ) + 1)))
            atTop (𝓝 ((1 / u) * (-1))) := by
          refine hkr_div_j.mul ?_
          have h2j : Tendsto (fun n : ℕ => (2 * (n : ℝ)) / (2 * (n : ℝ) + 1)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun n : ℕ => 1 + 1 / (2 * (n : ℝ))) atTop (𝓝 (1 + 0)) :=
              tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
                  (tendsto_natCast_atTop_atTop (R := ℝ))))
            have hinv' : Tendsto (fun n : ℕ => (1 + 1 / (2 * (n : ℝ)))⁻¹) atTop (𝓝 1) := by
              simpa using hinv.inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
            refine hinv'.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
          simpa [neg_div] using (h2j.comp hj_atTop).neg
        have hval : (1 / u) * (-1 : ℝ) = -1 / u := by ring
        rw [hval] at h1
        refine h1.congr' (eventually_atTop.mpr ⟨1, fun k _ => ?_⟩)
        have hjk0 : (j k : ℝ) ≠ 0 := by
          have : 0 < j k := Nat.ceil_pos.mpr (by positivity)
          exact Nat.cast_ne_zero.mpr this.ne'
        field_simp
      exact Real.continuous_exp.continuousAt.tendsto.comp hexp
    have h4sum : ∀ k : ℕ,
        (((k * d 0 : ℕ) : ℝ) ^ 4 + ((k * d 1 : ℕ) : ℝ) ^ 4 + ((k * d 2 : ℕ) : ℝ) ^ 4) ≤
          ((k : ℝ) ^ 2 * (r2 d : ℝ)) ^ 2 := by
      intro k
      unfold r2
      push_cast
      nlinarith [sq_nonneg ((k : ℝ) * d 0), sq_nonneg ((k : ℝ) * d 1), sq_nonneg ((k : ℝ) * d 2)]
    have h_lb : Tendsto
        (fun k : ℕ => exp (-((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ) -
            ((k : ℝ) ^ 2 * (r2 d : ℝ)) ^ 2 / (j k : ℝ) ^ 3))
        atTop (𝓝 (exp (-1 / u))) := by
      have hexp : Tendsto
          (fun k : ℕ => -((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ) -
            ((k : ℝ) ^ 2 * (r2 d : ℝ)) ^ 2 / (j k : ℝ) ^ 3)
          atTop (𝓝 (-1 / u - 0)) := by
        have hneg : Tendsto (fun k : ℕ => -((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ))
            atTop (𝓝 (-1 / u)) := by
          simpa [neg_div] using hkr_div_j.neg
        refine hneg.sub ?_
        have h0 : Tendsto
            (fun k : ℕ => (((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ)) ^ 2 / (j k : ℝ))
            atTop (𝓝 0) :=
          (hkr_div_j.pow 2).div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hj_atTop)
        exact h0.congr' (eventually_atTop.mpr ⟨1, fun k _ => by ring⟩)
      have hexp' : Tendsto
          (fun k : ℕ => -((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ) -
            ((k : ℝ) ^ 2 * (r2 d : ℝ)) ^ 2 / (j k : ℝ) ^ 3)
          atTop (𝓝 (-1 / u)) := by simpa using hexp
      exact Real.continuous_exp.continuousAt.tendsto.comp hexp'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lb h_ub ?_ ?_
    · filter_upwards [h2k_all, eventually_ge_atTop 1] with k hkall _
      have hj1 : 1 ≤ j k := Nat.ceil_pos.mpr (by positivity)
      have h0 := exp_le_R (hkall 0) hj1
      have h1 := exp_le_R (hkall 1) hj1
      have h2 := exp_le_R (hkall 2) hj1
      have hprod : exp (-((k * d 0 : ℕ) : ℝ) ^ 2 / (j k : ℝ) - ((k * d 0 : ℕ) : ℝ) ^ 4 / (j k : ℝ) ^ 3) *
          exp (-((k * d 1 : ℕ) : ℝ) ^ 2 / (j k : ℝ) - ((k * d 1 : ℕ) : ℝ) ^ 4 / (j k : ℝ) ^ 3) *
          exp (-((k * d 2 : ℕ) : ℝ) ^ 2 / (j k : ℝ) - ((k * d 2 : ℕ) : ℝ) ^ 4 / (j k : ℝ) ^ 3) ≤
          R (j k) (k * d 0) * R (j k) (k * d 1) * R (j k) (k * d 2) :=
        mul_le_mul (mul_le_mul h0 h1 (exp_pos _).le (by rw [R]; positivity)) h2
          (exp_pos _).le (mul_nonneg (by rw [R]; positivity) (by rw [R]; positivity))
      refine le_trans ?_ hprod
      rw [← Real.exp_add, ← Real.exp_add]
      refine exp_le_exp.mpr ?_
      have hj0 : (0 : ℝ) < j k := by exact_mod_cast hj1
      have hsum_num :
          (-((k * d 0 : ℕ) : ℝ) ^ 2 / (j k : ℝ) - ((k * d 0 : ℕ) : ℝ) ^ 4 / (j k : ℝ) ^ 3) +
          (-((k * d 1 : ℕ) : ℝ) ^ 2 / (j k : ℝ) - ((k * d 1 : ℕ) : ℝ) ^ 4 / (j k : ℝ) ^ 3) +
          (-((k * d 2 : ℕ) : ℝ) ^ 2 / (j k : ℝ) - ((k * d 2 : ℕ) : ℝ) ^ 4 / (j k : ℝ) ^ 3) =
          -((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ) -
            (((k * d 0 : ℕ) : ℝ) ^ 4 + ((k * d 1 : ℕ) : ℝ) ^ 4 + ((k * d 2 : ℕ) : ℝ) ^ 4) / (j k : ℝ) ^ 3 := by
        unfold r2; push_cast; ring
      rw [hsum_num]
      gcongr
      exact h4sum k
    · filter_upwards [h2k_all] with k hkall
      have hk0 : k * d 0 ≤ j k := by have := hkall 0; omega
      have hk1 : k * d 1 ≤ j k := by have := hkall 1; omega
      have hk2 : k * d 2 ≤ j k := by have := hkall 2; omega
      have h0 := R_le_exp hk0
      have h1 := R_le_exp hk1
      have h2 := R_le_exp hk2
      have hprod := mul_le_mul (mul_le_mul h0 h1 (by rw [R]; positivity) (exp_pos _).le) h2
        (by rw [R]; positivity) (mul_nonneg (exp_pos _).le (exp_pos _).le)
      refine hprod.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine exp_le_exp.mpr ?_
      have hsum : -2 * ((k * d 0 : ℕ) : ℝ) ^ 2 / (2 * (j k : ℝ) + 1) +
          -2 * ((k * d 1 : ℕ) : ℝ) ^ 2 / (2 * (j k : ℝ) + 1) +
          -2 * ((k * d 2 : ℕ) : ℝ) ^ 2 / (2 * (j k : ℝ) + 1) =
          -2 * ((k : ℝ) ^ 2 * (r2 d : ℝ)) / (2 * (j k : ℝ) + 1) := by
        unfold r2; push_cast; ring
      rw [hsum]
  have ha_lim : Tendsto (fun k : ℕ => (Real.sqrt (j k : ℝ) * a (j k)) ^ 3)
      atTop (𝓝 ((1 / Real.sqrt Real.pi) ^ 3)) :=
    ((tendsto_sqrt_mul_a.pow 3).comp hj_atTop)
  have hpref : Tendsto (fun k : ℕ =>
      2 * (((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ)) *
        Real.sqrt (((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ)))
      atTop (𝓝 (2 * (1 / u) * Real.sqrt (1 / u))) :=
    (tendsto_const_nhds.mul hkr_div_j).mul (hkr_div_j.sqrt)
  have hprod : Tendsto (fun k : ℕ =>
      (2 * (((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ)) *
          Real.sqrt (((k : ℝ) ^ 2 * (r2 d : ℝ)) / (j k : ℝ))) *
        (Real.sqrt (j k : ℝ) * a (j k)) ^ 3 *
        (R (j k) (k * d 0) * R (j k) (k * d 1) * R (j k) (k * d 2)))
      atTop (𝓝 ((2 * (1 / u) * Real.sqrt (1 / u)) * (1 / Real.sqrt Real.pi) ^ 3 * exp (-1 / u))) :=
    (hpref.mul ha_lim).mul hR_lim
  have hlim_eq : (2 * (1 / u) * Real.sqrt (1 / u)) * (1 / Real.sqrt Real.pi) ^ 3 * exp (-1 / u) =
      (2 / (Real.pi * Real.sqrt Real.pi)) * (u ^ (-(3 / 2 : ℝ)) * exp (-1 / u)) := by
    have hrpow : (1 / u) * Real.sqrt (1 / u) = u ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hu0.le, ← Real.rpow_neg_one,
        ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0]
      norm_num
    have hpi : (1 / Real.sqrt Real.pi) ^ 3 = 1 / (Real.pi * Real.sqrt Real.pi) := by
      rw [div_pow, one_pow, pow_succ, Real.sq_sqrt Real.pi_pos.le]
    rw [hpi, show 2 * (1 / u) * Real.sqrt (1 / u) = 2 * ((1 / u) * Real.sqrt (1 / u)) by ring, hrpow]
    ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := by positivity
  have hjpos : (0 : ℝ) < j k := by
    have : 1 ≤ j k := Nat.ceil_pos.mpr (by positivity)
    positivity
  unfold F_ray rNorm
  rw [ite_eq_left_iff.mpr (fun h => absurd hu0 h), p_even_ray]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hkpos.le]
  have hsqj : (Real.sqrt (j k : ℝ)) ^ 2 = (j k : ℝ) := Real.sq_sqrt hjpos.le
  have hsqj3 : (Real.sqrt (j k : ℝ)) ^ 3 * (Real.sqrt (j k : ℝ))⁻¹ = (j k : ℝ) := by
    have hne : Real.sqrt (j k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hjpos).ne'
    calc (Real.sqrt (j k : ℝ)) ^ 3 * (Real.sqrt (j k : ℝ))⁻¹
        = (Real.sqrt (j k : ℝ)) ^ 2 * (Real.sqrt (j k : ℝ) * (Real.sqrt (j k : ℝ))⁻¹) := by ring
      _ = (j k : ℝ) * 1 := by rw [hsqj, mul_inv_cancel₀ hne]
      _ = (j k : ℝ) := mul_one _
  have hr2sq : Real.sqrt (r2 d : ℝ) ^ 2 = (r2 d : ℝ) := Real.sq_sqrt hr0.le
  have hner : Real.sqrt (r2 d : ℝ) ≠ 0 := by positivity
  have hnej : Real.sqrt (j k : ℝ) ≠ 0 := by positivity
  calc 2 * ((k : ℝ) ^ 2 * (r2 d : ℝ) / (j k : ℝ)) *
        ((k : ℝ) * Real.sqrt (r2 d : ℝ) / Real.sqrt (j k : ℝ)) *
        (Real.sqrt (j k : ℝ) * a (j k)) ^ 3 *
        (R (j k) (k * d 0) * R (j k) (k * d 1) * R (j k) (k * d 2))
      = 2 * (k : ℝ) ^ 3 * (r2 d : ℝ) * Real.sqrt (r2 d : ℝ) *
          ((j k : ℝ)⁻¹ * (Real.sqrt (j k : ℝ) ^ 3 * (Real.sqrt (j k : ℝ))⁻¹)) *
          (R (j k) (k * d 0) * R (j k) (k * d 1) * R (j k) (k * d 2) * a (j k) ^ 3) := by ring
    _ = 2 * (k : ℝ) ^ 3 * (r2 d : ℝ) * Real.sqrt (r2 d : ℝ) * ((j k : ℝ)⁻¹ * (j k : ℝ)) *
          (R (j k) (k * d 0) * R (j k) (k * d 1) * R (j k) (k * d 2) * a (j k) ^ 3) := by rw [hsqj3]
    _ = (k : ℝ) ^ 2 * (r2 d : ℝ) * (2 * (k : ℝ) * Real.sqrt (r2 d : ℝ) *
          (R (j k) (k * d 0) * R (j k) (k * d 1) * R (j k) (k * d 2) * a (j k) ^ 3)) := by
        rw [inv_mul_cancel₀ hjpos.ne', mul_one]; ring

/-! ## §4 Main off-axis far-field theorems -/

theorem ray_G_le_div (d : Fin 3 → ℕ) (hr : 0 < r2 d) (k : ℕ) (hk : 2 ≤ k) :
    G (ray d k) ≤ Real.sqrt (3 * Real.pi) / (2 * (k : ℝ) * rNorm d) := by
  have hk1 : 1 ≤ k := by omega
  have hrnorm : 0 < rNorm d := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have hH_int : IntegrableOn H (Ioi 0) :=
    integrableOn_rpow_neg_three_halves_mul_exp (c := (1 / 3 : ℝ)) (by norm_num)
  have hF_int : IntegrableOn (F_ray d k) (Ioi 0) := by
    refine hH_int.mono' (measurable_F_ray d k).aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => F_ray_le_H d hr hk hu)
  have hint_le : ∫ u in Ioi 0, F_ray d k u ≤ ∫ u in Ioi 0, H u := by
    refine setIntegral_mono_on hF_int hH_int measurableSet_Ioi (fun u hu => ?_)
    have := F_ray_le_H d hr hk hu
    rwa [Real.norm_of_nonneg (F_ray_nonneg d k u)] at this
  rw [integral_F_ray_eq d hr k hk1 hF_int] at hint_le
  have hH_val : ∫ u in Ioi 0, H u = Real.sqrt (3 * Real.pi) := by
    simpa [H, show (1 : ℝ) / 3 = (1 / 3 : ℝ) by norm_num, div_eq_mul_inv, mul_comm] using
      integral_rpow_neg_three_halves_mul_exp (c := (1 / 3 : ℝ)) (by norm_num)
  rw [hH_val] at hint_le
  have hkpos : (0 : ℝ) < 2 * (k : ℝ) * rNorm d := by positivity
  exact (le_div_iff₀ hkpos).mpr (by linarith)

lemma norm_ray_eq (d : Fin 3 → ℕ) (k : ℕ) :
    Real.sqrt (∑ i : Fin 3, (ray d k i : ℝ) ^ 2) = 2 * (k : ℝ) * rNorm d := by
  have hsum : ∑ i : Fin 3, (ray d k i : ℝ) ^ 2 = (2 * (k : ℝ)) ^ 2 * (r2 d : ℝ) := by
    rw [Fin.sum_univ_three]
    unfold ray r2
    push_cast
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), rNorm]

/-- **Main theorem (`H1`, off-axis far field along every non-zero natural ray):**
for EVERY `d : Fin 3 → ℕ` with `d ≠ 0`, `|ray d k| * G (ray d k) → 2 / π` as `k → ∞`. -/
theorem nat_ray_far_field (d : Fin 3 → ℕ) (hd : d ≠ 0) :
    Tendsto (fun k : ℕ => Real.sqrt (∑ i : Fin 3, (ray d k i : ℝ) ^ 2) * G (ray d k))
      atTop (𝓝 (2 / Real.pi)) := by
  have hr : 0 < r2 d := by
    apply r2_pos_of_ne_zero
    by_contra h
    push Not at h
    exact hd (funext fun i => Nat.eq_zero_of_le_zero (by simpa using h i))
  have hH_int : IntegrableOn H (Ioi 0) :=
    integrableOn_rpow_neg_three_halves_mul_exp (c := (1 / 3 : ℝ)) (by norm_num)
  let Φ : ℝ → ℝ := fun u => (2 / (Real.pi * Real.sqrt Real.pi)) * (u ^ (-(3 / 2 : ℝ)) * exp (-1 / u))
  have hF_tend_shift :
      Tendsto (fun k : ℕ => ∫ u in Ioi 0, F_ray d (k + 2) u) atTop (𝓝 (∫ u in Ioi 0, Φ u)) := by
    refine tendsto_integral_of_dominated_convergence H ?_ hH_int ?_ ?_
    · intro k
      exact (measurable_F_ray d (k + 2)).aestronglyMeasurable
    · intro k
      exact ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => F_ray_le_H d hr (by omega) hu)
    · exact ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu =>
        (tendsto_F_ray_atTop d hr hu).comp (tendsto_add_atTop_nat 2))
  have hF_tend : Tendsto (fun k : ℕ => ∫ u in Ioi 0, F_ray d k u) atTop (𝓝 (∫ u in Ioi 0, Φ u)) :=
    (tendsto_add_atTop_iff_nat 2).mp hF_tend_shift
  have hΦ_int : ∫ u in Ioi 0, Φ u = 2 / Real.pi := by
    have h1 := integral_rpow_neg_three_halves_mul_exp (c := (1 : ℝ)) one_pos
    have heq : ∫ u in Ioi 0, Φ u =
        (2 / (Real.pi * Real.sqrt Real.pi)) * ∫ u in Ioi 0, u ^ (-(3 / 2 : ℝ)) * exp (-1 / u) :=
      MeasureTheory.integral_const_mul _ _
    rw [heq]
    have h1' : ∫ u in Ioi 0, u ^ (-(3 / 2 : ℝ)) * exp (-1 / u) = Real.sqrt Real.pi := by
      simpa [div_one] using h1
    rw [h1']
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hne, hpi]
  rw [hΦ_int] at hF_tend
  refine hF_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hFi : IntegrableOn (F_ray d k) (Ioi 0) :=
    hH_int.mono' (measurable_F_ray d k).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => F_ray_le_H d hr hk hu))
  rw [integral_F_ray_eq d hr k (by omega) hFi, norm_ray_eq d k]

/-- **Extension to ALL signed non-zero integer rays `d : Fin 3 → ℤ` (`d ≠ 0`):**
along `n(k) = (2 k d₀, 2 k d₁, 2 k d₂)`, `|n(k)| * G (n(k)) → 2 / π` as `k → ∞`. -/
theorem ray_far_field (d : Fin 3 → ℤ) (hd : d ≠ 0) :
    Tendsto (fun k : ℕ => Real.sqrt (∑ i : Fin 3, (rayInt d k i : ℝ) ^ 2) * G (rayInt d k))
      atTop (𝓝 (2 / Real.pi)) := by
  let dNat : Fin 3 → ℕ := fun i => (d i).natAbs
  have hdNat : dNat ≠ 0 := by
    intro h
    apply hd
    ext i
    have hi : dNat i = 0 := congrFun h i
    exact Int.natAbs_eq_zero.mp hi
  have hG : ∀ k : ℕ, G (rayInt d k) = G (ray dNat k) := by
    intro k
    rw [← G_abs (rayInt d k)]
    congr 1
    ext i
    unfold ray rayInt dNat
    rw [Int.natAbs_mul, Int.natAbs_mul]
    simp
  have hnorm : ∀ k : ℕ,
      Real.sqrt (∑ i : Fin 3, (rayInt d k i : ℝ) ^ 2) =
        Real.sqrt (∑ i : Fin 3, (ray dNat k i : ℝ) ^ 2) := by
    intro k
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hZ : rayInt d k i ^ 2 = ray dNat k i ^ 2 := by
      unfold ray rayInt dNat
      have hsq : d i ^ 2 = ((d i).natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq (d i)]
      have hlhs : (2 * ((k : ℤ) * d i)) ^ 2 = 4 * (k : ℤ) ^ 2 * d i ^ 2 := by ring
      have hrhs : (2 * ((k * (d i).natAbs : ℕ) : ℤ)) ^ 2 = 4 * (k : ℤ) ^ 2 * ((d i).natAbs : ℤ) ^ 2 := by
        push_cast; ring
      rw [hlhs, hrhs, hsq]
    exact_mod_cast hZ
  simpa only [hG, hnorm] using nat_ray_far_field dNat hdNat

/-- **Face diagonal `(2k, 2k, 0)` corollary:** `2 * √2 * k * G ![2k, 2k, 0] → 2 / π`. -/
theorem face_diagonal_far_field :
    Tendsto (fun k : ℕ => 2 * Real.sqrt 2 * (k : ℝ) * G ![2 * (k : ℤ), 2 * (k : ℤ), 0])
      atTop (𝓝 (2 / Real.pi)) := by
  have h := nat_ray_far_field ![1, 1, 0] (by decide)
  refine h.congr' (eventually_atTop.mpr ⟨0, fun k _ => ?_⟩)
  have hray : ray ![1, 1, 0] k = ![2 * (k : ℤ), 2 * (k : ℤ), 0] := by
    ext i; fin_cases i <;> simp [ray]
  have hrn : rNorm ![1, 1, 0] = Real.sqrt 2 := by
    unfold rNorm r2; norm_num
  rw [norm_ray_eq, hrn, hray]
  ring

/-- **Space diagonal `(2k, 2k, 2k)` corollary:** `2 * √3 * k * G ![2k, 2k, 2k] → 2 / π`. -/
theorem space_diagonal_far_field :
    Tendsto (fun k : ℕ => 2 * Real.sqrt 3 * (k : ℝ) * G ![2 * (k : ℤ), 2 * (k : ℤ), 2 * (k : ℤ)])
      atTop (𝓝 (2 / Real.pi)) := by
  have h := nat_ray_far_field ![1, 1, 1] (by decide)
  refine h.congr' (eventually_atTop.mpr ⟨0, fun k _ => ?_⟩)
  have hray : ray ![1, 1, 1] k = ![2 * (k : ℤ), 2 * (k : ℤ), 2 * (k : ℤ)] := by
    ext i; fin_cases i <;> simp [ray]
  have hrn : rNorm ![1, 1, 1] = Real.sqrt 3 := by
    unfold rNorm r2; norm_num
  rw [norm_ray_eq, hrn, hray]
  ring

/-- **Join with `TheSteadyCountIsUnique`:** every steady count `f` balancing a point source `s` at `0`
and vanishing far satisfies `|n(k)| * f (n(k)) → 2 * s / π` along EVERY non-zero integer ray
`n(k) = (2 * k * d₀, 2 * k * d₁, 2 * k * d₂)`. -/
theorem steady_count_ray_far_field (f : (Fin 3 → ℤ) → ℝ) (s : ℝ)
    (hf : ∀ n, f n - (1 / 8) * ∑ σ : Fin 3 → Bool, f (n + sgn σ) = if n = 0 then s else 0)
    (vf : VanishesFar f) (d : Fin 3 → ℤ) (hd : d ≠ 0) :
    Tendsto (fun k : ℕ => Real.sqrt (∑ i : Fin 3, (rayInt d k i : ℝ) ^ 2) * f (rayInt d k))
      atTop (𝓝 (s * (2 / Real.pi))) := by
  have huniq : ∀ n, f n = s * G n := steady_count_is_the_visit_count f s hf vf
  have hG := (ray_far_field d hd).const_mul s
  refine hG.congr' (eventually_atTop.mpr ⟨0, fun k _ => ?_⟩)
  dsimp
  rw [huniq (rayInt d k)]
  ring

/-- Concrete witness of `steady_count_ray_far_field` for `f := fun n => 3 * G n` (`s = 3`) along
the face diagonal `![1, 1, 0]` (`(2k, 2k, 0)`) and space diagonal `![1, -1, 1]` (`(2k, -2k, 2k)`). -/
theorem witness_off_axis_far_field :
    Tendsto (fun k : ℕ => Real.sqrt (∑ i : Fin 3, (rayInt ![1, 1, 0] k i : ℝ) ^ 2) * (3 * G (rayInt ![1, 1, 0] k)))
      atTop (𝓝 (3 * (2 / Real.pi))) ∧
    Tendsto (fun k : ℕ => Real.sqrt (∑ i : Fin 3, (rayInt ![1, -1, 1] k i : ℝ) ^ 2) * G (rayInt ![1, -1, 1] k))
      atTop (𝓝 (2 / Real.pi)) := by
  refine ⟨?_, ray_far_field ![1, -1, 1] (by decide)⟩
  have hbal3 : ∀ n, (3 * G n) - (1 / 8) * ∑ σ : Fin 3 → Bool, (3 * G (n + sgn σ)) =
      if n = 0 then (3 : ℝ) else 0 := by
    intro n
    have hg := visit_count_balance n
    rw [← Finset.mul_sum]
    split_ifs at hg ⊢ <;> linarith
  exact steady_count_ray_far_field (fun n => 3 * G n) 3 hbal3
    (G_vanishes_far.const_mul 3) ![1, 1, 0] (by decide)

end

end Physics.Gravity.TheFarFieldOffTheAxes

#print axioms Physics.Gravity.TheFarFieldOffTheAxes.ray_G_le_div
#print axioms Physics.Gravity.TheFarFieldOffTheAxes.nat_ray_far_field
#print axioms Physics.Gravity.TheFarFieldOffTheAxes.ray_far_field
#print axioms Physics.Gravity.TheFarFieldOffTheAxes.face_diagonal_far_field
#print axioms Physics.Gravity.TheFarFieldOffTheAxes.space_diagonal_far_field
#print axioms Physics.Gravity.TheFarFieldOffTheAxes.steady_count_ray_far_field
#print axioms Physics.Gravity.TheFarFieldOffTheAxes.witness_off_axis_far_field
