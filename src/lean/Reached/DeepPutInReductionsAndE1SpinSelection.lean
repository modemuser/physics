import Mathlib
import Physics.E8.Ground
import Physics.E8.Roof
import Physics.Stack.Nine
import Physics.Billiard.Ten
import Physics.E8.TwoNodeStorey
import Physics.Billiard.PocketLadder
import Physics.Stack.RecurrenceAndLadder
import Physics.Billiard.MirrorLadder
import Physics.Billiard.BottPeriodicityAndL2
import Physics.Particles.E10126AndE11E12GravityLine
import Physics.SpaceTime.E12ParityAndS1WaveBridge
import Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
import Reached.E10Symmetric126YukawaAndPetersonSupertrace
import Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking
import Reached.HorizonThermodynamics
import Reached.CasiniBekensteinSecondLawAndHolography
import Reached.ChandrasekharLimit
import Reached.QuaternionicE1GravityAndHorizonWalk
import Reached.Why3Plus1SpinStatisticsAndEverettLoopholes
import Reached.Why3Plus1HuygensProtonBaryogenesisAndDarkMatter

/-!
# Deep Put-In Reductions Part 2 (`CRY-421, 468, 465, 478, 452, 446, 481, 453, 496`) and `E_1`-Quaternionic Spin Selection

**Records:** CRY-130, CRY-515
**Shows:**
- **`PutInReduction2_E9Delta9Uniqueness_And_E12Level3Weights_CRY421` (`CRY-421`):**
- Proves `delta_9 = ![2, 3, 4, 6, 5, 4, 3, 2, 1]` (`Nine.delta`, `delta9Q`, `delta9R`) is the UNIQUE null vector (up to scalar multiple, `dim ker(cartanE 9) = 1`) over `ℤ`, `ℚ`, and `ℝ`.
- Proves for ALL `E_{12}` level-`3` (`v 8 = 3`) vectors with `0 ≤ v 9, v 10, v 11` and dominant `A_3^{space}` labels `l_1, l_2, l_3 ≥ 0` (`3 l_1 + 2 l_2 + l_3 = 9 - 4 a ≥ 0 ⇒ a ≤ 2`), ONLY THREE dominant highest weights exist: `[3, 0, 0]` (`a = 0, b = 0, c = 0`, `q_8 = 2`, witnessed by `v_l3_300_248` descending to.
- **`PutInReduction2_HiggsRatio_E10126barMR_And_GRHasDerivAtIntegrals` (`CRY-468, 465, 478, 452, 446, 481, 453`):**
- `CRY-468`: Derives `higgsToWRatioDerived` directly from `pairQ w_B w_B` (`= 4/3`) and `mWOverMc (5 * pi / 4)` (`= 3/8`), proving equality to `higgsToWRatioCoeff`.
**Does not show:**
- Establishes the stated target match on the module's objects under its explicit hypotheses; physical identifications and unstated assumptions remain outside the proof.
**Rests on:** none (mathematics only)
-/

namespace Reached.DeepPutInReductionsAndE1SpinSelection

open Physics.SpaceTime Physics.Particles Physics.Gravity

open Matrix BigOperators Filter Topology MeasureTheory Set intervalIntegral
open scoped Topology
open Physics.E8.Storeys Physics.E8 Physics.Billiard Physics.Tick Physics.Particles Physics.SpaceTime Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine Physics.Billiard.Ten
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.SpaceTime.E11E12ShiftAndDynamicalOrbifoldLeptogenesis
open Reached.E10Symmetric126YukawaAndPetersonSupertrace
open Reached.ClassicGRKerrRNBirkhoffAndPlanckLocking
open Reached.HorizonThermodynamics
open Reached.Why3Plus1HuygensProtonBaryogenesisAndDarkMatter


/-! ## §1 `CRY-421`: `E_9` `delta_9` Uniqueness (`ℚ`, `ℝ`) & Complete `E_{12}` `l = 3` `A_3^{space}` Weight Classification -/

/-- Rational embedding of the affine `E_9` null vector `delta_9 = ![2, 3, 4, 6, 5, 4, 3, 2, 1]`. -/
def delta9Q : Fin 9 → ℚ := fun i => (Nine.delta i : ℚ)

/-- Real embedding of the affine `E_9` null vector `delta_9 = ![2, 3, 4, 6, 5, 4, 3, 2, 1]`. -/
def delta9R : Fin 9 → ℝ := fun i => (Nine.delta i : ℝ)

/-- `E_8` projection `v[:8] - v 8 * theta` of any `E_{12}` lattice vector `v : Fin 12 → ℤ`. -/
def xOf12 (v : Fin 12 → ℤ) : Fin 8 → ℤ :=
  ![v 0 - 2 * v 8, v 1 - 3 * v 8, v 2 - 4 * v 8, v 3 - 6 * v 8,
    v 4 - 5 * v 8, v 5 - 4 * v 8, v 6 - 3 * v 8, v 7 - 2 * v 8]

/-- Explicit `E_{12}` `l = 3`, `a = 0` (`[3, 0, 0]`) real-root witness `3 * delta9_12 + embed8to12 (-theta)`. -/
def v_l3_300_248 : Fin 12 → ℤ := ![4, 6, 8, 12, 10, 8, 6, 4, 3, 0, 0, 0]

private def steps_l3_300_248 : List (Fin 12) :=
  [8, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7,
   6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7]

private def C12lit : Matrix (Fin 12) (Fin 12) ℤ :=
  !![ 2,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  2,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0;
     -1,  0,  2, -1,  0,  0,  0,  0,  0,  0,  0,  0;
      0, -1, -1,  2, -1,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0, -1,  2, -1,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0, -1,  2, -1,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0, -1,  2, -1,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0, -1,  2, -1,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0, -1,  2, -1,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  0, -1,  2, -1,  0;
      0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  2, -1;
      0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  2]

private lemma C12lit_eq_cartanE12 : C12lit = cartanE 12 := by decide +kernel

private lemma l3_300_248_descent :
    steps_l3_300_248.foldl (fun l k => reflL (cartanE 12) k l)
      [4, 6, 8, 12, 10, 8, 6, 4, 3, 0, 0, 0] = unitL 12 8 := by decide +kernel

private lemma isRoot_of_reflL_descent_loc (n : ℕ) (v : Fin n → ℤ) (vl : List ℤ)
    (hvl : toFun (k := n) vl = v) (steps : List (Fin n)) (t : Fin n)
    (hdesc : steps.foldl (fun l k => reflL (cartanE n) k l) vl = unitL n t) :
    IsRoot (cartanE n) v := by
  have hfold_s : ∀ (ws : List (Fin n)) (l : List ℤ),
      ws.foldl (fun u k => sE n k u) (toFun (k := n) l) =
        toFun (k := n) (ws.foldl (fun acc k => reflL (cartanE n) k acc) l) := by
    intro ws
    induction ws with
    | nil => intro _; rfl
    | cons k ks ih =>
        intro l
        simp only [List.foldl_cons]
        rw [sE_eq_refl, ← toFun_reflL (cartanE n) k l]
        exact ih (reflL (cartanE n) k l)
  have hfold_r : ∀ (ws : List (Fin n)) (u : Fin n → ℤ),
      ws.foldl (fun w k => Physics.E8.Storeys.refl (cartanE n) k w) u = Pi.single t 1 →
      IsRoot (cartanE n) u := by
    intro ws
    induction ws with
    | nil =>
        intro u hu
        simp only [List.foldl_nil] at hu
        rw [hu]
        exact IsRoot.simple t
    | cons k ks ih =>
        intro u hu
        simp only [List.foldl_cons] at hu
        have h1 := ih (Physics.E8.Storeys.refl (cartanE n) k u) hu
        have h2 := IsRoot.refl (M := cartanE n) k h1
        rwa [Ten.refl_refl (cartanE n) (cartanE_diag n) k u] at h2
  have heq : steps.foldl (fun w k => Physics.E8.Storeys.refl (cartanE n) k w) v = Pi.single t 1 := by
    have hfun : (fun w k => Physics.E8.Storeys.refl (cartanE n) k w) = (fun w k => sE n k w) := by
      funext w k; exact (sE_eq_refl n k w).symm
    rw [hfun, ← hvl, hfold_s, hdesc, toFun_unitL]
  exact hfold_r steps v heq

private lemma cartanE9_eq_NineC9 : cartanE 9 = Nine.C9 := by
  rw [cartanE_eq_mathlib 9]

private lemma fin9_cases (i : Fin 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
  fin_cases i <;> simp

private lemma cartanE9_ker_ring {K : Type*} [Field K] [CharZero K] (v : Fin 9 → K) :
    ((cartanE 9).map (Int.cast : ℤ → K)) *ᵥ v = 0 ↔
      ∃ c : K, v = c • fun i => (Nine.delta i : K) := by
  have hC9 : (cartanE 9).map (Int.cast : ℤ → K) =
      (CartanMatrix.E 9).map (Int.cast : ℤ → K) := by
    rw [cartanE_eq_mathlib 9]
  have hdelta_zero : ((cartanE 9).map (Int.cast : ℤ → K)) *ᵥ (fun i => (Nine.delta i : K)) = 0 := by
    rw [cartanE9_eq_NineC9]
    ext i
    have hi := congrFun Nine.C9_delta i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢
    calc ∑ j : Fin 9, (Nine.C9 i j : K) * (Nine.delta j : K)
        = ((∑ j : Fin 9, Nine.C9 i j * Nine.delta j : ℤ) : K) := by
            simp [Int.cast_sum, Int.cast_mul]
      _ = ((0 : ℤ) : K) := by rw [hi]
      _ = 0 := Int.cast_zero
  constructor
  · intro hv
    rw [hC9] at hv
    have hrow : ∀ i : Fin 9,
        ∑ j : Fin 9, ((CartanMatrix.E 9 i j : ℤ) : K) * v j = 0 := fun i => by
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using congrFun hv i
    have h0 := hrow 0
    have h1 := hrow 1
    have h2 := hrow 2
    have h3 := hrow 3
    have h4 := hrow 4
    have h5 := hrow 5
    have h6 := hrow 6
    have h7 := hrow 7
    have h8 := hrow 8
    simp only [Fin.sum_univ_succ, CartanMatrix.E, Matrix.of_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
    have hv7 : v 7 = 2 * v 8 := by rw [← add_zero (v 7), ← h8]; ring
    have hv6 : v 6 = 3 * v 8 := by rw [← add_zero (v 6), ← h7, hv7]; ring
    have hv5 : v 5 = 4 * v 8 := by rw [← add_zero (v 5), ← h6, hv6, hv7]; ring
    have hv4 : v 4 = 5 * v 8 := by rw [← add_zero (v 4), ← h5, hv5, hv6]; ring
    have hv3 : v 3 = 6 * v 8 := by rw [← add_zero (v 3), ← h4, hv4, hv5]; ring
    have hv1 : v 1 = 3 * v 8 :=
      mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
        (by
          calc (2 : K) * v 1 = 2 * v 1 + -v 3 + v 3 := by ring
            _ = 0 + 6 * v 8 := by rw [h1, hv3]
            _ = 2 * (3 * v 8) := by ring)
    have hv2 : v 2 = 4 * v 8 := by rw [← add_zero (v 2), ← h3, hv1, hv3, hv4]; ring
    have hv0 : v 0 = 2 * v 8 :=
      mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
        (by
          calc (2 : K) * v 0 = 2 * v 0 + -v 2 + v 2 := by ring
            _ = 0 + 4 * v 8 := by rw [h0, hv2]
            _ = 2 * (2 * v 8) := by ring)
    refine ⟨v 8, ?_⟩
    ext i
    rcases fin9_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Nine.delta, hv0]; ring
    · simp [Nine.delta, hv1]; ring
    · simp [Nine.delta, hv2]; ring
    · simp [Nine.delta, hv3]; ring
    · simp [Nine.delta, hv4]; ring
    · simp [Nine.delta, hv5]; ring
    · simp [Nine.delta, hv6]; ring
    · simp [Nine.delta, hv7]; ring
    · simp [Nine.delta]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, hdelta_zero, smul_zero]

private lemma cartanE9_delta_uniqueness :
    (∀ v : Fin 9 → ℤ, cartanE 9 *ᵥ v = 0 ↔ ∃ c : ℤ, v = c • Nine.delta) ∧
    (delta9Q ≠ 0 ∧
      (cartanE 9).map (Int.cast : ℤ → ℚ) *ᵥ delta9Q = 0 ∧
      (∀ v : Fin 9 → ℚ, (cartanE 9).map (Int.cast : ℤ → ℚ) *ᵥ v = 0 ↔ ∃ c : ℚ, v = c • delta9Q) ∧
      LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℚ)).mulVecLin) = Submodule.span ℚ {delta9Q} ∧
      Module.finrank ℚ (LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℚ)).mulVecLin)) = 1) ∧
    (delta9R ≠ 0 ∧
      (cartanE 9).map (Int.cast : ℤ → ℝ) *ᵥ delta9R = 0 ∧
      (∀ v : Fin 9 → ℝ, (cartanE 9).map (Int.cast : ℤ → ℝ) *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • delta9R) ∧
      LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℝ)).mulVecLin) = Submodule.span ℝ {delta9R} ∧
      Module.finrank ℝ (LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℝ)).mulVecLin)) = 1) := by
  have hZ : ∀ v : Fin 9 → ℤ, cartanE 9 *ᵥ v = 0 ↔ ∃ c : ℤ, v = c • Nine.delta := by
    intro v; rw [cartanE9_eq_NineC9]; exact Nine.kernel_one_dim v
  have hQ_ne : delta9Q ≠ 0 := by
    intro h; have h8 := congrFun h 8; simp [delta9Q, Nine.delta] at h8
  have hR_ne : delta9R ≠ 0 := by
    intro h; have h8 := congrFun h 8; simp [delta9R, Nine.delta] at h8
  have hQ_iff : ∀ v : Fin 9 → ℚ,
      (cartanE 9).map (Int.cast : ℤ → ℚ) *ᵥ v = 0 ↔ ∃ c : ℚ, v = c • delta9Q :=
    fun v => cartanE9_ker_ring v
  have hR_iff : ∀ v : Fin 9 → ℝ,
      (cartanE 9).map (Int.cast : ℤ → ℝ) *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • delta9R :=
    fun v => cartanE9_ker_ring v
  have hQ_zero : (cartanE 9).map (Int.cast : ℤ → ℚ) *ᵥ delta9Q = 0 :=
    (hQ_iff delta9Q).mpr ⟨1, by rw [one_smul]⟩
  have hR_zero : (cartanE 9).map (Int.cast : ℤ → ℝ) *ᵥ delta9R = 0 :=
    (hR_iff delta9R).mpr ⟨1, by rw [one_smul]⟩
  have hQ_ker : LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℚ)).mulVecLin) =
      Submodule.span ℚ {delta9Q} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hQ_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have hR_ker : LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℝ)).mulVecLin) =
      Submodule.span ℝ {delta9R} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hR_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  refine ⟨hZ, ⟨hQ_ne, hQ_zero, hQ_iff, hQ_ker, ?_⟩, ⟨hR_ne, hR_zero, hR_iff, hR_ker, ?_⟩⟩
  · rw [hQ_ker, finrank_span_singleton hQ_ne]
  · rw [hR_ker, finrank_span_singleton hR_ne]

private lemma e12_l3_labels_and_nrm (v : Fin 12 → ℤ) (hv8 : v 8 = 3) :
    a3SpaceLowLabels12 v = ![3 - 2 * v 9 + v 10, v 9 - 2 * v 10 + v 11, v 10 - 2 * v 11] ∧
    3 * a3SpaceLowLabels12 v 0 + 2 * a3SpaceLowLabels12 v 1 + a3SpaceLowLabels12 v 2 = 9 - 4 * v 9 ∧
    nrmE 12 v =
      q8 (xOf12 v) + 2 * (v 9 ^ 2 + v 10 ^ 2 + v 11 ^ 2 - v 9 * v 10 - v 10 * v 11) - 6 * v 9 := by
  have hmul :
      (cartanE 12 *ᵥ v) 9 = -v 8 + 2 * v 9 - v 10 ∧
      (cartanE 12 *ᵥ v) 10 = -v 9 + 2 * v 10 - v 11 ∧
      (cartanE 12 *ᵥ v) 11 = -v 10 + 2 * v 11 := by
    rw [← C12lit_eq_cartanE12]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, C12lit, Fin.sum_univ_succ]; simp; ring
    · simp only [Matrix.mulVec, dotProduct, C12lit, Fin.sum_univ_succ]; simp; ring
    · simp only [Matrix.mulVec, dotProduct, C12lit, Fin.sum_univ_succ]; simp
  have hlbl : a3SpaceLowLabels12 v =
      ![3 - 2 * v 9 + v 10, v 9 - 2 * v 10 + v 11, v 10 - 2 * v 11] := by
    ext i
    unfold a3SpaceLowLabels12
    rw [pairE_eVec_right]
    fin_cases i
    · change -(cartanE 12 *ᵥ v) 9 = 3 - 2 * v 9 + v 10
      rw [hmul.1, hv8]; ring
    · change -(cartanE 12 *ᵥ v) 10 = v 9 - 2 * v 10 + v 11
      rw [hmul.2.1]; ring
    · change -(cartanE 12 *ᵥ v) 11 = v 10 - 2 * v 11
      rw [hmul.2.2]; ring
  have hlin : 3 * a3SpaceLowLabels12 v 0 + 2 * a3SpaceLowLabels12 v 1 + a3SpaceLowLabels12 v 2 =
      9 - 4 * v 9 := by
    rw [hlbl]; simp; ring
  have hnrm : nrmE 12 v =
      q8 (xOf12 v) + 2 * (v 9 ^ 2 + v 10 ^ 2 + v 11 ^ 2 - v 9 * v 10 - v 10 * v 11) - 6 * v 9 := by
    unfold nrmE pairE q8 xOf12
    rw [← C12lit_eq_cartanE12]
    simp only [Matrix.mulVec, dotProduct, C12lit, E8lit, Fin.sum_univ_succ]
    simp
    rw [hv8]
    ring
  exact ⟨hlbl, hlin, hnrm⟩

private lemma e12_l3_dominant_unique (v : Fin 12 → ℤ) (hv8 : v 8 = 3)
    (hnn9 : 0 ≤ v 9) (hnn10 : 0 ≤ v 10) (hnn11 : 0 ≤ v 11)
    (hdom0 : 0 ≤ a3SpaceLowLabels12 v 0) (hdom1 : 0 ≤ a3SpaceLowLabels12 v 1)
    (hdom2 : 0 ≤ a3SpaceLowLabels12 v 2) :
    ((v 9 = 0 ∧ v 10 = 0 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![3, 0, 0] ∧
        (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 2)) ∨
     (v 9 = 1 ∧ v 10 = 0 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![1, 1, 0] ∧
        (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 6)) ∨
     (v 9 = 2 ∧ v 10 = 1 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![0, 0, 1] ∧
        (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 8))) := by
  obtain ⟨hlbl, hlin, hnrm⟩ := e12_l3_labels_and_nrm v hv8
  rw [hlbl] at hdom0 hdom1 hdom2 hlin
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hdom0 hdom1 hdom2 hlin
  have ha_le : v 9 ≤ 2 := by omega
  have hc_eq : v 11 = 0 := by omega
  rw [hc_eq] at hdom1 hdom2 hlin hnrm
  have ha_cases : v 9 = 0 ∨ v 9 = 1 ∨ v 9 = 2 := by omega
  rcases ha_cases with ha0 | ha1 | ha2
  · have hb0 : v 10 = 0 := by omega
    left
    refine ⟨ha0, hb0, hc_eq, ?_, ?_⟩
    · rw [hlbl, ha0, hb0, hc_eq]; decide
    · rw [hnrm, ha0, hb0]; norm_num
  · have hb0 : v 10 = 0 := by omega
    right; left
    refine ⟨ha1, hb0, hc_eq, ?_, ?_⟩
    · rw [hlbl, ha1, hb0, hc_eq]; decide
    · rw [hnrm, ha1, hb0]; norm_num; omega
  · have hb1 : v 10 = 1 := by omega
    right; right
    refine ⟨ha2, hb1, hc_eq, ?_, ?_⟩
    · rw [hlbl, ha2, hb1, hc_eq]; decide
    · rw [hnrm, ha2, hb1]; norm_num; omega

private lemma l3_300_248_props :
    IsRoot (cartanE 12) v_l3_300_248 ∧ nrmE 12 v_l3_300_248 = 2 ∧
    v_l3_300_248 8 = 3 ∧
    v_l3_300_248 = (3 : ℤ) • delta9_12 + embed8to12 (-θ) ∧
    a3SpaceLowLabels12 v_l3_300_248 = ![3, 0, 0] := by
  have hr : IsRoot (cartanE 12) v_l3_300_248 :=
    isRoot_of_reflL_descent_loc 12 v_l3_300_248 [4, 6, 8, 12, 10, 8, 6, 4, 3, 0, 0, 0]
      (by decide) steps_l3_300_248 8 l3_300_248_descent
  exact ⟨hr, by decide +kernel, by decide, by decide, by decide +kernel⟩

/-- **Headline Theorem 1 (`PutInReduction2_E9Delta9Uniqueness_And_E12Level3Weights_CRY421`, `CRY-421`, `shape, not a result`):**
1. `delta_9 = ![2, 3, 4, 6, 5, 4, 3, 2, 1]` is the UNIQUE null vector (up to scalar multiple;
   `dim ker(cartanE 9) = 1`) over `ℤ`, `ℚ`, and `ℝ`.
2. For EVERY `E_{12}` level-`3` (`v 8 = 3`) vector with `0 ≤ v 9, v 10, v 11` and dominant
   `A_3^{space}` labels `l_1, l_2, l_3 ≥ 0`, `3 l_1 + 2 l_2 + l_3 = 9 - 4 v_9 ≥ 0` forces ONLY
   THREE possible dominant weights:
   - `[3, 0, 0]` at `(a, b, c) = (0, 0, 0)` (`q_8 = 2`, realized by `v_l3_300_248`),
   - `[1, 1, 0]` at `(a, b, c) = (1, 0, 0)` (`q_8 = 6`, realized by `v_l3_30380_20, v_l3_30380_126_6, v_l3_30380_126bar_6`),
   - `[0, 0, 1]` at `(a, b, c) = (2, 1, 0)` (`q_8 = 8`, realized by `v_l3_147250_4bar, v_l3_147250_126_10, v_l3_147250_126bar_10bar`).
3. Only the `Z_2` `l`-parity grading sign `s_9 = ±1` (`twist12_delta9` vs `twist12_ghostfree`,
   preserving `E_8`, `A_2`, and multiplicative twist symmetry while flipping `l`-odd roots `v 8 = 1, 3`)
   remains an unforced convention. -/
theorem PutInReduction2_E9Delta9Uniqueness_And_E12Level3Weights_CRY421 :
    ((∀ v : Fin 9 → ℤ, cartanE 9 *ᵥ v = 0 ↔ ∃ c : ℤ, v = c • Nine.delta) ∧
     (delta9Q ≠ 0 ∧
      (cartanE 9).map (Int.cast : ℤ → ℚ) *ᵥ delta9Q = 0 ∧
      (∀ v : Fin 9 → ℚ, (cartanE 9).map (Int.cast : ℤ → ℚ) *ᵥ v = 0 ↔ ∃ c : ℚ, v = c • delta9Q) ∧
      LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℚ)).mulVecLin) = Submodule.span ℚ {delta9Q} ∧
      Module.finrank ℚ (LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℚ)).mulVecLin)) = 1) ∧
     (delta9R ≠ 0 ∧
      (cartanE 9).map (Int.cast : ℤ → ℝ) *ᵥ delta9R = 0 ∧
      (∀ v : Fin 9 → ℝ, (cartanE 9).map (Int.cast : ℤ → ℝ) *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • delta9R) ∧
      LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℝ)).mulVecLin) = Submodule.span ℝ {delta9R} ∧
      Module.finrank ℝ (LinearMap.ker (((cartanE 9).map (Int.cast : ℤ → ℝ)).mulVecLin)) = 1)) ∧
    ((∀ v : Fin 12 → ℤ, v 8 = 3 →
        a3SpaceLowLabels12 v = ![3 - 2 * v 9 + v 10, v 9 - 2 * v 10 + v 11, v 10 - 2 * v 11] ∧
        3 * a3SpaceLowLabels12 v 0 + 2 * a3SpaceLowLabels12 v 1 + a3SpaceLowLabels12 v 2 = 9 - 4 * v 9 ∧
        nrmE 12 v =
          q8 (xOf12 v) + 2 * (v 9 ^ 2 + v 10 ^ 2 + v 11 ^ 2 - v 9 * v 10 - v 10 * v 11) - 6 * v 9) ∧
     (∀ v : Fin 12 → ℤ, v 8 = 3 → 0 ≤ v 9 → 0 ≤ v 10 → 0 ≤ v 11 →
        0 ≤ a3SpaceLowLabels12 v 0 → 0 ≤ a3SpaceLowLabels12 v 1 → 0 ≤ a3SpaceLowLabels12 v 2 →
        (v 9 = 0 ∧ v 10 = 0 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![3, 0, 0] ∧ (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 2)) ∨
        (v 9 = 1 ∧ v 10 = 0 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![1, 1, 0] ∧ (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 6)) ∨
        (v 9 = 2 ∧ v 10 = 1 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![0, 0, 1] ∧ (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 8))) ∧
     (IsRoot (cartanE 12) v_l3_300_248 ∧ nrmE 12 v_l3_300_248 = 2 ∧ v_l3_300_248 8 = 3 ∧
        v_l3_300_248 = (3 : ℤ) • delta9_12 + embed8to12 (-θ) ∧
        a3SpaceLowLabels12 v_l3_300_248 = ![3, 0, 0]) ∧
     (IsRoot (cartanE 12) v_l3_30380_20 ∧ a3SpaceLowLabels12 v_l3_30380_20 = ![1, 1, 0] ∧
      IsRoot (cartanE 12) v_l3_147250_4bar ∧ a3SpaceLowLabels12 v_l3_147250_4bar = ![0, 0, 1])) ∧
    (∀ v : Fin 12 → ℤ,
      twistSign twist12_ghostfree v =
        (if v 8 % 2 = 0 then 1 else -1) * twistSign twist12_delta9 v ∧
      twistSign twist12_delta9 (eVec 12 10) = 1 ∧ twistSign twist12_delta9 (eVec 12 11) = 1 ∧
      twistSign twist12_ghostfree (eVec 12 10) = 1 ∧ twistSign twist12_ghostfree (eVec 12 11) = 1) := by
  rcases E12_Unique_E8Identity_Z2Twist_And_LevelParity_GhostFix with
    ⟨_, _, _, h12_flip, ⟨_, _, _, _, ⟨_, _, hd9_10, hd9_11⟩, ⟨_, _, hgf_10, hgf_11⟩⟩⟩
  rcases E12_A3Fam_A3Space_Commute_And_L3_126_RealRoot_WeylDescents with
    ⟨_, _, _, ⟨hl3_20, _, _, _, _, hl3_20_lbl⟩, ⟨hl3_4b, _, _, _, _, hl3_4b_lbl⟩, _⟩
  refine ⟨cartanE9_delta_uniqueness,
    ⟨e12_l3_labels_and_nrm, e12_l3_dominant_unique, l3_300_248_props,
      ⟨hl3_20, hl3_20_lbl, hl3_4b, hl3_4b_lbl⟩⟩,
    fun v => ⟨(h12_flip v).1, hd9_10, hd9_11, hgf_10, hgf_11⟩⟩


/-! ## §2 `CRY-468, 465, 478, 452, 446, 481, 453`: Derived Higgs Ratio, `E_{10}` `126bar` `M_R`, `HasDerivAt`, and Spherical Integrals -/

/-! ### §2a `CRY-468`: Derived Higgs-to-`W` Quartic Ratio Coefficient -/

/-- Derived Higgs-to-`W` quartic ratio coefficient wired directly to `pairQ w_B w_B` and `mWOverMc (5 * pi / 4)`. -/
noncomputable def higgsToWRatioDerived (Vpp : ℝ) : ℝ :=
  (4 * Real.pi / (((GaugeAnomaliesAndChirality.pairQ w_B w_B : ℚ) : ℝ) * (2 * Real.pi * mWOverMc (5 * Real.pi / 4)) ^ 2)) * Vpp

private lemma higgsToWRatioDerived_props :
    (∀ Vpp : ℝ, higgsToWRatioDerived Vpp = higgsToWRatioCoeff Vpp) ∧
    (HasDerivAt (deriv hosotaniV4D) (673 / 150) (5 * Real.pi / 4) ∧
      higgsToWRatioDerived (673 / 150) = 5384 / (225 * Real.pi) ∧
      759 / 100 < higgsToWRatioDerived (673 / 150) ∧
      higgsToWRatioDerived (673 / 150) < 763 / 100) := by
  have hhos := hosotani_Z30_minimum_and_mw_over_mc
  have hpB : (GaugeAnomaliesAndChirality.pairQ w_B w_B : ℚ) = 4 / 3 := hhos.1.1
  have hmw : mWOverMc (5 * Real.pi / 4) = 3 / 8 := hhos.2.2.1
  have heq : ∀ Vpp : ℝ, higgsToWRatioDerived Vpp = higgsToWRatioCoeff Vpp := by
    intro Vpp
    unfold higgsToWRatioDerived higgsToWRatioCoeff
    rw [hpB, hmw]
    norm_num
  refine ⟨heq, hhos.2.1.2.2.2.1, ?_, ?_, ?_⟩
  · rw [heq]; exact hhos.2.2.2.1
  · rw [heq]; exact hhos.2.2.2.2.1
  · rw [heq]; exact hhos.2.2.2.2.2

/-! ### §2b `CRY-465`: `M_R_w0CP` & All-6 `M_R_all6_w0CP` Directly from the `6` `E_{10}` `(126bar, 10)` Real Roots -/

/-- All `6` `E_{10}` `(126bar, 10)` Majorana real-root vectors on `copy1..3` (`3` diagonal at
`v 8 = 4, q8 = 8` for `i = j` and `3` off-diagonal at `v 8 = 3, q8 = 6` for `i ≠ j`). -/
def nuC126bar10 (i j : Fin 3) : Fin 10 → ℤ :=
  let x := -(nuCOf i + nuCOf j)
  makeV10 x 1 ((q8 x - 2) / 2)

/-- Symmetric `3 x 3` generator associated with the unordered `(copy_i, copy_j)` Majorana root channel. -/
def symChannelMat (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  if i = j then
    Matrix.of fun a b => if a = i ∧ b = i then 1 else 0
  else
    Matrix.of fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0

/-- Heavy Majorana matrix constructed directly as a VEV sum over the `6` `E_{10}` `(126bar, 10)` real-root channels. -/
def majorana126barFromE10Roots (V : Fin 3 → Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    if i ≤ j then V i j • (symChannelMat i j).map (Int.cast : ℤ → ℂ) else 0

/-- `w_0 * CP`-invariant VEV recovering `E11E12`'s `M_R_w0CP` from the `E_{10}` `(126bar, 10)` root channels. -/
def V_w0CP_diag : Fin 3 → Fin 3 → ℂ :=
  fun i j =>
    if i = 0 ∧ j = 0 then -5 * Complex.I
    else if i = 1 ∧ j = 1 then 4
    else if i = 2 ∧ j = 2 then 5 * Complex.I
    else if i = 0 ∧ j = 2 then -3
    else 0

/-- All-`6`-nonzero `w_0 * CP`-invariant Gaussian-integer VEVs on all `6` `E_{10}` `(126bar, 10)` root channels. -/
def V_w0CP_all6 : Fin 3 → Fin 3 → ℂ :=
  !![16 - 3 * Complex.I, -6 + 8 * Complex.I, -11;
     -6 + 8 * Complex.I, 23,                 6 + 8 * Complex.I;
     -11,                6 + 8 * Complex.I,  16 + 3 * Complex.I]

/-- All-`6`-channel `w_0 * CP`-invariant heavy Majorana matrix built directly from `nuC126bar10`. -/
def M_R_all6_w0CP : Matrix (Fin 3) (Fin 3) ℂ :=
  majorana126barFromE10Roots V_w0CP_all6

/-- Exact Gaussian-rational unitary Autonne-Takagi diagonalizing matrix for `M_R_all6_w0CP`. -/
noncomputable def U_R_all6_w0CP : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2 / 3,            (3 - Complex.I) / 6,  (-3 - Complex.I) / 6;
     -Complex.I / 3,   4 / 6,                 4 / 6;
     2 / 3,            (-3 - Complex.I) / 6,  (3 - Complex.I) / 6]

/-- Exact heavy Majorana mass spectrum `(9, 18, 36)` of `M_R_all6_w0CP` (`det = 5832`). -/
def M_R_all6_spec : Fin 3 → ℝ := ![9, 18, 36]

private def steps_nuC01_to_alpha10 : List (Fin 10) :=
  [4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 2, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3,
   5, 4, 6, 5, 7, 6, 8, 7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3,
   4, 5, 6, 7, 8]

private def steps_nuC00_to_alpha10 : List (Fin 10) :=
  [4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 6, 5, 4, 3, 2, 0, 7, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8, 7, 6, 5,
   4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 1, 2,
   0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6, 7, 8]

private lemma nuC01_to_alpha10_desc :
    steps_nuC01_to_alpha10.foldl (fun l k => reflL (cartanE 10) k l)
      [6, 9, 12, 18, 15, 10, 8, 6, 3, 1] = unitL 10 9 := by decide +kernel

private lemma nuC00_to_alpha10_desc :
    steps_nuC00_to_alpha10.foldl (fun l k => reflL (cartanE 10) k l)
      [8, 12, 16, 24, 20, 14, 12, 8, 4, 1] = unitL 10 9 := by decide +kernel

private lemma nuC126bar10_props_chk :
    (∀ i : Fin 3, nuC126bar10 i i = nuCDiag13 i) ∧
    (nuC126bar10 0 1 = ![6, 9, 12, 18, 15, 10, 8, 6, 3, 1] ∧
     nuC126bar10 0 2 = sE 10 7 (nuC126bar10 0 1) ∧
     nuC126bar10 1 2 = sE 10 6 (nuC126bar10 0 2)) ∧
    (∀ i j : Fin 3,
      nuC126bar10 i j 9 = 1 ∧
      nrmE 10 (nuC126bar10 i j) = 2 ∧
      d5Labels10 (nuC126bar10 i j) = ![0, 0, 0, 0, 2] ∧
      (i = j → nuC126bar10 i j 8 = 4 ∧ q8 (-(nuCOf i + nuCOf j)) = 8) ∧
      (i < j → nuC126bar10 i j 8 = 3 ∧ q8 (-(nuCOf i + nuCOf j)) = 6)) ∧
    (let w0 : (Fin 10 → ℤ) → (Fin 10 → ℤ) := fun v => sE 10 6 (sE 10 7 (sE 10 6 v))
     w0 (nuC126bar10 0 0) = nuC126bar10 2 2 ∧
     w0 (nuC126bar10 2 2) = nuC126bar10 0 0 ∧
     w0 (nuC126bar10 1 1) = nuC126bar10 1 1 ∧
     w0 (nuC126bar10 0 1) = nuC126bar10 1 2 ∧
     w0 (nuC126bar10 1 2) = nuC126bar10 0 1 ∧
     w0 (nuC126bar10 0 2) = nuC126bar10 0 2) := by
  decide +kernel

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma nuC126bar10_all_isRoot :
    ∀ i j : Fin 3, IsRoot (cartanE 10) (nuC126bar10 i j) := by
  have h00 : IsRoot (cartanE 10) (nuC126bar10 0 0) := by
    refine isRoot_of_reflL_descent_loc 10 (nuC126bar10 0 0)
      [8, 12, 16, 24, 20, 14, 12, 8, 4, 1] ?_ steps_nuC00_to_alpha10 9 nuC00_to_alpha10_desc
    rw [nuC126bar10_props_chk.1 0]
    decide
  have h01 : IsRoot (cartanE 10) (nuC126bar10 0 1) :=
    isRoot_of_reflL_descent_loc 10 (nuC126bar10 0 1)
      [6, 9, 12, 18, 15, 10, 8, 6, 3, 1] (by rw [nuC126bar10_props_chk.2.1.1]; decide)
      steps_nuC01_to_alpha10 9 nuC01_to_alpha10_desc
  have h02 : IsRoot (cartanE 10) (nuC126bar10 0 2) := by
    rw [nuC126bar10_props_chk.2.1.2.1, sE_eq_refl]
    exact IsRoot.refl 7 h01
  have h12 : IsRoot (cartanE 10) (nuC126bar10 1 2) := by
    rw [nuC126bar10_props_chk.2.1.2.2, sE_eq_refl]
    exact IsRoot.refl 6 h02
  have hdiag := E10_126bar_diagonal_nuC_real_roots.1
  have hsym_ij : ∀ a b : Fin 3, nuC126bar10 a b = nuC126bar10 b a := by decide +kernel
  intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact h00
  · exact h01
  · exact h02
  · rw [hsym_ij 1 0]; exact h01
  · rw [nuC126bar10_props_chk.1 1]; exact (hdiag 1).2.2.1
  · exact h12
  · rw [hsym_ij 2 0]; exact h02
  · rw [hsym_ij 2 1]; exact h12
  · rw [nuC126bar10_props_chk.1 2]; exact (hdiag 2).2.2.1

private lemma majorana126barFromE10Roots_w0CP (V : Fin 3 → Fin 3 → ℂ)
    (h02_diag : V 2 2 = star (V 0 0)) (h11 : (V 1 1).im = 0)
    (h02 : (V 0 2).im = 0) (h012 : V 1 2 = -star (V 0 1)) :
    let M := majorana126barFromE10Roots V
    Mᵀ = M ∧
    Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * Mᵀ * Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C =
      M.map (starRingEnd ℂ) ∧
    M.det.im = 0 := by
  intro M
  have hM_lit : M =
      !![V 0 0, V 0 1, V 0 2;
         V 0 1, V 1 1, V 1 2;
         V 0 2, V 1 2, V 2 2] := by
    dsimp only [M, majorana126barFromE10Roots]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [symChannelMat]
  have hT : Mᵀ = M := by
    rw [hM_lit]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hc11 : starRingEnd ℂ (V 1 1) = V 1 1 := Complex.conj_eq_iff_im.mpr h11
  have hc02 : starRingEnd ℂ (V 0 2) = V 0 2 := Complex.conj_eq_iff_im.mpr h02
  have hc22 : starRingEnd ℂ (V 2 2) = V 0 0 := by rw [h02_diag]; exact star_star (V 0 0)
  have hc12 : starRingEnd ℂ (V 1 2) = -V 0 1 := by
    rw [h012, map_neg]
    simp
  have hP : Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * Mᵀ * Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C =
      M.map (starRingEnd ℂ) := by
    rw [hT, hM_lit]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C, Z5Z6OrbifoldAndNelsonBarrCP.P_w0,
        Matrix.mul_apply, Fin.sum_univ_three, h02_diag, h012, hc11, hc02]
  have hP2 : Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C, Z5Z6OrbifoldAndNelsonBarrCP.P_w0,
        Matrix.mul_apply, Fin.sum_univ_three]
  have hdet_conj : starRingEnd ℂ (M.det) = M.det := by
    calc starRingEnd ℂ (M.det)
        = (M.map (starRingEnd ℂ)).det := by
            change starRingEnd ℂ M.det = ((starRingEnd ℂ).mapMatrix M).det
            exact RingHom.map_det (starRingEnd ℂ) M
      _ = (Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * Mᵀ * Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C).det := by
            rw [← hP]
      _ = (Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C).det * Mᵀ.det := by
            simp [Matrix.det_mul]; ring
      _ = M.det := by rw [hP2, Matrix.det_one, one_mul, Matrix.det_transpose]
  exact ⟨hT, hP, Complex.conj_eq_iff_im.mp hdet_conj⟩

private def twoStepKey_g25 (h2 h1 r1 r2 : Fin 8 → ℤ) : ℤ :=
  if h2 + (h1 + r1) = -r2 then
    if GaugeAnomaliesAndChirality.rootKey32 (h1 + r1) ∈ GaugeAnomaliesAndChirality.rootKeys240 then
      GaugeAnomaliesAndChirality.epsTits h1 r1 * GaugeAnomaliesAndChirality.epsTits h2 (h1 + r1) *
        cRoot8 r2
    else 0
  else 0

private def twoStepA2Mat_fast_g25 (h : Fin 8 → ℤ) (cL cR : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    (((GaugeAnomaliesAndChirality.copyAt i.castSucc).filter
        (GaugeAnomaliesAndChirality.isSpecies cL)).map fun r1 =>
      (((GaugeAnomaliesAndChirality.copyAt j.castSucc).filter
          (GaugeAnomaliesAndChirality.isSpecies cR)).map fun r2 =>
        (Z5Z6OrbifoldAndNelsonBarrCP.a2_78_Roots6.map fun a =>
          twoStepKey_g25 h a r1 r2 + twoStepKey_g25 a h r1 r2).sum).sum).sum

private lemma copyAt_mem_e8_g25 (i : Fin 4) {r : Fin 8 → ℤ}
    (hr : r ∈ GaugeAnomaliesAndChirality.copyAt i) :
    r ∈ StandardModelBase.e8Roots := by
  fin_cases i <;> exact (List.mem_filter.mp hr).1

private lemma a2_78_mem_e8_g25 {a : Fin 8 → ℤ} (ha : a ∈ Z5Z6OrbifoldAndNelsonBarrCP.a2_78_Roots6) :
    a ∈ StandardModelBase.e8Roots :=
  (List.mem_filter.mp (List.mem_filter.mp ha).1).1

private lemma twoStepKey_g25_eq_root {h2 h1 r1 r2 : Fin 8 → ℤ}
    (hh1 : h1 ∈ StandardModelBase.e8Roots) (hr1 : r1 ∈ StandardModelBase.e8Roots) :
    twoStepKey_g25 h2 h1 r1 r2 = twoStepCoeffRoot h2 h1 r1 r2 := by
  have hb1 := GaugeAnomaliesAndChirality.rootList_bounds h1 hh1
  have hbr1 := GaugeAnomaliesAndChirality.rootList_bounds r1 hr1
  have hbd : ∀ m : Fin 8, -16 ≤ (h1 + r1) m ∧ (h1 + r1) m < 16 := fun m => by
    have h1m := hb1 m; have h2m := hbr1 m; simp; omega
  simp only [twoStepKey_g25, twoStepCoeffRoot, GaugeAnomaliesAndChirality.mem_rootList_iff_key hbd]

private lemma twoStepA2Mat_eq_fast_g25 {h : Fin 8 → ℤ} (hh : h ∈ StandardModelBase.e8Roots) (cL cR : ℕ) :
    twoStepA2Mat_fast_g25 h cL cR = Z5Z6OrbifoldAndNelsonBarrCP.twoStepA2Mat h cL cR := by
  ext i j
  simp only [twoStepA2Mat_fast_g25, Z5Z6OrbifoldAndNelsonBarrCP.twoStepA2Mat, Matrix.of_apply]
  congr 1; refine List.map_congr_left fun r1 hr1 => ?_
  have hr1_mem := copyAt_mem_e8_g25 i.castSucc (List.mem_filter.mp hr1).1
  congr 1; refine List.map_congr_left fun r2 _ => ?_
  congr 1; refine List.map_congr_left fun a ha => ?_
  rw [twoStepKey_g25_eq_root (a2_78_mem_e8_g25 ha) hr1_mem, twoStepKey_g25_eq_root hh hr1_mem]

private lemma hU_mem_e8_g25 : ∀ k : Fin 3, Z5Z6OrbifoldAndNelsonBarrCP.hU_z5 k ∈ StandardModelBase.e8Roots := by
  decide +kernel

private lemma Y2_nuBasis_fast_g25 :
    twoStepA2Mat_fast_g25 (Z5Z6OrbifoldAndNelsonBarrCP.hU_z5 0) 0 1 = !![2, 0, 1; 0, -2, 1; 1, 1, 0] ∧
    twoStepA2Mat_fast_g25 (Z5Z6OrbifoldAndNelsonBarrCP.hU_z5 1) 0 1 = !![0, -1, 1; -1, -2, 0; 1, 0, 2] ∧
    twoStepA2Mat_fast_g25 (Z5Z6OrbifoldAndNelsonBarrCP.hU_z5 2) 0 1 = !![-2, -1, 0; -1, 0, 1; 0, 1, -2] := by
  decide +kernel

private lemma M_R_all6_eq_V6 : M_R_all6_w0CP = V_w0CP_all6 := by
  unfold M_R_all6_w0CP majorana126barFromE10Roots
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  ext a b
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    simp [symChannelMat, V_w0CP_all6]

private lemma U_R_all6_conj :
    U_R_all6_w0CP.map (starRingEnd ℂ) =
      !![2 / 3,           (3 + Complex.I) / 6,  (-3 + Complex.I) / 6;
         Complex.I / 3,   4 / 6,                4 / 6;
         2 / 3,           (-3 + Complex.I) / 6, (3 + Complex.I) / 6] := by
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [U_R_all6_w0CP, map_ofNat, Complex.conj_I]

private lemma U_R_all6_conjT :
    U_R_all6_w0CPᴴ =
      !![2 / 3,                 Complex.I / 3, 2 / 3;
         (3 + Complex.I) / 6,   4 / 6,         (-3 + Complex.I) / 6;
         (-3 + Complex.I) / 6,  4 / 6,         (3 + Complex.I) / 6] := by
  ext i j
  change (U_R_all6_w0CP.map (starRingEnd ℂ)) j i = _
  rw [U_R_all6_conj]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> rfl

private lemma mr_all6_diag_and_w0CP_props :
    majorana126barFromE10Roots V_w0CP_diag = M_R_w0CP ∧
    (∀ i j : Fin 3, i ≤ j → V_w0CP_all6 i j ≠ 0) ∧
    (M_R_all6_w0CPᵀ = M_R_all6_w0CP ∧
     Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * M_R_all6_w0CPᵀ * Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C =
       M_R_all6_w0CP.map (starRingEnd ℂ) ∧
     M_R_all6_w0CP.det = 5832 ∧ M_R_all6_w0CP.det.im = 0 ∧ 0 < M_R_all6_w0CP.det.re) := by
  have hdiag_eq : majorana126barFromE10Roots V_w0CP_diag = M_R_w0CP := by
    unfold majorana126barFromE10Roots V_w0CP_diag M_R_w0CP
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    ext a b
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
      simp [symChannelMat]
  have hV6_nz : ∀ i j : Fin 3, i ≤ j → V_w0CP_all6 i j ≠ 0 := by
    intro i j hij h0
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    · have hre := congrArg Complex.re h0; simp [V_w0CP_all6] at hre
    · have hre := congrArg Complex.re h0; simp [V_w0CP_all6] at hre
    · simp [V_w0CP_all6] at h0
    · simp at hij
    · simp [V_w0CP_all6] at h0
    · have hre := congrArg Complex.re h0; simp [V_w0CP_all6] at hre
    · simp at hij
    · simp at hij
    · have hre := congrArg Complex.re h0; simp [V_w0CP_all6] at hre
  have hM6_lit : M_R_all6_w0CP =
      !![16 - 3 * Complex.I, -6 + 8 * Complex.I, -11;
         -6 + 8 * Complex.I, 23,                 6 + 8 * Complex.I;
         -11,                6 + 8 * Complex.I,  16 + 3 * Complex.I] := by
    rw [M_R_all6_eq_V6]; rfl
  have hV6_w0CP := majorana126barFromE10Roots_w0CP V_w0CP_all6
    (by apply Complex.ext <;> simp [V_w0CP_all6])
    (by simp [V_w0CP_all6])
    (by simp [V_w0CP_all6])
    (by apply Complex.ext <;> simp [V_w0CP_all6])
  have hdet6 : M_R_all6_w0CP.det = 5832 := by
    rw [hM6_lit, Matrix.det_fin_three]
    apply Complex.ext <;> simp <;> try norm_num
  refine ⟨hdiag_eq, hV6_nz, ⟨hV6_w0CP.1, hV6_w0CP.2.1, hdet6, hV6_w0CP.2.2, ?_⟩⟩
  rw [hdet6]; norm_num

private lemma uR_all6_unitary_1 : U_R_all6_w0CPᴴ * U_R_all6_w0CP = 1 := by
  rw [U_R_all6_conjT]
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    apply Complex.ext <;> simp [U_R_all6_w0CP, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma uR_all6_unitary_2 : U_R_all6_w0CP * U_R_all6_w0CPᴴ = 1 := by
  rw [U_R_all6_conjT]
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    apply Complex.ext <;> simp [U_R_all6_w0CP, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma uR_all6_takagi :
    U_R_all6_w0CPᵀ * M_R_all6_w0CP * U_R_all6_w0CP =
      Matrix.diagonal (fun i => (M_R_all6_spec i : ℂ)) := by
  rw [M_R_all6_eq_V6]
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    apply Complex.ext <;>
    simp [U_R_all6_w0CP, V_w0CP_all6, M_R_all6_spec, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma uR_all6_PU :
    Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * U_R_all6_w0CP =
      U_R_all6_w0CP.map (starRingEnd ℂ) *
        Matrix.diagonal (fun i => ((![(1 : ℤ), -1, -1] i : ℤ) : ℂ)) := by
  rw [U_R_all6_conj]
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    apply Complex.ext <;>
    simp [Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C, Z5Z6OrbifoldAndNelsonBarrCP.P_w0,
      U_R_all6_w0CP, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

private lemma mr_all6_crvEpsilon_neg :
    crvEpsilon (yukawaNuC 1 (1 / 2) Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss * U_R_all6_w0CP)
      M_R_all6_spec 0 < 0 := by
  have hY1_vals : Y1_nuBasis 0 = !![0, -1, 0; 1, 0, 0; 0, 0, 0] ∧
      Y1_nuBasis 1 = !![0, 0, 0; 0, 0, 1; 0, -1, 0] ∧
      Y1_nuBasis 2 = !![0, 0, -1; 0, 0, 0; 1, 0, 0] := by
    decide +kernel
  have hY2_vals : Y2_nuBasis 0 = !![2, 0, 1; 0, -2, 1; 1, 1, 0] ∧
      Y2_nuBasis 1 = !![0, -1, 1; -1, -2, 0; 1, 0, 2] ∧
      Y2_nuBasis 2 = !![-2, -1, 0; -1, 0, 1; 0, 1, -2] := by
    unfold Y2_nuBasis
    rw [← twoStepA2Mat_eq_fast_g25 (hU_mem_e8_g25 0) 0 1,
      ← twoStepA2Mat_eq_fast_g25 (hU_mem_e8_g25 1) 0 1,
      ← twoStepA2Mat_eq_fast_g25 (hU_mem_e8_g25 2) 0 1]
    exact Y2_nuBasis_fast_g25
  have hYnu_lit : yukawaNuC 1 (1 / 2) Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss =
      !![-2 + 2 * Complex.I, -3 - Complex.I, -2;
         -1 + 3 * Complex.I, -2,             3 - Complex.I;
          4,                  1 + 3 * Complex.I, -2 - 2 * Complex.I] := by
    unfold yukawaNuC Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss
    rw [Fin.sum_univ_three, hY1_vals.1, hY1_vals.2.1, hY1_vals.2.2,
      hY2_vals.1, hY2_vals.2.1, hY2_vals.2.2]
    ext a b
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
      apply Complex.ext <;> simp <;> try norm_num
  let h := yukawaNuC 1 (1 / 2) Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss * U_R_all6_w0CP
  have h_lit : h =
      !![-3 + 7 / 3 * Complex.I,       -5 / 3 + Complex.I,         -5 / 3 - Complex.I;
         4 / 3 + 2 * Complex.I,        -3 + 5 / 3 * Complex.I,     1 - 7 / 3 * Complex.I;
         7 / 3 - 5 / 3 * Complex.I,    10 / 3 + 8 / 3 * Complex.I, -8 / 3 + 2 / 3 * Complex.I] := by
    dsimp only [h]
    rw [hYnu_lit]
    ext a b
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
      apply Complex.ext <;> simp [U_R_all6_w0CP, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  have h_conjT : hᴴ =
      !![-3 - 7 / 3 * Complex.I,     4 / 3 - 2 * Complex.I,     7 / 3 + 5 / 3 * Complex.I;
         -5 / 3 - Complex.I,         -3 - 5 / 3 * Complex.I,    10 / 3 - 8 / 3 * Complex.I;
         -5 / 3 + Complex.I,         1 + 7 / 3 * Complex.I,     -8 / 3 - 2 / 3 * Complex.I] := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    change (starRingEnd ℂ) (h j i) = _
    rw [h_lit]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      (simp [map_ofNat, Complex.conj_I]; try ring)
  let H := hᴴ * h
  have hh00 : (H 0 0).re = 256 / 9 := by
    dsimp only [H]
    rw [h_conjT, h_lit]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have him01 : ((H 0 1) ^ 2).im = 3760 / 9 := by
    dsimp only [H]
    rw [h_conjT, h_lit]
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have him02 : ((H 0 2) ^ 2).im = 160 / 9 := by
    dsimp only [H]
    rw [h_conjT, h_lit]
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hcrv := w0CP_1step_nogo_and_12step_leptogenesis_survival.1
  have hf4_neg : crvLoopF 4 < 0 := by linarith [hcrv.2.1.2]
  have hf16_neg : crvLoopF 16 < 0 := by linarith [hcrv.2.2.2]
  unfold crvEpsilon
  dsimp only
  rw [Fin.sum_univ_three]
  change (1 / (8 * Real.pi * (H 0 0).re)) *
    (0 + (((H 0 1) ^ 2).im * crvLoopF ((M_R_all6_spec 1 / M_R_all6_spec 0) ^ 2)) +
      (((H 0 2) ^ 2).im * crvLoopF ((M_R_all6_spec 2 / M_R_all6_spec 0) ^ 2))) < 0
  have hm1 : (M_R_all6_spec 1 / M_R_all6_spec 0) ^ 2 = 4 := by norm_num [M_R_all6_spec]
  have hm2 : (M_R_all6_spec 2 / M_R_all6_spec 0) ^ 2 = 16 := by norm_num [M_R_all6_spec]
  rw [hm1, hm2, hh00, him01, him02]
  have hnum : 0 + (3760 / 9 : ℝ) * crvLoopF 4 + (160 / 9 : ℝ) * crvLoopF 16 < 0 := by
    nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  exact mul_neg_of_pos_of_neg (by positivity) hnum

private lemma MR_all6_and_w0CP_props :
    majorana126barFromE10Roots V_w0CP_diag = M_R_w0CP ∧
    (∀ i j : Fin 3, i ≤ j → V_w0CP_all6 i j ≠ 0) ∧
    (M_R_all6_w0CPᵀ = M_R_all6_w0CP ∧
     Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * M_R_all6_w0CPᵀ * Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C =
       M_R_all6_w0CP.map (starRingEnd ℂ) ∧
     M_R_all6_w0CP.det = 5832 ∧ M_R_all6_w0CP.det.im = 0 ∧ 0 < M_R_all6_w0CP.det.re) ∧
    (U_R_all6_w0CPᴴ * U_R_all6_w0CP = 1 ∧
     U_R_all6_w0CP * U_R_all6_w0CPᴴ = 1 ∧
     U_R_all6_w0CPᵀ * M_R_all6_w0CP * U_R_all6_w0CP =
       Matrix.diagonal (fun i => (M_R_all6_spec i : ℂ)) ∧
     Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * U_R_all6_w0CP =
       U_R_all6_w0CP.map (starRingEnd ℂ) *
         Matrix.diagonal (fun i => ((![(1 : ℤ), -1, -1] i : ℤ) : ℂ))) ∧
    crvEpsilon (yukawaNuC 1 (1 / 2) Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss * U_R_all6_w0CP)
      M_R_all6_spec 0 < 0 :=
  ⟨mr_all6_diag_and_w0CP_props.1, mr_all6_diag_and_w0CP_props.2.1,
   mr_all6_diag_and_w0CP_props.2.2,
   ⟨uR_all6_unitary_1, uR_all6_unitary_2, uR_all6_takagi, uR_all6_PU⟩,
   mr_all6_crvEpsilon_neg⟩

/-! ### §2c `CRY-478`: `kappaRN = fRN'(r_+)/2` & `kRotFLRW` / `kBoost1FLRW` `HasDerivAt` Links -/

private lemma kappaRN_and_flrw_hasDerivAt :
    (∀ (G M Q : ℝ), 0 < G → 0 < M → Q ^ 2 ≤ G * M ^ 2 →
      let rp := rRN_plus G M Q
      0 < rp ∧
      fRN G M Q rp = 0 ∧
      HasDerivAt (fRN G M Q) (fRN' G M Q rp) rp ∧
      kappaRN G M Q = fRN' G M Q rp / 2) ∧
    (∀ (i : Fin 3) (mu nu : Fin 4) (x : Fin 4 → ℝ),
      HasDerivAt (fun s => kRotFLRW i (Function.update x nu s) mu) (dkRotFLRW i mu nu) (x nu)) ∧
    (∀ (mu nu : Fin 4) (x : Fin 4 → ℝ),
      HasDerivAt (fun s => kBoost1FLRW (Function.update x nu s) mu) (dkBoost1FLRW mu nu) (x nu)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M Q hG hM hQ rp
    have hgr := ClassicGR_ReissnerNordstrom_Birkhoff_Kerr_And_LenseThirring.1.2.2 G M Q hG hM hQ
    rcases hgr with ⟨hrp_pos, _, hf_zero, _⟩
    have hdisc : 0 ≤ G ^ 2 * M ^ 2 - G * Q ^ 2 := by nlinarith
    have hsq : Real.sqrt (G ^ 2 * M ^ 2 - G * Q ^ 2) ^ 2 = G ^ 2 * M ^ 2 - G * Q ^ 2 :=
      Real.sq_sqrt hdisc
    have hsum : rp + rRN_minus G M Q = 2 * G * M := by
      dsimp only [rp]; unfold rRN_plus rRN_minus; ring
    have hprod : rp * rRN_minus G M Q = G * Q ^ 2 := by
      dsimp only [rp]; unfold rRN_plus rRN_minus
      nlinarith [hsq]
    have hid : HasDerivAt (fun ρ : ℝ => ρ) 1 rp := hasDerivAt_id rp
    have h1 : HasDerivAt (fun ρ => 1 - 2 * G * M / ρ) (2 * G * M / rp ^ 2) rp := by
      have hdiv := (hasDerivAt_const rp (2 * G * M)).fun_div hid hrp_pos.ne'
      refine (hdiv.const_sub 1).congr_deriv ?_
      field_simp [hrp_pos.ne']; ring
    have hr2 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * rp) rp :=
      (hid.fun_pow 2).congr_deriv (by simp [Nat.cast_ofNat])
    have h2 : HasDerivAt (fun ρ => G * Q ^ 2 / ρ ^ 2) (-(2 * G * Q ^ 2 / rp ^ 3)) rp := by
      have hdiv := (hasDerivAt_const rp (G * Q ^ 2)).fun_div hr2 (pow_ne_zero 2 hrp_pos.ne')
      refine hdiv.congr_deriv ?_
      field_simp [hrp_pos.ne']; ring
    have hder : HasDerivAt (fRN G M Q) (fRN' G M Q rp) rp := by
      refine (h1.fun_add h2).congr_deriv ?_
      unfold fRN'; ring
    have hkap : kappaRN G M Q = fRN' G M Q rp / 2 := by
      unfold kappaRN fRN'
      change (rp - rRN_minus G M Q) / (2 * rp ^ 2) = (2 * G * M / rp ^ 2 - 2 * G * Q ^ 2 / rp ^ 3) / 2
      have hnum : (rp - rRN_minus G M Q) * rp = 2 * G * M * rp - 2 * G * Q ^ 2 := by
        calc (rp - rRN_minus G M Q) * rp
            = (rp + rRN_minus G M Q) * rp - 2 * (rp * rRN_minus G M Q) := by ring
          _ = (2 * G * M) * rp - 2 * (G * Q ^ 2) := by rw [hsum, hprod]
          _ = 2 * G * M * rp - 2 * G * Q ^ 2 := by ring
      calc (rp - rRN_minus G M Q) / (2 * rp ^ 2)
          = ((rp - rRN_minus G M Q) * rp) / (2 * rp ^ 3) := by
              field_simp [hrp_pos.ne']
        _ = (2 * G * M * rp - 2 * G * Q ^ 2) / (2 * rp ^ 3) := by rw [hnum]
        _ = (2 * G * M / rp ^ 2 - 2 * G * Q ^ 2 / rp ^ 3) / 2 := by
              field_simp [hrp_pos.ne']
    exact ⟨hrp_pos, hf_zero, hder, hkap⟩
  · intro i mu nu x
    have hupd : ∀ a : Fin 4,
        HasDerivAt (fun s => Function.update x nu s a) (if a = nu then 1 else 0) (x nu) := by
      intro a
      by_cases h : a = nu
      · subst h; simp only [ite_true, Function.update_self]; exact hasDerivAt_id (x a)
      · simp only [h, ite_false, Function.update_of_ne h]; exact hasDerivAt_const (x nu) (x a)
    have h4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      intro j; fin_cases j <;> simp
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases h4 mu with rfl | rfl | rfl | rfl
    · exact (hasDerivAt_const (x nu) 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hasDerivAt_const (x nu) 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hupd 3).neg.congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hupd 2).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hasDerivAt_const (x nu) 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hupd 3).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hasDerivAt_const (x nu) 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hupd 1).neg.congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hasDerivAt_const (x nu) 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hupd 2).neg.congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hupd 1).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
    · exact (hasDerivAt_const (x nu) 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkRotFLRW])
  · intro mu nu x
    have hupd : ∀ a : Fin 4,
        HasDerivAt (fun s => Function.update x nu s a) (if a = nu then 1 else 0) (x nu) := by
      intro a
      by_cases h : a = nu
      · subst h; simp only [ite_true, Function.update_self]; exact hasDerivAt_id (x a)
      · simp only [h, ite_false, Function.update_of_ne h]; exact hasDerivAt_const (x nu) (x a)
    have h4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      intro j; fin_cases j <;> simp
    rcases h4 mu with rfl | rfl | rfl | rfl
    · exact (hupd 1).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkBoost1FLRW])
    · exact (hupd 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkBoost1FLRW])
    · exact (hasDerivAt_const (x nu) 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkBoost1FLRW])
    · exact (hasDerivAt_const (x nu) 0).congr_deriv (by rcases h4 nu with rfl | rfl | rfl | rfl <;> simp [dkBoost1FLRW])

/-! ### §2d `CRY-452, 446, 481, 453`: Derived `c_FCC_Z3`, `V_sphere`, `alpha_G = 3/5`, & `M_evap` (`C_SB`) -/

/-- Half-open even-parity `FCC` cube `[-R, R)^3` of exact site density `(4 R^3) / (2 R)^3 = 1/2`. -/
def fccHalfOpenBox (R : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let I : Finset ℤ := Finset.Ico (-(R : ℤ)) (R : ℤ)
  (I ×ˢ (I ×ˢ I)).filter fun p => (p.1 + p.2.1 + p.2.2) % 2 = 0

/-- Continuum `FCC` boundary link density derived directly from `fccUnitShifts`, `fccHalfOpenBox`
site density `1/2`, and `intervalIntegral` spherical outgoing flux averaging over `S^2`. -/
noncomputable def c_FCC_Z3_derived : ℝ :=
  ∑ s ∈ CasiniBekensteinSecondLawAndHolography.fccUnitShifts,
    (1 / 2 : ℝ) * ((1 / (4 * Real.pi)) *
      ∫ _φ in (0 : ℝ)..(2 * Real.pi),
        ∫ u in (-1 : ℝ)..1,
          max 0 (Real.sqrt ((s.1 : ℝ) ^ 2 + (s.2.1 : ℝ) ^ 2 + (s.2.2 : ℝ) ^ 2) * u))

private lemma fccHalfOpenBox_card_exact (R : ℕ) :
    fccHalfOpenBox R ⊆ CasiniBekensteinSecondLawAndHolography.fccBox R ∧
    (fccHalfOpenBox R).card = 4 * R ^ 3 := by
  have hsub : fccHalfOpenBox R ⊆ CasiniBekensteinSecondLawAndHolography.fccBox R := by
    intro p hp
    simp only [fccHalfOpenBox, CasiniBekensteinSecondLawAndHolography.fccBox,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.le⟩, ⟨hp.1.2.1.1, hp.1.2.1.2.le⟩,
      ⟨hp.1.2.2.1, hp.1.2.2.2.le⟩⟩, hp.2⟩
  let I2 : Finset ℤ := Finset.Ico (-(R : ℤ)) (R : ℤ)
  let D : Finset (ℤ × ℤ × ℕ) := I2 ×ˢ (I2 ×ˢ Finset.range R)
  let φ : ℤ × ℤ × ℕ → ℤ × ℤ × ℤ := fun q =>
    (q.1, q.2.1, -(R : ℤ) + 2 * (q.2.2 : ℤ) + (if (q.1 + q.2.1 - (R : ℤ)) % 2 = 0 then 0 else 1))
  have hI2_card : I2.card = 2 * R := by
    dsimp only [I2]; rw [Int.card_Ico]; omega
  have hD_card : D.card = 4 * R ^ 3 := by
    dsimp only [D]; rw [Finset.card_product, Finset.card_product, hI2_card, Finset.card_range]; ring
  have hmem : ∀ q ∈ D, φ q ∈ fccHalfOpenBox R := by
    rintro ⟨x, y, k⟩ hq
    simp only [D, I2, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hq
    rcases hq with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hk⟩
    simp only [fccHalfOpenBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, φ]
    refine ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ?_, ?_⟩, ?_⟩ <;> split_ifs <;> omega
  have hsurj : ∀ p ∈ fccHalfOpenBox R, ∃ q ∈ D, φ q = p := by
    rintro ⟨x, y, z⟩ hp
    simp only [fccHalfOpenBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hpar⟩
    let off : ℤ := if (x + y - (R : ℤ)) % 2 = 0 then 0 else 1
    have hoff : (z + (R : ℤ) - off) % 2 = 0 := by
      dsimp only [off]; split_ifs <;> omega
    have hk_nn : 0 ≤ (z + (R : ℤ) - off) / 2 := by
      dsimp only [off]; split_ifs <;> omega
    let k : ℕ := Int.toNat ((z + (R : ℤ) - off) / 2)
    have hk_lt : k < R := by
      dsimp only [k, off]; split_ifs <;> omega
    refine ⟨(x, y, k), ?_, ?_⟩
    · simp only [D, I2, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
      exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hk_lt⟩
    · dsimp only [φ, k]
      rw [Int.toNat_of_nonneg hk_nn]
      have hdiv : 2 * ((z + (R : ℤ) - off) / 2) = z + (R : ℤ) - off :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hoff)
      have hz_eq : -(R : ℤ) + 2 * ((z + (R : ℤ) - off) / 2) + off = z := by linarith [hdiv]
      change (x, y, -(R : ℤ) + 2 * ((z + (R : ℤ) - off) / 2) + off) = (x, y, z)
      exact Prod.ext rfl (Prod.ext rfl hz_eq)
  have hinj : Function.Injective φ := by
    rintro ⟨x₁, y₁, k₁⟩ ⟨x₂, y₂, k₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, hz⟩
    have hk : k₁ = k₂ := by omega
    subst hk; rfl
  have hcard : (fccHalfOpenBox R).card = D.card := by
    refine (Finset.card_bij (fun q _ => φ q) hmem (fun a _ b _ hab => hinj hab)
      (fun p hp => let ⟨q, hq, hqp⟩ := hsurj p hp; ⟨q, hq, hqp⟩)).symm
  exact ⟨hsub, hcard.trans hD_card⟩

private lemma c_FCC_Z3_derived_eq :
    CasiniBekensteinSecondLawAndHolography.fccUnitShifts.card = 12 ∧
    (∀ s ∈ CasiniBekensteinSecondLawAndHolography.fccUnitShifts,
      (s.1 : ℝ) ^ 2 + (s.2.1 : ℝ) ^ 2 + (s.2.2 : ℝ) ^ 2 = 2) ∧
    (∫ u in (-1 : ℝ)..1, max (0 : ℝ) (Real.sqrt 2 * u)) = Real.sqrt 2 / 2 ∧
    c_FCC_Z3_derived = c_FCC_Z3 ∧
    c_FCC_Z3_derived = 3 / Real.sqrt 2 := by
  have hcard : CasiniBekensteinSecondLawAndHolography.fccUnitShifts.card = 12 := by decide
  have hsq : ∀ s ∈ CasiniBekensteinSecondLawAndHolography.fccUnitShifts,
      (s.1 : ℤ) ^ 2 + s.2.1 ^ 2 + s.2.2 ^ 2 = 2 := by decide
  have hsqR : ∀ s ∈ CasiniBekensteinSecondLawAndHolography.fccUnitShifts,
      (s.1 : ℝ) ^ 2 + (s.2.1 : ℝ) ^ 2 + (s.2.2 : ℝ) ^ 2 = 2 := by
    intro s hs
    have h := hsq s hs
    exact_mod_cast h
  have hf_cont : Continuous (fun u : ℝ => max (0 : ℝ) (Real.sqrt 2 * u)) :=
    continuous_const.max (continuous_const.mul continuous_id)
  have hint1 : IntervalIntegrable (fun u : ℝ => max (0 : ℝ) (Real.sqrt 2 * u)) volume (-1) 0 :=
    hf_cont.intervalIntegrable (-1) 0
  have hint2 : IntervalIntegrable (fun u : ℝ => max (0 : ℝ) (Real.sqrt 2 * u)) volume 0 1 :=
    hf_cont.intervalIntegrable 0 1
  have hI1 : ∫ u in (-1 : ℝ)..0, max (0 : ℝ) (Real.sqrt 2 * u) = 0 := by
    have hc : ∫ u in (-1 : ℝ)..0, max (0 : ℝ) (Real.sqrt 2 * u) = ∫ _ in (-1 : ℝ)..0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2) hu.2)
    rw [hc, intervalIntegral.integral_zero]
  have hI2 : ∫ u in (0 : ℝ)..1, max (0 : ℝ) (Real.sqrt 2 * u) = Real.sqrt 2 / 2 := by
    have hc : ∫ u in (0 : ℝ)..1, max (0 : ℝ) (Real.sqrt 2 * u) =
        ∫ u in (0 : ℝ)..1, Real.sqrt 2 * u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      exact max_eq_right (mul_nonneg (Real.sqrt_nonneg 2) hu.1)
    have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Real.sqrt 2 * x ^ 2 / 2) (Real.sqrt 2 * u) u := by
      intro u _
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u :=
        (((hasDerivAt_id u).pow 2).div_const (2 : ℝ)).congr_deriv (by simp only [id_eq]; ring)
      exact ((hp.const_mul (Real.sqrt 2)).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by ring)
    have hint_id : IntervalIntegrable (fun u : ℝ => Real.sqrt 2 * u) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_id]
    norm_num
  have hI_tot : ∫ u in (-1 : ℝ)..1, max (0 : ℝ) (Real.sqrt 2 * u) = Real.sqrt 2 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2, zero_add]
  have hc_eq : c_FCC_Z3_derived = 3 / Real.sqrt 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hterm : ∀ s ∈ CasiniBekensteinSecondLawAndHolography.fccUnitShifts,
        (1 / 2 : ℝ) * ((1 / (4 * Real.pi)) *
          ∫ _φ in (0 : ℝ)..(2 * Real.pi),
            ∫ u in (-1 : ℝ)..1,
              max 0 (Real.sqrt ((s.1 : ℝ) ^ 2 + (s.2.1 : ℝ) ^ 2 + (s.2.2 : ℝ) ^ 2) * u)) =
          Real.sqrt 2 / 8 := by
      intro s hs
      rw [hsqR s hs, hI_tot, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hpi]
      ring
    unfold c_FCC_Z3_derived
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [eq_div_iff hs2_pos.ne']
    nlinarith [hs2_sq]
  have hc_fcc : c_FCC_Z3_derived = c_FCC_Z3 := by
    rw [hc_eq, AreaOverFour_Uniqueness_And_FCCBoundaryObstruction.2.1]
  exact ⟨hcard, hsqR, hI_tot, hc_fcc, hc_eq⟩

private lemma vsphere_and_alphaG_integrals (G M R : ℝ) (hR : 0 < R) :
    ChandrasekharLimit.V_sphere R = CasiniBekensteinSecondLawAndHolography.V_sphere R ∧
    (∫ z in (-R)..R, Real.pi * (R ^ 2 - z ^ 2)) = ChandrasekharLimit.V_sphere R ∧
    (∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2) = ChandrasekharLimit.V_sphere R ∧
    (let ρ := M / ChandrasekharLimit.V_sphere R
     (∫ r in (0 : ℝ)..R, (-G * (ρ * ChandrasekharLimit.V_sphere r) / r) * (4 * Real.pi * r ^ 2 * ρ)) =
       ChandrasekharLimit.E_grav_star (3 / 5) G M R) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hVeq : ChandrasekharLimit.V_sphere R = CasiniBekensteinSecondLawAndHolography.V_sphere R := rfl
  have hslice : (∫ z in (-R)..R, Real.pi * (R ^ 2 - z ^ 2)) = ChandrasekharLimit.V_sphere R := by
    let F : ℝ → ℝ := fun z => Real.pi * (R ^ 2 * z - z ^ 3 / 3)
    have hF : ∀ z ∈ Set.uIcc (-R) R, HasDerivAt F (Real.pi * (R ^ 2 - z ^ 2)) z := by
      intro z _
      have h1 : HasDerivAt (fun w : ℝ => R ^ 2 * w) (R ^ 2) z := by
        simpa using (hasDerivAt_id z).const_mul (R ^ 2)
      have h2 : HasDerivAt (fun w : ℝ => w ^ 3 / 3) (z ^ 2) z := by
        exact (((hasDerivAt_id z).pow 3).div_const (3 : ℝ)).congr_deriv (by simp only [id_eq]; ring)
      exact ((h1.sub h2).const_mul Real.pi).congr_deriv (by ring)
    have hcont : IntervalIntegrable (fun z => Real.pi * (R ^ 2 - z ^ 2)) volume (-R) R :=
      (continuous_const.mul (continuous_const.sub (continuous_pow 2))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    dsimp only [F, ChandrasekharLimit.V_sphere]
    ring
  have hshell : (∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2) = ChandrasekharLimit.V_sphere R := by
    let F : ℝ → ℝ := fun r => (4 / 3 : ℝ) * Real.pi * r ^ 3
    have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (4 * Real.pi * r ^ 2) r := by
      intro r _
      exact (((hasDerivAt_id r).pow 3).const_mul ((4 / 3 : ℝ) * Real.pi)).congr_deriv
        (by simp only [id_eq]; ring)
    have hcont : IntervalIntegrable (fun r => 4 * Real.pi * r ^ 2) volume 0 R :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    dsimp only [F, ChandrasekharLimit.V_sphere]
    ring
  have hgrav :
      (let ρ := M / ChandrasekharLimit.V_sphere R
       (∫ r in (0 : ℝ)..R, (-G * (ρ * ChandrasekharLimit.V_sphere r) / r) * (4 * Real.pi * r ^ 2 * ρ)) =
         ChandrasekharLimit.E_grav_star (3 / 5) G M R) := by
    intro ρ
    have hfn : (fun r : ℝ => (-G * (ρ * ChandrasekharLimit.V_sphere r) / r) * (4 * Real.pi * r ^ 2 * ρ)) =
        fun r : ℝ => -((16 / 3 : ℝ) * G * Real.pi ^ 2 * ρ ^ 2) * r ^ 4 := by
      funext r
      by_cases hr : r = 0
      · subst hr; simp [ChandrasekharLimit.V_sphere]
      · unfold ChandrasekharLimit.V_sphere
        field_simp [hr]
        ring
    let F : ℝ → ℝ := fun r => -((16 / 15 : ℝ) * G * Real.pi ^ 2 * ρ ^ 2) * r ^ 5
    have hF : ∀ r ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt F (-((16 / 3 : ℝ) * G * Real.pi ^ 2 * ρ ^ 2) * r ^ 4) r := by
      intro r _
      exact (((hasDerivAt_id r).pow 5).const_mul
        (-((16 / 15 : ℝ) * G * Real.pi ^ 2 * ρ ^ 2))).congr_deriv (by simp only [id_eq]; ring)
    have hcont : IntervalIntegrable
        (fun r : ℝ => -((16 / 3 : ℝ) * G * Real.pi ^ 2 * ρ ^ 2) * r ^ 4) volume 0 R :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    dsimp only [F, ρ, ChandrasekharLimit.V_sphere, ChandrasekharLimit.E_grav_star]
    field_simp [hR.ne', hpi]
    ring
  exact ⟨hVeq, hslice, hshell, hgrav⟩

/-- **Headline Theorem 2 (`PutInReduction2_HiggsRatio_E10126barMR_And_GRHasDerivAtIntegrals`, `shape, not a result`):**
Bundles all clean-crystal put-in reductions in Part 2:
1. `CRY-468`: `higgsToWRatioDerived` wired directly to `pairQ w_B w_B` and `mWOverMc (5 * pi / 4)`.
2. `CRY-465`: All `6` `E_{10}` `(126bar, 10)` real roots `nuC126bar10` (`W(E_{10})` descent to
   `alpha_{10}`, `nrm = 2`, `d5Labels10 = [0, 0, 0, 0, 2]`), universal `w_0 * CP` theorem for
   `majorana126barFromE10Roots`, exact reconstruction of `M_R_w0CP`, and all-`6`-nonzero
   `M_R_all6_w0CP` with exact unitary Takagi matrix `U_R_all6_w0CP` and `crvEpsilon < 0`.
3. `CRY-478`: `kappaRN G M Q = fRN' G M Q (rRN_plus G M Q) / 2` and entrywise `HasDerivAt` links
   `kRotFLRW -> dkRotFLRW` and `kBoost1FLRW -> dkBoost1FLRW`.
4. `CRY-452`: `c_FCC_Z3_derived = c_FCC_Z3 = 3 / sqrt 2` from `fccUnitShifts` (`12` shifts of
   norm `sqrt 2`), `fccHalfOpenBox` density `1/2`, and `intervalIntegral` spherical flux averaging.
5. `CRY-446, 481, 453`: `V_sphere` deduplication + newly derived disk-slice & shell
   `intervalIntegral` formulas (`CRY-481`, `CRY-446`), uniform-sphere self-energy `alpha_G = 3/5`,
   and `M_evap -> C_SB / t_evap_SB` re-exported from `CasiniBekensteinSecondLawAndHolography`
   (Gem #14, `CRY-479`). -/
theorem PutInReduction2_HiggsRatio_E10126barMR_And_GRHasDerivAtIntegrals :
    ((∀ Vpp : ℝ, higgsToWRatioDerived Vpp = higgsToWRatioCoeff Vpp) ∧
      HasDerivAt (deriv hosotaniV4D) (673 / 150) (5 * Real.pi / 4) ∧
      higgsToWRatioDerived (673 / 150) = 5384 / (225 * Real.pi) ∧
      759 / 100 < higgsToWRatioDerived (673 / 150) ∧
      higgsToWRatioDerived (673 / 150) < 763 / 100) ∧
    ((∀ i j : Fin 3,
        IsRoot (cartanE 10) (nuC126bar10 i j) ∧
        nrmE 10 (nuC126bar10 i j) = 2 ∧
        nuC126bar10 i j 9 = 1 ∧
        d5Labels10 (nuC126bar10 i j) = ![0, 0, 0, 0, 2] ∧
        (i = j → nuC126bar10 i j 8 = 4 ∧ q8 (-(nuCOf i + nuCOf j)) = 8) ∧
        (i < j → nuC126bar10 i j 8 = 3 ∧ q8 (-(nuCOf i + nuCOf j)) = 6)) ∧
      (∀ V : Fin 3 → Fin 3 → ℂ,
        V 2 2 = star (V 0 0) → (V 1 1).im = 0 → (V 0 2).im = 0 → V 1 2 = -star (V 0 1) →
        (majorana126barFromE10Roots V)ᵀ = majorana126barFromE10Roots V ∧
        Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * (majorana126barFromE10Roots V)ᵀ *
          Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C =
            (majorana126barFromE10Roots V).map (starRingEnd ℂ) ∧
        (majorana126barFromE10Roots V).det.im = 0) ∧
      majorana126barFromE10Roots V_w0CP_diag = M_R_w0CP ∧
      (∀ i j : Fin 3, i ≤ j → V_w0CP_all6 i j ≠ 0) ∧
      (M_R_all6_w0CPᵀ = M_R_all6_w0CP ∧
       Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C * M_R_all6_w0CPᵀ * Z5Z6OrbifoldAndNelsonBarrCP.P_w0_C =
         M_R_all6_w0CP.map (starRingEnd ℂ) ∧
       M_R_all6_w0CP.det = 5832 ∧ M_R_all6_w0CP.det.im = 0 ∧ 0 < M_R_all6_w0CP.det.re) ∧
      (U_R_all6_w0CPᴴ * U_R_all6_w0CP = 1 ∧ U_R_all6_w0CP * U_R_all6_w0CPᴴ = 1 ∧
       U_R_all6_w0CPᵀ * M_R_all6_w0CP * U_R_all6_w0CP =
         Matrix.diagonal (fun i => (M_R_all6_spec i : ℂ)) ∧
       crvEpsilon (yukawaNuC 1 (1 / 2) Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss * U_R_all6_w0CP)
         M_R_all6_spec 0 < 0)) ∧
    ((∀ (G M Q : ℝ), 0 < G → 0 < M → Q ^ 2 ≤ G * M ^ 2 →
        let rp := rRN_plus G M Q
        0 < rp ∧ fRN G M Q rp = 0 ∧ HasDerivAt (fRN G M Q) (fRN' G M Q rp) rp ∧
        kappaRN G M Q = fRN' G M Q rp / 2) ∧
      (∀ (i : Fin 3) (mu nu : Fin 4) (x : Fin 4 → ℝ),
        HasDerivAt (fun s => kRotFLRW i (Function.update x nu s) mu) (dkRotFLRW i mu nu) (x nu)) ∧
      (∀ (mu nu : Fin 4) (x : Fin 4 → ℝ),
        HasDerivAt (fun s => kBoost1FLRW (Function.update x nu s) mu) (dkBoost1FLRW mu nu) (x nu))) ∧
    ((∀ R : ℕ, fccHalfOpenBox R ⊆ CasiniBekensteinSecondLawAndHolography.fccBox R ∧
        (fccHalfOpenBox R).card = 4 * R ^ 3) ∧
      CasiniBekensteinSecondLawAndHolography.fccUnitShifts.card = 12 ∧
      (∀ s ∈ CasiniBekensteinSecondLawAndHolography.fccUnitShifts,
        (s.1 : ℝ) ^ 2 + (s.2.1 : ℝ) ^ 2 + (s.2.2 : ℝ) ^ 2 = 2) ∧
      (∫ u in (-1 : ℝ)..1, max (0 : ℝ) (Real.sqrt 2 * u)) = Real.sqrt 2 / 2 ∧
      c_FCC_Z3_derived = c_FCC_Z3 ∧
      c_FCC_Z3_derived = 3 / Real.sqrt 2) ∧
    ((∀ (G M R : ℝ), 0 < R →
        ChandrasekharLimit.V_sphere R = CasiniBekensteinSecondLawAndHolography.V_sphere R ∧
        (∫ z in (-R)..R, Real.pi * (R ^ 2 - z ^ 2)) = ChandrasekharLimit.V_sphere R ∧
        (∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2) = ChandrasekharLimit.V_sphere R ∧
        (let ρ := M / ChandrasekharLimit.V_sphere R
         (∫ r in (0 : ℝ)..R, (-G * (ρ * ChandrasekharLimit.V_sphere r) / r) * (4 * Real.pi * r ^ 2 * ρ)) =
           ChandrasekharLimit.E_grav_star (3 / 5) G M R)) ∧
      (∀ G M₀ t : ℝ, 0 < G → 0 < M₀ → 0 ≤ t →
        t < CasiniBekensteinSecondLawAndHolography.t_evap_SB M₀ G →
        HasDerivAt (M_evap M₀ (CasiniBekensteinSecondLawAndHolography.C_SB G))
          (-(1 / 4 : ℝ) * SchwarzschildAndEinstein.horizonAreaSchw G
              (M_evap M₀ (CasiniBekensteinSecondLawAndHolography.C_SB G) t) *
            CasiniBekensteinSecondLawAndHolography.uRadSB
              (tempHawking G (M_evap M₀ (CasiniBekensteinSecondLawAndHolography.C_SB G) t))) t ∧
        M_evap M₀ (CasiniBekensteinSecondLawAndHolography.C_SB G)
          (CasiniBekensteinSecondLawAndHolography.t_evap_SB M₀ G) = 0)) := by
  have hcas :=
    CasiniBekensteinSecondLawAndHolography.CasiniBekenstein_SecondLaw_Holography_And_Evaporation_master
  refine ⟨higgsToWRatioDerived_props,
    ⟨fun i j => ⟨nuC126bar10_all_isRoot i j,
      (nuC126bar10_props_chk.2.2.1 i j).2.1,
      (nuC126bar10_props_chk.2.2.1 i j).1,
      (nuC126bar10_props_chk.2.2.1 i j).2.2.1,
      (nuC126bar10_props_chk.2.2.1 i j).2.2.2.1,
      (nuC126bar10_props_chk.2.2.1 i j).2.2.2.2⟩,
      fun V h02d h11 h02 h012 => majorana126barFromE10Roots_w0CP V h02d h11 h02 h012,
      MR_all6_and_w0CP_props.1,
      MR_all6_and_w0CP_props.2.1,
      MR_all6_and_w0CP_props.2.2.1,
      ⟨MR_all6_and_w0CP_props.2.2.2.1.1, MR_all6_and_w0CP_props.2.2.2.1.2.1,
       MR_all6_and_w0CP_props.2.2.2.1.2.2.1, MR_all6_and_w0CP_props.2.2.2.2⟩⟩,
    kappaRN_and_flrw_hasDerivAt,
    ⟨fccHalfOpenBox_card_exact, c_FCC_Z3_derived_eq.1, c_FCC_Z3_derived_eq.2.1,
     c_FCC_Z3_derived_eq.2.2.1, c_FCC_Z3_derived_eq.2.2.2.1, c_FCC_Z3_derived_eq.2.2.2.2⟩,
    ⟨vsphere_and_alphaG_integrals, fun G M₀ t hG hM₀ ht0 ht =>
      hcas.2.2.2.1 G M₀ t hG hM₀ ht0 ht⟩⟩


/-! ## §3 `CRY-496` & `CRY-130`: Linearized Graviton DOF (`Sym_D - 2 D`) & `E_1`-Quaternionic `E_{12}` Selection -/

/-! ### §3a `CRY-496`: Linear-Algebra Derivation of `gravitonDOF D` from `Sym_D`, de Donder, & Residual Harmonic Gauge -/

/-- `D`-dimensional Minkowski metric `diag(-1, 1, ..., 1)`. -/
def etaD (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal fun μ => if μ.val = 0 then -1 else 1

/-- `D`-dimensional Minkowski inner product `sum_mu eta_{mu mu} u_mu v_mu`. -/
def minkDotD (D : ℕ) (u v : Fin D → ℝ) : ℝ :=
  ∑ μ : Fin D, etaD D μ μ * u μ * v μ

/-- Canonical null wavevector `e_0 + e_{D-1}` in `D >= 2` dimensions (`minkDotD = 0`). -/
def nullWaveVec (D : ℕ) : Fin D → ℝ :=
  fun μ => if μ.val = 0 ∨ μ.val + 1 = D then 1 else 0

/-- Submodule of symmetric `D x D` real matrices `Sym_D`. -/
def SymMatD (D : ℕ) : Submodule ℝ (Matrix (Fin D) (Fin D) ℝ) where
  carrier := {M | Mᵀ = M}
  zero_mem' := Matrix.transpose_zero
  add_mem' {A B} ha hb := by change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, ha, hb]
  smul_mem' c {A} ha := by change (c • A)ᵀ = c • A; rw [Matrix.transpose_smul, ha]

/-- Ambient linearized de Donder (harmonic) gauge constraint map `M_D(ℝ) -> ℝ^D` along `k`. -/
def deDonderMat (D : ℕ) (k : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ →ₗ[ℝ] (Fin D → ℝ) where
  toFun M ν := ∑ μ : Fin D, etaD D μ μ * k μ * M μ ν
  map_add' M N := by
    ext ν; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    ext ν; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring

/-- Linearized de Donder (harmonic) gauge constraint map `Sym_D -> ℝ^D` along `k`. -/
def deDonderMap (D : ℕ) (k : Fin D → ℝ) : SymMatD D →ₗ[ℝ] (Fin D → ℝ) :=
  (deDonderMat D k).domRestrict (SymMatD D)

/-- Submodule of symmetric de Donder `D x D` metric perturbations `Sym_D ∩ ker (deDonderMat D k)`. -/
def deDonderKerMat (D : ℕ) (k : Fin D → ℝ) : Submodule ℝ (Matrix (Fin D) (Fin D) ℝ) :=
  SymMatD D ⊓ LinearMap.ker (deDonderMat D k)

/-- Trace-reversed linearized diffeomorphism shift `k_mu xi_nu + k_nu xi_mu - (k . xi) eta_{mu nu}`
in `D` dimensions. -/
def hbarShiftD (D : ℕ) (k ξ : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun μ ν => k μ * ξ ν + k ν * ξ μ - minkDotD D k ξ * etaD D μ ν

private lemma card_pairLe_and_lt (D : ℕ) :
    Fintype.card {p : Fin D × Fin D // p.1 ≤ p.2} = D * (D + 1) / 2 ∧
    Fintype.card {p : Fin D × Fin D // p.1 < p.2} = D * (D - 1) / 2 := by
  let U : Finset (Fin D × Fin D) := Finset.univ
  let S_le := U.filter fun p => p.1 ≤ p.2
  let S_lt := U.filter fun p => p.1 < p.2
  let S_gt := U.filter fun p => p.2 < p.1
  let S_eq := U.filter fun p => p.1 = p.2
  have hlt_gt : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_gt, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ hab
      exact Prod.ext (Prod.mk.inj hab).2 (Prod.mk.inj hab).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S_lt, S_gt, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have h_eq : S_eq.card = D := by
    calc S_eq.card = (Finset.univ : Finset (Fin D)).card := by
          refine (Finset.card_bij (fun i _ => (i, i)) ?_ ?_ ?_).symm
          · intro i _; simp [S_eq, U]
          · intro a _ b _ hab; exact (Prod.mk.inj hab).1
          · intro p hp
            simp only [S_eq, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩
      _ = D := Fintype.card_fin D
  have hle_split : S_le.card = S_lt.card + S_eq.card := by
    have hun : S_lt ∪ S_eq = S_le := by
      ext p
      simp only [S_lt, S_eq, S_le, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact le_iff_lt_or_eq.symm
    have hdisj : Disjoint S_lt S_eq := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_lt, S_eq, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact absurd hp2 (ne_of_lt hp1)
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  have htot : S_le.card + S_gt.card = D * D := by
    have hun : S_le ∪ S_gt = U := by
      ext p
      simp only [S_le, S_gt, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt p.1 p.2
    have hdisj : Disjoint S_le S_gt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_le, S_gt, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact absurd hp2 (not_lt_of_ge hp1)
    rw [← Finset.card_union_of_disjoint hdisj, hun]
    simp [U, Fintype.card_prod, Fintype.card_fin]
  have h2le : 2 * S_le.card = D * (D + 1) := by
    have h1 : 2 * S_le.card = D * D + D := by omega
    rw [h1]; ring
  have hle_val : S_le.card = D * (D + 1) / 2 := by
    have hdiv : S_le.card = (2 * S_le.card) / 2 := (Nat.mul_div_right S_le.card (by decide)).symm
    rw [hdiv, h2le]
  have h2lt : 2 * S_lt.card = D * (D - 1) := by
    have h1 : 2 * S_lt.card = D * D - D := by omega
    have hmul : D * (D - 1) = D * D - D := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [h1, hmul]
  have hlt_val : S_lt.card = D * (D - 1) / 2 := by
    have hdiv : S_lt.card = (2 * S_lt.card) / 2 := (Nat.mul_div_right S_lt.card (by decide)).symm
    rw [hdiv, h2lt]
  have hcard_le : Fintype.card {p : Fin D × Fin D // p.1 ≤ p.2} = S_le.card := by
    rw [Fintype.card_of_subtype S_le]
    intro p; simp [S_le, U]
  have hcard_lt : Fintype.card {p : Fin D × Fin D // p.1 < p.2} = S_lt.card := by
    rw [Fintype.card_of_subtype S_lt]
    intro p; simp [S_lt, U]
  exact ⟨hcard_le.trans hle_val, hcard_lt.trans hlt_val⟩

private lemma finrank_symMatD (D : ℕ) :
    Module.finrank ℝ (SymMatD D) = D * (D + 1) / 2 := by
  let e : SymMatD D ≃ₗ[ℝ] ({p : Fin D × Fin D // p.1 ≤ p.2} → ℝ) :=
    { toFun := fun M p => M.1 p.1.1 p.1.2
      invFun := fun c =>
        ⟨Matrix.of fun i j => if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_not_ge h⟩,
         by
           ext i j
           simp only [Matrix.transpose_apply, Matrix.of_apply]
           by_cases hij : i ≤ j
           · by_cases hji : j ≤ i
             · have heq : i = j := le_antisymm hij hji
               subst heq; simp
             · simp [hij, hji]
           · have hji : j ≤ i := le_of_not_ge hij
             simp [hij, hji]⟩
      left_inv := fun M => by
        ext i j
        simp only [Matrix.of_apply]
        split_ifs with hij
        · rfl
        · exact congrFun (congrFun M.2 i) j
      right_inv := fun c => by
        ext p
        simp only [Matrix.of_apply, p.2, ↓reduceDIte]
      map_add' := fun M N => by ext p; rfl
      map_smul' := fun r M => by ext p; rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact (card_pairLe_and_lt D).1

/-- Canonical null wavevector `e_0 + e_{D-1}` is Minkowski-null for all `D >= 2`. -/
private lemma nullWaveVec_null {D : ℕ} (hD : 2 ≤ D) :
    minkDotD D (nullWaveVec D) (nullWaveVec D) = 0 := by
  let : NeZero D := ⟨by omega⟩
  let dLast : Fin D := ⟨D - 1, by omega⟩
  have h0_ne : (0 : Fin D) ≠ dLast := by
    intro h
    have := congrArg Fin.val h
    dsimp only [dLast] at this
    change 0 = D - 1 at this
    omega
  have hd_mem : dLast ∈ (Finset.univ : Finset (Fin D)).erase 0 :=
    Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩
  unfold minkDotD
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin D)), ← Finset.add_sum_erase _ _ hd_mem]
  have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin D)).erase 0).erase dLast,
      etaD D μ μ * nullWaveVec D μ * nullWaveVec D μ = 0 := by
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hμd : μ ≠ dLast := (Finset.mem_erase.mp hμ).1
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
    have hnv : nullWaveVec D μ = 0 := by
      unfold nullWaveVec
      have h1 : μ.val ≠ 0 := fun h => hμ0 (Fin.ext h)
      have h2 : μ.val + 1 ≠ D := fun h => hμd (Fin.ext (by dsimp [dLast]; omega))
      simp [h1, h2]
    simp [hnv]
  have h0_term : etaD D 0 0 * nullWaveVec D 0 * nullWaveVec D 0 = -1 := by
    simp [etaD, nullWaveVec]
  have hd_term : etaD D dLast dLast * nullWaveVec D dLast * nullWaveVec D dLast = 1 := by
    have hval : dLast.val ≠ 0 := by dsimp [dLast]; omega
    have hadd : dLast.val + 1 = D := by dsimp [dLast]; omega
    simp only [etaD, Matrix.diagonal_apply, ↓reduceIte, hval, ↓reduceIte, nullWaveVec, hadd,
      or_true, mul_one]
  rw [hrest, add_zero, h0_term, hd_term]
  ring

private lemma deDonder_null_surj {D : ℕ} (hD : 2 ≤ D) :
    Function.Surjective (deDonderMap D (nullWaveVec D)) := by
  intro v
  let : NeZero D := ⟨by omega⟩
  let dLast : Fin D := ⟨D - 1, by omega⟩
  have h0_ne : (0 : Fin D) ≠ dLast := by
    intro h
    have := congrArg Fin.val h
    dsimp only [dLast] at this
    change 0 = D - 1 at this
    omega
  let M_raw : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then -v 0
    else if i = dLast ∧ j = dLast then v dLast
    else if i = 0 ∧ j ≠ 0 ∧ j ≠ dLast then -v j
    else if j = 0 ∧ i ≠ 0 ∧ i ≠ dLast then -v i
    else 0
  have hsym : M_rawᵀ = M_raw := by
    ext i j
    simp only [Matrix.transpose_apply, M_raw, Matrix.of_apply]
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
      by_cases hid : i = dLast <;> by_cases hjd : j = dLast <;>
      simp [hi0, hj0, hid, hjd, h0_ne, h0_ne.symm]
  refine ⟨⟨M_raw, hsym⟩, ?_⟩
  ext ν
  change ∑ μ : Fin D, etaD D μ μ * nullWaveVec D μ * M_raw μ ν = v ν
  have hd_mem : dLast ∈ (Finset.univ : Finset (Fin D)).erase 0 :=
    Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin D)), ← Finset.add_sum_erase _ _ hd_mem]
  have hrest : ∑ μ ∈ ((Finset.univ : Finset (Fin D)).erase 0).erase dLast,
      etaD D μ μ * nullWaveVec D μ * M_raw μ ν = 0 := by
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hμd : μ ≠ dLast := (Finset.mem_erase.mp hμ).1
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hμ).2).1
    have hnv : nullWaveVec D μ = 0 := by
      unfold nullWaveVec
      have h1 : μ.val ≠ 0 := fun h => hμ0 (Fin.ext h)
      have h2 : μ.val + 1 ≠ D := fun h => hμd (Fin.ext (by dsimp [dLast]; omega))
      simp [h1, h2]
    simp [hnv]
  have heta0 : etaD D 0 0 * nullWaveVec D 0 = -1 := by simp [etaD, nullWaveVec]
  have hetad : etaD D dLast dLast * nullWaveVec D dLast = 1 := by
    have h1 : dLast.val ≠ 0 := by dsimp [dLast]; omega
    have h2 : dLast.val + 1 = D := by dsimp [dLast]; omega
    simp only [etaD, Matrix.diagonal_apply, ↓reduceIte, h1, ↓reduceIte, nullWaveVec, h2,
      or_true, mul_one]
  rw [hrest, add_zero, heta0, hetad]
  simp only [M_raw, Matrix.of_apply]
  by_cases hν0 : ν = 0
  · subst hν0; simp [h0_ne, h0_ne.symm]
  · by_cases hνd : ν = dLast
    · subst hνd; simp [h0_ne, h0_ne.symm]
    · simp [hν0, hνd, h0_ne, h0_ne.symm]

private lemma hbarShiftD_mem_deDonderKer (D : ℕ) (k ξ : Fin D → ℝ) (hk : minkDotD D k k = 0) :
    hbarShiftD D k ξ ∈ deDonderKerMat D k := by
  have hsym : (hbarShiftD D k ξ)ᵀ = hbarShiftD D k ξ := by
    ext μ ν
    simp only [Matrix.transpose_apply, hbarShiftD, Matrix.of_apply]
    by_cases h : μ = ν
    · subst h; ring
    · simp only [etaD, Matrix.diagonal_apply, h, ↓reduceIte, ne_comm.mp h]
      ring
  have hdd : deDonderMat D k (hbarShiftD D k ξ) = 0 := by
    ext ν
    simp only [deDonderMat, LinearMap.coe_mk, AddHom.coe_mk, hbarShiftD, Matrix.of_apply,
      Pi.zero_apply]
    have hsplit : ∀ μ : Fin D,
        etaD D μ μ * k μ * (k μ * ξ ν + k ν * ξ μ - minkDotD D k ξ * etaD D μ ν) =
          (etaD D μ μ * k μ * k μ) * ξ ν + k ν * (etaD D μ μ * k μ * ξ μ) -
          minkDotD D k ξ * (etaD D μ μ * etaD D μ ν * k μ) := fun μ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    have hk2 : ∑ μ : Fin D, etaD D μ μ * k μ * k μ = minkDotD D k k := rfl
    have hkxi : ∑ μ : Fin D, etaD D μ μ * k μ * ξ μ = minkDotD D k ξ := rfl
    have heta_id : ∑ μ : Fin D, etaD D μ μ * etaD D μ ν * k μ = k ν := by
      rw [Finset.sum_eq_single ν]
      · simp [etaD]; split_ifs <;> norm_num
      · intro μ _ hμν; simp [etaD, hμν]
      · intro h; exact absurd (Finset.mem_univ ν) h
    rw [hk2, hkxi, heta_id, hk, zero_mul, zero_add, mul_comm (k ν), sub_self]
  exact ⟨hsym, hdd⟩

/-- Residual harmonic gauge linear map `(Fin D → ℝ) →ₗ[ℝ] M_D(ℝ)` sending `ξ` to `hbarShiftD D k ξ`. -/
def resGaugeMap (D : ℕ) (k : Fin D → ℝ) :
    (Fin D → ℝ) →ₗ[ℝ] Matrix (Fin D) (Fin D) ℝ where
  toFun := hbarShiftD D k
  map_add' ξ η := by
    ext μ ν
    have hkadd : minkDotD D k (ξ + η) = minkDotD D k ξ + minkDotD D k η := by
      unfold minkDotD
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => by ring
    change hbarShiftD D k (ξ + η) μ ν = hbarShiftD D k ξ μ ν + hbarShiftD D k η μ ν
    simp only [hbarShiftD, Matrix.of_apply, Pi.add_apply]
    rw [hkadd]
    ring
  map_smul' c ξ := by
    ext μ ν
    have hksm : minkDotD D k (c • ξ) = c * minkDotD D k ξ := by
      unfold minkDotD
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    change hbarShiftD D k (c • ξ) μ ν = c * hbarShiftD D k ξ μ ν
    simp only [hbarShiftD, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [hksm]
    ring

/-- Physical linearized graviton quotient space `deDonderKerMat / range (resGaugeMap)`
as a subspace of `M_D(ℝ) / range (resGaugeMap D k)`. -/
abbrev PhysGravSpace (D : ℕ) (k : Fin D → ℝ) :
    Submodule ℝ (Matrix (Fin D) (Fin D) ℝ ⧸ LinearMap.range (resGaugeMap D k)) :=
  Submodule.map (LinearMap.range (resGaugeMap D k)).mkQ (deDonderKerMat D k)

private lemma resGauge_null_inj {D : ℕ} (hD : 3 ≤ D) :
    Function.Injective (resGaugeMap D (nullWaveVec D)) := by
  let : NeZero D := ⟨by omega⟩
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hmat : hbarShiftD D (nullWaveVec D) ξ = 0 := hξ
  let i1 : Fin D := ⟨1, by omega⟩
  have h10' : i1.val ≠ 0 := by dsimp [i1]; omega
  have h1d : i1.val + 1 ≠ D := by dsimp [i1]; omega
  have hnv1 : nullWaveVec D i1 = 0 := by
    unfold nullWaveVec
    simp [h10', h1d]
  have heta1 : etaD D i1 i1 = 1 := by
    simp only [etaD, Matrix.diagonal_apply, ↓reduceIte, h10', ↓reduceIte]
  have he11 := congrFun (congrFun hmat i1) i1
  simp only [hbarShiftD, Matrix.of_apply, hnv1, heta1, Matrix.zero_apply,
    zero_mul, add_zero, mul_one, zero_sub, neg_eq_zero] at he11
  have hkxi : minkDotD D (nullWaveVec D) ξ = 0 := he11
  have hnv0 : nullWaveVec D 0 = 1 := by simp [nullWaveVec]
  have he00 := congrFun (congrFun hmat 0) 0
  simp only [hbarShiftD, Matrix.of_apply, hnv0, hkxi, Matrix.zero_apply,
    one_mul, zero_mul, sub_zero] at he00
  have hξ0 : ξ 0 = 0 := by linarith
  ext ν
  have he0ν := congrFun (congrFun hmat 0) ν
  simp only [hbarShiftD, Matrix.of_apply, hnv0, hkxi, hξ0, Matrix.zero_apply,
    one_mul, mul_zero, add_zero, zero_mul, sub_zero] at he0ν
  exact he0ν

private lemma deDonderKerMat_finrank (D : ℕ) (k : Fin D → ℝ) :
    Module.finrank ℝ (deDonderKerMat D k) = Module.finrank ℝ (LinearMap.ker (deDonderMap D k)) := by
  let e : LinearMap.ker (deDonderMap D k) ≃ₗ[ℝ] deDonderKerMat D k :=
    { toFun := fun M => ⟨M.1.1, ⟨M.1.2, M.2⟩⟩
      invFun := fun H => ⟨⟨H.1, H.2.1⟩, H.2.2⟩
      left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.symm

private lemma physGrav_finrank_add (D : ℕ) (k : Fin D → ℝ) (hk : minkDotD D k k = 0) :
    Module.finrank ℝ (PhysGravSpace D k) +
      Module.finrank ℝ (LinearMap.range (resGaugeMap D k)) =
      Module.finrank ℝ (deDonderKerMat D k) := by
  let G := LinearMap.range (resGaugeMap D k)
  let K := deDonderKerMat D k
  let f := G.mkQ.domRestrict K
  have hGK : G ≤ K := by
    rintro _ ⟨ξ, rfl⟩
    exact hbarShiftD_mem_deDonderKer D k ξ hk
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = PhysGravSpace D k := LinearMap.range_domRestrict K G.mkQ
  have hker_map : (LinearMap.ker f).map K.subtype = G := by
    ext H
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype]
    constructor
    · rintro ⟨y, hyG, rfl⟩; exact hyG
    · intro hHG; exact ⟨⟨H, hGK hHG⟩, hHG, rfl⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ G := by
    rw [← Submodule.finrank_map_subtype_eq K (LinearMap.ker f), hker_map]
  rw [hrange, hker_dim] at hrk
  exact hrk

private lemma gravitonDOF_linear_algebra_derivation :
    (∀ D : ℕ, Module.finrank ℝ (SymMatD D) = D * (D + 1) / 2) ∧
    (∀ D : ℕ, 2 ≤ D →
      Module.finrank ℝ (LinearMap.ker (deDonderMap D (nullWaveVec D))) = D * (D + 1) / 2 - D) ∧
    (Module.finrank ℝ (PhysGravSpace 2 (nullWaveVec 2)) = 0 ∧
      ((Module.finrank ℝ (PhysGravSpace 2 (nullWaveVec 2)) : ℤ) = gravitonDOF 2)) ∧
    (∀ D : ℕ, 3 ≤ D →
      Module.finrank ℝ (LinearMap.range (resGaugeMap D (nullWaveVec D))) = D ∧
      Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) = D * (D + 1) / 2 - 2 * D ∧
      ((Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) : ℤ) = gravitonDOF D) ∧
      gravitonDOF D = ((D : ℤ) * ((D : ℤ) - 3)) / 2) ∧
    (have hep_ker : GravitationalWaves.epsPlus4 ∈ deDonderKerMat 4 (nullWaveVec 4) := by
       refine ⟨?_, ?_⟩
       · ext i j; fin_cases i <;> fin_cases j <;> simp [GravitationalWaves.epsPlus4]
       · ext ν; fin_cases ν <;>
           simp [deDonderMat, nullWaveVec, GravitationalWaves.epsPlus4, Fin.sum_univ_four]
     have hec_ker : GravitationalWaves.epsCross4 ∈ deDonderKerMat 4 (nullWaveVec 4) := by
       refine ⟨?_, ?_⟩
       · ext i j; fin_cases i <;> fin_cases j <;> simp [GravitationalWaves.epsCross4]
       · ext ν; fin_cases ν <;>
           simp [deDonderMat, nullWaveVec, GravitationalWaves.epsCross4, Fin.sum_univ_four]
     Module.finrank ℝ (PhysGravSpace 4 (nullWaveVec 4)) = 2 ∧
     LinearIndependent ℝ
       (fun a : Fin 2 =>
         if a = 0 then
           (⟨(LinearMap.range (resGaugeMap 4 (nullWaveVec 4))).mkQ GravitationalWaves.epsPlus4,
             Submodule.mem_map_of_mem hep_ker⟩ : PhysGravSpace 4 (nullWaveVec 4))
         else
           (⟨(LinearMap.range (resGaugeMap 4 (nullWaveVec 4))).mkQ GravitationalWaves.epsCross4,
             Submodule.mem_map_of_mem hec_ker⟩ : PhysGravSpace 4 (nullWaveVec 4)))) := by
  have hker_dim : ∀ D : ℕ, 2 ≤ D →
      Module.finrank ℝ (LinearMap.ker (deDonderMap D (nullWaveVec D))) = D * (D + 1) / 2 - D := by
    intro D hD
    have hrk := LinearMap.finrank_range_add_finrank_ker (deDonderMap D (nullWaveVec D))
    have hsurj := deDonder_null_surj hD
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, finrank_symMatD] at hrk
    omega
  have h2_phys : Module.finrank ℝ (PhysGravSpace 2 (nullWaveVec 2)) = 0 := by
    have hk2 := nullWaveVec_null (D := 2) (by omega)
    have hker2 : Module.finrank ℝ (deDonderKerMat 2 (nullWaveVec 2)) = 1 := by
      rw [deDonderKerMat_finrank, hker_dim 2 (by omega)]
    have hrg_ne : LinearMap.range (resGaugeMap 2 (nullWaveVec 2)) ≠ ⊥ := by
      intro hbot
      have hmem : resGaugeMap 2 (nullWaveVec 2) ![1, 0] ∈ (⊥ : Submodule ℝ _) := by
        rw [← hbot]; exact LinearMap.mem_range_self _ _
      rw [Submodule.mem_bot] at hmem
      have h00 := congrFun (congrFun hmem 0) 0
      simp [resGaugeMap, hbarShiftD, minkDotD, etaD, nullWaveVec, Fin.sum_univ_two] at h00
    have hrg_pos : 1 ≤ Module.finrank ℝ (LinearMap.range (resGaugeMap 2 (nullWaveVec 2))) :=
      Submodule.one_le_finrank_iff.mpr hrg_ne
    have hq := physGrav_finrank_add 2 (nullWaveVec 2) hk2
    rw [hker2] at hq
    omega
  have h3_phys : ∀ D : ℕ, 3 ≤ D →
      Module.finrank ℝ (LinearMap.range (resGaugeMap D (nullWaveVec D))) = D ∧
      Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) = D * (D + 1) / 2 - 2 * D ∧
      ((Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) : ℤ) = gravitonDOF D) ∧
      gravitonDOF D = ((D : ℤ) * ((D : ℤ) - 3)) / 2 := by
    intro D hD
    have hk := nullWaveVec_null (D := D) (by omega)
    have hrg : Module.finrank ℝ (LinearMap.range (resGaugeMap D (nullWaveVec D))) = D := by
      rw [LinearMap.finrank_range_of_inj (resGauge_null_inj hD), Module.finrank_fin_fun]
    have hq := physGrav_finrank_add D (nullWaveVec D) hk
    rw [hrg, deDonderKerMat_finrank, hker_dim D (by omega)] at hq
    have hle : 2 * D ≤ D * (D + 1) / 2 := by
      have hmul : 4 * D ≤ D * (D + 1) := by nlinarith
      have : 2 * D = (4 * D) / 2 := by omega
      rw [this]
      exact Nat.div_le_div_right hmul
    have hdim : Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) = D * (D + 1) / 2 - 2 * D := by
      omega
    have hdof : gravitonDOF D = ((D : ℤ) * ((D : ℤ) - 3)) / 2 := by
      unfold gravitonDOF
      have hn : ¬ D ≤ 2 := by omega
      simp only [hn, ↓reduceIte]
      have hmul : (D : ℤ) * ((D : ℤ) + 1) - 4 * (D : ℤ) = (D : ℤ) * ((D : ℤ) - 3) := by ring
      have hsub : ((D : ℤ) * ((D : ℤ) + 1) - 4 * (D : ℤ)) / 2 =
          ((D : ℤ) * ((D : ℤ) + 1)) / 2 - (4 * (D : ℤ)) / 2 :=
        Int.sub_ediv_of_dvd _ ⟨2 * (D : ℤ), by ring⟩
      have hdiv4 : (4 * (D : ℤ)) / 2 = 2 * (D : ℤ) := by omega
      rw [← hmul, hsub, hdiv4]
    have hcast : ((Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) : ℤ)) = gravitonDOF D := by
      rw [hdim]
      unfold gravitonDOF
      have hn : ¬ D ≤ 2 := by omega
      simp only [hn, ↓reduceIte]
      have heven : ∃ q : ℕ, D * (D + 1) = 2 * q := by
        rcases Nat.even_or_odd D with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      rcases heven with ⟨q, hq⟩
      have hdivN : D * (D + 1) / 2 = q := by
        rw [hq, Nat.mul_div_right q (by decide)]
      have hdivZ : ((D : ℤ) * ((D : ℤ) + 1)) / 2 = (q : ℤ) := by
        have hqZ : (D : ℤ) * ((D : ℤ) + 1) = 2 * (q : ℤ) := by exact_mod_cast hq
        rw [hqZ]; omega
      have hq_ge : 2 * D ≤ q := by omega
      rw [hdivN, hdivZ]
      zify [hq_ge]
    exact ⟨hrg, hdim, hcast, hdof⟩
  refine ⟨finrank_symMatD, hker_dim, ⟨h2_phys, by simp [h2_phys, gravitonDOF]⟩, h3_phys, ?_⟩
  intro hep_ker hec_ker
  have h4dim : Module.finrank ℝ (PhysGravSpace 4 (nullWaveVec 4)) = 2 := by
    rw [(h3_phys 4 (by omega)).2.1]
  refine ⟨h4dim, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' :
      c 0 • (⟨(LinearMap.range (resGaugeMap 4 (nullWaveVec 4))).mkQ GravitationalWaves.epsPlus4,
        Submodule.mem_map_of_mem hep_ker⟩ : PhysGravSpace 4 (nullWaveVec 4)) +
      c 1 • (⟨(LinearMap.range (resGaugeMap 4 (nullWaveVec 4))).mkQ GravitationalWaves.epsCross4,
        Submodule.mem_map_of_mem hec_ker⟩ : PhysGravSpace 4 (nullWaveVec 4)) = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have hval : c 0 • (LinearMap.range (resGaugeMap 4 (nullWaveVec 4))).mkQ GravitationalWaves.epsPlus4 +
      c 1 • (LinearMap.range (resGaugeMap 4 (nullWaveVec 4))).mkQ GravitationalWaves.epsCross4 = 0 := by
    simpa only [Submodule.coe_add, SetLike.val_smul, Submodule.coe_zero] using congrArg Subtype.val hc'
  have hmk : Submodule.Quotient.mk
      (c 0 • GravitationalWaves.epsPlus4 + c 1 • GravitationalWaves.epsCross4) =
      (0 : Matrix (Fin 4) (Fin 4) ℝ ⧸ LinearMap.range (resGaugeMap 4 (nullWaveVec 4))) := by
    simpa [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] using hval
  rw [Submodule.Quotient.mk_eq_zero] at hmk
  rcases hmk with ⟨ξ, hξ⟩
  have hmat : c 0 • GravitationalWaves.epsPlus4 + c 1 • GravitationalWaves.epsCross4 =
      hbarShiftD 4 (nullWaveVec 4) ξ := hξ.symm
  have h11 := congrFun (congrFun hmat 1) 1
  have h22 := congrFun (congrFun hmat 2) 2
  have h12 := congrFun (congrFun hmat 1) 2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, GravitationalWaves.epsPlus4,
    GravitationalWaves.epsCross4, hbarShiftD, Matrix.of_apply, nullWaveVec, etaD,
    Matrix.diagonal_apply, minkDotD, Fin.sum_univ_four] at h11 h22 h12
  norm_num at h11 h22 h12
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  intro a; fin_cases a <;> assumption

/-! ### §3b Universal `E_n` (`n ≥ 10`) Determinant, Lorentzian Signature `(n - 1, 1, 0)`, & `E_8^perp` Tail -/

/-- Lower-unitriangular rational factor `L_A(m)` in `cartanAm m = L_A(m) * diag(d_AmQ m) * L_A(m)ᵀ`. -/
private def L_AmQ (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j =>
    if i = j then 1
    else if i.val = j.val + 1 then -((j.val : ℚ) + 1) / ((j.val : ℚ) + 2)
    else 0

/-- Upper-unitriangular rational congruence matrix `U_A(m) = (L_A(m)ᵀ)⁻¹` for `cartanAm m`. -/
def U_AmQ (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j =>
    if i.val ≤ j.val then ((i.val : ℚ) + 1) / ((j.val : ℚ) + 1) else 0

/-- Strictly positive rational diagonal entries `(j + 2) / (j + 1) > 0` of `U_A(m)ᵀ A_m U_A(m)`. -/
def d_AmQ (m : ℕ) (j : Fin m) : ℚ :=
  ((j.val : ℚ) + 2) / ((j.val : ℚ) + 1)

/-- Universal rational congruence matrix diagonalizing `cartanE (10 + m)` for ALL `m : ℕ`. -/
noncomputable def bEnUniv (m : ℕ) : Matrix (Fin (10 + m)) (Fin (10 + m)) ℚ :=
  (RecurrenceAndLadder.splitBasis m).map (Int.cast : ℤ → ℚ) *
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (bCongRat 10) 0 0 (U_AmQ m))

/-- Universal diagonal entries of `(bEnUniv m)ᵀ * cartanE (10 + m) * (bEnUniv m)`
(`9 + m` positive, `1` negative, `0` zero for ALL `m : ℕ`). -/
def dEnUniv (m : ℕ) (i : Fin (10 + m)) : ℚ :=
  if h : i.val < 10 then dRat 10 ⟨i.val, h⟩ else d_AmQ m ⟨i.val - 10, by omega⟩

private lemma e8lit_eq_cn8 : E8lit = PocketLadder.cartanCN 8 := by decide +kernel

private lemma adjCNDir_of_ge7 (a b : ℕ) (ha : 7 ≤ a) :
    PocketLadder.adjCNDir a b = decide (b = a + 1) := by
  have h0 : (a == 0) = false := beq_false_of_ne (by omega)
  have h2 : (a == 2) = false := beq_false_of_ne (by omega)
  have h3 : (a == 3) = false := beq_false_of_ne (by omega)
  have h4 : (a == 4) = false := beq_false_of_ne (by omega)
  have h5 : (a == 5) = false := beq_false_of_ne (by omega)
  have h6 : (a == 6) = false := beq_false_of_ne (by omega)
  by_cases hb : b = a + 1 <;>
    simp [PocketLadder.adjCNDir, h0, h2, h3, h4, h5, h6, ha, hb]

private lemma adjCNDir_lt7_ge8 (a b : ℕ) (ha : a < 7) (hb : 8 ≤ b) :
    PocketLadder.adjCNDir a b = false := by
  interval_cases a <;> simp [PocketLadder.adjCNDir, beq_eq_false_iff_ne] <;> try omega

private lemma cartanE_eq_cartanCN (n : ℕ) : cartanE n = PocketLadder.cartanCN n := by
  ext i j
  unfold cartanE PocketLadder.cartanCN
  simp only [Matrix.of_apply]
  by_cases h8 : i.val < 8 ∧ j.val < 8
  · simp only [h8, and_self, ↓reduceDIte]
    rw [congrFun (congrFun e8lit_eq_cn8 ⟨i.val, h8.1⟩) ⟨j.val, h8.2⟩]
    unfold PocketLadder.cartanCN
    simp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij8 : (⟨i.val, h8.1⟩ : Fin 8) ≠ ⟨j.val, h8.2⟩ := fun h =>
        hij (Fin.ext (Fin.mk.inj h))
      simp [hij, hij8]
  · simp only [eq_false h8, ↓reduceDIte]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hadj_iff : PocketLadder.adjCN i.val j.val =
          decide ((7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val)) := by
        unfold PocketLadder.adjCN
        have h_or : ¬ i.val < 8 ∨ ¬ j.val < 8 := not_and_or.mp h8
        rcases h_or with hi8 | hj8
        · have hi7 : 7 ≤ i.val := by omega
          rw [adjCNDir_of_ge7 i.val j.val hi7]
          rcases lt_or_ge j.val 7 with hj7 | hj7
          · rw [adjCNDir_lt7_ge8 j.val i.val hj7 (by omega), Bool.or_false]
            by_cases h1 : j.val = i.val + 1
            · have heq : (7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val) :=
                Or.inl ⟨hi7, h1.symm⟩
              rw [decide_eq_true h1, decide_eq_true heq]
            · have hne : ¬ ((7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val)) := by
                omega
              rw [decide_eq_false h1, decide_eq_false hne]
          · rw [adjCNDir_of_ge7 j.val i.val hj7]
            by_cases h1 : j.val = i.val + 1 <;> by_cases h2 : i.val = j.val + 1
            · exfalso; omega
            · have heq : (7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val) :=
                Or.inl ⟨hi7, h1.symm⟩
              rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true heq]; rfl
            · have heq : (7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val) :=
                Or.inr ⟨hj7, h2.symm⟩
              rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true heq]; rfl
            · have hne : ¬ ((7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val)) := by
                omega
              rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false hne]; rfl
        · have hj7 : 7 ≤ j.val := by omega
          rw [adjCNDir_of_ge7 j.val i.val hj7]
          rcases lt_or_ge i.val 7 with hi7 | hi7
          · rw [adjCNDir_lt7_ge8 i.val j.val hi7 (by omega), Bool.false_or]
            by_cases h1 : i.val = j.val + 1
            · have heq : (7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val) :=
                Or.inr ⟨hj7, h1.symm⟩
              rw [decide_eq_true h1, decide_eq_true heq]
            · have hne : ¬ ((7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val)) := by
                omega
              rw [decide_eq_false h1, decide_eq_false hne]
          · rw [adjCNDir_of_ge7 i.val j.val hi7]
            by_cases h1 : j.val = i.val + 1 <;> by_cases h2 : i.val = j.val + 1
            · exfalso; omega
            · have heq : (7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val) :=
                Or.inl ⟨hi7, h1.symm⟩
              rw [decide_eq_true h1, decide_eq_false h2, decide_eq_true heq]; rfl
            · have heq : (7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val) :=
                Or.inr ⟨hj7, h2.symm⟩
              rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true heq]; rfl
            · have hne : ¬ ((7 ≤ i.val ∧ i.val + 1 = j.val) ∨ (7 ≤ j.val ∧ j.val + 1 = i.val)) := by
                omega
              rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false hne]; rfl
      rw [hadj_iff]
      simp only [decide_eq_true_eq]

private lemma uAmQ_det_one (m : ℕ) : (U_AmQ m).det = 1 := by
  have hU_ut : (U_AmQ m).IsUpperTriangular := by
    intro i j hij
    have hnot : ¬ i.val ≤ j.val := by change j < i at hij; omega
    simp only [U_AmQ, Matrix.of_apply, hnot, ↓reduceIte]
  rw [Matrix.det_of_isUpperTriangular hU_ut]
  refine Finset.prod_eq_one fun i _ => ?_
  have hden : ((i.val : ℚ) + 1) ≠ 0 := by positivity
  simp [U_AmQ, div_self hden]

private lemma lAmQ_LDL (m : ℕ) :
    L_AmQ m * Matrix.diagonal (d_AmQ m) * (L_AmQ m)ᵀ =
      (RecurrenceAndLadder.cartanAm m).map (Int.cast : ℤ → ℚ) := by
  have hinner : ∀ i k : Fin m, (L_AmQ m * Matrix.diagonal (d_AmQ m)) i k =
      L_AmQ m i k * d_AmQ m k := fun i k => by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ k) h
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [hinner]
  simp only [Matrix.transpose_apply, Matrix.map_apply, RecurrenceAndLadder.cartanAm, Matrix.of_apply]
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single i]
    · simp only [L_AmQ, Matrix.of_apply, ite_true, one_mul]
      by_cases hij : i = j
      · subst hij; simp [d_AmQ, hi0]
      · by_cases hij1 : j.val = i.val + 1
        · have hne_ji : j ≠ i := Ne.symm hij
          have hden : ((i.val : ℚ) + 2) ≠ 0 := by positivity
          have hden1 : ((i.val : ℚ) + 1) ≠ 0 := by positivity
          simp [hne_ji, hij1, hij, d_AmQ]
          field_simp [hden, hden1]
          ring
        · have hnot1 : ¬ i.val + 1 = j.val := by omega
          have hnot2 : ¬ j.val + 1 = i.val := by omega
          simp [hij, Ne.symm hij, hnot1, hnot2, hij1]
    · intro k _ hki
      have hnot : ¬ i.val = k.val + 1 := by omega
      simp [L_AmQ, hki.symm, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · let im1 : Fin m := ⟨i.val - 1, by omega⟩
    have him1_ne : im1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [im1] at this; omega
    have hsum2 : (∑ k : Fin m, (L_AmQ m i k * d_AmQ m k) * L_AmQ m j k) =
        (L_AmQ m i i * d_AmQ m i) * L_AmQ m j i +
        (L_AmQ m i im1 * d_AmQ m im1) * L_AmQ m j im1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [Finset.sum_eq_single im1]
      · intro k hk hkim1
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hnot : ¬ i.val = k.val + 1 := fun heq => hkim1 (Fin.ext (by dsimp [im1]; omega))
        simp [L_AmQ, hki.symm, hnot]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨him1_ne, Finset.mem_univ im1⟩) h
    rw [hsum2]
    have hLii : L_AmQ m i i = 1 := by simp [L_AmQ]
    have hLim1 : L_AmQ m i im1 = -((i.val : ℚ)) / ((i.val : ℚ) + 1) := by
      have hi1 : i.val = im1.val + 1 := by dsimp [im1]; omega
      have hcast1 : ((im1.val : ℚ) + 1) = (i.val : ℚ) := by
        have : im1.val + 1 = i.val := by dsimp [im1]; omega
        exact_mod_cast this
      have hcast2 : ((im1.val : ℚ) + 2) = (i.val : ℚ) + 1 := by linarith
      unfold L_AmQ
      simp only [Matrix.of_apply, him1_ne.symm, hi1, ↓reduceIte, hcast1, hcast2]
    have hd_im1 : d_AmQ m im1 = ((i.val : ℚ) + 1) / (i.val : ℚ) := by
      have hcast1 : ((im1.val : ℚ) + 1) = (i.val : ℚ) := by
        have : im1.val + 1 = i.val := by dsimp [im1]; omega
        exact_mod_cast this
      have hcast2 : ((im1.val : ℚ) + 2) = (i.val : ℚ) + 1 := by linarith
      simp [d_AmQ, hcast1, hcast2]
    rw [hLii, one_mul, hLim1, hd_im1]
    by_cases hij : i = j
    · subst hij
      have hLjim1 : L_AmQ m i im1 = -((i.val : ℚ)) / ((i.val : ℚ) + 1) := hLim1
      rw [hLii, hLjim1, mul_one]
      have hden1 : (i.val : ℚ) ≠ 0 := by exact_mod_cast hi0
      have hden2 : ((i.val : ℚ) + 1) ≠ 0 := by positivity
      simp only [ite_true, d_AmQ, Int.cast_ofNat]
      field_simp [hden1, hden2]
      ring
    · by_cases hij1 : i.val + 1 = j.val
      · have hLji : L_AmQ m j i = -((i.val : ℚ) + 1) / ((i.val : ℚ) + 2) := by
          unfold L_AmQ
          simp only [Matrix.of_apply, Ne.symm hij, hij1.symm, ↓reduceIte]
        have hj_ne_im1 : j ≠ im1 := fun h => by
          have := congrArg Fin.val h; dsimp [im1] at this; omega
        have hj_not : ¬ j.val = im1.val + 1 := by dsimp [im1]; omega
        have hLjim1 : L_AmQ m j im1 = 0 := by simp [L_AmQ, hj_ne_im1, hj_not]
        rw [hLji, hLjim1, mul_zero, add_zero]
        have hden1 : ((i.val : ℚ) + 1) ≠ 0 := by positivity
        have hden2 : ((i.val : ℚ) + 2) ≠ 0 := by positivity
        simp [hij, hij1, d_AmQ]
        field_simp [hden1, hden2]
        ring
      · by_cases hji1 : j.val + 1 = i.val
        · have hj_eq : j = im1 := Fin.ext (by dsimp [im1]; omega)
          subst hj_eq
          have hLji : L_AmQ m im1 i = 0 := by
            have hnot : ¬ im1.val = i.val + 1 := by dsimp [im1]; omega
            simp [L_AmQ, him1_ne, hnot]
          have hLjim1 : L_AmQ m im1 im1 = 1 := by simp [L_AmQ]
          rw [hLji, hLjim1, mul_zero, zero_add, mul_one]
          have hden1 : (i.val : ℚ) ≠ 0 := by exact_mod_cast hi0
          have hden2 : ((i.val : ℚ) + 1) ≠ 0 := by positivity
          simp [hij, hji1]
          field_simp [hden1, hden2]
        · have hLji : L_AmQ m j i = 0 := by
            have hnot : ¬ j.val = i.val + 1 := by omega
            simp [L_AmQ, Ne.symm hij, hnot]
          have hj_ne_im1 : j ≠ im1 := fun h => hji1 (by rw [h]; dsimp [im1]; omega)
          have hj_not : ¬ j.val = im1.val + 1 := by dsimp [im1]; omega
          have hLjim1 : L_AmQ m j im1 = 0 := by simp [L_AmQ, hj_ne_im1, hj_not]
          simp [hLji, hLjim1, hij, hij1, hji1]

private lemma lAmQ_T_mul_uAmQ (m : ℕ) : (L_AmQ m)ᵀ * U_AmQ m = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases him : i.val + 1 < m
  · let ip1 : Fin m := ⟨i.val + 1, him⟩
    have hip1_ne : ip1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp [ip1] at this; omega
    have hsum2 : (∑ k : Fin m, L_AmQ m k i * U_AmQ m k j) =
        L_AmQ m i i * U_AmQ m i j + L_AmQ m ip1 i * U_AmQ m ip1 j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [Finset.sum_eq_single ip1]
      · intro k hk hkip1
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hnot : ¬ k.val = i.val + 1 := fun h => hkip1 (Fin.ext (by dsimp [ip1]; omega))
        simp [L_AmQ, hki, hnot]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hip1_ne, Finset.mem_univ ip1⟩) h
    rw [hsum2]
    have hLii : L_AmQ m i i = 1 := by simp [L_AmQ]
    have hLip1 : L_AmQ m ip1 i = -((i.val : ℚ) + 1) / ((i.val : ℚ) + 2) := by
      have h1 : ip1.val = i.val + 1 := rfl
      simp [L_AmQ, hip1_ne, h1]
    rw [hLii, one_mul, hLip1]
    by_cases hij : i = j
    · subst hij
      have hUii : U_AmQ m i i = 1 := by
        have hden : ((i.val : ℚ) + 1) ≠ 0 := by positivity
        simp [U_AmQ, div_self hden]
      have hUip1 : U_AmQ m ip1 i = 0 := by
        have hnot : ¬ ip1.val ≤ i.val := by dsimp [ip1]; omega
        simp only [U_AmQ, Matrix.of_apply, hnot, ↓reduceIte]
      rw [hUii, hUip1]; simp
    · by_cases hlt : i.val < j.val
      · have hle1 : i.val ≤ j.val := hlt.le
        have hle2 : ip1.val ≤ j.val := by dsimp [ip1]; omega
        have hU1 : U_AmQ m i j = ((i.val : ℚ) + 1) / ((j.val : ℚ) + 1) := by
          simp only [U_AmQ, Matrix.of_apply, hle1, ↓reduceIte]
        have hU2 : U_AmQ m ip1 j = ((i.val : ℚ) + 2) / ((j.val : ℚ) + 1) := by
          have hcast : ((ip1.val : ℚ) + 1) = (i.val : ℚ) + 2 := by
            have : ip1.val + 1 = i.val + 2 := by dsimp [ip1]
            exact_mod_cast this
          simp only [U_AmQ, Matrix.of_apply, hle2, ↓reduceIte, hcast]
        rw [hU1, hU2]
        have hden1 : ((i.val : ℚ) + 2) ≠ 0 := by positivity
        have hden2 : ((j.val : ℚ) + 1) ≠ 0 := by positivity
        simp only [hij, ite_false]
        field_simp [hden1, hden2]
        ring
      · have hgt : j.val < i.val := by omega
        have hn1 : ¬ i.val ≤ j.val := by omega
        have hn2 : ¬ ip1.val ≤ j.val := by dsimp [ip1]; omega
        simp only [U_AmQ, Matrix.of_apply, hn1, hn2, hij, ↓reduceIte, mul_zero, add_zero]
  · rw [Finset.sum_eq_single i]
    · have hLii : L_AmQ m i i = 1 := by simp [L_AmQ]
      rw [hLii, one_mul]
      by_cases hij : i = j
      · subst hij
        have hden : ((i.val : ℚ) + 1) ≠ 0 := by positivity
        simp [U_AmQ, div_self hden]
      · have hgt : j.val < i.val := by have := j.isLt; omega
        have hn : ¬ i.val ≤ j.val := by omega
        simp only [U_AmQ, Matrix.of_apply, hn, hij, ↓reduceIte]
    · intro k _ hki
      have hnot : ¬ k.val = i.val + 1 := by have := k.isLt; omega
      simp [L_AmQ, hki, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma uAmQ_cong_and_det (m : ℕ) :
    (U_AmQ m).det = 1 ∧
    (U_AmQ m)ᵀ * (RecurrenceAndLadder.cartanAm m).map (Int.cast : ℤ → ℚ) * (U_AmQ m) =
      Matrix.diagonal (d_AmQ m) ∧
    (∀ j : Fin m, 0 < d_AmQ m j) := by
  have hcong : (U_AmQ m)ᵀ * (RecurrenceAndLadder.cartanAm m).map (Int.cast : ℤ → ℚ) * (U_AmQ m) =
      Matrix.diagonal (d_AmQ m) := by
    rw [← lAmQ_LDL m]
    calc (U_AmQ m)ᵀ * (L_AmQ m * Matrix.diagonal (d_AmQ m) * (L_AmQ m)ᵀ) * (U_AmQ m)
        = ((U_AmQ m)ᵀ * L_AmQ m) * Matrix.diagonal (d_AmQ m) * ((L_AmQ m)ᵀ * U_AmQ m) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * Matrix.diagonal (d_AmQ m) * 1 := by
            nth_rw 1 [← Matrix.transpose_transpose (L_AmQ m)]
            rw [← Matrix.transpose_mul, lAmQ_T_mul_uAmQ m, Matrix.transpose_one]
      _ = Matrix.diagonal (d_AmQ m) := by rw [Matrix.one_mul, Matrix.mul_one]
  exact ⟨uAmQ_det_one m, hcong, fun j => by unfold d_AmQ; positivity⟩

private lemma cartanA_entry (d : ℕ) (i j : Fin d) :
    CartanMatrix.A d i j =
      if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := rfl

private lemma universal_En_det_and_signature (n : ℕ) (hn : 10 ≤ n) :
    let m := n - 10
    (cartanE n).det = 9 - (n : ℤ) ∧
    (cartanE n).det < 0 ∧
    (∃ (hnm : 10 + m = n),
      let bCast : Matrix (Fin n) (Fin n) ℚ :=
        Matrix.reindex (finCongr hnm) (finCongr hnm) (bEnUniv m)
      let dCast : Fin n → ℚ := fun i => dEnUniv m ((finCongr hnm).symm i)
      bCast.det ≠ 0 ∧
      bCastᵀ * (cartanE n).map (Int.cast : ℤ → ℚ) * bCast = Matrix.diagonal dCast ∧
      (Finset.univ.filter fun i : Fin n => 0 < dCast i).card = n - 1 ∧
      (Finset.univ.filter fun i : Fin n => dCast i < 0).card = 1 ∧
      (Finset.univ.filter fun i : Fin n => dCast i = 0).card = 0) := by
  intro m
  have hnm : 10 + m = n := by omega
  have hup := Why3Plus1SpinStatisticsAndEverettLoopholes.Why3Plus1_E8ToE14Signatures_E8PerpTower_D4Uniqueness_And_E10KasnerSymmetry
  rcases hup.1.2.2.2 10 (by simp) with ⟨_, hB10_det, hB10_cong', h10_pos, h10_neg, h10_zero⟩
  have hB10_cong : (bCongRat 10)ᵀ * (cartanE 10).map (Int.cast : ℤ → ℚ) * (bCongRat 10) =
      Matrix.diagonal (dRat 10) := hB10_cong'
  have hdet_univ : (cartanE (10 + m)).det = 9 - ((10 + m : ℕ) : ℤ) := by
    rw [cartanE_eq_cartanCN (10 + m), RecurrenceAndLadder.cartanCN_det_eq_neg_succ m]
    simp only [Nat.cast_add, Nat.cast_ofNat]; ring
  have hC_re : cartanE n = Matrix.reindex (finCongr hnm) (finCongr hnm) (cartanE (10 + m)) := by
    have hval : ∀ x : Fin n, ((finCongr hnm).symm x).val = x.val := fun _ => rfl
    ext i j
    simp only [cartanE, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      hval, Equiv.apply_eq_iff_eq]
  have hdet_n : (cartanE n).det = 9 - (n : ℤ) := by
    rw [hC_re, Matrix.det_reindex_self, hdet_univ]
    have hn_eq : ((10 + m : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hnm
    rw [hn_eq]
  have hdet_neg : (cartanE n).det < 0 := by rw [hdet_n]; omega
  obtain ⟨_, hU_cong, hU_pos⟩ := uAmQ_cong_and_det m
  let eSum : Fin 10 ⊕ Fin m ≃ Fin (10 + m) := finSumFinEquiv
  have hsplit_cong :
      ((RecurrenceAndLadder.splitBasis m).map (Int.cast : ℤ → ℚ))ᵀ *
        (cartanE (10 + m)).map (Int.cast : ℤ → ℚ) *
        ((RecurrenceAndLadder.splitBasis m).map (Int.cast : ℤ → ℚ)) =
      (RecurrenceAndLadder.blockII91Am m).map (Int.cast : ℤ → ℚ) := by
    rw [cartanE_eq_cartanCN (10 + m)]
    have hmul : ∀ A B : Matrix (Fin (10 + m)) (Fin (10 + m)) ℤ,
        (A * B).map (Int.cast : ℤ → ℚ) =
          A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := fun A B => by
      ext i j; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    have htr : ∀ A : Matrix (Fin (10 + m)) (Fin (10 + m)) ℤ,
        Aᵀ.map (Int.cast : ℤ → ℚ) = (A.map (Int.cast : ℤ → ℚ))ᵀ := fun A => by
      ext i j; simp
    rw [← htr, ← hmul, ← hmul, RecurrenceAndLadder.E10_plus_m_orthog_split m]
  have hblk_II : Matrix.reindex eSum.symm eSum.symm
      ((RecurrenceAndLadder.blockII91Am m).map (Int.cast : ℤ → ℚ)) =
      Matrix.fromBlocks ((cartanE 10).map (Int.cast : ℤ → ℚ)) 0 0
        ((RecurrenceAndLadder.cartanAm m).map (Int.cast : ℤ → ℚ)) := by
    ext i j
    cases i with
    | inl i10 =>
        cases j with
        | inl j10 =>
            simp [eSum, RecurrenceAndLadder.blockII91Am, finSumFinEquiv, i10.isLt, j10.isLt,
              cartanE_eq_cartanCN 10]
        | inr jm =>
            have hnot : ¬ (10 + jm.val < 10) := by omega
            simp [eSum, RecurrenceAndLadder.blockII91Am, finSumFinEquiv, i10.isLt, hnot]
    | inr im =>
        cases j with
        | inl j10 =>
            have hnot : ¬ (10 + im.val < 10) := by omega
            simp [eSum, RecurrenceAndLadder.blockII91Am, finSumFinEquiv, hnot, j10.isLt]
        | inr jm =>
            have hnot1 : ¬ (10 + im.val < 10) := by omega
            have hnot2 : ¬ (10 + jm.val < 10) := by omega
            simp [eSum, RecurrenceAndLadder.blockII91Am, finSumFinEquiv, hnot1, hnot2]
  have hB_det_m : (bEnUniv m).det ≠ 0 := by
    unfold bEnUniv
    rw [Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, uAmQ_det_one m,
      mul_one]
    have hs_det : ((RecurrenceAndLadder.splitBasis m).map (Int.cast : ℤ → ℚ)).det = 1 := by
      change ((Int.castRingHom ℚ).mapMatrix (RecurrenceAndLadder.splitBasis m)).det = 1
      rw [← RingHom.map_det (Int.castRingHom ℚ), RecurrenceAndLadder.splitBasis_det_one m, map_one]
    rw [hs_det, one_mul]
    exact hB10_det
  have hB_cong_m : (bEnUniv m)ᵀ * (cartanE (10 + m)).map (Int.cast : ℤ → ℚ) * (bEnUniv m) =
      Matrix.diagonal (dEnUniv m) := by
    let Bblk := Matrix.reindex eSum eSum (Matrix.fromBlocks (bCongRat 10) 0 0 (U_AmQ m))
    have h1 : (bEnUniv m)ᵀ * (cartanE (10 + m)).map (Int.cast : ℤ → ℚ) * (bEnUniv m) =
        Bblkᵀ * ((RecurrenceAndLadder.blockII91Am m).map (Int.cast : ℤ → ℚ)) * Bblk := by
      unfold bEnUniv
      rw [Matrix.transpose_mul]
      calc Bblkᵀ * ((RecurrenceAndLadder.splitBasis m).map Int.cast)ᵀ *
              (cartanE (10 + m)).map Int.cast *
              (((RecurrenceAndLadder.splitBasis m).map Int.cast) * Bblk)
          = Bblkᵀ * (((RecurrenceAndLadder.splitBasis m).map Int.cast)ᵀ *
              (cartanE (10 + m)).map Int.cast *
              ((RecurrenceAndLadder.splitBasis m).map Int.cast)) * Bblk := by
              simp only [Matrix.mul_assoc]
        _ = Bblkᵀ * ((RecurrenceAndLadder.blockII91Am m).map Int.cast) * Bblk := by
              rw [hsplit_cong]
    rw [h1]
    have hre_II : (RecurrenceAndLadder.blockII91Am m).map (Int.cast : ℤ → ℚ) =
        Matrix.reindex eSum eSum
          (Matrix.fromBlocks ((cartanE 10).map (Int.cast : ℤ → ℚ)) 0 0
            ((RecurrenceAndLadder.cartanAm m).map (Int.cast : ℤ → ℚ))) := by
      rw [← hblk_II]
      ext i j; simp [Matrix.reindex_apply]
    have hBblkT : Bblkᵀ =
        Matrix.reindex eSum eSum (Matrix.fromBlocks (bCongRat 10)ᵀ 0 0 (U_AmQ m)ᵀ) := by
      ext i j
      simp only [Bblk, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases eSum.symm i <;> cases eSum.symm j <;> simp
    have hre_mul : ∀ A B : Matrix (Fin 10 ⊕ Fin m) (Fin 10 ⊕ Fin m) ℚ,
        Matrix.reindex eSum eSum A * Matrix.reindex eSum eSum B =
          Matrix.reindex eSum eSum (A * B) := fun A B => by
      simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hre_II, hBblkT, hre_mul, hre_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hB10_cong, hU_cong]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
    by_cases hi : i.val < 10 <;> by_cases hj : j.val < 10
    · have hei : eSum.symm i = Sum.inl ⟨i.val, hi⟩ :=
        eSum.symm_apply_eq.mpr (by ext; simp [eSum])
      have hej : eSum.symm j = Sum.inl ⟨j.val, hj⟩ :=
        eSum.symm_apply_eq.mpr (by ext; simp [eSum])
      rw [hei, hej]
      by_cases hij : i = j
      · subst hij; simp [dEnUniv, hi]
      · have hij10 : (⟨i.val, hi⟩ : Fin 10) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
        simp [hij, hij10]
    · have hei : eSum.symm i = Sum.inl ⟨i.val, hi⟩ :=
        eSum.symm_apply_eq.mpr (by ext; simp [eSum])
      have hej : eSum.symm j = Sum.inr ⟨j.val - 10, by omega⟩ :=
        eSum.symm_apply_eq.mpr (by ext; simp [eSum]; omega)
      have hne : i ≠ j := fun h => by subst h; omega
      rw [hei, hej]; simp [hne]
    · have hei : eSum.symm i = Sum.inr ⟨i.val - 10, by omega⟩ :=
        eSum.symm_apply_eq.mpr (by ext; simp [eSum]; omega)
      have hej : eSum.symm j = Sum.inl ⟨j.val, hj⟩ :=
        eSum.symm_apply_eq.mpr (by ext; simp [eSum])
      have hne : i ≠ j := fun h => by subst h; omega
      rw [hei, hej]; simp [hne]
    · have hei : eSum.symm i = Sum.inr ⟨i.val - 10, by omega⟩ :=
        eSum.symm_apply_eq.mpr (by ext; simp [eSum]; omega)
      have hej : eSum.symm j = Sum.inr ⟨j.val - 10, by omega⟩ :=
        eSum.symm_apply_eq.mpr (by ext; simp [eSum]; omega)
      rw [hei, hej]
      by_cases hij : i = j
      · subst hij; simp [dEnUniv, hi]
      · have hijm : (⟨i.val - 10, by omega⟩ : Fin m) ≠ ⟨j.val - 10, by omega⟩ := fun h =>
          hij (Fin.ext (by have := Fin.mk.inj h; omega))
        simp [hij, hijm]
  refine ⟨hdet_n, hdet_neg, ⟨hnm, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hb : (Matrix.reindex (finCongr hnm) (finCongr hnm) (bEnUniv m)).det = (bEnUniv m).det :=
      Matrix.det_reindex_self (finCongr hnm) (bEnUniv m)
    rw [hb]; exact hB_det_m
  · have hC_reQ : (cartanE n).map (Int.cast : ℤ → ℚ) =
        Matrix.reindex (finCongr hnm) (finCongr hnm)
          ((cartanE (10 + m)).map (Int.cast : ℤ → ℚ)) := by
      rw [hC_re]; ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hbij : (Matrix.reindex (finCongr hnm) (finCongr hnm) (bEnUniv m))ᵀ *
          (cartanE n).map (Int.cast : ℤ → ℚ) *
          Matrix.reindex (finCongr hnm) (finCongr hnm) (bEnUniv m) =
        Matrix.reindex (finCongr hnm) (finCongr hnm)
          ((bEnUniv m)ᵀ * (cartanE (10 + m)).map (Int.cast : ℤ → ℚ) * (bEnUniv m)) := by
      have hT : (Matrix.reindex (finCongr hnm) (finCongr hnm) (bEnUniv m))ᵀ =
          Matrix.reindex (finCongr hnm) (finCongr hnm) (bEnUniv m)ᵀ := by
        ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      have hmul : ∀ A B : Matrix (Fin (10 + m)) (Fin (10 + m)) ℚ,
          Matrix.reindex (finCongr hnm) (finCongr hnm) A *
            Matrix.reindex (finCongr hnm) (finCongr hnm) B =
            Matrix.reindex (finCongr hnm) (finCongr hnm) (A * B) := fun A B => by
        simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      rw [hC_reQ, hT, hmul, hmul]
    rw [hbij, hB_cong_m]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (finCongr hnm).symm i ≠ (finCongr hnm).symm j :=
        (finCongr hnm).symm.injective.ne hij
      simp only [hij', hij, ↓reduceIte]
  · have hsplit_card : ∀ (p : ℚ → Prop) [DecidablePred p],
        (Finset.univ.filter fun i : Fin n => p (dEnUniv m ((finCongr hnm).symm i))).card =
          (Finset.univ.filter fun a : Fin 10 => p (dRat 10 a)).card +
          (Finset.univ.filter fun b : Fin m => p (d_AmQ m b)).card := by
      intro p _
      have h1 : (Finset.univ.filter fun i : Fin n =>
            ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))).card =
          (Finset.univ.filter fun a : Fin 10 => p (dRat 10 a)).card := by
        refine Finset.card_bij (fun i hi => ⟨((finCongr hnm).symm i).val,
            (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hp := h.2
          rw [dEnUniv, dite_eq_left h.1] at hp
          exact hp
        · intro i _ j _ hij
          exact (finCongr hnm).symm.injective (Fin.ext (Fin.mk.inj hij))
        · intro a ha
          have ha' : p (dRat 10 a) := (Finset.mem_filter.mp ha).2
          refine ⟨finCongr hnm ⟨a.val, by omega⟩, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(finCongr hnm).symm_apply_apply]
          refine ⟨a.isLt, ?_⟩
          rw [dEnUniv, dite_eq_left a.isLt]
          exact ha'
      have h2 : (Finset.univ.filter fun i : Fin n =>
            ¬ ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))).card =
          (Finset.univ.filter fun b : Fin m => p (d_AmQ m b)).card := by
        refine Finset.card_bij (fun i hi => ⟨((finCongr hnm).symm i).val - 10, by
            have := (Finset.mem_filter.mp hi).2.1; have := ((finCongr hnm).symm i).isLt; omega⟩) ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hp := h.2
          rw [dEnUniv, dite_eq_right h.1] at hp
          exact hp
        · intro i hi j hj hij
          have hi' := (Finset.mem_filter.mp hi).2.1
          have hj' := (Finset.mem_filter.mp hj).2.1
          exact (finCongr hnm).symm.injective (Fin.ext (by have := Fin.mk.inj hij; omega))
        · intro b hb
          have hb' : p (d_AmQ m b) := (Finset.mem_filter.mp hb).2
          refine ⟨finCongr hnm ⟨10 + b.val, by omega⟩, ?_, by ext; dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(finCongr hnm).symm_apply_apply]
          have hnot : ¬ (10 + b.val < 10) := by omega
          refine ⟨hnot, ?_⟩
          rw [dEnUniv, dite_eq_right hnot]
          have hidx : (⟨(⟨10 + b.val, by omega⟩ : Fin (10 + m)).val - 10, by omega⟩ : Fin m) = b :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hb'
      have hun : (Finset.univ.filter fun i : Fin n =>
            ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))) ∪
          (Finset.univ.filter fun i : Fin n =>
            ¬ ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))) =
          Finset.univ.filter fun i : Fin n => p (dEnUniv m ((finCongr hnm).symm i)) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.elim And.right And.right,
          fun hp => if h : ((finCongr hnm).symm i).val < 10 then Or.inl ⟨h, hp⟩ else Or.inr ⟨h, hp⟩⟩
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin n =>
            ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i)))
          (Finset.univ.filter fun i : Fin n =>
            ¬ ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2; exact absurd hi1.2.1 hi2.2.1
      rw [← hun, Finset.card_union_of_disjoint hdisj, h1, h2]
    rw [hsplit_card (0 < ·), h10_pos]
    have hm_pos : (Finset.univ.filter fun b : Fin m => 0 < d_AmQ m b).card = m := by
      rw [Finset.filter_true_of_mem (fun b _ => hU_pos b), Finset.card_univ, Fintype.card_fin]
    rw [hm_pos]; omega
  · have hsplit_neg : ∀ (p : ℚ → Prop) [DecidablePred p],
        (Finset.univ.filter fun i : Fin n => p (dEnUniv m ((finCongr hnm).symm i))).card =
          (Finset.univ.filter fun a : Fin 10 => p (dRat 10 a)).card +
          (Finset.univ.filter fun b : Fin m => p (d_AmQ m b)).card := by
      intro p _
      have hun : (Finset.univ.filter fun i : Fin n =>
            ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))) ∪
          (Finset.univ.filter fun i : Fin n =>
            ¬ ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))) =
          Finset.univ.filter fun i : Fin n => p (dEnUniv m ((finCongr hnm).symm i)) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.elim And.right And.right,
          fun hp => if h : ((finCongr hnm).symm i).val < 10 then Or.inl ⟨h, hp⟩ else Or.inr ⟨h, hp⟩⟩
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin n =>
            ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i)))
          (Finset.univ.filter fun i : Fin n =>
            ¬ ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2; exact absurd hi1.2.1 hi2.2.1
      have h1 : (Finset.univ.filter fun i : Fin n =>
            ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))).card =
          (Finset.univ.filter fun a : Fin 10 => p (dRat 10 a)).card := by
        refine Finset.card_bij (fun i hi => ⟨((finCongr hnm).symm i).val,
            (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hp := h.2
          rw [dEnUniv, dite_eq_left h.1] at hp
          exact hp
        · intro i _ j _ hij; exact (finCongr hnm).symm.injective (Fin.ext (Fin.mk.inj hij))
        · intro a ha
          have ha' : p (dRat 10 a) := (Finset.mem_filter.mp ha).2
          refine ⟨finCongr hnm ⟨a.val, by omega⟩, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(finCongr hnm).symm_apply_apply]
          refine ⟨a.isLt, ?_⟩
          rw [dEnUniv, dite_eq_left a.isLt]
          exact ha'
      have h2 : (Finset.univ.filter fun i : Fin n =>
            ¬ ((finCongr hnm).symm i).val < 10 ∧ p (dEnUniv m ((finCongr hnm).symm i))).card =
          (Finset.univ.filter fun b : Fin m => p (d_AmQ m b)).card := by
        refine Finset.card_bij (fun i hi => ⟨((finCongr hnm).symm i).val - 10, by
            have := (Finset.mem_filter.mp hi).2.1; have := ((finCongr hnm).symm i).isLt; omega⟩) ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hp := h.2
          rw [dEnUniv, dite_eq_right h.1] at hp
          exact hp
        · intro i hi j hj hij
          have hi' := (Finset.mem_filter.mp hi).2.1
          have hj' := (Finset.mem_filter.mp hj).2.1
          exact (finCongr hnm).symm.injective (Fin.ext (by have := Fin.mk.inj hij; omega))
        · intro b hb
          have hb' : p (d_AmQ m b) := (Finset.mem_filter.mp hb).2
          refine ⟨finCongr hnm ⟨10 + b.val, by omega⟩, ?_, by ext; dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [(finCongr hnm).symm_apply_apply]
          have hnot : ¬ (10 + b.val < 10) := by omega
          refine ⟨hnot, ?_⟩
          rw [dEnUniv, dite_eq_right hnot]
          have hidx : (⟨(⟨10 + b.val, by omega⟩ : Fin (10 + m)).val - 10, by omega⟩ : Fin m) = b :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          exact hb'
      rw [← hun, Finset.card_union_of_disjoint hdisj, h1, h2]
    have hm_neg : (Finset.univ.filter fun b : Fin m => d_AmQ m b < 0).card = 0 := by
      rw [Finset.filter_false_of_mem (fun b _ => not_lt_of_gt (hU_pos b)), Finset.card_empty]
    rw [hsplit_neg (· < 0), h10_neg, hm_neg]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h0
    by_cases hlt10 : ((finCongr hnm).symm i).val < 10
    · simp only [dEnUniv, hlt10, ↓reduceDIte] at h0
      have hne : dRat 10 ⟨((finCongr hnm).symm i).val, hlt10⟩ ≠ 0 := by
        have hz := Finset.card_eq_zero.mp h10_zero
        intro heq
        have hmem : (⟨((finCongr hnm).symm i).val, hlt10⟩ : Fin 10) ∈
            Finset.univ.filter fun a : Fin 10 => dRat 10 a = 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [hz] at hmem; simp at hmem
      exact hne h0
    · simp only [dEnUniv, hlt10, ↓reduceDIte] at h0
      have hpos := hU_pos ⟨((finCongr hnm).symm i).val - 10, by
        have := ((finCongr hnm).symm i).isLt; omega⟩
      exact hpos.ne' h0

private lemma universal_En_tail_and_wTime (n : ℕ) (hn : 10 ≤ n) :
    let d := n - 9
    (cartanE n).submatrix (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA n)
        (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA n) = CartanMatrix.A d ∧
    (CartanMatrix.A d).det = (d : ℤ) + 1 ∧
    (∀ a ∈ (Finset.univ : Finset (Fin 8)),
      pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
        (eVec n ⟨a.val, by omega⟩) = 0) ∧
    (∀ k : Fin d,
      pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
        (eVec n ⟨k.val + 9, by have := k.isLt; omega⟩) = 0) ∧
    nrmE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n) = -((d : ℤ) * ((d : ℤ) + 1)) := by
  intro d
  have htail_eq :
      (cartanE n).submatrix (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA n)
        (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA n) = CartanMatrix.A d := by
    ext i j
    unfold cartanE CartanMatrix.A Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have hnot8 : ¬ (i.val + 9 < 8 ∧ j.val + 9 < 8) := by omega
    simp only [hnot8, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hij' : (⟨i.val + 9, by have := i.isLt; omega⟩ : Fin n) ≠
          ⟨j.val + 9, by have := j.isLt; omega⟩ := fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega))
      simp [hij, hij']
  have hAd_det : (CartanMatrix.A d).det = (d : ℤ) + 1 :=
    RecurrenceAndLadder.cartanAm_det d
  have hW_e8 : ∀ a ∈ (Finset.univ : Finset (Fin 8)),
      pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n) (eVec n ⟨a.val, by omega⟩) = 0 := by
    intro a _
    rw [pairE_eVec_right]
    simp only [Why3Plus1SpinStatisticsAndEverettLoopholes.wTime, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    have hd9 : (cartanE n *ᵥ Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n n) ⟨a.val, by omega⟩ = 0 := by
      have ha8 : a.val < 8 := a.isLt
      simp only [Matrix.mulVec, dotProduct, Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n]
      have hsub : ∀ j : Fin n, 9 ≤ j.val →
          cartanE n ⟨a.val, by omega⟩ j *
            (if h : j.val < 9 then (![2, 3, 4, 6, 5, 4, 3, 2, 1] : Fin 9 → ℤ) ⟨j.val, h⟩ else 0) = 0 :=
          fun j hj => by
        have hnot : ¬ j.val < 9 := by omega
        simp [hnot]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < 9)]
      have hzero_tail : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < 9),
          cartanE n ⟨a.val, by omega⟩ j *
            (if h : j.val < 9 then (![2, 3, 4, 6, 5, 4, 3, 2, 1] : Fin 9 → ℤ) ⟨j.val, h⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => hsub j (by have := (Finset.mem_filter.mp hj).2; omega)
      rw [hzero_tail, add_zero]
      have hsum9 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < 9),
          cartanE n ⟨a.val, by omega⟩ j *
            (if h : j.val < 9 then (![2, 3, 4, 6, 5, 4, 3, 2, 1] : Fin 9 → ℤ) ⟨j.val, h⟩ else 0)) =
          (Nine.C9 *ᵥ Nine.delta) a.castSucc := by
        rw [← cartanE9_eq_NineC9]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x _ y _ hxy; exact Fin.ext (Fin.mk.inj hxy)
        · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
        · intro j hj
          have hj9 : j.val < 9 := (Finset.mem_filter.mp hj).2
          simp only [hj9, ↓reduceDIte]
          congr 1
          unfold cartanE
          simp only [Matrix.of_apply]
          by_cases h8 : a.val < 8 ∧ j.val < 8
          · simp [h8]
          · have hne1 : (⟨a.val, by omega⟩ : Fin n) ≠ j := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            have hne2 : a.castSucc ≠ ⟨j.val, hj9⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hne1, hne2]
      rw [hsum9, Nine.C9_delta]; rfl
    have he_tail : ∀ k : Fin (n - 9),
        (cartanE n *ᵥ eVec n ⟨k.val + 9, by have := k.isLt; omega⟩) ⟨a.val, by omega⟩ = 0 := by
      intro k
      rw [← pairE_eVec_right, pairE_symm, pairE_eVec_right]
      simp only [Matrix.mulVec, dotProduct, eVec]
      rw [Finset.sum_eq_single ⟨a.val, by omega⟩]
      · simp only [Pi.single_eq_same, mul_one]
        unfold cartanE
        have hnot : ¬ (k.val + 9 < 8 ∧ a.val < 8) := by omega
        have hne : (⟨k.val + 9, by have := k.isLt; omega⟩ : Fin n) ≠ ⟨a.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        have hnot2 : ¬ ((7 ≤ k.val + 9 ∧ k.val + 9 + 1 = a.val) ∨
            (7 ≤ a.val ∧ a.val + 1 = k.val + 9)) := by omega
        simp only [Matrix.of_apply, hnot, ↓reduceDIte, hne, ↓reduceIte, hnot2]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hd9, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun k _ => by rw [he_tail k, mul_zero]
  have hW_tail : ∀ k : Fin d,
      pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
        (eVec n ⟨k.val + 9, by have := k.isLt; omega⟩) = 0 := by
    intro k
    rw [pairE_eVec_right]
    simp only [Why3Plus1SpinStatisticsAndEverettLoopholes.wTime, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    have hd9_tail :
        (cartanE n *ᵥ Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n n) ⟨k.val + 9, by have := k.isLt; omega⟩ =
          if k.val = 0 then -1 else 0 := by
      simp only [Matrix.mulVec, dotProduct, Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < 9)]
      have hzero_t : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < 9),
          cartanE n ⟨k.val + 9, by have := k.isLt; omega⟩ j *
            (if h : j.val < 9 then (![2, 3, 4, 6, 5, 4, 3, 2, 1] : Fin 9 → ℤ) ⟨j.val, h⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot : ¬ j.val < 9 := (Finset.mem_filter.mp hj).2
        simp [hnot]
      rw [hzero_t, add_zero]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨8, by omega⟩]
        · have h89 : (8 : ℕ) < 9 := by omega
          simp only [h89, ↓reduceDIte]
          have hC : cartanE n ⟨0 + 9, by have := k.isLt; omega⟩ ⟨8, by omega⟩ = -1 := by
            unfold cartanE; simp only [Matrix.of_apply]
            have hne : (⟨0 + 9, by have := k.isLt; omega⟩ : Fin n) ≠ ⟨8, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [hne]
          rw [hC]; simp
        · intro j hj hne
          have hj9 : j.val < 9 := (Finset.mem_filter.mp hj).2
          have hj8 : j.val < 8 := by
            by_contra hge
            exact hne (Fin.ext (show j.val = 8 by omega))
          have hC : cartanE n ⟨0 + 9, by have := k.isLt; omega⟩ j = 0 := by
            unfold cartanE
            have hnot : ¬ (0 + 9 < 8 ∧ j.val < 8) := by omega
            have hne' : (⟨0 + 9, by have := k.isLt; omega⟩ : Fin n) ≠ j := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            have hzero : ¬ ((7 ≤ 0 + 9 ∧ 0 + 9 + 1 = j.val) ∨
                (7 ≤ j.val ∧ j.val + 1 = 0 + 9)) := by omega
            simp only [Matrix.of_apply, hnot, ↓reduceDIte, hne', ↓reduceIte, hzero]
          simp [hC]
        · intro h
          exact absurd (Finset.mem_filter.mpr
            ⟨Finset.mem_univ (⟨8, by omega⟩ : Fin n),
              show (⟨8, by omega⟩ : Fin n).val < 9 by dsimp; omega⟩) h
      · simp only [hk0, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj9 : j.val < 9 := (Finset.mem_filter.mp hj).2
        have hC : cartanE n ⟨k.val + 9, by have := k.isLt; omega⟩ j = 0 := by
          unfold cartanE
          have hnot : ¬ (k.val + 9 < 8 ∧ j.val < 8) := by omega
          have hne' : (⟨k.val + 9, by have := k.isLt; omega⟩ : Fin n) ≠ j := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hzero : ¬ ((7 ≤ k.val + 9 ∧ k.val + 9 + 1 = j.val) ∨
              (7 ≤ j.val ∧ j.val + 1 = k.val + 9)) := by omega
          simp only [Matrix.of_apply, hnot, ↓reduceDIte, hne', ↓reduceIte, hzero]
        simp [hC]
    have hC_evec : ∀ j : Fin d,
        (cartanE n *ᵥ eVec n ⟨j.val + 9, by have := j.isLt; omega⟩)
          ⟨k.val + 9, by have := k.isLt; omega⟩ =
          CartanMatrix.A d k j := by
      intro j
      simp only [Matrix.mulVec, dotProduct, eVec]
      rw [Finset.sum_eq_single ⟨j.val + 9, by have := j.isLt; omega⟩]
      · simp only [Pi.single_eq_same, mul_one]
        have h := congrFun (congrFun htail_eq k) j
        simpa [Matrix.submatrix_apply, Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA] using h
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hd9_tail]
    have hsumA : (∑ j : Fin d, ((d - j.val : ℕ) : ℤ) *
        (cartanE n *ᵥ eVec n ⟨j.val + 9, by have := j.isLt; omega⟩)
          ⟨k.val + 9, by have := k.isLt; omega⟩) =
        if k.val = 0 then (n : ℤ) - 8 else 0 := by
      have hcongr : ∀ j : Fin d,
          ((d - j.val : ℕ) : ℤ) *
            (cartanE n *ᵥ eVec n ⟨j.val + 9, by have := j.isLt; omega⟩)
              ⟨k.val + 9, by have := k.isLt; omega⟩ =
            ((d - j.val : ℕ) : ℤ) * CartanMatrix.A d k j := fun j => by
        rw [hC_evec j]
      simp_rw [hcongr]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        by_cases hd1 : d = 1
        · have hj0 : ∀ j : Fin d, j = ⟨0, by omega⟩ := fun j => by
            ext; have := j.isLt; omega
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [cartanA_entry, hd1]; dsimp only [d]; omega
          · intro j _ hj; exact absurd (hj0 j) hj
          · intro h; exact absurd (Finset.mem_univ _) h
        · let j0 : Fin d := ⟨0, by omega⟩
          let j1 : Fin d := ⟨1, by omega⟩
          have hj01 : j1 ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01, Finset.mem_univ j1⟩)]
          have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin d)).erase j0).erase j1,
              ((d - j.val : ℕ) : ℤ) * CartanMatrix.A d k j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
            have hnj0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hj2 : 2 ≤ j.val := by
              by_contra hlt
              rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
              · exact hnj0 (Fin.ext h0)
              · exact hnj1 (Fin.ext h1)
            have hne : k ≠ j := fun h => by subst h; omega
            have hne1 : ¬ k.val + 1 = j.val := by omega
            have hne2 : ¬ j.val + 1 = k.val := by omega
            have hA0 : CartanMatrix.A d k j = 0 := by
              simp only [cartanA_entry, hne, hne1, hne2, or_self, ↓reduceIte]
            rw [hA0, mul_zero]
          have hA00 : CartanMatrix.A d k j0 = 2 := by
            have heq : k = j0 := Fin.ext (by dsimp [j0]; exact hk0)
            simp [cartanA_entry, heq]
          have hA01 : CartanMatrix.A d k j1 = -1 := by
            have hne : k ≠ j1 := fun h => by
              have := congrArg Fin.val h; dsimp [j1] at this; omega
            have h1 : k.val + 1 = j1.val := by dsimp [j1]; omega
            simp only [cartanA_entry, hne, h1, true_or, ↓reduceIte]
          rw [hrest, add_zero, hA00, hA01]
          dsimp [j0, j1, d]
          omega
      · simp only [hk0, ↓reduceIte]
        let km1 : Fin d := ⟨k.val - 1, by have := k.isLt; omega⟩
        have hkm1_ne : km1 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km1] at this; omega
        by_cases hklast : k.val + 1 = d
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkm1_ne, Finset.mem_univ km1⟩)]
          have hrest : ∑ j ∈ ((Finset.univ : Finset (Fin d)).erase k).erase km1,
              ((d - j.val : ℕ) : ℤ) * CartanMatrix.A d k j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnj1 : j ≠ km1 := (Finset.mem_erase.mp hj).1
            have hnj0 : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hne : k ≠ j := hnj0.symm
            have hne1 : ¬ k.val + 1 = j.val := fun h => by have := j.isLt; omega
            have hne2 : ¬ j.val + 1 = k.val := fun h => hnj1 (Fin.ext (by dsimp [km1]; omega))
            have hA0 : CartanMatrix.A d k j = 0 := by
              simp only [cartanA_entry, hne, hne1, hne2, or_self, ↓reduceIte]
            rw [hA0, mul_zero]
          have hAkk : CartanMatrix.A d k k = 2 := by simp [cartanA_entry]
          have hAkm1 : CartanMatrix.A d k km1 = -1 := by
            have h1 : km1.val + 1 = k.val := by dsimp [km1]; omega
            simp only [cartanA_entry, hkm1_ne.symm, h1, or_true, ↓reduceIte]
          rw [hrest, add_zero, hAkk, hAkm1]
          dsimp [km1, d]; omega
        · let kp1 : Fin d := ⟨k.val + 1, by have := k.isLt; omega⟩
          have hkp1_ne0 : kp1 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [kp1] at this; omega
          have hkp1_ne1 : kp1 ≠ km1 := fun h => by have := congrArg Fin.val h; dsimp [kp1, km1] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkm1_ne, Finset.mem_univ km1⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkp1_ne1,
              Finset.mem_erase.mpr ⟨hkp1_ne0, Finset.mem_univ kp1⟩⟩)]
          have hrest : ∑ j ∈ (((Finset.univ : Finset (Fin d)).erase k).erase km1).erase kp1,
              ((d - j.val : ℕ) : ℤ) * CartanMatrix.A d k j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hnj2 : j ≠ kp1 := (Finset.mem_erase.mp hj).1
            have hnj1 : j ≠ km1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hnj0 : j ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
            have hne : k ≠ j := hnj0.symm
            have hne1 : ¬ k.val + 1 = j.val := fun h => hnj2 (Fin.ext (by dsimp [kp1]; omega))
            have hne2 : ¬ j.val + 1 = k.val := fun h => hnj1 (Fin.ext (by dsimp [km1]; omega))
            have hA0 : CartanMatrix.A d k j = 0 := by
              simp only [cartanA_entry, hne, hne1, hne2, or_self, ↓reduceIte]
            rw [hA0, mul_zero]
          have hAkk : CartanMatrix.A d k k = 2 := by simp [cartanA_entry]
          have hAkm1 : CartanMatrix.A d k km1 = -1 := by
            have h1 : km1.val + 1 = k.val := by dsimp [km1]; omega
            simp only [cartanA_entry, hkm1_ne.symm, h1, or_true, ↓reduceIte]
          have hAkp1 : CartanMatrix.A d k kp1 = -1 := by
            have h1 : k.val + 1 = kp1.val := rfl
            simp only [cartanA_entry, hkp1_ne0.symm, h1, true_or, ↓reduceIte]
          rw [hrest, add_zero, hAkk, hAkm1, hAkp1]
          dsimp [km1, kp1, d]; omega
    change ((n : ℤ) - 8) * (if k.val = 0 then -1 else 0) +
        (∑ j : Fin d, ((d - j.val : ℕ) : ℤ) *
          (cartanE n *ᵥ eVec n ⟨j.val + 9, by have := j.isLt; omega⟩)
            ⟨k.val + 9, by have := k.isLt; omega⟩) = 0
    rw [hsumA]
    split_ifs <;> ring
  have hW_nrm : nrmE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n) = -((d : ℤ) * ((d : ℤ) + 1)) := by
    have hd9_8 : (cartanE n *ᵥ Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n n) ⟨8, by omega⟩ = 0 := by
      simp only [Matrix.mulVec, dotProduct, Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < 9)]
      have hzt : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < 9),
          cartanE n ⟨8, by omega⟩ j *
            (if h : j.val < 9 then (![2, 3, 4, 6, 5, 4, 3, 2, 1] : Fin 9 → ℤ) ⟨j.val, h⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot : ¬ j.val < 9 := (Finset.mem_filter.mp hj).2
        simp [hnot]
      rw [hzt, add_zero]
      have hsum9 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < 9),
          cartanE n ⟨8, by omega⟩ j *
            (if h : j.val < 9 then (![2, 3, 4, 6, 5, 4, 3, 2, 1] : Fin 9 → ℤ) ⟨j.val, h⟩ else 0)) =
          (Nine.C9 *ᵥ Nine.delta) 8 := by
        rw [← cartanE9_eq_NineC9]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x _ y _ hxy; exact Fin.ext (Fin.mk.inj hxy)
        · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩
        · intro j hj
          have hj9 : j.val < 9 := (Finset.mem_filter.mp hj).2
          simp only [hj9, ↓reduceDIte]
          congr 1
          unfold cartanE; dsimp only [Matrix.of_apply]
          have h8 : ¬ (8 < 8 ∧ j.val < 8) := fun h => Nat.lt_irrefl 8 h.1
          simp only [h8, ↓reduceDIte]
          by_cases hj8 : j.val = 8
          · have h1 : (⟨8, by omega⟩ : Fin n) = j := Fin.ext hj8.symm
            have h2 : (8 : Fin 9) = ⟨j.val, hj9⟩ := Fin.ext hj8.symm
            have hlt : ¬ (j.val < 8) := by omega
            simp [h1, h2, hlt]
          · have h1 : (⟨8, by omega⟩ : Fin n) ≠ j := fun h => hj8 (Fin.mk.inj h).symm
            have h2 : (8 : Fin 9) ≠ ⟨j.val, hj9⟩ := fun h => hj8 (Fin.mk.inj h).symm
            simp [h1, h2]
      rw [hsum9, Nine.C9_delta]; rfl
    have he_8 : ∀ k : Fin d,
        pairE n (eVec n ⟨k.val + 9, by have := k.isLt; omega⟩) (eVec n ⟨8, by omega⟩) =
          if k.val = 0 then -1 else 0 := by
      intro k
      rw [pairE_eVec_right]
      simp only [Matrix.mulVec, dotProduct, eVec]
      rw [Finset.sum_eq_single ⟨k.val + 9, by have := k.isLt; omega⟩]
      · simp only [Pi.single_eq_same, mul_one]
        unfold cartanE; simp only [Matrix.of_apply]
        have hnot : ¬ (8 < 8 ∧ k.val + 9 < 8) := by omega
        have hne : (⟨8, by omega⟩ : Fin n) ≠ ⟨k.val + 9, by have := k.isLt; omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp only [hnot, ↓reduceDIte, hne, ↓reduceIte]
        by_cases hk0 : k.val = 0 <;> simp [hk0]
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hW_8 : pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n) (eVec n ⟨8, by omega⟩) = -(d : ℤ) := by
      rw [pairE_eVec_right]
      simp only [Why3Plus1SpinStatisticsAndEverettLoopholes.wTime, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, hd9_8, mul_zero, zero_add]
      have hcongr : ∀ k : Fin d,
          ((d - k.val : ℕ) : ℤ) *
            (cartanE n *ᵥ eVec n ⟨k.val + 9, by have := k.isLt; omega⟩) ⟨8, by omega⟩ =
            ((d - k.val : ℕ) : ℤ) * (if k.val = 0 then -1 else 0) := fun k => by
        have h := he_8 k
        rw [pairE_eVec_right] at h
        rw [h]
      change (∑ k : Fin d, ((d - k.val : ℕ) : ℤ) *
        (cartanE n *ᵥ eVec n ⟨k.val + 9, by have := k.isLt; omega⟩) ⟨8, by omega⟩) = -(d : ℤ)
      simp_rw [hcongr]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · dsimp only [d]; simp
      · intro k _ hk; have hne : k.val ≠ 0 := fun h => hk (Fin.ext h); simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hW_split :
        Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n =
          ((n : ℤ) - 8) • Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n n +
            ∑ k : Fin (n - 9), ((n - 9 - k.val : ℕ) : ℤ) •
              eVec n ⟨k.val + 9, by have := k.isLt; omega⟩ := rfl
    have hW_pair_d9 :
        pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
          (Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n n) = -(d : ℤ) := by
      have hd9_eq : Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n n =
          (∑ a : Fin 8, (Nine.delta a.castSucc) • eVec n ⟨a.val, by omega⟩) + eVec n ⟨8, by omega⟩ := by
        ext j
        simp only [Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n, Finset.sum_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, eVec]
        by_cases hj8 : j.val < 8
        · have hj9 : j.val < 9 := by omega
          have hne8 : j ≠ ⟨8, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
          simp only [hj9, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨j.val, hj8⟩]
          · have hcast : (⟨j.val, hj8⟩ : Fin 8).castSucc = ⟨j.val, hj9⟩ := Fin.ext rfl
            simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hne8, add_zero]
            rw [hcast]; rfl
          · intro a _ ha
            have hne : j ≠ ⟨a.val, by omega⟩ := fun h => ha (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; exact hv.symm))
            simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ (⟨j.val, hj8⟩ : Fin 8)) h
        · by_cases hj8' : j.val = 8
          · have hjeq : j = ⟨8, by omega⟩ := Fin.ext hj8'
            rw [hjeq]
            have hsum0 : ∑ a : Fin 8, Nine.delta a.castSucc * (Pi.single ⟨a.val, by omega⟩ (1 : ℤ) : Fin n → ℤ) ⟨8, by omega⟩ = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              have hne : (⟨8, by omega⟩ : Fin n) ≠ ⟨a.val, by omega⟩ := fun h => by
                have hv := congrArg Fin.val h; simp at hv; omega
              simp [Pi.single_eq_of_ne hne]
            rw [hsum0, zero_add]
            simp
          · have hnot9 : ¬ j.val < 9 := by omega
            have hne8 : j ≠ ⟨8, by omega⟩ := fun h => by have hv := congrArg Fin.val h; simp at hv; omega
            have hsum0 : ∑ a : Fin 8, Nine.delta a.castSucc * (Pi.single ⟨a.val, by omega⟩ (1 : ℤ) : Fin n → ℤ) j = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              have hne : j ≠ ⟨a.val, by omega⟩ := fun h => by
                have hv := congrArg Fin.val h; simp at hv; omega
              simp [Pi.single_eq_of_ne hne]
            simp only [hnot9, ↓reduceDIte]
            rw [hsum0, zero_add, Pi.single_eq_of_ne hne8]
      rw [hd9_eq]
      unfold pairE
      rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_sum, dotProduct_sum]
      have hsum_0 : (∑ a : Fin 8, Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n ⬝ᵥ
          (cartanE n *ᵥ (Nine.delta a.castSucc • eVec n ⟨a.val, by omega⟩))) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have ha0 := hW_e8 a (Finset.mem_univ a)
        unfold pairE at ha0
        rw [ha0, mul_zero]
      rw [hsum_0, zero_add]
      exact hW_8
    unfold nrmE
    nth_rw 2 [hW_split]
    unfold pairE
    rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      Matrix.mulVec_sum, dotProduct_sum]
    have htail_sum0 : (∑ k : Fin (n - 9), Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n ⬝ᵥ
        (cartanE n *ᵥ (((n - 9 - k.val : ℕ) : ℤ) • eVec n ⟨k.val + 9, by have := k.isLt; omega⟩))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hk0 := hW_tail k
      unfold pairE at hk0
      rw [hk0, mul_zero]
    rw [htail_sum0, add_zero]
    change ((n : ℤ) - 8) * pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
        (Why3Plus1SpinStatisticsAndEverettLoopholes.delta9_n n) = -((d : ℤ) * ((d : ℤ) + 1))
    rw [hW_pair_d9]
    have hd_eq : (d : ℤ) + 1 = (n : ℤ) - 8 := by dsimp only [d]; omega
    rw [hd_eq]; ring
  exact ⟨htail_eq, hAd_det, hW_e8, hW_tail, hW_nrm⟩

private lemma universal_En_and_E8Perp (n : ℕ) (hn : 10 ≤ n) :
    let m := n - 10
    let d := n - 9
    (cartanE n).det = 9 - (n : ℤ) ∧
    (cartanE n).det < 0 ∧
    (∃ (hnm : 10 + m = n),
      let bCast : Matrix (Fin n) (Fin n) ℚ :=
        Matrix.reindex (finCongr hnm) (finCongr hnm) (bEnUniv m)
      let dCast : Fin n → ℚ := fun i => dEnUniv m ((finCongr hnm).symm i)
      bCast.det ≠ 0 ∧
      bCastᵀ * (cartanE n).map (Int.cast : ℤ → ℚ) * bCast = Matrix.diagonal dCast ∧
      (Finset.univ.filter fun i : Fin n => 0 < dCast i).card = n - 1 ∧
      (Finset.univ.filter fun i : Fin n => dCast i < 0).card = 1 ∧
      (Finset.univ.filter fun i : Fin n => dCast i = 0).card = 0) ∧
    ((cartanE n).submatrix (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA n)
        (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA n) = CartanMatrix.A d ∧
      (CartanMatrix.A d).det = (d : ℤ) + 1 ∧
      (∀ a ∈ (Finset.univ : Finset (Fin 8)),
        pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
          (eVec n ⟨a.val, by omega⟩) = 0) ∧
      (∀ k : Fin d,
        pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
          (eVec n ⟨k.val + 9, by have := k.isLt; omega⟩) = 0) ∧
      nrmE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n) = -((d : ℤ) * ((d : ℤ) + 1))) :=
  have hs := universal_En_det_and_signature n hn
  have ht := universal_En_tail_and_wTime n hn
  ⟨hs.1, hs.2.1, hs.2.2, ht⟩

/-! ### §3c Quaternionic `E_1` (`su(2) = im(H)` & `sl(2, C)`) -> `E_{12}` Algebraic Uniqueness & Honest Limit -/

/-- Real spatial rotation Lie algebra `so(d) = {A in M_d(R) | A^T = -A}`. -/
def soMat (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' {A B} ha hb := by
    change (A + B)ᵀ = -(A + B)
    have ha' : Aᵀ = -A := ha
    have hb' : Bᵀ = -B := hb
    rw [Matrix.transpose_add, ha', hb', neg_add]
  smul_mem' c {A} ha := by
    change (c • A)ᵀ = -(c • A)
    have ha' : Aᵀ = -A := ha
    rw [Matrix.transpose_smul, ha', smul_neg]

/-- Real Lorentz Lie algebra `so(1, d) = {X in M_{d+1}(R) | X^T eta + eta X = 0}`. -/
def soLorentzMat (d : ℕ) : Submodule ℝ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) where
  carrier := {X | Xᵀ * etaD (d + 1) + etaD (d + 1) * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} ha hb := by
    change (X + Y)ᵀ * etaD (d + 1) + etaD (d + 1) * (X + Y) = 0
    have h1 : Xᵀ * etaD (d + 1) + etaD (d + 1) * X = 0 := ha
    have h2 : Yᵀ * etaD (d + 1) + etaD (d + 1) * Y = 0 := hb
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc Xᵀ * etaD (d + 1) + Yᵀ * etaD (d + 1) + (etaD (d + 1) * X + etaD (d + 1) * Y)
        = (Xᵀ * etaD (d + 1) + etaD (d + 1) * X) +
            (Yᵀ * etaD (d + 1) + etaD (d + 1) * Y) := by abel
      _ = 0 + 0 := by rw [h1, h2]
      _ = 0 := add_zero 0
  smul_mem' c {X} ha := by
    change (c • X)ᵀ * etaD (d + 1) + etaD (d + 1) * (c • X) = 0
    have h1 : Xᵀ * etaD (d + 1) + etaD (d + 1) * X = 0 := ha
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h1, smul_zero]

/-- Purely imaginary quaternion subspace `im(H) = {q in H | q_0 = 0} ~= R^3`. -/
def imQuatR : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {q | q 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by change a 0 + b 0 = 0; rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by change c * a 0 = 0; rw [ha, mul_zero]

/-- Real Lie algebra `su(2) = {A in M_2(C) | Aᴴ = -A ∧ Tr(A) = 0}`. -/
def su2Mat : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {A | Aᴴ = -A ∧ Matrix.trace A = 0}
  zero_mem' := by simp
  add_mem' {A B} ha hb := by
    refine ⟨?_, ?_⟩
    · change (A + B)ᴴ = -(A + B)
      rw [Matrix.conjTranspose_add, ha.1, hb.1, neg_add]
    · change Matrix.trace (A + B) = 0
      rw [Matrix.trace_add, ha.2, hb.2, add_zero]
  smul_mem' c {A} ha := by
    refine ⟨?_, ?_⟩
    · change (c • A)ᴴ = -(c • A)
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply,
        Complex.real_smul]
      have hij := congrFun (congrFun ha.1 i) j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hij
      rw [star_mul, hij, Complex.star_def, Complex.conj_ofReal]
      ring
    · change Matrix.trace (c • A) = 0
      rw [Matrix.trace_smul, ha.2, smul_zero]

/-- Real Lie algebra `sl(2, C) = {X in M_2(C) | Tr(X) = 0}` regarded over `ℝ`. -/
def sl2CMat : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X | Matrix.trace X = 0}
  zero_mem' := by simp
  add_mem' {A B} ha hb := by
    change Matrix.trace (A + B) = 0
    rw [Matrix.trace_add, ha, hb, add_zero]
  smul_mem' c {A} ha := by
    change Matrix.trace (c • A) = 0
    rw [Matrix.trace_smul, ha, smul_zero]

private lemma finrank_soMat (d : ℕ) :
    Module.finrank ℝ (soMat d) = d * (d - 1) / 2 := by
  let e : soMat d ≃ₗ[ℝ] ({p : Fin d × Fin d // p.1 < p.2} → ℝ) :=
    { toFun := fun A p => A.1 p.1.1 p.1.2
      invFun := fun c =>
        ⟨Matrix.of fun i j =>
            if h : i < j then c ⟨(i, j), h⟩
            else if h' : j < i then -c ⟨(j, i), h'⟩
            else 0,
         by
           ext i j
           simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
           by_cases hij : i < j
           · have hji : ¬ j < i := not_lt_of_gt hij
             simp [hij, hji]
           · by_cases hji : j < i
             · simp [hij, hji]
             · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
               subst heq; simp⟩
      left_inv := fun A => by
        ext i j
        simp only [Matrix.of_apply]
        by_cases hij : i < j
        · simp [hij]
        · by_cases hji : j < i
          · have hA := congrFun (congrFun A.2 i) j
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at hA
            simp [hij, hji]
            linarith
          · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
            subst heq
            have hA := congrFun (congrFun A.2 i) i
            simp only [Matrix.transpose_apply, Matrix.neg_apply] at hA
            simp
            linarith
      right_inv := fun c => by
        ext p
        simp only [Matrix.of_apply, p.2, ↓reduceDIte]
      map_add' := fun _ _ => by ext p; rfl
      map_smul' := fun _ _ => by ext p; rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact (card_pairLe_and_lt d).2

private lemma finrank_soLorentzMat (d : ℕ) :
    Module.finrank ℝ (soLorentzMat d) = d * (d + 1) / 2 := by
  let η := etaD (d + 1)
  have hηT : ηᵀ = η := by
    ext i j
    simp only [η, etaD, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hη2 : η * η = 1 := by
    dsimp only [η, etaD]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.one_apply_eq]
      split_ifs <;> norm_num
    · simp [hij]
  let e : soLorentzMat d ≃ₗ[ℝ] soMat (d + 1) :=
    { toFun := fun X =>
        ⟨η * X.1, by
          have hX : X.1ᵀ * η + η * X.1 = 0 := X.2
          change (η * X.1)ᵀ = -(η * X.1)
          rw [Matrix.transpose_mul, hηT]
          exact eq_neg_of_add_eq_zero_left hX⟩
      invFun := fun A =>
        ⟨η * A.1, by
          have hA : A.1ᵀ = -A.1 := A.2
          change (η * A.1)ᵀ * η + η * (η * A.1) = 0
          rw [Matrix.transpose_mul, hηT, Matrix.mul_assoc, ← Matrix.mul_assoc η η A.1,
            hη2, Matrix.mul_one, Matrix.one_mul, hA, neg_add_cancel]⟩
      left_inv := fun X => by
        apply Subtype.ext
        change η * (η * X.1) = X.1
        rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
      right_inv := fun A => by
        apply Subtype.ext
        change η * (η * A.1) = A.1
        rw [← Matrix.mul_assoc, hη2, Matrix.one_mul]
      map_add' := fun X Y => by
        apply Subtype.ext
        change η * (X.1 + Y.1) = η * X.1 + η * Y.1
        rw [Matrix.mul_add]
      map_smul' := fun c X => by
        apply Subtype.ext
        change η * (c • X.1) = c • (η * X.1)
        rw [Matrix.mul_smul] }
  rw [e.finrank_eq, finrank_soMat (d + 1), Nat.add_sub_cancel, Nat.mul_comm (d + 1) d]

private lemma finrank_imQuatR_su2_sl2C :
    Module.finrank ℝ imQuatR = 3 ∧
    Module.finrank ℝ su2Mat = 3 ∧
    Module.finrank ℝ sl2CMat = 6 ∧
    (Why3Plus1SpinStatisticsAndEverettLoopholes.qI ∈ imQuatR ∧
     Why3Plus1SpinStatisticsAndEverettLoopholes.qJ ∈ imQuatR ∧
     Why3Plus1SpinStatisticsAndEverettLoopholes.qK ∈ imQuatR ∧
     (∀ p q : Fin 4 → ℝ, p ∈ imQuatR → q ∈ imQuatR →
       QuaternionicE1GravityAndHorizonWalk.qmulR p q -
         QuaternionicE1GravityAndHorizonWalk.qmulR q p ∈ imQuatR) ∧
     QuaternionicE1GravityAndHorizonWalk.qmulR Why3Plus1SpinStatisticsAndEverettLoopholes.qI
         Why3Plus1SpinStatisticsAndEverettLoopholes.qJ -
       QuaternionicE1GravityAndHorizonWalk.qmulR Why3Plus1SpinStatisticsAndEverettLoopholes.qJ
         Why3Plus1SpinStatisticsAndEverettLoopholes.qI =
       (2 : ℝ) • Why3Plus1SpinStatisticsAndEverettLoopholes.qK) := by
  let eIm : imQuatR ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q => ![q.1 1, q.1 2, q.1 3]
      invFun := fun v => ⟨![0, v 0, v 1, v 2], rfl⟩
      left_inv := fun q => by
        apply Subtype.ext
        have h0 : q.1 0 = 0 := q.2
        ext i; fin_cases i <;> simp [h0]
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }
  let eSu2 : su2Mat ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun A => ![(A.1 0 1).re, (A.1 0 1).im, (A.1 0 0).im]
      invFun := fun v =>
        ⟨!![Complex.I * (v 2 : ℂ), (v 0 : ℂ) + Complex.I * (v 1 : ℂ);
            -(v 0 : ℂ) + Complex.I * (v 1 : ℂ), -(Complex.I * (v 2 : ℂ))],
         by
           refine ⟨?_, ?_⟩
           · ext i j
             fin_cases i <;> fin_cases j <;>
               (apply Complex.ext <;>
                 simp [Matrix.conjTranspose_apply, Complex.conj_ofReal])
           · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
      left_inv := fun A => by
        apply Subtype.ext
        rcases A with ⟨A, hAH, hAtr⟩
        have h00 : (A 0 0).re = 0 := by
          have h := congrArg Complex.re (congrFun (congrFun hAH 0) 0)
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
            Complex.conj_re, Complex.neg_re] at h
          linarith
        have h11 : A 1 1 = -A 0 0 := by
          have htr' : A 0 0 + A 1 1 = 0 := by
            simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hAtr
          exact eq_neg_of_add_eq_zero_right htr'
        have h10 : A 1 0 = -star (A 0 1) := by
          have h := congrFun (congrFun hAH 1) 0
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
          exact neg_eq_iff_eq_neg.mp h.symm
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [h00, h11, h10]
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun A B => by ext i; fin_cases i <;> simp
      map_smul' := fun c A => by
        ext i; fin_cases i <;> simp [Matrix.smul_apply, Complex.real_smul] }
  let eSl2 : sl2CMat ≃ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun X =>
        ![(X.1 0 0).re, (X.1 0 0).im,
          (X.1 0 1).re, (X.1 0 1).im,
          (X.1 1 0).re, (X.1 1 0).im]
      invFun := fun v =>
        ⟨!![(v 0 : ℂ) + Complex.I * (v 1 : ℂ), (v 2 : ℂ) + Complex.I * (v 3 : ℂ);
            (v 4 : ℂ) + Complex.I * (v 5 : ℂ), -((v 0 : ℂ) + Complex.I * (v 1 : ℂ))],
         by
           change Matrix.trace _ = 0
           simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
      left_inv := fun X => by
        apply Subtype.ext
        rcases X with ⟨X, hXtr⟩
        change Matrix.trace X = 0 at hXtr
        have h11 : X 1 1 = -X 0 0 := by
          have htr' : X 0 0 + X 1 1 = 0 := by
            simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hXtr
          exact eq_neg_of_add_eq_zero_right htr'
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h11]
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun A B => by ext i; fin_cases i <;> simp
      map_smul' := fun c A => by
        ext i; fin_cases i <;> simp [Matrix.smul_apply, Complex.real_smul] }
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [eIm.finrank_eq, Module.finrank_fin_fun]
  · rw [eSu2.finrank_eq, Module.finrank_fin_fun]
  · rw [eSl2.finrank_eq, Module.finrank_fin_fun]
  · intro p q hp hq
    change (QuaternionicE1GravityAndHorizonWalk.qmulR p q 0 -
      QuaternionicE1GravityAndHorizonWalk.qmulR q p 0) = 0
    have hp0 : p 0 = 0 := hp
    have hq0 : q 0 = 0 := hq
    simp [QuaternionicE1GravityAndHorizonWalk.qmulR, hp0, hq0]
    ring
  · ext i; fin_cases i <;>
      (simp [Why3Plus1SpinStatisticsAndEverettLoopholes.qI,
        Why3Plus1SpinStatisticsAndEverettLoopholes.qJ,
        Why3Plus1SpinStatisticsAndEverettLoopholes.qK,
        QuaternionicE1GravityAndHorizonWalk.qmulR]; try norm_num)

private lemma e1_spin_dimension_uniqueness :
    (∀ d : ℕ, Module.finrank ℝ (soMat d) = Module.finrank ℝ su2Mat ↔ d = 3) ∧
    (∀ d : ℕ, Module.finrank ℝ (soLorentzMat d) = Module.finrank ℝ sl2CMat ↔ d = 3) ∧
    (∀ n : ℕ, 10 ≤ n → (Module.finrank ℝ (soMat (n - 9)) = 3 ↔ n = 12)) ∧
    (∀ n : ℕ, 10 ≤ n → (Module.finrank ℝ (soLorentzMat (n - 9)) = 6 ↔ n = 12)) := by
  obtain ⟨_, hsu2, hsl2, _⟩ := finrank_imQuatR_su2_sl2C
  have hso_iff : ∀ d : ℕ, d * (d - 1) / 2 = 3 ↔ d = 3 := by
    intro d
    constructor
    · intro h
      by_cases hd : d ≤ 3
      · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
        · simp at h
        · simp at h
        · simp at h
        · rfl
      · have h4 : 4 ≤ d := by omega
        have h3 : 3 ≤ d - 1 := by omega
        have hmul : 12 ≤ d * (d - 1) := by simpa using Nat.mul_le_mul h4 h3
        omega
    · rintro rfl; norm_num
  have hlor_iff : ∀ d : ℕ, d * (d + 1) / 2 = 6 ↔ d = 3 := by
    intro d
    constructor
    · intro h
      by_cases hd : d ≤ 3
      · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
        · simp at h
        · simp at h
        · simp at h
        · rfl
      · have h4 : 4 ≤ d := by omega
        have h5 : 5 ≤ d + 1 := by omega
        have hmul : 20 ≤ d * (d + 1) := by simpa using Nat.mul_le_mul h4 h5
        omega
    · rintro rfl; norm_num
  refine ⟨fun d => ?_, fun d => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [finrank_soMat d, hsu2]; exact hso_iff d
  · rw [finrank_soLorentzMat d, hsl2]; exact hlor_iff d
  · rw [finrank_soMat (n - 9), hso_iff (n - 9)]; omega
  · rw [finrank_soLorentzMat (n - 9), hlor_iff (n - 9)]; omega

private lemma kepler_and_huygens_without_odd_proxy :
    (∀ d : ℕ,
      (0 < gravitonDOF (d + 1) ∧
        (∀ k L : ℝ, 0 < k → 0 < L →
          (∃ r0 : ℝ, 0 < r0 ∧ HasDerivAt (vEffFromLaplace d k L) 0 r0 ∧
            (∀ r : ℝ, 0 < r → vEffFromLaplace d k L r0 ≤ vEffFromLaplace d k L r)) ∧
          Tendsto (vEffFromLaplace d k L) atTop (𝓝 0))) ↔ d = 3) := by
  have hveff :=
    Why3Plus1HuygensProtonBaryogenesisAndDarkMatter.Why3Plus1_LaplaceGauss_HuygensSharpPropagation_GravitonDOF_CRY130.2.1
  have hgdof :=
    Why3Plus1HuygensProtonBaryogenesisAndDarkMatter.Why3Plus1_LaplaceGauss_HuygensSharpPropagation_GravitonDOF_CRY130.2.2.2.1
  intro d
  constructor
  · rintro ⟨hg, hstab⟩
    have h4 : 4 ≤ d + 1 := (hgdof.2.2.2.2.2.2.1 (d + 1)).mp hg
    have hd3 : 3 ≤ d := by omega
    by_cases h3 : d = 3
    · exact h3
    · by_cases h4d : d = 4
      · subst h4d
        obtain ⟨⟨r0, hr0_pos, hr0_der, _⟩, _⟩ := hstab 1 1 (by norm_num) (by norm_num)
        have hne := ((hveff 1 1 (by norm_num)).2.2.2.1 (by norm_num) r0 hr0_pos)
        have hval := hr0_der.unique hne.1
        exact absurd hval.symm hne.2
      · have h5 : 5 ≤ d := by omega
        obtain ⟨⟨r0, _, _, hr0_min⟩, _⟩ := hstab 1 1 (by norm_num) (by norm_num)
        have hbot := ((hveff 1 1 (by norm_num)).2.2.2.2 d h5).2
        have hbound : ∀ r : ℝ, r ∈ Set.Ioi (0 : ℝ) → vEffFromLaplace d 1 1 r0 ≤ vEffFromLaplace d 1 1 r :=
          fun r hr => hr0_min r hr
        rw [Filter.tendsto_atBot] at hbot
        have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
            vEffFromLaplace d 1 1 x ≤ vEffFromLaplace d 1 1 r0 - 1 ∧ x ∈ Set.Ioi (0 : ℝ) :=
          (hbot (vEffFromLaplace d 1 1 r0 - 1)).and self_mem_nhdsWithin
        rcases hev.exists with ⟨x, h1, hxpos⟩
        have h2 := hbound x hxpos
        linarith
  · rintro rfl
    refine ⟨by rw [hgdof.2.2.2.1]; norm_num, fun k L hk hL => ?_⟩
    rcases (hveff k L hk).2.2.1 hL with ⟨hr3_pos, hr3_der, _, _, hr3_min, hr3_tend⟩
    exact ⟨⟨L ^ 2 / k, hr3_pos, hr3_der, hr3_min⟩, hr3_tend⟩

private lemma en_no_cartan_stopping_rule :
    (∀ n : ℕ, 10 ≤ n → (cartanE n).det = 9 - (n : ℤ) ∧ (cartanE n).det < 0) ∧
    (∀ n : ℕ, 10 ≤ n → ((cartanE n).det.natAbs = 1 ↔ n = 10)) ∧
    (cartanE 12).det = -3 ∧
    (∀ m : ℕ, ∀ y : Fin 10 → ℤ, ∀ k : Fin (m + 1) → ℤ,
      MirrorLadder.nrmExt (m + 1) (MirrorLadder.s11Y y k) (MirrorLadder.s11K y k) =
        MirrorLadder.nrmExt (m + 1) y k) ∧
    (∀ k : ℕ, ∀ hk : 4 ≤ k,
      BottPeriodicityAndL2.arfEN k hk = (((k - 4) / 2 : ℕ) : ZMod 2)) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_, ?_, ?_⟩
  · have h := universal_En_and_E8Perp n hn
    exact ⟨h.1, h.2.1⟩
  · have hdet : (cartanE n).det = 9 - (n : ℤ) := (universal_En_and_E8Perp n hn).1
    rw [hdet]
    omega
  · exact (universal_En_and_E8Perp 12 (by omega)).1
  · intro m y k
    exact MirrorLadder.s11_preserves_nrm y k
  · intro k hk
    exact (BottPeriodicityAndL2.even_EN_symplectic_basis_and_Bott_period_8 k hk).2.1

/-- **Headline Theorem 3 (`CRY130_GravitonGaugeDOF_And_QuaternionicE1SpinSelection`, `CRY-496` + `CRY-130`, `shape, not a result`):**
Closes Audit DI's algebraic and linear-algebra blockers for `CRY-130`, while explicitly stating
the honest dynamical limit:
1. **`CRY-496` Linear-algebra derivation of `gravitonDOF D`:** `dim_R Sym_D = D(D+1)/2`,
   `deDonderMap D (nullWaveVec D)` is surjective for `D >= 2` (removing `D` DOFs),
   `PhysGravSpace 2` has `finrank = 0 = gravitonDOF 2`, `resGaugeMap D (nullWaveVec D)` is
   injective for `D >= 3` (removing `D` DOFs), leaving exact `finrank = D(D+1)/2 - 2D =
   gravitonDOF D = D(D-3)/2`, with 2-dimensional `PhysGravSpace 4` with linearly independent
   `[epsPlus4, epsCross4]`.
2. **Universal `E_n` (`n >= 10`) Lorentzian tower & `E_1`-quaternionic spin selection (`n = 12, d = 3`):**
   Every `cartanE n` (`n >= 10`) has `det = 9 - n < 0`, rational congruence signature `(n - 1, 1, 0)`,
   and `E_8^perp = A_{n-9}` (`d = n - 9` orthogonal to `E_8`, with `wTime n` orthogonal to both `E_8`
   and `A_{n-9}` and of norm `-d(d + 1)`).
   Matching `E_1`'s quaternionic rotation algebra (`dim_R im(H) = dim_R su(2) = 3`) and complexified
   Lorentz algebra `sl(2, C)` (`dim_R = 6`) uniquely selects `d = 3` (`n = 12`, `E_{12}`):
   `dim_R so(d) = d(d-1)/2 = 3 <-> d = 3 <-> n = 12` and
   `dim_R so(1, d) = d(d+1)/2 = 6 <-> d = 3 <-> n = 12`, together with `SU(2) -> SO(3)` (`ker = {+-1}`),
   `SL(2, C)` preserving `t^2 - x^2 - y^2 - z^2`, and `Cl(1, 3)` `4x4` Weyl chirality vs `Cl(1, 4)`
   `X = 0` obstruction.
3. **Audit DI continuum/Huygens/L715 closure & `CRY-005` `E_1`/`E_{12}` bridge:**
   Both `gravitonDOF (d+1) > 0 /\ distortion-free Huygens` and `gravitonDOF (d+1) > 0 /\ Kepler
   stability+escape` select `d = 3` WITHOUT assuming `Odd d`; `darbouxD5Wave` is explicitly separated
   as a derivative-distorted `d = 5` shell (L715 fix); and `CRY-005` wires `Roof.node 0` clash +
   `SpaceTwo.no_split` inside `E_8` against `E_{12}` `A_3 perp E_8`.
4. **Honest negative / limit statement:** Pure `E_n` Cartan/Weyl algebra has NO stopping rule at
   `n = 12`: `|(cartanE n).det| = 1 <-> n = 10` (`E_{10}`, NOT `E_{12}` where `det = -3`),
   `MirrorLadder.s11_preserves_nrm` extends `E_{10+m} = E_{10} + A_m` for all `m`, and
   `BottPeriodicityAndL2.arfEN` continues period-`8` indefinitely (`E_1` spin matching is an
   external algebraic condition; dynamical selection of `n = 12` remains open). -/
theorem CRY130_GravitonGaugeDOF_And_QuaternionicE1SpinSelection :
    ((∀ D : ℕ, Module.finrank ℝ (SymMatD D) = D * (D + 1) / 2) ∧
     (∀ D : ℕ, 2 ≤ D →
       Module.finrank ℝ (LinearMap.ker (deDonderMap D (nullWaveVec D))) = D * (D + 1) / 2 - D) ∧
     (Module.finrank ℝ (PhysGravSpace 2 (nullWaveVec 2)) = 0 ∧
       ((Module.finrank ℝ (PhysGravSpace 2 (nullWaveVec 2)) : ℤ) = gravitonDOF 2)) ∧
     (∀ D : ℕ, 3 ≤ D →
       Module.finrank ℝ (LinearMap.range (resGaugeMap D (nullWaveVec D))) = D ∧
       Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) = D * (D + 1) / 2 - 2 * D ∧
       ((Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) : ℤ) = gravitonDOF D) ∧
       gravitonDOF D = ((D : ℤ) * ((D : ℤ) - 3)) / 2) ∧
     (have hep_ker : GravitationalWaves.epsPlus4 ∈ deDonderKerMat 4 (nullWaveVec 4) := by
        refine ⟨?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [GravitationalWaves.epsPlus4]
        · ext ν; fin_cases ν <;>
            simp [deDonderMat, nullWaveVec, GravitationalWaves.epsPlus4, Fin.sum_univ_four]
      have hec_ker : GravitationalWaves.epsCross4 ∈ deDonderKerMat 4 (nullWaveVec 4) := by
        refine ⟨?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [GravitationalWaves.epsCross4]
        · ext ν; fin_cases ν <;>
            simp [deDonderMat, nullWaveVec, GravitationalWaves.epsCross4, Fin.sum_univ_four]
      Module.finrank ℝ (PhysGravSpace 4 (nullWaveVec 4)) = 2 ∧
      LinearIndependent ℝ
        (fun a : Fin 2 =>
          if a = 0 then
            (⟨(LinearMap.range (resGaugeMap 4 (nullWaveVec 4))).mkQ GravitationalWaves.epsPlus4,
              Submodule.mem_map_of_mem hep_ker⟩ : PhysGravSpace 4 (nullWaveVec 4))
          else
            (⟨(LinearMap.range (resGaugeMap 4 (nullWaveVec 4))).mkQ GravitationalWaves.epsCross4,
              Submodule.mem_map_of_mem hec_ker⟩ : PhysGravSpace 4 (nullWaveVec 4))))) ∧
    ((∀ (n : ℕ) (hn : 10 ≤ n),
        let m := n - 10
        let d := n - 9
        (cartanE n).det = 9 - (n : ℤ) ∧ (cartanE n).det < 0 ∧
        (∃ (hnm : 10 + m = n),
          let bCast : Matrix (Fin n) (Fin n) ℚ :=
            Matrix.reindex (finCongr hnm) (finCongr hnm) (bEnUniv m)
          let dCast : Fin n → ℚ := fun i => dEnUniv m ((finCongr hnm).symm i)
          bCast.det ≠ 0 ∧
          bCastᵀ * (cartanE n).map (Int.cast : ℤ → ℚ) * bCast = Matrix.diagonal dCast ∧
          (Finset.univ.filter fun i : Fin n => 0 < dCast i).card = n - 1 ∧
          (Finset.univ.filter fun i : Fin n => dCast i < 0).card = 1 ∧
          (Finset.univ.filter fun i : Fin n => dCast i = 0).card = 0) ∧
        ((cartanE n).submatrix (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA n)
            (Why3Plus1SpinStatisticsAndEverettLoopholes.idxTailA n) = CartanMatrix.A d ∧
          (CartanMatrix.A d).det = (d : ℤ) + 1 ∧
          (∀ a ∈ (Finset.univ : Finset (Fin 8)),
            pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
              (eVec n ⟨a.val, by omega⟩) = 0) ∧
          (∀ k : Fin d,
            pairE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n)
              (eVec n ⟨k.val + 9, by have := k.isLt; omega⟩) = 0) ∧
          nrmE n (Why3Plus1SpinStatisticsAndEverettLoopholes.wTime n) = -((d : ℤ) * ((d : ℤ) + 1)))) ∧
      (∀ d : ℕ, Module.finrank ℝ (soMat d) = d * (d - 1) / 2 ∧
        Module.finrank ℝ (soLorentzMat d) = d * (d + 1) / 2) ∧
      (Module.finrank ℝ imQuatR = 3 ∧ Module.finrank ℝ su2Mat = 3 ∧ Module.finrank ℝ sl2CMat = 6 ∧
        (∀ p q : Fin 4 → ℝ, p ∈ imQuatR → q ∈ imQuatR →
          QuaternionicE1GravityAndHorizonWalk.qmulR p q -
            QuaternionicE1GravityAndHorizonWalk.qmulR q p ∈ imQuatR) ∧
        QuaternionicE1GravityAndHorizonWalk.qmulR Why3Plus1SpinStatisticsAndEverettLoopholes.qI
            Why3Plus1SpinStatisticsAndEverettLoopholes.qJ -
          QuaternionicE1GravityAndHorizonWalk.qmulR Why3Plus1SpinStatisticsAndEverettLoopholes.qJ
            Why3Plus1SpinStatisticsAndEverettLoopholes.qI =
          (2 : ℝ) • Why3Plus1SpinStatisticsAndEverettLoopholes.qK) ∧
      ((∀ d : ℕ, Module.finrank ℝ (soMat d) = Module.finrank ℝ su2Mat ↔ d = 3) ∧
        (∀ d : ℕ, Module.finrank ℝ (soLorentzMat d) = Module.finrank ℝ sl2CMat ↔ d = 3) ∧
        (∀ n : ℕ, 10 ≤ n → (Module.finrank ℝ (soMat (n - 9)) = 3 ↔ n = 12)) ∧
        (∀ n : ℕ, 10 ≤ n → (Module.finrank ℝ (soLorentzMat (n - 9)) = 6 ↔ n = 12))) ∧
      ((∀ q : Fin 4 → ℝ, QuaternionicE1GravityAndHorizonWalk.qnormSqR q = 1 →
          (Why3Plus1SpinStatisticsAndEverettLoopholes.so3OfQuat q = 1 ↔
            q = ![1, 0, 0, 0] ∨ q = ![-1, 0, 0, 0])) ∧
        (∀ (t x y z : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), M.det = 1 →
          (M * Why3Plus1SpinStatisticsAndEverettLoopholes.hermMink t x y z * Mᴴ).det =
            ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ)) ∧
        (Matrix.trace Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjL = 2 ∧
          Matrix.trace Why3Plus1SpinStatisticsAndEverettLoopholes.chiralProjR = 2 ∧
          ∀ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
            (∀ μ : Fin 5,
              X * Why3Plus1SpinStatisticsAndEverettLoopholes.gamma5D μ +
              Why3Plus1SpinStatisticsAndEverettLoopholes.gamma5D μ * X = 0) → X = 0))) ∧
    (((∀ d : ℕ, ((0 < gravitonDOF (d + 1) ∧ (((d : ℝ) - 1) * ((d : ℝ) - 3) / 4 = 0)) ↔ d = 3)) ∧
       (∀ d : ℕ,
         (0 < gravitonDOF (d + 1) ∧
           (∀ k L : ℝ, 0 < k → 0 < L →
             (∃ r0 : ℝ, 0 < r0 ∧ HasDerivAt (vEffFromLaplace d k L) 0 r0 ∧
               (∀ r : ℝ, 0 < r → vEffFromLaplace d k L r0 ≤ vEffFromLaplace d k L r)) ∧
             Tendsto (vEffFromLaplace d k L) atTop (𝓝 0))) ↔ d = 3) ∧
       (∀ (d : ℕ) (F F' F'' : ℝ → ℝ) (r t : ℝ), 0 < r →
         (∀ s : ℝ, HasDerivAt F (F' s) s) → (∀ s : ℝ, HasDerivAt F' (F'' s) s) →
         F (r - t) ≠ 0 →
         ((r ^ (-(((d : ℝ) - 1) / 2)) * F'' (r - t)) -
           radialLaplacian d (fun s => sphWaveAnsatz d F s t)
             (fun s => sphWaveFirstR d F F' s t) (fun s => sphWaveSecondR d F F' F'' s t) r = 0 ↔
           d = 1 ∨ d = 3)) ∧
       (∀ (F F' F'' F''' : ℝ → ℝ) (r t : ℝ), 0 < r →
         (∀ s : ℝ, HasDerivAt F (F' s) s) → (∀ s : ℝ, HasDerivAt F' (F'' s) s) →
         (∀ s : ℝ, HasDerivAt F'' (F''' s) s) →
         (F'' (r - t) / r ^ 3 - F''' (r - t) / r ^ 2) -
           radialLaplacian 5 (fun s => darbouxD5Wave F F' s t)
             (fun s => darbouxD5FirstR F F' F'' s t)
             (fun s => darbouxD5SecondR F F' F'' F''' s t) r = 0)) ∧
      ((Ground.Storey 1).ncard = 2 ∧
        Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (Physics.E8.Roof.node 0) = 2 ∧
        Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0) (Physics.E8.Roof.node 2) = -1 ∧
        Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0)
          (QuaternionicE1GravityAndHorizonWalk.secondFourSimple 0) = 1 ∧
        Physics.Billiard.WebMotion.pair8 (Physics.E8.Roof.node 0)
          (QuaternionicE1GravityAndHorizonWalk.secondFourSimple 2) = -1 ∧
        (∀ d : Fin 8 → ℝ,
          d ∈ Physics.E8.TwoNodeStorey.LSpan Physics.E8.Roof.Leftover ∨
            d ∈ Physics.E8.TwoNodeStorey.LSpan Physics.E8.Roof.LeftoverCeil →
          (∀ r ∈ Physics.E8.TwoNodeStorey.Sixteen, Physics.E8.TwoNodeStorey.pairR d r = 1 ∨ Physics.E8.TwoNodeStorey.pairR d r = -1) →
          ¬ ∃ r ∈ Physics.E8.TwoNodeStorey.Sixteen, ∃ r' ∈ Physics.E8.TwoNodeStorey.Sixteen,
            Physics.E8.TwoNodeStorey.pairR d r = 1 ∧ Physics.E8.TwoNodeStorey.pairR d r' = -1) ∧
        (cartanE 12).submatrix idxE12_E8 idxE12_A3 = 0 ∧
        (cartanE 12).submatrix idxE12_A3 idxE12_A3 = CartanMatrix.A 3)) ∧
    ((∀ n : ℕ, 10 ≤ n → (cartanE n).det = 9 - (n : ℤ) ∧ (cartanE n).det < 0) ∧
     (∀ n : ℕ, 10 ≤ n → ((cartanE n).det.natAbs = 1 ↔ n = 10)) ∧
     (cartanE 12).det = -3 ∧
     (∀ m : ℕ, ∀ y : Fin 10 → ℤ, ∀ k : Fin (m + 1) → ℤ,
       MirrorLadder.nrmExt (m + 1) (MirrorLadder.s11Y y k) (MirrorLadder.s11K y k) =
         MirrorLadder.nrmExt (m + 1) y k) ∧
     (∀ k : ℕ, ∀ hk : 4 ≤ k,
       BottPeriodicityAndL2.arfEN k hk = (((k - 4) / 2 : ℕ) : ZMod 2))) := by
  rcases Why3Plus1HuygensProtonBaryogenesisAndDarkMatter.Why3Plus1_LaplaceGauss_HuygensSharpPropagation_GravitonDOF_CRY130 with
    ⟨_, _, ⟨h19_sph, h19_d5⟩, _, _, _, h19_d3, _⟩
  rcases Why3Plus1SpinStatisticsAndEverettLoopholes.Why3Plus1_E8ToE14Signatures_E8PerpTower_D4Uniqueness_And_E10KasnerSymmetry with
    ⟨_, _, ⟨⟨_, hso3, hsl2_mink⟩, ⟨⟨_, _, _, _, _, _, htrL, htrR, _⟩, ⟨_, _, _, hcl5_nogo⟩⟩, _⟩, _⟩
  rcases QuaternionicE1GravityAndHorizonWalk.Biquaternion_Gravitomagnetism_DoubleCopy_And_E8Clash with
    ⟨_, _, _, _, ⟨_, _, _, h00, h02, hs0, hs2, hE12_orth, hE12_A3⟩⟩
  rcases Ground.chain with ⟨_, _, _, hstore_card, _⟩
  obtain ⟨him_rank, hsu2_rank, hsl2_rank, _, _, _, hbrack, hIJK⟩ := finrank_imQuatR_su2_sl2C
  refine ⟨gravitonDOF_linear_algebra_derivation,
    ⟨fun n hn => ?_, fun d => ⟨finrank_soMat d, finrank_soLorentzMat d⟩,
     ⟨him_rank, hsu2_rank, hsl2_rank, hbrack, hIJK⟩,
     e1_spin_dimension_uniqueness,
     ⟨fun q hq => (hso3 ![(1 : ℝ), 0, 0, 0] q ![0, 0, 0]).2.2.2.2.1 hq,
      fun t x y z M hM => (hsl2_mink t x y z M hM).2,
      ⟨htrL, htrR, hcl5_nogo⟩⟩⟩,
    ⟨⟨fun d => (h19_d3 d).1, kepler_and_huygens_without_odd_proxy,
      fun d F F' F'' r t hr hF hF' hnz =>
        (h19_sph d F F' F'' r t hr hF hF').2.2.2.2.2 hnz,
      fun F F' F'' F''' r t hr hF hF' hF'' =>
        (h19_d5 F F' F'' F''' r t hr hF hF' hF'').2.2⟩,
     ⟨by simpa using hstore_card 1 (by omega),
      h00, h02, hs0, hs2, fun d hd h => Physics.E8.TwoNodeStorey.no_split d hd h, hE12_orth, hE12_A3⟩⟩,
    en_no_cartan_stopping_rule⟩
  · have hu := universal_En_and_E8Perp n hn
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1,
      hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2⟩

/-- **Headline Theorem 4 (`DeepPutInReductions_And_E1SpinSelection_master`, `shape, not a result`):**
Unified clean-crystal master theorem bundling all Deep Put-In Reductions Part 2 (`CRY-421, 468,
465, 478, 452, 446, 481, 453, 496`) and the `E_1`-quaternionic `E_{12}` spin-selection &
honest-limit closure of `CRY-130`. -/
theorem DeepPutInReductions_And_E1SpinSelection_master :
    ((∀ v : Fin 9 → ℝ, (cartanE 9).map (Int.cast : ℤ → ℝ) *ᵥ v = 0 ↔ ∃ c : ℝ, v = c • delta9R) ∧
     (∀ v : Fin 12 → ℤ, v 8 = 3 → 0 ≤ v 9 → 0 ≤ v 10 → 0 ≤ v 11 →
        0 ≤ a3SpaceLowLabels12 v 0 → 0 ≤ a3SpaceLowLabels12 v 1 → 0 ≤ a3SpaceLowLabels12 v 2 →
        (v 9 = 0 ∧ v 10 = 0 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![3, 0, 0] ∧ (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 2)) ∨
        (v 9 = 1 ∧ v 10 = 0 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![1, 1, 0] ∧ (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 6)) ∨
        (v 9 = 2 ∧ v 10 = 1 ∧ v 11 = 0 ∧ a3SpaceLowLabels12 v = ![0, 0, 1] ∧ (nrmE 12 v = 2 ↔ q8 (xOf12 v) = 8)))) ∧
    ((∀ Vpp : ℝ, higgsToWRatioDerived Vpp = higgsToWRatioCoeff Vpp) ∧
     (∀ i j : Fin 3, IsRoot (cartanE 10) (nuC126bar10 i j)) ∧
     majorana126barFromE10Roots V_w0CP_diag = M_R_w0CP ∧
     crvEpsilon (yukawaNuC 1 (1 / 2) Z5Z6OrbifoldAndNelsonBarrCP.v_d_gauss * U_R_all6_w0CP)
       M_R_all6_spec 0 < 0 ∧
     (∀ G M Q : ℝ, 0 < G → 0 < M → Q ^ 2 ≤ G * M ^ 2 →
        let rp := rRN_plus G M Q
        HasDerivAt (fRN G M Q) (fRN' G M Q rp) rp ∧ kappaRN G M Q = fRN' G M Q rp / 2) ∧
     (∀ i : Fin 3, ∀ mu nu : Fin 4, ∀ x : Fin 4 → ℝ,
        HasDerivAt (fun s => kRotFLRW i (Function.update x nu s) mu) (dkRotFLRW i mu nu) (x nu)) ∧
     (∀ mu nu : Fin 4, ∀ x : Fin 4 → ℝ,
        HasDerivAt (fun s => kBoost1FLRW (Function.update x nu s) mu) (dkBoost1FLRW mu nu) (x nu)) ∧
     c_FCC_Z3_derived = c_FCC_Z3 ∧ c_FCC_Z3_derived = 3 / Real.sqrt 2 ∧
     (∀ G M R : ℝ, 0 < R →
        ChandrasekharLimit.V_sphere R = CasiniBekensteinSecondLawAndHolography.V_sphere R ∧
        (∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2) = ChandrasekharLimit.V_sphere R ∧
        (let ρ := M / ChandrasekharLimit.V_sphere R
         (∫ r in (0 : ℝ)..R, (-G * (ρ * ChandrasekharLimit.V_sphere r) / r) * (4 * Real.pi * r ^ 2 * ρ)) =
           ChandrasekharLimit.E_grav_star (3 / 5) G M R))) ∧
    ((∀ D : ℕ, 3 ≤ D →
        ((Module.finrank ℝ (PhysGravSpace D (nullWaveVec D)) : ℤ) = gravitonDOF D) ∧
        gravitonDOF D = ((D : ℤ) * ((D : ℤ) - 3)) / 2) ∧
     (∀ d : ℕ, Module.finrank ℝ (soMat d) = Module.finrank ℝ su2Mat ↔ d = 3) ∧
     (∀ d : ℕ, Module.finrank ℝ (soLorentzMat d) = Module.finrank ℝ sl2CMat ↔ d = 3) ∧
     (∀ n : ℕ, 10 ≤ n → (Module.finrank ℝ (soMat (n - 9)) = 3 ↔ n = 12)) ∧
     (∀ n : ℕ, 10 ≤ n → (Module.finrank ℝ (soLorentzMat (n - 9)) = 6 ↔ n = 12)) ∧
     (∀ n : ℕ, 10 ≤ n → ((cartanE n).det.natAbs = 1 ↔ n = 10)) ∧
     (∀ m : ℕ, ∀ y : Fin 10 → ℤ, ∀ k : Fin (m + 1) → ℤ,
       MirrorLadder.nrmExt (m + 1) (MirrorLadder.s11Y y k) (MirrorLadder.s11K y k) =
         MirrorLadder.nrmExt (m + 1) y k)) := by
  rcases PutInReduction2_E9Delta9Uniqueness_And_E12Level3Weights_CRY421 with
    ⟨⟨_, _, ⟨_, _, h_d9R, _, _⟩⟩, ⟨_, h_l3dom, _⟩, _⟩
  rcases PutInReduction2_HiggsRatio_E10126barMR_And_GRHasDerivAtIntegrals with
    ⟨⟨h_higgs, _⟩, ⟨h_nu_roots, _, h_mr_rec, _, _, ⟨_, _, _, h_eps⟩⟩,
     ⟨h_rn, h_drot, h_dboost⟩, ⟨_, _, _, _, h_cfcc_eq, h_cfcc_val⟩, ⟨h_vsph, _⟩⟩
  rcases CRY130_GravitonGaugeDOF_And_QuaternionicE1SpinSelection with
    ⟨⟨_, _, _, h_gdof3, _⟩, ⟨_, _, _, ⟨h_so3_u, h_so13_u, h_en_so3, h_en_so13⟩, _⟩, _,
     ⟨_, h_unimod, _, h_mir, _⟩⟩
  refine ⟨⟨h_d9R, h_l3dom⟩,
    ⟨h_higgs, fun i j => (h_nu_roots i j).1, h_mr_rec, h_eps,
     fun G M Q hG hM hQ => ⟨(h_rn G M Q hG hM hQ).2.2.1, (h_rn G M Q hG hM hQ).2.2.2⟩,
     h_drot, h_dboost, h_cfcc_eq, h_cfcc_val,
     fun G M R hR => ⟨(h_vsph G M R hR).1, (h_vsph G M R hR).2.2.1, (h_vsph G M R hR).2.2.2⟩⟩,
    ⟨fun D hD => ⟨(h_gdof3 D hD).2.2.1, (h_gdof3 D hD).2.2.2⟩,
     h_so3_u, h_so13_u, h_en_so3, h_en_so13, h_unimod, h_mir⟩⟩

#print axioms PutInReduction2_E9Delta9Uniqueness_And_E12Level3Weights_CRY421
#print axioms PutInReduction2_HiggsRatio_E10126barMR_And_GRHasDerivAtIntegrals
#print axioms CRY130_GravitonGaugeDOF_And_QuaternionicE1SpinSelection
#print axioms DeepPutInReductions_And_E1SpinSelection_master

end Reached.DeepPutInReductionsAndE1SpinSelection
