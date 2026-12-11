import Mathlib
import Physics.Particles.StandardModelBase

/-!
# The Weak Mixing Angle (`sin^2(theta_W) = 3/8`, `CRY-344`) Across `E_8` and Exact 1-Loop Gauge Betas

**Records:** CRY-436, CRY-457
**Shows:**
- Proves the main results (qT3L_eq_EdgeAxes, qY_eq_EdgeAxes, qEM_eq_sixQ, qBLhalf_eq, cartan_traces_universal_across_E8, copy1_dynkin_indices_equal_two, WeinbergAngle_ThreeEighths_AcrossE8_And_OneLoopBetas, qT3c_eq_EdgeAxes) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.WeinbergAngle

open Matrix BigOperators
open scoped Kronecker Topology
open Physics.E8.Storeys Physics.SpaceTime Physics.Tick Physics.Billiard Physics.E8 Physics.Particles Physics.Stack
open Physics.E8.Ground Physics.E8.Roof Physics.Billiard.Ten
open Physics.Stack.Weil16 Physics.E8.Hamming8ToE8 Physics.Tick.HalfDayWeakpair
open Physics.Particles.GaugeAnomaliesAndChirality
open Physics.Particles.E10126AndE11E12GravityLine
open Physics.SpaceTime.E12ParityAndS1WaveBridge
open Physics.Stack.RecurrenceAndLadder
open Physics.Particles.StandardModelBase

/-! ## §2 Weinberg Angle `sin^2(theta_W) = 3/8` Across `E_8` and 1-Loop Gauge Betas (`CRY-344`, BG §3B note 4) -/

/-- Rational electric charge `Q = T_{3L} + Y` directly on `E_8` roots. -/
def qEM (r : Fin 8 → ℤ) : ℚ := qT3L r + qY r

/-- Copy-universal `(B - L) / 2` pairing (`CRY-402`), exact agreement with `qY - qT3R` and `EdgeAxes`. -/
def qBLhalf (r : Fin 8 → ℤ) : ℚ := pairQ hBL2 (intToRat8 r)

lemma qT3L_eq_EdgeAxes (r : Fin 8 → ℤ) : qT3L r = (EdgeAxes.twoT3 r : ℚ) / 2 :=
  (pairQ_charges_eq r).1

lemma qY_eq_EdgeAxes (r : Fin 8 → ℤ) : qY r = (EdgeAxes.sixY r : ℚ) / 6 :=
  (pairQ_charges_eq r).2.2.2.1

/-- Exact integer numerator `6 * Q = 3 * (2*T3L) + (6*Y)`. -/
def sixQ (r : Fin 8 → ℤ) : ℤ := 3 * EdgeAxes.twoT3 r + EdgeAxes.sixY r

lemma qEM_eq_sixQ (r : Fin 8 → ℤ) : qEM r = (sixQ r : ℚ) / 6 := by
  unfold qEM sixQ
  rw [qT3L_eq_EdgeAxes, qY_eq_EdgeAxes]
  push_cast; ring

lemma qBLhalf_eq (r : Fin 8 → ℤ) : qBLhalf r = qBL r / 2 := by
  unfold qBLhalf qBL; ring

def CartanTraceQuad (L : List (Fin 8 → ℤ)) (m t y q : ℚ) : Prop :=
  (L.map fun r => qT3L r * qY r).sum = m ∧
  (L.map fun r => qT3L r ^ 2).sum = t ∧
  (L.map fun r => qY r ^ 2).sum = y ∧
  (L.map fun r => qEM r ^ 2).sum = q

/-- Exact `ℚ` Cartan trace triple `(Tr(T_{3L}^2), Tr(Y^2), Tr(Q^2))` and orthogonal mixing `Tr(T_{3L} Y)` across `E_8`. -/
theorem cartan_traces_universal_across_E8 :
    CartanTraceQuad EdgeAxes.copy1 0 2 (10 / 3) (16 / 3) ∧
    CartanTraceQuad copyList3 0 6 10 16 ∧
    CartanTraceQuad copyList4 0 8 (40 / 3) (64 / 3) ∧
    CartanTraceQuad e8Roots 0 30 50 80 := by
  have hm : ∀ L : List (Fin 8 → ℤ),
      (L.map fun r => qT3L r * qY r).sum =
        (((L.map fun r => EdgeAxes.twoT3 r * EdgeAxes.sixY r).sum : ℤ) : ℚ) / 12 := by
    intro L
    simpa only [show (2 : ℚ) * 6 = 12 by norm_num] using
      list_sum_mul_div L qT3L qY EdgeAxes.twoT3 EdgeAxes.sixY 2 6 qT3L_eq_EdgeAxes qY_eq_EdgeAxes
  have ht : ∀ L : List (Fin 8 → ℤ),
      (L.map fun r => qT3L r ^ 2).sum =
        (((L.map fun r => EdgeAxes.twoT3 r ^ 2).sum : ℤ) : ℚ) / 4 := by
    intro L
    simpa only [show (2 : ℚ) ^ 2 = 4 by norm_num] using
      list_sum_sq_div L qT3L EdgeAxes.twoT3 2 qT3L_eq_EdgeAxes
  have hy : ∀ L : List (Fin 8 → ℤ),
      (L.map fun r => qY r ^ 2).sum =
        (((L.map fun r => EdgeAxes.sixY r ^ 2).sum : ℤ) : ℚ) / 36 := by
    intro L
    simpa only [show (6 : ℚ) ^ 2 = 36 by norm_num] using
      list_sum_sq_div L qY EdgeAxes.sixY 6 qY_eq_EdgeAxes
  have hq : ∀ L : List (Fin 8 → ℤ),
      (L.map fun r => qEM r ^ 2).sum =
        (((L.map fun r => sixQ r ^ 2).sum : ℤ) : ℚ) / 36 := by
    intro L
    simpa only [show (6 : ℚ) ^ 2 = 36 by norm_num] using
      list_sum_sq_div L qEM sixQ 6 qEM_eq_sixQ
  have hc1_m : (EdgeAxes.copy1.map fun r => EdgeAxes.twoT3 r * EdgeAxes.sixY r).sum = 0 := by decide +kernel
  have hc1_t : (EdgeAxes.copy1.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 8 := by decide +kernel
  have hc1_y : (EdgeAxes.copy1.map fun r => EdgeAxes.sixY r ^ 2).sum = 120 := by decide +kernel
  have hc1_q : (EdgeAxes.copy1.map fun r => sixQ r ^ 2).sum = 192 := by decide +kernel
  have hc3_m : (copyList3.map fun r => EdgeAxes.twoT3 r * EdgeAxes.sixY r).sum = 0 := by decide +kernel
  have hc3_t : (copyList3.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 24 := by decide +kernel
  have hc3_y : (copyList3.map fun r => EdgeAxes.sixY r ^ 2).sum = 360 := by decide +kernel
  have hc3_q : (copyList3.map fun r => sixQ r ^ 2).sum = 576 := by decide +kernel
  have hc4_m : (copyList4.map fun r => EdgeAxes.twoT3 r * EdgeAxes.sixY r).sum = 0 := by decide +kernel
  have hc4_t : (copyList4.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 32 := by decide +kernel
  have hc4_y : (copyList4.map fun r => EdgeAxes.sixY r ^ 2).sum = 480 := by decide +kernel
  have hc4_q : (copyList4.map fun r => sixQ r ^ 2).sum = 768 := by decide +kernel
  have he8_m : (e8Roots.map fun r => EdgeAxes.twoT3 r * EdgeAxes.sixY r).sum = 0 := by decide +kernel
  have he8_t : (e8Roots.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 120 := by decide +kernel
  have he8_y : (e8Roots.map fun r => EdgeAxes.sixY r ^ 2).sum = 1800 := by decide +kernel
  have he8_q : (e8Roots.map fun r => sixQ r ^ 2).sum = 2880 := by decide +kernel
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hm, hc1_m]; norm_num
  · rw [ht, hc1_t]; norm_num
  · rw [hy, hc1_y]; norm_num
  · rw [hq, hc1_q]; norm_num
  · rw [hm, hc3_m]; norm_num
  · rw [ht, hc3_t]; norm_num
  · rw [hy, hc3_y]; norm_num
  · rw [hq, hc3_q]; norm_num
  · rw [hm, hc4_m]; norm_num
  · rw [ht, hc4_t]; norm_num
  · rw [hy, hc4_y]; norm_num
  · rw [hq, hc4_q]; norm_num
  · rw [hm, he8_m]; norm_num
  · rw [ht, he8_t]; norm_num
  · rw [hy, he8_y]; norm_num
  · rw [hq, he8_q]; norm_num

/-- `copy1` left-handed Weyl Dynkin indices `(T_1, T_2, T_3) = (2, 2, 2)` computed directly from species.
Per `isSpecies`: `u (3,2,1/6)`, `d (3,2,1/6)`, `u^c (3bar,1,-2/3)`, `d^c (3bar,1,1/3)`, `nu,e (1,2,-1/2)`, `e^c (1,1,1)`, `nu^c (1,1,0)`. -/
def copy1ColoredCount : ℕ :=
  (EdgeAxes.copy1.filter fun r => decide (EdgeAxes.c2Col r ≠ 0)).length

theorem copy1_dynkin_indices_equal_two :
    copy1ColoredCount = 12 ∧
    (3 / 5 : ℚ) * (EdgeAxes.copy1.map fun r => qY r ^ 2).sum = 2 ∧
    (EdgeAxes.copy1.map fun r => qT3L r ^ 2).sum = 2 ∧
    ((copy1ColoredCount : ℚ) / 6 = 2) := by
  have hcol : copy1ColoredCount = 12 := by decide +kernel
  rcases cartan_traces_universal_across_E8.1 with ⟨_, hT, hY, _⟩
  refine ⟨hcol, ?_, hT, ?_⟩
  · rw [hY]; norm_num
  · rw [hcol]; norm_num

/-- Exact 1-loop gauge beta coefficients `(b_1, b_2, b_3)` for `N_gen` Weyl `16`-plets (`T_i = 2`),
`n_H` complex Higgs doublets (`(T_1, T_2, T_3) = (3/10, 1/2, 0)` -> `(1/10, 1/6, 0)` per doublet;
`n_H = 2` is one complex `(1, 2, 2)` Pati-Salam bidoublet, `BG §3B note 4`), and `k_10` extra Weyl `10`-plets (`T_1 = T_2 = T_3 = 1`). -/
def beta1 (N_gen n_H k_10 : ℚ) : ℚ := (4 / 3 : ℚ) * N_gen + (1 / 10 : ℚ) * n_H + (2 / 3 : ℚ) * k_10
def beta2 (N_gen n_H k_10 : ℚ) : ℚ := (-22 / 3 : ℚ) + (4 / 3 : ℚ) * N_gen + (1 / 6 : ℚ) * n_H + (2 / 3 : ℚ) * k_10
def beta3 (N_gen k_10 : ℚ) : ℚ := (-11 : ℚ) + (4 / 3 : ℚ) * N_gen + (2 / 3 : ℚ) * k_10

/-- Universal one-loop running inverse coupling `α_i^{-1}(μ) = α_0^{-1} + (b_i / (2π)) log(μ / μ_0)`. -/
noncomputable def invAlpha1Loop (a0 b mu mu0 : ℝ) : ℝ :=
  a0⁻¹ + (b / (2 * Real.pi)) * Real.log (mu / mu0)

/-- **Headline Theorem 2 (`WeinbergAngle_ThreeEighths_AcrossE8_And_OneLoopBetas`, `CRY-344`, `shape, not a result`):**
Proves `Tr(T_{3L} Y) = 0`, `k_Y = 5/3`, `sin^2(theta_W)_tree = 3/8`,
and `cos^2(theta_W)_tree = 5/8` identically across `copy1` (`16`), `copy1..3` (`48`), `copy1..4` (`64`), and all `240` `E_8` roots (`248` adjoint);
derives 1-loop `(b_1, b_2, b_3) = (41/10, -19/6, -7)` at `(N_gen=3, n_H=1)` and exact invariance of `B = 115 / 218` under complete `16`-plets and `10`-plets. -/
theorem WeinbergAngle_ThreeEighths_AcrossE8_And_OneLoopBetas :
    (∀ L ∈ ([EdgeAxes.copy1, copyList3, copyList4, e8Roots] : List (List (Fin 8 → ℤ))),
      (L.map fun r => qT3L r * qY r).sum = 0 ∧
      (L.map fun r => qY r ^ 2).sum / (L.map fun r => qT3L r ^ 2).sum = 5 / 3 ∧
      (L.map fun r => qT3L r ^ 2).sum / (L.map fun r => qEM r ^ 2).sum = 3 / 8 ∧
      (L.map fun r => qY r ^ 2).sum / (L.map fun r => qEM r ^ 2).sum = 5 / 8) ∧
    ((copy1ColoredCount = 12 ∧ (3 / 5 : ℚ) * (EdgeAxes.copy1.map fun r => qY r ^ 2).sum = 2 ∧
        (EdgeAxes.copy1.map fun r => qT3L r ^ 2).sum = 2) ∧
      beta1 3 1 0 = 41 / 10 ∧ beta2 3 1 0 = -19 / 6 ∧ beta3 3 0 = -7 ∧
      (beta2 3 1 0 - beta3 3 0) / (beta1 3 1 0 - beta2 3 1 0) = 115 / 218 ∧
      (∀ (k_16 k_10 : ℚ),
        (beta2 (3 + k_16) 1 k_10 - beta3 (3 + k_16) k_10) /
          (beta1 (3 + k_16) 1 k_10 - beta2 (3 + k_16) 1 k_10) = 115 / 218) ∧
      (∀ (a0 mu mu0 : ℝ), a0 ≠ 0 →
        let a1inv := invAlpha1Loop a0 (beta1 3 1 0) mu mu0
        let a2inv := invAlpha1Loop a0 (beta2 3 1 0) mu mu0
        let aeminv := (5 / 3 : ℝ) * a1inv + a2inv
        aeminv ≠ 0 →
        (a2inv / aeminv = a2inv / ((5 / 3 : ℝ) * a1inv + a2inv)) ∧
        (mu = mu0 → 0 < mu0 → a2inv / aeminv = 3 / 8))) := by
  rcases cartan_traces_universal_across_E8 with ⟨hc1, hc3, hc4, he8⟩
  have hdyn := copy1_dynkin_indices_equal_two
  refine ⟨?_, ⟨⟨hdyn.1, hdyn.2.1, hdyn.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · rcases hc1 with ⟨hm, ht, hy, hq⟩; rw [hm, ht, hy, hq]; norm_num
    · rcases hc3 with ⟨hm, ht, hy, hq⟩; rw [hm, ht, hy, hq]; norm_num
    · rcases hc4 with ⟨hm, ht, hy, hq⟩; rw [hm, ht, hy, hq]; norm_num
    · rcases he8 with ⟨hm, ht, hy, hq⟩; rw [hm, ht, hy, hq]; norm_num
  · unfold beta1; norm_num
  · unfold beta2; norm_num
  · unfold beta3; norm_num
  · unfold beta1 beta2 beta3; norm_num
  · intro k16 k10
    have hnum : beta2 (3 + k16) 1 k10 - beta3 (3 + k16) k10 = 23 / 6 := by
      unfold beta2 beta3; ring
    have hden : beta1 (3 + k16) 1 k10 - beta2 (3 + k16) 1 k10 = 109 / 15 := by
      unfold beta1 beta2; ring
    rw [hnum, hden]; norm_num
  · intro a0 mu mu0 ha0 a1inv a2inv aeminv hae
    refine ⟨rfl, fun hmu hmu0 => ?_⟩
    have hlog : Real.log (mu / mu0) = 0 := by
      rw [hmu, div_self hmu0.ne', Real.log_one]
    have ha1 : a1inv = a0⁻¹ := by
      dsimp only [a1inv, invAlpha1Loop]; rw [hlog, mul_zero, add_zero]
    have ha2 : a2inv = a0⁻¹ := by
      dsimp only [a2inv, invAlpha1Loop]; rw [hlog, mul_zero, add_zero]
    have ha0i : a0⁻¹ ≠ 0 := inv_ne_zero ha0
    dsimp only [aeminv]
    rw [ha1, ha2, show a0⁻¹ / ((5 / 3 : ℝ) * a0⁻¹ + a0⁻¹) = (1 * a0⁻¹) / ((8 / 3 : ℝ) * a0⁻¹) by ring,
      mul_div_mul_right _ _ ha0i]
    norm_num


/-! ## §3 Direct `E_8` Root-Summed 1-Loop Betas, Universal QCD-Pole Invariant `23/134`, and Exact Scale-Generation Obstruction -/

/-! ### §3a Direct `E_8` Root-Summed Dynkin Indices `(T_1, T_2, T_3)` and Gauge Casimirs -/

lemma qT3c_eq_EdgeAxes (r : Fin 8 → ℤ) : qT3c r = (EdgeAxes.c1 r : ℚ) / 2 :=
  (pairQ_charges_eq r).2.2.2.2.2.2.1

private lemma wC1_eq_node0 : EdgeAxes.wC1 = Roof.node 0 := by decide

lemma EdgeAxes_c1_eq_pair8 (r : Fin 8 → ℤ) : EdgeAxes.c1 r = WebMotion.pair8 r (Roof.node 0) := by
  unfold EdgeAxes.c1
  rw [wC1_eq_node0]

/-- The `6` `SU(3)_c` gluon roots inside `d5RootsList` (`T_{3L} = 0`, `Y = 0`, nonzero color pairing). -/
def d5GluonRoots6 : List (Fin 8 → ℤ) :=
  d5RootsList.filter fun r =>
    decide (EdgeAxes.twoT3 r = 0 ∧ EdgeAxes.sixY r = 0 ∧
      (WebMotion.pair8 r (Roof.node 0) ≠ 0 ∨ WebMotion.pair8 r (Roof.node 2) ≠ 0))

/-- The `2` `SU(2)_L` `W^+-` roots `[Roof.node 1, -Roof.node 1]` inside `d5RootsList`. -/
def d5WRoots2 : List (Fin 8 → ℤ) := [Roof.node 1, -Roof.node 1]

/-- The `6` upper `T_{3L} = +1/2, Y = +1/2` components of the `(10, 6)` Higgs doublets inside `tens60`. -/
def higgsDoubletsPos6_W : List (Fin 8 → ℤ) :=
  tens60.filter fun r =>
    decide (WebMotion.pair8 r (Roof.node 0) = 0 ∧ WebMotion.pair8 r (Roof.node 2) = 0 ∧
      EdgeAxes.twoT3 r = 1 ∧ EdgeAxes.sixY r = 3)

/-- The first `n_H` `Y = +1/2` Higgs doublets (`2 * n_H` roots `[r_up, r_up - Roof.node 1]`). -/
def higgsDoubletRoots (n_H : ℕ) : List (Fin 8 → ℤ) :=
  (higgsDoubletsPos6_W.take n_H).flatMap fun r_up => [r_up, r_up - Roof.node 1]

/-- The `30` exotic `10`-plet roots inside `3 x 27` (`E_6 x A_2^{(7,8)}` triplet weights, `r 5 = -2`). -/
def e8Exotic3x10 : List (Fin 8 → ℤ) :=
  tens60.filter fun r => decide (r 5 = -2)

/-- GUT-normalized hypercharge Dynkin index `T_1(L) = (3/5) ∑_{r ∈ L} Y(r)^2`. -/
def dynkinT1 (L : List (Fin 8 → ℤ)) : ℚ := (3 / 5 : ℚ) * (L.map fun r => qY r ^ 2).sum

/-- Weak `SU(2)_L` Dynkin index `T_2(L) = ∑_{r ∈ L} T_{3L}(r)^2`. -/
def dynkinT2 (L : List (Fin 8 → ℤ)) : ℚ := (L.map fun r => qT3L r ^ 2).sum

/-- Color `SU(3)_c` Dynkin index `T_3(L) = ∑_{r ∈ L} T_{3c}(r)^2`. -/
def dynkinT3 (L : List (Fin 8 → ℤ)) : ℚ := (L.map fun r => qT3c r ^ 2).sum

/-- Direct `E_8` root-summed 1-loop gauge beta coefficients `(b_1, b_2, b_3)` (`shape, not a result`). -/
def b1FromRoots (L_Weyl L_Higgs : List (Fin 8 → ℤ)) : ℚ :=
  (2 / 3 : ℚ) * dynkinT1 L_Weyl + (1 / 3 : ℚ) * dynkinT1 L_Higgs

def b2FromRoots (L_Weyl L_Higgs : List (Fin 8 → ℤ)) : ℚ :=
  -(11 / 3 : ℚ) * dynkinT2 d5WRoots2 + (2 / 3 : ℚ) * dynkinT2 L_Weyl + (1 / 3 : ℚ) * dynkinT2 L_Higgs

def b3FromRoots (L_Weyl L_Higgs : List (Fin 8 → ℤ)) : ℚ :=
  -(11 / 3 : ℚ) * dynkinT3 d5GluonRoots6 + (2 / 3 : ℚ) * dynkinT3 L_Weyl + (1 / 3 : ℚ) * dynkinT3 L_Higgs

private lemma dynkinT1_eq_Z (L : List (Fin 8 → ℤ)) :
    dynkinT1 L = (((L.map fun r => EdgeAxes.sixY r ^ 2).sum : ℤ) : ℚ) / 60 := by
  unfold dynkinT1
  rw [list_sum_sq_div L qY EdgeAxes.sixY 6 qY_eq_EdgeAxes]
  ring

private lemma dynkinT2_eq_Z (L : List (Fin 8 → ℤ)) :
    dynkinT2 L = (((L.map fun r => EdgeAxes.twoT3 r ^ 2).sum : ℤ) : ℚ) / 4 := by
  unfold dynkinT2
  rw [list_sum_sq_div L qT3L EdgeAxes.twoT3 2 qT3L_eq_EdgeAxes]
  ring

private lemma dynkinT3_eq_Z (L : List (Fin 8 → ℤ)) :
    dynkinT3 L = (((L.map fun r => EdgeAxes.c1 r ^ 2).sum : ℤ) : ℚ) / 4 := by
  unfold dynkinT3
  rw [list_sum_sq_div L qT3c EdgeAxes.c1 2 qT3c_eq_EdgeAxes]
  ring

private lemma dynkinT1_append (A B : List (Fin 8 → ℤ)) :
    dynkinT1 (A ++ B) = dynkinT1 A + dynkinT1 B := by
  unfold dynkinT1
  simp only [List.map_append, List.sum_append]
  ring

private lemma dynkinT2_append (A B : List (Fin 8 → ℤ)) :
    dynkinT2 (A ++ B) = dynkinT2 A + dynkinT2 B := by
  unfold dynkinT2
  simp only [List.map_append, List.sum_append]

private lemma dynkinT3_append (A B : List (Fin 8 → ℤ)) :
    dynkinT3 (A ++ B) = dynkinT3 A + dynkinT3 B := by
  unfold dynkinT3
  simp only [List.map_append, List.sum_append]

private lemma EdgeAxes_sixY_neg (r : Fin 8 → ℤ) : EdgeAxes.sixY (-r) = -EdgeAxes.sixY r := by
  simp only [EdgeAxes.sixY, Pi.neg_apply]
  ring

private lemma EdgeAxes_twoT3_neg (r : Fin 8 → ℤ) : EdgeAxes.twoT3 (-r) = -EdgeAxes.twoT3 r := by
  simp only [EdgeAxes.twoT3, Pi.neg_apply]
  ring

private lemma EdgeAxes_c1_neg (r : Fin 8 → ℤ) : EdgeAxes.c1 (-r) = -EdgeAxes.c1 r := by
  simp only [EdgeAxes.c1, EdgeAxes.wC1, WebMotion.pair8, Matrix.mulVec, dotProduct,
    Fin.sum_univ_eight, Pi.neg_apply]
  ring

private lemma dynkinT1_map_neg (L : List (Fin 8 → ℤ)) :
    dynkinT1 (L.map Neg.neg) = dynkinT1 L := by
  rw [dynkinT1_eq_Z, dynkinT1_eq_Z]
  congr 2
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, EdgeAxes_sixY_neg, neg_sq, ih]

private lemma dynkinT2_map_neg (L : List (Fin 8 → ℤ)) :
    dynkinT2 (L.map Neg.neg) = dynkinT2 L := by
  rw [dynkinT2_eq_Z, dynkinT2_eq_Z]
  congr 2
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, EdgeAxes_twoT3_neg, neg_sq, ih]

private lemma dynkinT3_map_neg (L : List (Fin 8 → ℤ)) :
    dynkinT3 (L.map Neg.neg) = dynkinT3 L := by
  rw [dynkinT3_eq_Z, dynkinT3_eq_Z]
  congr 2
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, EdgeAxes_c1_neg, neg_sq, ih]

private lemma e8Roots_c1_Z : (e8Roots.map fun r => EdgeAxes.c1 r ^ 2).sum = 120 := by
  decide +kernel

private lemma d5GluonRoots6_spec :
    d5GluonRoots6.length = 6 ∧
    (d5GluonRoots6.map fun r => EdgeAxes.sixY r ^ 2).sum = 0 ∧
    (d5GluonRoots6.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 0 ∧
    (d5GluonRoots6.map fun r => EdgeAxes.c1 r ^ 2).sum = 12 := by
  decide +kernel

private lemma d5GluonRoots6_sub_d5 : ∀ r ∈ d5GluonRoots6, r ∈ d5RootsList := by
  intro r hr
  unfold d5GluonRoots6 at hr
  simp only [List.mem_filter, decide_eq_true_eq] at hr
  exact hr.1

private lemma d5GluonRoots6_sub_e8 : ∀ r ∈ d5GluonRoots6, r ∈ e8Roots := by
  intro r hr
  have hd5 := d5GluonRoots6_sub_d5 r hr
  unfold d5RootsList at hd5
  simp only [List.mem_filter, decide_eq_true_eq] at hd5
  exact hd5.1

private lemma d5WRoots2_spec :
    d5WRoots2.length = 2 ∧
    (∀ r ∈ d5WRoots2, r ∈ d5RootsList) ∧
    (∀ r ∈ d5WRoots2, r ∈ e8Roots) ∧
    (d5WRoots2.map fun r => EdgeAxes.sixY r ^ 2).sum = 0 ∧
    (d5WRoots2.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 8 ∧
    (d5WRoots2.map fun r => EdgeAxes.c1 r ^ 2).sum = 0 := by
  decide +kernel

private lemma copy_c1_and_copy4_Z :
    (EdgeAxes.copy1.map fun r => EdgeAxes.c1 r ^ 2).sum = 8 ∧
    (copyList3.map fun r => EdgeAxes.c1 r ^ 2).sum = 24 ∧
    (copyList4.map fun r => EdgeAxes.c1 r ^ 2).sum = 32 ∧
    (EdgeAxes.copy4.map fun r => EdgeAxes.sixY r ^ 2).sum = 120 ∧
    (EdgeAxes.copy4.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 8 ∧
    (EdgeAxes.copy4.map fun r => EdgeAxes.c1 r ^ 2).sum = 8 := by
  decide +kernel

private lemma e8Exotic3x10_spec :
    e8Exotic3x10.length = 30 ∧
    (∀ r ∈ e8Exotic3x10,
      (WebMotion.pair8 r (Roof.node 6), WebMotion.pair8 r (Roof.node 7)) ∈ [(-1, 0), (1, -1), (0, 1)]) ∧
    (e8Exotic3x10.map fun r => EdgeAxes.sixY r ^ 2).sum = 180 ∧
    (e8Exotic3x10.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 12 ∧
    (e8Exotic3x10.map fun r => EdgeAxes.c1 r ^ 2).sum = 12 := by
  decide +kernel

private lemma e8Exotic3x10_sub_e8 : ∀ r ∈ e8Exotic3x10, r ∈ e8Roots := by
  intro r hr
  unfold e8Exotic3x10 tens60 at hr
  simp only [List.mem_filter, decide_eq_true_eq] at hr
  exact hr.1.1

private lemma higgsDoubletsPos6_W_len : higgsDoubletsPos6_W.length = 6 := by
  decide +kernel

private lemma higgsDoubletsPos6_W_spec :
    ∀ r_up ∈ higgsDoubletsPos6_W,
      (r_up - Roof.node 1) ∈ e8Roots ∧
      EdgeAxes.c1 r_up = 0 ∧ EdgeAxes.c1 (r_up - Roof.node 1) = 0 ∧
      EdgeAxes.twoT3 r_up = 1 ∧ EdgeAxes.twoT3 (r_up - Roof.node 1) = -1 ∧
      EdgeAxes.sixY r_up = 3 ∧ EdgeAxes.sixY (r_up - Roof.node 1) = 3 := by
  decide +kernel

private lemma higgsDoubletsPos6_W_sub_e8 : ∀ r_up ∈ higgsDoubletsPos6_W, r_up ∈ e8Roots := by
  intro r hr
  unfold higgsDoubletsPos6_W tens60 at hr
  simp only [List.mem_filter, decide_eq_true_eq] at hr
  exact hr.1.1

private lemma mem_of_mem_take_local {α : Type*} :
    ∀ (n : ℕ) (L : List α) {x : α}, x ∈ L.take n → x ∈ L := by
  intro n
  induction n with
  | zero => intro L x hx; simp at hx
  | succ n ih =>
    intro L x hx
    cases L with
    | nil => simp at hx
    | cons a as =>
      simp only [List.take_succ_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hxt
      · exact Or.inl rfl
      · exact Or.inr (ih as hxt)

private lemma higgsDoublets_flatMap_props (S : List (Fin 8 → ℤ))
    (hS : ∀ r_up ∈ S,
      (r_up - Roof.node 1) ∈ e8Roots ∧
      EdgeAxes.c1 r_up = 0 ∧ EdgeAxes.c1 (r_up - Roof.node 1) = 0 ∧
      EdgeAxes.twoT3 r_up = 1 ∧ EdgeAxes.twoT3 (r_up - Roof.node 1) = -1 ∧
      EdgeAxes.sixY r_up = 3 ∧ EdgeAxes.sixY (r_up - Roof.node 1) = 3)
    (hSe8 : ∀ r_up ∈ S, r_up ∈ e8Roots) :
    let L := S.flatMap fun r_up => [r_up, r_up - Roof.node 1]
    L.length = 2 * S.length ∧
    (∀ r ∈ L, r ∈ e8Roots) ∧
    (L.map fun r => EdgeAxes.sixY r ^ 2).sum = 18 * (S.length : ℤ) ∧
    (L.map fun r => EdgeAxes.twoT3 r ^ 2).sum = 2 * (S.length : ℤ) ∧
    (L.map fun r => EdgeAxes.c1 r ^ 2).sum = 0 := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    have hx := hS x (by simp)
    have hxe8 := hSe8 x (by simp)
    have ih' := ih (fun y hy => hS y (by simp [hy])) (fun y hy => hSe8 y (by simp [hy]))
    dsimp only at ih' ⊢
    rcases ih' with ⟨hlen, hmem, hY, hT, hC⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        hlen]
      omega
    · intro r hr
      simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl) | hr_xs
      · exact hxe8
      · exact hx.1
      · exact hmem r hr_xs
    · simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hY, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2,
        List.length_cons]
      push_cast; ring
    · simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hT, hx.2.2.2.1, hx.2.2.2.2.1,
        List.length_cons]
      push_cast; ring
    · simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, hC, hx.2.1, hx.2.2.1]
      norm_num

/-- **Direct `E_8` Root-Summed Dynkin Indices and 1-Loop Betas (`shape, not a result`):**
Computes `(T_1, T_2, T_3)` and `(b_1, b_2, b_3)` directly from `e8Roots`, `d5GluonRoots6`, `d5WRoots2`,
`copy1`, `copyList3`, `copyList4`, `e8Exotic3x10`, and `higgsDoubletRoots n_H` (`n_H = 0..6`),
recovering `(beta1, beta2, beta3)` across all standard and complete `SO(10)`/`E_6` extensions. -/
theorem E8_rootSummed_dynkin_and_betas :
    (dynkinT1 e8Roots = 30 ∧ dynkinT2 e8Roots = 30 ∧ dynkinT3 e8Roots = 30) ∧
    (d5GluonRoots6.length = 6 ∧ (∀ r ∈ d5GluonRoots6, r ∈ d5RootsList) ∧
      (∀ r ∈ d5GluonRoots6, r ∈ e8Roots) ∧
      dynkinT1 d5GluonRoots6 = 0 ∧ dynkinT2 d5GluonRoots6 = 0 ∧ dynkinT3 d5GluonRoots6 = 3) ∧
    (d5WRoots2.length = 2 ∧ (∀ r ∈ d5WRoots2, r ∈ d5RootsList) ∧
      (∀ r ∈ d5WRoots2, r ∈ e8Roots) ∧
      dynkinT1 d5WRoots2 = 0 ∧ dynkinT2 d5WRoots2 = 2 ∧ dynkinT3 d5WRoots2 = 0) ∧
    (dynkinT1 EdgeAxes.copy1 = 2 ∧ dynkinT2 EdgeAxes.copy1 = 2 ∧ dynkinT3 EdgeAxes.copy1 = 2) ∧
    (dynkinT1 copyList3 = 6 ∧ dynkinT2 copyList3 = 6 ∧ dynkinT3 copyList3 = 6) ∧
    (dynkinT1 copyList4 = 8 ∧ dynkinT2 copyList4 = 8 ∧ dynkinT3 copyList4 = 8) ∧
    (e8Exotic3x10.length = 30 ∧ (∀ r ∈ e8Exotic3x10, r ∈ e8Roots ∧
        (WebMotion.pair8 r (Roof.node 6), WebMotion.pair8 r (Roof.node 7)) ∈ [(-1, 0), (1, -1), (0, 1)]) ∧
      dynkinT1 e8Exotic3x10 = 3 ∧ dynkinT2 e8Exotic3x10 = 3 ∧ dynkinT3 e8Exotic3x10 = 3) ∧
    (∀ n_H : Fin 7,
      (higgsDoubletRoots n_H.val).length = 2 * n_H.val ∧
      (∀ r ∈ higgsDoubletRoots n_H.val, r ∈ e8Roots) ∧
      dynkinT1 (higgsDoubletRoots n_H.val) = (3 / 10 : ℚ) * n_H.val ∧
      dynkinT2 (higgsDoubletRoots n_H.val) = (1 / 2 : ℚ) * n_H.val ∧
      dynkinT3 (higgsDoubletRoots n_H.val) = 0) ∧
    ((∀ n_H : Fin 7,
        b1FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta1 3 n_H.val 0 ∧
        b2FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta2 3 n_H.val 0 ∧
        b3FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta3 3 0) ∧
      (b1FromRoots copyList3 (higgsDoubletRoots 1) = 41 / 10 ∧
        b2FromRoots copyList3 (higgsDoubletRoots 1) = -19 / 6 ∧
        b3FromRoots copyList3 (higgsDoubletRoots 1) = -7) ∧
      (b1FromRoots copyList4 (higgsDoubletRoots 1) = beta1 4 1 0 ∧
        b2FromRoots copyList4 (higgsDoubletRoots 1) = beta2 4 1 0 ∧
        b3FromRoots copyList4 (higgsDoubletRoots 1) = beta3 4 0) ∧
      (b1FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
          beta1 5 1 0 ∧
        b2FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
          beta2 5 1 0 ∧
        b3FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
          beta3 5 0) ∧
      (b1FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta1 3 1 3 ∧
        b2FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta2 3 1 3 ∧
        b3FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta3 3 3)) := by
  rcases cartan_traces_universal_across_E8 with ⟨⟨_, hc1_t, hc1_y, _⟩, ⟨_, hc3_t, hc3_y, _⟩,
    ⟨_, hc4_t, hc4_y, _⟩, ⟨_, he8_t, he8_y, _⟩⟩
  obtain ⟨hc1_c, hc3_c, hc4_c, hcp4_y, hcp4_t, hcp4_c⟩ := copy_c1_and_copy4_Z
  obtain ⟨hg_len, hg_y, hg_t, hg_c⟩ := d5GluonRoots6_spec
  obtain ⟨hw_len, hw_d5, hw_e8, hw_y, hw_t, hw_c⟩ := d5WRoots2_spec
  obtain ⟨hx_len, hx_w78, hx_y, hx_t, hx_c⟩ := e8Exotic3x10_spec
  have he8_T : dynkinT1 e8Roots = 30 ∧ dynkinT2 e8Roots = 30 ∧ dynkinT3 e8Roots = 30 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold dynkinT1; rw [he8_y]; norm_num
    · exact he8_t
    · rw [dynkinT3_eq_Z, e8Roots_c1_Z]; norm_num
  have hg_T : dynkinT1 d5GluonRoots6 = 0 ∧ dynkinT2 d5GluonRoots6 = 0 ∧ dynkinT3 d5GluonRoots6 = 3 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [dynkinT1_eq_Z, hg_y]; norm_num
    · rw [dynkinT2_eq_Z, hg_t]; norm_num
    · rw [dynkinT3_eq_Z, hg_c]; norm_num
  have hw_T : dynkinT1 d5WRoots2 = 0 ∧ dynkinT2 d5WRoots2 = 2 ∧ dynkinT3 d5WRoots2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [dynkinT1_eq_Z, hw_y]; norm_num
    · rw [dynkinT2_eq_Z, hw_t]; norm_num
    · rw [dynkinT3_eq_Z, hw_c]; norm_num
  have hc1_T : dynkinT1 EdgeAxes.copy1 = 2 ∧ dynkinT2 EdgeAxes.copy1 = 2 ∧ dynkinT3 EdgeAxes.copy1 = 2 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold dynkinT1; rw [hc1_y]; norm_num
    · exact hc1_t
    · rw [dynkinT3_eq_Z, hc1_c]; norm_num
  have hc3_T : dynkinT1 copyList3 = 6 ∧ dynkinT2 copyList3 = 6 ∧ dynkinT3 copyList3 = 6 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold dynkinT1; rw [hc3_y]; norm_num
    · exact hc3_t
    · rw [dynkinT3_eq_Z, hc3_c]; norm_num
  have hc4_T : dynkinT1 copyList4 = 8 ∧ dynkinT2 copyList4 = 8 ∧ dynkinT3 copyList4 = 8 := by
    refine ⟨?_, ?_, ?_⟩
    · unfold dynkinT1; rw [hc4_y]; norm_num
    · exact hc4_t
    · rw [dynkinT3_eq_Z, hc4_c]; norm_num
  have hcp4_T : dynkinT1 EdgeAxes.copy4 = 2 ∧ dynkinT2 EdgeAxes.copy4 = 2 ∧ dynkinT3 EdgeAxes.copy4 = 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [dynkinT1_eq_Z, hcp4_y]; norm_num
    · rw [dynkinT2_eq_Z, hcp4_t]; norm_num
    · rw [dynkinT3_eq_Z, hcp4_c]; norm_num
  have hx_T : dynkinT1 e8Exotic3x10 = 3 ∧ dynkinT2 e8Exotic3x10 = 3 ∧ dynkinT3 e8Exotic3x10 = 3 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [dynkinT1_eq_Z, hx_y]; norm_num
    · rw [dynkinT2_eq_Z, hx_t]; norm_num
    · rw [dynkinT3_eq_Z, hx_c]; norm_num
  have hH_all : ∀ n_H : Fin 7,
      (higgsDoubletRoots n_H.val).length = 2 * n_H.val ∧
      (∀ r ∈ higgsDoubletRoots n_H.val, r ∈ e8Roots) ∧
      dynkinT1 (higgsDoubletRoots n_H.val) = (3 / 10 : ℚ) * n_H.val ∧
      dynkinT2 (higgsDoubletRoots n_H.val) = (1 / 2 : ℚ) * n_H.val ∧
      dynkinT3 (higgsDoubletRoots n_H.val) = 0 := by
    intro n_H
    set S := higgsDoubletsPos6_W.take n_H.val
    have hS_len : S.length = n_H.val := by
      dsimp only [S]
      rw [List.length_take, higgsDoubletsPos6_W_len]
      omega
    have hS_props := higgsDoublets_flatMap_props S
      (fun r hr => higgsDoubletsPos6_W_spec r (mem_of_mem_take_local n_H.val higgsDoubletsPos6_W hr))
      (fun r hr => higgsDoubletsPos6_W_sub_e8 r (mem_of_mem_take_local n_H.val higgsDoubletsPos6_W hr))
    dsimp only at hS_props
    rcases hS_props with ⟨hlen, hmem, hY, hT, hC⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hlen.trans (by rw [hS_len])
    · intro r hr; exact hmem r hr
    · have hY' : ((higgsDoubletRoots n_H.val).map fun r => EdgeAxes.sixY r ^ 2).sum = 18 * (n_H.val : ℤ) :=
        calc ((higgsDoubletRoots n_H.val).map fun r => EdgeAxes.sixY r ^ 2).sum
            = 18 * (S.length : ℤ) := hY
          _ = 18 * (n_H.val : ℤ) := by rw [hS_len]
      rw [dynkinT1_eq_Z, hY']; push_cast; ring
    · have hT' : ((higgsDoubletRoots n_H.val).map fun r => EdgeAxes.twoT3 r ^ 2).sum = 2 * (n_H.val : ℤ) :=
        calc ((higgsDoubletRoots n_H.val).map fun r => EdgeAxes.twoT3 r ^ 2).sum
            = 2 * (S.length : ℤ) := hT
          _ = 2 * (n_H.val : ℤ) := by rw [hS_len]
      rw [dynkinT2_eq_Z, hT']; push_cast; ring
    · have hC' : ((higgsDoubletRoots n_H.val).map fun r => EdgeAxes.c1 r ^ 2).sum = 0 := hC
      rw [dynkinT3_eq_Z, hC']; norm_num
  have hb_3n : ∀ n_H : Fin 7,
      b1FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta1 3 n_H.val 0 ∧
      b2FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta2 3 n_H.val 0 ∧
      b3FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta3 3 0 := by
    intro n_H
    obtain ⟨_, _, hH1, hH2, hH3⟩ := hH_all n_H
    refine ⟨?_, ?_, ?_⟩
    · unfold b1FromRoots beta1
      rw [hc3_T.1, hH1]; ring
    · unfold b2FromRoots beta2
      rw [hw_T.2.1, hc3_T.2.1, hH2]; ring
    · unfold b3FromRoots beta3
      rw [hg_T.2.2, hc3_T.2.2, hH3]; ring
  have hH_one := hH_all ⟨1, by omega⟩
  have hb_31 :
      b1FromRoots copyList3 (higgsDoubletRoots 1) = 41 / 10 ∧
      b2FromRoots copyList3 (higgsDoubletRoots 1) = -19 / 6 ∧
      b3FromRoots copyList3 (higgsDoubletRoots 1) = -7 := by
    obtain ⟨hb1, hb2, hb3⟩ := hb_3n ⟨1, by omega⟩
    dsimp only at hb1 hb2 hb3
    rw [hb1, hb2, hb3]
    unfold beta1 beta2 beta3
    norm_num
  have hb_41 :
      b1FromRoots copyList4 (higgsDoubletRoots 1) = beta1 4 1 0 ∧
      b2FromRoots copyList4 (higgsDoubletRoots 1) = beta2 4 1 0 ∧
      b3FromRoots copyList4 (higgsDoubletRoots 1) = beta3 4 0 := by
    obtain ⟨_, _, hH1, hH2, hH3⟩ := hH_one
    refine ⟨?_, ?_, ?_⟩
    · unfold b1FromRoots beta1; rw [hc4_T.1, hH1]; norm_num
    · unfold b2FromRoots beta2; rw [hw_T.2.1, hc4_T.2.1, hH2]; norm_num
    · unfold b3FromRoots beta3; rw [hg_T.2.2, hc4_T.2.2, hH3]; norm_num
  have hb_51 :
      b1FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
        beta1 5 1 0 ∧
      b2FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
        beta2 5 1 0 ∧
      b3FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
        beta3 5 0 := by
    obtain ⟨_, _, hH1, hH2, hH3⟩ := hH_one
    have hT1 : dynkinT1 (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) = 10 := by
      rw [dynkinT1_append, dynkinT1_append, dynkinT1_map_neg, hc3_T.1, hcp4_T.1]; norm_num
    have hT2 : dynkinT2 (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) = 10 := by
      rw [dynkinT2_append, dynkinT2_append, dynkinT2_map_neg, hc3_T.2.1, hcp4_T.2.1]; norm_num
    have hT3 : dynkinT3 (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) = 10 := by
      rw [dynkinT3_append, dynkinT3_append, dynkinT3_map_neg, hc3_T.2.2, hcp4_T.2.2]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · unfold b1FromRoots beta1; rw [hT1, hH1]; norm_num
    · unfold b2FromRoots beta2; rw [hw_T.2.1, hT2, hH2]; norm_num
    · unfold b3FromRoots beta3; rw [hg_T.2.2, hT3, hH3]; norm_num
  have hb_27 :
      b1FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta1 3 1 3 ∧
      b2FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta2 3 1 3 ∧
      b3FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta3 3 3 := by
    obtain ⟨_, _, hH1, hH2, hH3⟩ := hH_one
    have hT1 : dynkinT1 (copyList3 ++ e8Exotic3x10) = 9 := by
      rw [dynkinT1_append, hc3_T.1, hx_T.1]; norm_num
    have hT2 : dynkinT2 (copyList3 ++ e8Exotic3x10) = 9 := by
      rw [dynkinT2_append, hc3_T.2.1, hx_T.2.1]; norm_num
    have hT3 : dynkinT3 (copyList3 ++ e8Exotic3x10) = 9 := by
      rw [dynkinT3_append, hc3_T.2.2, hx_T.2.2]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · unfold b1FromRoots beta1; rw [hT1, hH1]; norm_num
    · unfold b2FromRoots beta2; rw [hw_T.2.1, hT2, hH2]; norm_num
    · unfold b3FromRoots beta3; rw [hg_T.2.2, hT3, hH3]; norm_num
  exact ⟨he8_T,
    ⟨hg_len, d5GluonRoots6_sub_d5, d5GluonRoots6_sub_e8, hg_T⟩,
    ⟨hw_len, hw_d5, hw_e8, hw_T⟩,
    hc1_T, hc3_T, hc4_T,
    ⟨hx_len, fun r hr => ⟨e8Exotic3x10_sub_e8 r hr, hx_w78 r hr⟩, hx_T⟩,
    hH_all,
    ⟨hb_3n, hb_31, hb_41, hb_51, hb_27⟩⟩


/-! ### §3b Dimensionless RG Flow `x = alpha_GUT * t` and Universal QCD-Pole Invariant `23/134` -/

/-- Physical 1-loop running inverse coupling `alpha_i^{-1}(mu) = alpha_0^{-1} + (b_i / (2 * pi)) * log(mu_0 / mu)`
(`t = log(mu_0 / mu) / (2 * pi) >= 0` for `0 < mu <= mu_0`, `shape, not a result`). -/
noncomputable def invAlphaRG (a0 b mu mu0 : ℝ) : ℝ :=
  a0⁻¹ + (b / (2 * Real.pi)) * Real.log (mu0 / mu)

/-- Rational dimensionless-RG weak mixing angle `sin^2(theta_W)(x)` in `x = alpha_GUT * t` (`ℚ`). -/
def sin2_x (b1 b2 x : ℚ) : ℚ :=
  (3 + 3 * b2 * x) / (8 + (5 * b1 + 3 * b2) * x)

/-- Real dimensionless-RG weak mixing angle `sin^2(theta_W)(x)` in `x = alpha_GUT * t` (`ℝ`). -/
noncomputable def sin2_xR (b1 b2 x : ℝ) : ℝ :=
  (3 + 3 * b2 * x) / (8 + (5 * b1 + 3 * b2) * x)

lemma invAlphaRG_eq_mul (a0 b mu mu0 : ℝ) (ha0 : a0 ≠ 0) :
    invAlphaRG a0 b mu mu0 = a0⁻¹ * (1 + b * (a0 * (Real.log (mu0 / mu) / (2 * Real.pi)))) := by
  unfold invAlphaRG
  field_simp [ha0]

/-- Exact reduction of `alpha_2^{-1} / ((5/3) alpha_1^{-1} + alpha_2^{-1})` to `sin2_xR b1 b2 x`. -/
theorem invAlphaRG_sin2_eq_sin2_xR (a0 b1 b2 mu mu0 : ℝ) (ha0 : a0 ≠ 0) :
    let x := a0 * (Real.log (mu0 / mu) / (2 * Real.pi))
    let a1inv := invAlphaRG a0 b1 mu mu0
    let a2inv := invAlphaRG a0 b2 mu mu0
    ((5 / 3 : ℝ) * a1inv + a2inv ≠ 0 ↔ 8 + (5 * b1 + 3 * b2) * x ≠ 0) ∧
    (8 + (5 * b1 + 3 * b2) * x ≠ 0 →
      a2inv / ((5 / 3 : ℝ) * a1inv + a2inv) = sin2_xR b1 b2 x) := by
  intro x a1inv a2inv
  have ha1 : a1inv = a0⁻¹ * (1 + b1 * x) := invAlphaRG_eq_mul a0 b1 mu mu0 ha0
  have ha2 : a2inv = a0⁻¹ * (1 + b2 * x) := invAlphaRG_eq_mul a0 b2 mu mu0 ha0
  have hsum : (5 / 3 : ℝ) * a1inv + a2inv = (a0⁻¹ / 3) * (8 + (5 * b1 + 3 * b2) * x) := by
    rw [ha1, ha2]; ring
  have ha0i3 : a0⁻¹ / 3 ≠ 0 := div_ne_zero (inv_ne_zero ha0) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [hsum, mul_ne_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨ha0i3, h⟩⟩
  · intro hden
    rw [hsum, ha2]
    unfold sin2_xR
    field_simp [ha0, hden]

lemma sin2_x_SM (x : ℚ) (_hx : 16 + 22 * x ≠ 0) :
    sin2_x (41 / 10) (-19 / 6) x = (6 - 19 * x) / (16 + 22 * x) := by
  unfold sin2_x
  have hden : 8 + (5 * (41 / 10 : ℚ) + 3 * (-19 / 6)) * x = (16 + 22 * x) / 2 := by ring
  have hnum : 3 + 3 * (-19 / 6 : ℚ) * x = (6 - 19 * x) / 2 := by ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num)]

lemma sin2_xR_SM (x : ℝ) (_hx : 16 + 22 * x ≠ 0) :
    sin2_xR (41 / 10) (-19 / 6) x = (6 - 19 * x) / (16 + 22 * x) := by
  unfold sin2_xR
  have hden : 8 + (5 * (41 / 10 : ℝ) + 3 * (-19 / 6)) * x = (16 + 22 * x) / 2 := by ring
  have hnum : 3 + 3 * (-19 / 6 : ℝ) * x = (6 - 19 * x) / 2 := by ring
  rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num)]

/-- **Universal QCD-Pole Invariant (`shape, not a result`):**
For ANY `(b1, b2, b3) : ℚ` with `b3 < 0`, `b1 ≠ b2`, and `5 * b1 + 3 * b2 - 8 * b3 ≠ 0`,
setting `B := (b2 - b3) / (b1 - b2)`, `sin2_x b1 b2 (-1 / b3) = 3 * B / (5 + 8 * B)`. -/
theorem sin2_x_universal_QCD_pole_invariant (b1 b2 b3 : ℚ)
    (hb3 : b3 < 0) (hb12 : b1 ≠ b2) (hden : 5 * b1 + 3 * b2 - 8 * b3 ≠ 0) :
    let B := (b2 - b3) / (b1 - b2)
    5 + 8 * B ≠ 0 ∧
    8 + (5 * b1 + 3 * b2) * (-1 / b3) ≠ 0 ∧
    sin2_x b1 b2 (-1 / b3) = 3 * B / (5 + 8 * B) := by
  intro B
  have hb3_ne : b3 ≠ 0 := hb3.ne
  have hb12_sub : b1 - b2 ≠ 0 := sub_ne_zero.mpr hb12
  have h58 : 5 + 8 * B = (5 * b1 + 3 * b2 - 8 * b3) / (b1 - b2) := by
    dsimp only [B]; field_simp [hb12_sub]; ring
  have h58_ne : 5 + 8 * B ≠ 0 := by
    rw [h58]; exact div_ne_zero hden hb12_sub
  have hqcd_den : 8 + (5 * b1 + 3 * b2) * (-1 / b3) = -(5 * b1 + 3 * b2 - 8 * b3) / b3 := by
    field_simp [hb3_ne]; ring
  have hqcd_den_ne : 8 + (5 * b1 + 3 * b2) * (-1 / b3) ≠ 0 := by
    rw [hqcd_den]; exact div_ne_zero (neg_ne_zero.mpr hden) hb3_ne
  refine ⟨h58_ne, hqcd_den_ne, ?_⟩
  unfold sin2_x
  rw [div_eq_div_iff hqcd_den_ne h58_ne]
  dsimp only [B]
  field_simp [hb3_ne, hb12_sub]
  ring

/-- **Corollary Across All Complete `SO(10)`/`E_6` Extensions (`n_H = 1`):**
For ALL `(k_16, k_10) : ℚ` with `beta3 (3 + k_16) k_10 < 0`,
`sin2_x (beta1 (3 + k_16) 1 k_10) (beta2 (3 + k_16) 1 k_10) (-1 / beta3 (3 + k_16) k_10) = 23 / 134`,
verified explicitly at `x_QCD ∈ {1/7, 3/17, 3/13, 1/5}`. -/
theorem sin2_x_complete_extensions_pole_invariant :
    (∀ k_16 k_10 : ℚ, beta3 (3 + k_16) k_10 < 0 →
      sin2_x (beta1 (3 + k_16) 1 k_10) (beta2 (3 + k_16) 1 k_10) (-1 / beta3 (3 + k_16) k_10) = 23 / 134) ∧
    (-1 / beta3 3 0 = (1 / 7 : ℚ) ∧ sin2_x (beta1 3 1 0) (beta2 3 1 0) (1 / 7) = 23 / 134) ∧
    (-1 / beta3 4 0 = (3 / 17 : ℚ) ∧ sin2_x (beta1 4 1 0) (beta2 4 1 0) (3 / 17) = 23 / 134) ∧
    (-1 / beta3 5 0 = (3 / 13 : ℚ) ∧ sin2_x (beta1 5 1 0) (beta2 5 1 0) (3 / 13) = 23 / 134) ∧
    (-1 / beta3 3 3 = (1 / 5 : ℚ) ∧ sin2_x (beta1 3 1 3) (beta2 3 1 3) (1 / 5) = 23 / 134) := by
  have hall : ∀ k_16 k_10 : ℚ, beta3 (3 + k_16) k_10 < 0 →
      sin2_x (beta1 (3 + k_16) 1 k_10) (beta2 (3 + k_16) 1 k_10) (-1 / beta3 (3 + k_16) k_10) = 23 / 134 := by
    intro k_16 k_10 hk3
    have hb12 : beta1 (3 + k_16) 1 k_10 ≠ beta2 (3 + k_16) 1 k_10 := by
      intro heq
      have hdiff : beta1 (3 + k_16) 1 k_10 - beta2 (3 + k_16) 1 k_10 = 109 / 15 := by
        unfold beta1 beta2; ring
      rw [heq, sub_self] at hdiff
      norm_num at hdiff
    have hden : 5 * beta1 (3 + k_16) 1 k_10 + 3 * beta2 (3 + k_16) 1 k_10 -
        8 * beta3 (3 + k_16) k_10 ≠ 0 := by
      have hval : 5 * beta1 (3 + k_16) 1 k_10 + 3 * beta2 (3 + k_16) 1 k_10 -
          8 * beta3 (3 + k_16) k_10 = 67 := by
        unfold beta1 beta2 beta3; ring
      rw [hval]; norm_num
    have hinv := (sin2_x_universal_QCD_pole_invariant _ _ _ hk3 hb12 hden).2.2
    have hB : (beta2 (3 + k_16) 1 k_10 - beta3 (3 + k_16) k_10) /
        (beta1 (3 + k_16) 1 k_10 - beta2 (3 + k_16) 1 k_10) = 115 / 218 := by
      have hn : beta2 (3 + k_16) 1 k_10 - beta3 (3 + k_16) k_10 = 23 / 6 := by
        unfold beta2 beta3; ring
      have hd : beta1 (3 + k_16) 1 k_10 - beta2 (3 + k_16) 1 k_10 = 109 / 15 := by
        unfold beta1 beta2; ring
      rw [hn, hd]; norm_num
    rw [hinv, hB]; norm_num
  refine ⟨hall, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (simp only [sin2_x, beta1, beta2, beta3]; norm_num)


/-! ### §3c Exact `alpha_GUT` Scale-Generation Obstruction & 1-Loop `y_t = 0` Quartic Barrier -/

/-- **Exact RG Scaling Degeneracy (`alpha_GUT` unfixed, `shape, not a result`):**
Rescaling `(a0, mu) -> (c * a0, mu0 * (mu / mu0) ^ c⁻¹)` for ANY `c > 0` preserves `x = a0 * log(mu0 / mu) / (2 * pi)`,
every coupling ratio `alpha_i / alpha_j`, and `sin^2(theta_W)` identically. -/
theorem RG_scaling_degeneracy (a0 b1 b2 bi bj mu mu0 c : ℝ)
    (ha0 : 0 < a0) (hmu : 0 < mu) (hmu0 : 0 < mu0) (hc : 0 < c) :
    let a0' := c * a0
    let mu' := mu0 * (mu / mu0) ^ c⁻¹
    0 < a0' ∧ 0 < mu' ∧
    a0' * (Real.log (mu0 / mu') / (2 * Real.pi)) = a0 * (Real.log (mu0 / mu) / (2 * Real.pi)) ∧
    invAlphaRG a0' bi mu' mu0 = c⁻¹ * invAlphaRG a0 bi mu mu0 ∧
    (invAlphaRG a0' bi mu' mu0)⁻¹ / (invAlphaRG a0' bj mu' mu0)⁻¹ =
      (invAlphaRG a0 bi mu mu0)⁻¹ / (invAlphaRG a0 bj mu mu0)⁻¹ ∧
    invAlphaRG a0' b2 mu' mu0 / ((5 / 3 : ℝ) * invAlphaRG a0' b1 mu' mu0 + invAlphaRG a0' b2 mu' mu0) =
      invAlphaRG a0 b2 mu mu0 / ((5 / 3 : ℝ) * invAlphaRG a0 b1 mu mu0 + invAlphaRG a0 b2 mu mu0) := by
  intro a0' mu'
  have ha0' : 0 < a0' := mul_pos hc ha0
  have hq_pos : 0 < mu / mu0 := div_pos hmu hmu0
  have hrpow_pos : 0 < (mu / mu0) ^ c⁻¹ := Real.rpow_pos_of_pos hq_pos c⁻¹
  have hmu' : 0 < mu' := mul_pos hmu0 hrpow_pos
  have hlog : Real.log (mu0 / mu') = c⁻¹ * Real.log (mu0 / mu) := by
    have hdiv : mu0 / mu' = ((mu / mu0) ^ c⁻¹)⁻¹ := by
      dsimp only [mu']
      field_simp [hmu0.ne', hrpow_pos.ne']
    rw [hdiv, Real.log_inv, Real.log_rpow hq_pos, ← inv_div mu mu0, Real.log_inv]
    ring
  have hx : a0' * (Real.log (mu0 / mu') / (2 * Real.pi)) =
      a0 * (Real.log (mu0 / mu) / (2 * Real.pi)) := by
    dsimp only [a0']
    rw [hlog]
    field_simp [hc.ne']
  have hscale : ∀ b : ℝ, invAlphaRG a0' b mu' mu0 = c⁻¹ * invAlphaRG a0 b mu mu0 := by
    intro b
    unfold invAlphaRG
    dsimp only [a0']
    rw [hlog, mul_inv]
    ring
  refine ⟨ha0', hmu', hx, hscale bi, ?_, ?_⟩
  · rw [hscale bi, hscale bj, mul_inv, mul_inv, inv_inv]
    rw [mul_div_mul_left _ _ hc.ne']
  · rw [hscale b1, hscale b2]
    have hden : (5 / 3 : ℝ) * (c⁻¹ * invAlphaRG a0 b1 mu mu0) + c⁻¹ * invAlphaRG a0 b2 mu mu0 =
        c⁻¹ * ((5 / 3 : ℝ) * invAlphaRG a0 b1 mu mu0 + invAlphaRG a0 b2 mu mu0) := by ring
    rw [hden, mul_div_mul_left _ _ (inv_ne_zero hc.ne')]

/-- **Target `sin^2(theta_W)` Realizability and Multi-Scale Ambiguity:**
For ANY `s ∈ (23/134, 3/8)`, there exists a unique `x_* ∈ (0, 1/7)` solving `sin2_xR (41/10) (-19/6) x_* = s`,
and any two distinct couplings `a0_1 ≠ a0_2 > 0` realize `s` at distinct scales `mu_1 ≠ mu_2`. -/
theorem sin2_xR_SM_target_unique_and_scale_degeneracy (s : ℝ)
    (hs_lo : (23 / 134 : ℝ) < s) (hs_hi : s < 3 / 8) :
    (∃! x_star : ℝ, x_star ∈ Set.Ioo (0 : ℝ) (1 / 7) ∧ sin2_xR (41 / 10) (-19 / 6) x_star = s) ∧
    (∀ x_star mu0 a0_1 a0_2 : ℝ,
      x_star ∈ Set.Ioo (0 : ℝ) (1 / 7) → sin2_xR (41 / 10) (-19 / 6) x_star = s →
      0 < mu0 → 0 < a0_1 → 0 < a0_2 → a0_1 ≠ a0_2 →
      let mu_1 := mu0 * Real.exp (-2 * Real.pi * x_star / a0_1)
      let mu_2 := mu0 * Real.exp (-2 * Real.pi * x_star / a0_2)
      0 < mu_1 ∧ 0 < mu_2 ∧ mu_1 ≠ mu_2 ∧
      invAlphaRG a0_1 (-19 / 6) mu_1 mu0 /
          ((5 / 3 : ℝ) * invAlphaRG a0_1 (41 / 10) mu_1 mu0 + invAlphaRG a0_1 (-19 / 6) mu_1 mu0) = s ∧
      invAlphaRG a0_2 (-19 / 6) mu_2 mu0 /
          ((5 / 3 : ℝ) * invAlphaRG a0_2 (41 / 10) mu_2 mu0 + invAlphaRG a0_2 (-19 / 6) mu_2 mu0) = s) := by
  have hden_s : 0 < (19 : ℝ) + 22 * s := by linarith
  let x0 : ℝ := (6 - 16 * s) / (19 + 22 * s)
  have hx0_pos : 0 < x0 := div_pos (by linarith) hden_s
  have hx0_lt : x0 < 1 / 7 := by
    dsimp only [x0]
    rw [div_lt_div_iff₀ hden_s (by norm_num : (0 : ℝ) < 7)]
    linarith
  have hx0_den : (16 : ℝ) + 22 * x0 ≠ 0 := by linarith
  have hx0_val : sin2_xR (41 / 10) (-19 / 6) x0 = s := by
    rw [sin2_xR_SM x0 hx0_den]
    dsimp only [x0]
    field_simp [hden_s.ne']
    ring
  refine ⟨⟨x0, ⟨⟨hx0_pos, hx0_lt⟩, hx0_val⟩, ?_⟩, ?_⟩
  · intro x ⟨hxI, hxs⟩
    have hx_den : (16 : ℝ) + 22 * x ≠ 0 := by linarith [hxI.1]
    rw [sin2_xR_SM x hx_den] at hxs
    have hmul : 6 - 19 * x = s * (16 + 22 * x) := (div_eq_iff hx_den).mp hxs
    dsimp only [x0]
    field_simp [hden_s.ne']
    linarith
  · intro x_star mu0 a0_1 a0_2 hxI hxs hmu0 ha1 ha2 ha12 mu_1 mu_2
    have hmu1_pos : 0 < mu_1 := mul_pos hmu0 (Real.exp_pos _)
    have hmu2_pos : 0 < mu_2 := mul_pos hmu0 (Real.exp_pos _)
    have hmu_ne : mu_1 ≠ mu_2 := by
      intro heq
      dsimp only [mu_1, mu_2] at heq
      have hexp : Real.exp (-2 * Real.pi * x_star / a0_1) = Real.exp (-2 * Real.pi * x_star / a0_2) :=
        mul_left_cancel₀ hmu0.ne' heq
      have harg := Real.exp_injective hexp
      have hxpos : 0 < x_star := hxI.1
      have hpi : 0 < Real.pi := Real.pi_pos
      have hne0 : -2 * Real.pi * x_star ≠ 0 := by
        intro h0
        have : 0 < 2 * Real.pi * x_star := mul_pos (mul_pos (by norm_num) hpi) hxpos
        linarith
      have hinv : a0_1⁻¹ = a0_2⁻¹ := by
        have h1 : (-2 * Real.pi * x_star) * a0_1⁻¹ = (-2 * Real.pi * x_star) * a0_2⁻¹ := by
          simpa [div_eq_mul_inv] using harg
        exact mul_left_cancel₀ hne0 h1
      exact ha12 (inv_injective hinv)
    have hval_for : ∀ a0 : ℝ, 0 < a0 →
        let mu := mu0 * Real.exp (-2 * Real.pi * x_star / a0)
        invAlphaRG a0 (-19 / 6) mu mu0 /
            ((5 / 3 : ℝ) * invAlphaRG a0 (41 / 10) mu mu0 + invAlphaRG a0 (-19 / 6) mu mu0) = s := by
      intro a0 ha0 mu
      have hdiv_mu : mu0 / mu = Real.exp (2 * Real.pi * x_star / a0) := by
        dsimp only [mu]
        rw [div_mul_eq_div_div, div_self hmu0.ne', one_div, ← Real.exp_neg]
        congr 1; ring
      have hx_eq : a0 * (Real.log (mu0 / mu) / (2 * Real.pi)) = x_star := by
        rw [hdiv_mu, Real.log_exp]
        field_simp [ha0.ne', Real.pi_pos.ne']
      have hden_rg : 8 + (5 * (41 / 10 : ℝ) + 3 * (-19 / 6)) *
          (a0 * (Real.log (mu0 / mu) / (2 * Real.pi))) ≠ 0 := by
        rw [hx_eq]
        have hlin : (8 : ℝ) + (5 * (41 / 10 : ℝ) + 3 * (-19 / 6)) * x_star = 8 + 11 * x_star := by ring
        rw [hlin]
        linarith [hxI.1]
      have hred := (invAlphaRG_sin2_eq_sin2_xR a0 (41 / 10) (-19 / 6) mu mu0 ha0.ne').2 hden_rg
      rw [hx_eq, hxs] at hred
      exact hred
    exact ⟨hmu1_pos, hmu2_pos, hmu_ne, hval_for a0_1 ha1, hval_for a0_2 ha2⟩

/-- Scaled 1-loop `y_t = 0` quartic beta function `tilde_beta_lambda(lam, x)` at `(b1, b2) = (41/10, -19/6)`. -/
noncomputable def tildeBetaLam (lam x : ℝ) : ℝ :=
  24 * lam ^ 2 -
    ((9 / 5 : ℝ) / (1 + (41 / 10 : ℝ) * x) + 9 / (1 - (19 / 6 : ℝ) * x)) * lam +
    (27 / 200 : ℝ) / (1 + (41 / 10 : ℝ) * x) ^ 2 +
    (9 / 20 : ℝ) / ((1 + (41 / 10 : ℝ) * x) * (1 - (19 / 6 : ℝ) * x)) +
    (9 / 8 : ℝ) / (1 - (19 / 6 : ℝ) * x) ^ 2

private lemma tildeBetaLam_half_pos (x : ℝ) (hx0 : 0 ≤ x) (hx7 : x ≤ 1 / 7) :
    0 < tildeBetaLam (1 / 2) x := by
  set d1 : ℝ := 1 + (41 / 10 : ℝ) * x with hd1_def
  set d2 : ℝ := 1 - (19 / 6 : ℝ) * x with hd2_def
  have hd1 : d1 ≠ 0 := by dsimp only [d1]; linarith
  have hd2 : d2 ≠ 0 := by dsimp only [d2]; linarith
  set p1 : ℝ := 1 / d1
  set p2 : ℝ := 1 / d2
  have hid : tildeBetaLam (1 / 2) x =
      (9 / 8 : ℝ) * (p2 - 2 + p1 / 5) ^ 2 + (3 / 2 : ℝ) + (9 / 100 : ℝ) * p1 ^ 2 := by
    unfold tildeBetaLam
    rw [← hd1_def, ← hd2_def]
    dsimp only [p1, p2]
    first | (field_simp [hd1, hd2]; done) | (field_simp [hd1, hd2]; ring)
  rw [hid]
  have hs1 : 0 ≤ (9 / 8 : ℝ) * (p2 - 2 + p1 / 5) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hs2 : 0 ≤ (9 / 100 : ℝ) * p1 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

private lemma tildeBetaLam_fifth_pos (x : ℝ) (hx0 : 0 ≤ x) (hx7 : x ≤ 1 / 7) :
    0 < tildeBetaLam (1 / 5) x := by
  set d1 : ℝ := 1 + (41 / 10 : ℝ) * x with hd1_def
  set d2 : ℝ := 1 - (19 / 6 : ℝ) * x with hd2_def
  have hd1 : d1 ≠ 0 := by dsimp only [d1]; linarith
  have hd2 : d2 ≠ 0 := by dsimp only [d2]; linarith
  set p1 : ℝ := 1 / d1
  set p2 : ℝ := 1 / d2
  have hid : tildeBetaLam (1 / 5) x =
      (9 / 8 : ℝ) * (p2 - 4 / 5 + p1 / 5) ^ 2 + (6 / 25 : ℝ) + (9 / 100 : ℝ) * p1 ^ 2 := by
    unfold tildeBetaLam
    rw [← hd1_def, ← hd2_def]
    dsimp only [p1, p2]
    first | (field_simp [hd1, hd2]; done) | (field_simp [hd1, hd2]; ring)
  rw [hid]
  have hs1 : 0 ≤ (9 / 8 : ℝ) * (p2 - 4 / 5 + p1 / 5) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hs2 : 0 ≤ (9 / 100 : ℝ) * p1 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

private lemma tildeBetaLam_upper_split (u x p1max p2max qmax : ℝ)
    (hx0 : 0 ≤ x) (hx7 : x ≤ 1 / 7) (hu0 : 0 ≤ u)
    (hp1 : (1 : ℝ) / (1 + (41 / 10 : ℝ) * x) ≤ p1max)
    (hp2 : (1 : ℝ) / (1 - (19 / 6 : ℝ) * x) ≤ p2max)
    (hq : 24 * u ^ 2 - 10 * u ≤ qmax) :
    tildeBetaLam u x ≤
      qmax + (27 / 200 : ℝ) * p1max ^ 2 + (9 / 20 : ℝ) * (p1max * p2max) +
        (9 / 8 : ℝ) / (1 - (19 / 6 : ℝ) * x) ^ 2 := by
  have hd1_pos : (0 : ℝ) < 1 + (41 / 10 : ℝ) * x := by linarith
  have hd1_le : 1 + (41 / 10 : ℝ) * x ≤ 111 / 70 := by linarith
  have hd2_pos : (0 : ℝ) < 1 - (19 / 6 : ℝ) * x := by linarith
  have hd2_le : 1 - (19 / 6 : ℝ) * x ≤ 1 := by linarith
  set p1 : ℝ := (1 : ℝ) / (1 + (41 / 10 : ℝ) * x)
  set p2 : ℝ := (1 : ℝ) / (1 - (19 / 6 : ℝ) * x)
  have hp1_nonneg : 0 ≤ p1 := div_nonneg zero_le_one hd1_pos.le
  have hp2_nonneg : 0 ≤ p2 := div_nonneg zero_le_one hd2_pos.le
  have hp1_lb : (70 / 111 : ℝ) ≤ p1 := (le_div_iff₀ hd1_pos).mpr (by linarith)
  have hp2_lb : (1 : ℝ) ≤ p2 := (le_div_iff₀ hd2_pos).mpr (by linarith)
  have hA_lb : (10 : ℝ) ≤ (9 / 5 : ℝ) * p1 + 9 * p2 := by linarith
  have hquad_le : 24 * u ^ 2 - ((9 / 5 : ℝ) * p1 + 9 * p2) * u ≤ qmax := by nlinarith
  have hp1_sq : p1 ^ 2 ≤ p1max ^ 2 := by nlinarith
  have hmid : p1 * p2 ≤ p1max * p2max := by nlinarith
  have hrew : tildeBetaLam u x =
      (24 * u ^ 2 - ((9 / 5 : ℝ) * p1 + 9 * p2) * u) +
      (27 / 200 : ℝ) * p1 ^ 2 + (9 / 20 : ℝ) * (p1 * p2) +
      (9 / 8 : ℝ) / (1 - (19 / 6 : ℝ) * x) ^ 2 := by
    unfold tildeBetaLam
    dsimp only [p1, p2]
    field_simp [hd1_pos.ne', hd2_pos.ne']
  rw [hrew]
  linarith

private lemma barrier_lower_bound
    (lam : ℝ → ℝ) (a b U M L : ℝ)
    (hab : a ≤ b) (hb7 : b ≤ 1 / 7) (hM0 : 0 ≤ M)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x)
    (hUa : lam a ≤ U) (hLa : L < lam a) (hL0 : 0 ≤ L)
    (hquad : ∀ u x : ℝ, 0 ≤ u → u ≤ U → x ∈ Set.Icc a b →
      tildeBetaLam u x ≤ M + (9 / 8 : ℝ) / (1 - (19 / 6 : ℝ) * x) ^ 2)
    (hUpos : ∀ x ∈ Set.Icc a b, 0 < tildeBetaLam U x)
    (hdrop : (1 / 2 : ℝ) * (M * (b - a) +
      (9 / 8 : ℝ) * (b / (1 - (19 / 6 : ℝ) * b) - a / (1 - (19 / 6 : ℝ) * a))) < lam a - L) :
    ∀ x ∈ Set.Icc a b, L < lam x ∧ lam x ≤ U := by
  have hleU : ∀ x ∈ Set.Icc a b, lam x ≤ U := by
    intro x1 hx1
    by_contra hlt
    push Not at hlt
    let S : Set ℝ := {x ∈ Set.Icc a x1 | lam x ≤ U}
    have hSne : S.Nonempty := ⟨a, ⟨le_rfl, hx1.1⟩, hUa⟩
    have hSbdd : BddAbove S := ⟨x1, fun _ hy => hy.1.2⟩
    set x0 : ℝ := sSup S
    have hax0 : a ≤ x0 := le_csSup hSbdd ⟨⟨le_rfl, hx1.1⟩, hUa⟩
    have hx0x1 : x0 ≤ x1 := csSup_le hSne fun _ hy => hy.1.2
    have hx0Icc : x0 ∈ Set.Icc a b := ⟨hax0, hx0x1.trans hx1.2⟩
    have hx0_le : lam x0 ≤ U := by
      by_contra hgt
      push Not at hgt
      have hcont := (hderiv x0 hx0Icc).continuousAt
      have hev := hcont.eventually (lt_mem_nhds hgt)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hex : ∃ y ∈ S, x0 - δ < y := by
        by_contra hno
        push Not at hno
        have hle : x0 ≤ x0 - δ := csSup_le hSne hno
        linarith
      obtain ⟨y, hyS, hy_gt⟩ := hex
      have hy_le : y ≤ x0 := le_csSup hSbdd hyS
      have hdist : dist y x0 < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hy_lt : U < lam y := hball hdist
      linarith [hyS.2]
    have hx0_lt_x1 : x0 < x1 := lt_of_le_of_ne hx0x1 (fun h => by rw [h] at hx0_le; linarith)
    have hx0_eq : lam x0 = U := by
      refine le_antisymm hx0_le ?_
      by_contra hlt0
      push Not at hlt0
      have hcont := (hderiv x0 hx0Icc).continuousAt
      have hev := hcont.eventually (Ioo_mem_nhds (by linarith : lam x0 - 1 < lam x0) hlt0)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      set y : ℝ := x0 + min (δ / 2) ((x1 - x0) / 2)
      have hm_pos : 0 < min (δ / 2) ((x1 - x0) / 2) := lt_min (by linarith) (by linarith)
      have hy_gt : x0 < y := by dsimp only [y]; linarith
      have hy_le_x1 : y ≤ x1 := by
        have hm := min_le_right (δ / 2) ((x1 - x0) / 2)
        dsimp only [y]; linarith
      have hdist : dist y x0 < δ := by
        have hm := min_le_left (δ / 2) ((x1 - x0) / 2)
        dsimp only [y]
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hyU : lam y < U := (hball hdist).2
      have hyS : y ∈ S := ⟨⟨hax0.trans hy_gt.le, hy_le_x1⟩, hyU.le⟩
      have hyle := le_csSup hSbdd hyS
      linarith
    have hder0 : HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam U x0) x0 := by
      simpa only [hx0_eq] using hderiv x0 hx0Icc
    have hdneg : -(1 / 2 : ℝ) * tildeBetaLam U x0 < 0 := by
      have hp := hUpos x0 hx0Icc
      linarith
    have hslope := hder0.tendsto_slope_zero_right
    have hev := hslope.eventually
      (Ioo_mem_nhds (by linarith : -(1 / 2 : ℝ) * tildeBetaLam U x0 - 1 < -(1 / 2 : ℝ) * tildeBetaLam U x0) hdneg)
    rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev with ⟨δ, hδ, hsub⟩
    have hδpos : 0 < δ := hδ
    set t : ℝ := min (δ / 2) ((x1 - x0) / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
    have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hneg_slope : t⁻¹ • (lam (x0 + t) - lam x0) < 0 := (hsub ⟨ht_pos, ht_lt⟩).2
    rw [smul_eq_mul, hx0_eq] at hneg_slope
    have hlam_lt : lam (x0 + t) < U := by
      have ht_inv : 0 < t⁻¹ := inv_pos.mpr ht_pos
      have hmul : lam (x0 + t) - U < 0 := by nlinarith
      linarith
    have hy_le_x1 : x0 + t ≤ x1 := by
      have hm := min_le_right (δ / 2) ((x1 - x0) / 2)
      linarith
    have hyS : x0 + t ∈ S := ⟨⟨by linarith, hy_le_x1⟩, hlam_lt.le⟩
    have hyle := le_csSup hSbdd hyS
    linarith
  refine fun x hx => ⟨?_, hleU x hx⟩
  by_contra hnot
  push Not at hnot
  let T : Set ℝ := {t ∈ Set.Icc a b | lam t ≤ L}
  have hTne : T.Nonempty := ⟨x, hx, hnot⟩
  have hTbdd : BddBelow T := ⟨a, fun _ ht => ht.1.1⟩
  set x0 : ℝ := sInf T
  have hax0 : a ≤ x0 := le_csInf hTne fun _ ht => ht.1.1
  have hx0b : x0 ≤ b := le_trans (csInf_le hTbdd ⟨hx, hnot⟩) hx.2
  have hx0Icc : x0 ∈ Set.Icc a b := ⟨hax0, hx0b⟩
  have hx0_le : lam x0 ≤ L := by
    by_contra hgt
    push Not at hgt
    have hcont := (hderiv x0 hx0Icc).continuousAt
    have hev := hcont.eventually (lt_mem_nhds hgt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hex : ∃ y ∈ T, y < x0 + δ := by
      by_contra hno
      push Not at hno
      have hle : x0 + δ ≤ x0 := le_csInf hTne hno
      linarith
    obtain ⟨y, hyT, hy_lt⟩ := hex
    have hy_ge : x0 ≤ y := csInf_le hTbdd hyT
    have hdist : dist y x0 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hy_gt : L < lam y := hball hdist
    linarith [hyT.2]
  have hax0_lt : a < x0 := lt_of_le_of_ne hax0 (fun h => by rw [← h] at hx0_le; linarith)
  have hpos_below : ∀ y ∈ Set.Ico a x0, L < lam y := by
    intro y ⟨hya, hyx0⟩
    by_contra hyle
    push Not at hyle
    have hyT : y ∈ T := ⟨⟨hya, hyx0.le.trans hx0b⟩, hyle⟩
    have hx0_le_y : x0 ≤ y := csInf_le hTbdd hyT
    linarith
  have hx0_ge : L ≤ lam x0 := by
    by_contra hlt0
    push Not at hlt0
    have hcont := (hderiv x0 hx0Icc).continuousAt
    have hev := hcont.eventually (Ioo_mem_nhds (by linarith : lam x0 - 1 < lam x0) hlt0)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set y : ℝ := max a (x0 - δ / 2)
    have hy_lt : y < x0 := max_lt hax0_lt (by linarith)
    have hya : a ≤ y := le_max_left _ _
    have hdist : dist y x0 < δ := by
      have hy_ge : x0 - δ / 2 ≤ y := le_max_right _ _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hy_lam : lam y < L := (hball hdist).2
    have hy_above := hpos_below y ⟨hya, hy_lt⟩
    linarith
  have hx0_eq : lam x0 = L := le_antisymm hx0_le hx0_ge
  let F : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (M * t + (9 / 8 : ℝ) * (t / (1 - (19 / 6 : ℝ) * t)))
  have hden_pos : ∀ t ∈ Set.Icc a b, 0 < 1 - (19 / 6 : ℝ) * t := fun t ht => by
    have ht7 : t ≤ 1 / 7 := ht.2.trans hb7
    linarith
  have hF_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt F ((1 / 2 : ℝ) * (M + (9 / 8 : ℝ) / (1 - (19 / 6 : ℝ) * t) ^ 2)) t := by
    intro t ht
    have hd := hden_pos t ht
    have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have hlin : HasDerivAt (fun u : ℝ => 1 - (19 / 6 : ℝ) * u) (-(19 / 6 : ℝ)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hid.const_mul (19 / 6 : ℝ))
    have hq : HasDerivAt (fun u : ℝ => u / (1 - (19 / 6 : ℝ) * u))
        ((1 * (1 - (19 / 6 : ℝ) * t) - t * (-(19 / 6 : ℝ))) / (1 - (19 / 6 : ℝ) * t) ^ 2) t :=
      hid.fun_div hlin hd.ne'
    have hq' : HasDerivAt (fun u : ℝ => u / (1 - (19 / 6 : ℝ) * u))
        (1 / (1 - (19 / 6 : ℝ) * t) ^ 2) t := by
      refine hq.congr_deriv ?_
      ring
    have hsum : HasDerivAt (fun u : ℝ => M * u + (9 / 8 : ℝ) * (u / (1 - (19 / 6 : ℝ) * u)))
        (M + (9 / 8 : ℝ) / (1 - (19 / 6 : ℝ) * t) ^ 2) t := by
      refine ((hid.const_mul M).fun_add (hq'.const_mul (9 / 8 : ℝ))).congr_deriv ?_
      ring
    simpa [F] using hsum.const_mul (1 / 2 : ℝ)
  let G : ℝ → ℝ := fun t => lam t + F t
  have hG_deriv : ∀ t ∈ Set.Icc a x0,
      HasDerivAt G (-(1 / 2 : ℝ) * tildeBetaLam (lam t) t +
        (1 / 2 : ℝ) * (M + (9 / 8 : ℝ) / (1 - (19 / 6 : ℝ) * t) ^ 2)) t := by
    intro t ht
    have ht_ab : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hx0b⟩
    exact (hderiv t ht_ab).fun_add (hF_deriv t ht_ab)
  have hG_cont : ContinuousOn G (Set.Icc a x0) := fun t ht =>
    (hG_deriv t ht).continuousAt.continuousWithinAt
  have hG_diff : DifferentiableOn ℝ G (interior (Set.Icc a x0)) := fun t ht => by
    rw [interior_Icc] at ht
    exact (hG_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hG_mono : MonotoneOn G (Set.Icc a x0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a x0) hG_cont hG_diff fun t ht => ?_
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Set.Icc a x0 := ⟨ht.1.le, ht.2.le⟩
    have ht_ab : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le.trans hx0b⟩
    rw [(hG_deriv t ht_icc).deriv]
    have hlam_ge0 : 0 ≤ lam t := by
      have hlam_gt : L < lam t := hpos_below t ⟨ht.1.le, ht.2⟩
      linarith
    have hlam_leU : lam t ≤ U := hleU t ht_ab
    have htb := hquad (lam t) t hlam_ge0 hlam_leU ht_ab
    linarith
  have hGa_le_Gx0 : G a ≤ G x0 := hG_mono ⟨le_rfl, hax0_lt.le⟩ ⟨hax0_lt.le, le_rfl⟩ hax0_lt.le
  have hFx0_le_Fb : F x0 ≤ F b := by
    have hdx0 := hden_pos x0 hx0Icc
    have hdb := hden_pos b ⟨hab, le_rfl⟩
    have hratio : x0 / (1 - (19 / 6 : ℝ) * x0) ≤ b / (1 - (19 / 6 : ℝ) * b) := by
      rw [div_le_div_iff₀ hdx0 hdb]
      nlinarith
    dsimp only [F]
    nlinarith
  have hsub1 : lam a - L ≤ F x0 - F a := by
    dsimp only [G] at hGa_le_Gx0
    linarith
  have hsub2 : F b - F a < lam a - L := by
    dsimp only [F]
    linarith
  linarith

/-- **1-Loop `y_t = 0` Quartic Non-Crossing Theorem (`shape, not a result`):**
Certifies `tildeBetaLam (1/2) 0 = 231/100` and `tildeBetaLam (1/5) 0 = 51/100`,
and proves via an exact monotone barrier that any RG solution `lam` on `[0, 1/7]`
starting from `lam 0 = 1/2` or `lam 0 = 1/5` stays strictly positive on all of `[0, 1/7]`. -/
theorem tildeBetaLam_no_zero_crossing :
    (tildeBetaLam (1 / 2 : ℝ) 0 = 231 / 100 ∧ tildeBetaLam (1 / 5 : ℝ) 0 = 51 / 100) ∧
    (∀ lam : ℝ → ℝ, lam 0 = 1 / 2 →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x) →
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), 0 < lam x ∧ lam x ≤ 1 / 2) ∧
    (∀ lam : ℝ → ℝ, lam 0 = 1 / 5 →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x) →
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), 0 < lam x ∧ lam x ≤ 1 / 5) := by
  have h0_vals : tildeBetaLam (1 / 2 : ℝ) 0 = 231 / 100 ∧ tildeBetaLam (1 / 5 : ℝ) 0 = 51 / 100 := by
    constructor <;> (unfold tildeBetaLam; norm_num)
  have h_half : ∀ lam : ℝ → ℝ, lam 0 = 1 / 2 →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x) →
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), 0 < lam x ∧ lam x ≤ 1 / 2 := by
    intro lam hlam0 hderiv
    let M0 : ℝ := 1 + (27 / 200 : ℝ) * 1 ^ 2 + (9 / 20 : ℝ) * (1 * (42 / 23))
    have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; norm_num
    have hUa0 : lam 0 ≤ 1 / 2 := by linarith
    have hLa0 : (0 : ℝ) < lam 0 := by linarith
    refine barrier_lower_bound lam 0 (1 / 7) (1 / 2) M0 0 (by norm_num) le_rfl
      hM0_nn hderiv hUa0 hLa0 le_rfl ?_ ?_ ?_
    · intro u x hu0 huU hx
      have hp1 : (1 : ℝ) / (1 + (41 / 10 : ℝ) * x) ≤ 1 :=
        (div_le_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.1])
      have hp2 : (1 : ℝ) / (1 - (19 / 6 : ℝ) * x) ≤ 42 / 23 :=
        (div_le_iff₀ (by linarith [hx.2])).mpr (by linarith [hx.2])
      have hq : 24 * u ^ 2 - 10 * u ≤ 1 := by
        have hfac : (2 * u - 1) * (12 * u + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      exact tildeBetaLam_upper_split u x 1 (42 / 23) 1 hx.1 hx.2 hu0 hp1 hp2 hq
    · intro x hx; exact tildeBetaLam_half_pos x hx.1 hx.2
    · dsimp only [M0]; rw [hlam0]; norm_num
  have h_fifth : ∀ lam : ℝ → ℝ, lam 0 = 1 / 5 →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x) →
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), 0 < lam x ∧ lam x ≤ 1 / 5 := by
    intro lam hlam0 hderiv
    let M1 : ℝ := 0 + (27 / 200 : ℝ) * 1 ^ 2 + (9 / 20 : ℝ) * (1 * (84 / 65))
    let M2 : ℝ := 0 + (27 / 200 : ℝ) * (140 / 181) ^ 2 + (9 / 20 : ℝ) * ((140 / 181) * (42 / 23))
    have hderiv1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 14),
        HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x := fun x hx =>
      hderiv x ⟨hx.1, hx.2.trans (by norm_num)⟩
    have hpart1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 14), (61 / 500 : ℝ) < lam x ∧ lam x ≤ 1 / 5 := by
      have hM1_nn : 0 ≤ M1 := by dsimp only [M1]; norm_num
      have hUa1 : lam 0 ≤ 1 / 5 := by linarith
      have hLa1 : (61 / 500 : ℝ) < lam 0 := by linarith
      refine barrier_lower_bound lam 0 (1 / 14) (1 / 5) M1 (61 / 500) (by norm_num)
        (by norm_num) hM1_nn hderiv1 hUa1 hLa1 (by norm_num) ?_ ?_ ?_
      · intro u x hu0 huU hx
        have hp1 : (1 : ℝ) / (1 + (41 / 10 : ℝ) * x) ≤ 1 :=
          (div_le_iff₀ (by linarith [hx.1])).mpr (by linarith [hx.1])
        have hp2 : (1 : ℝ) / (1 - (19 / 6 : ℝ) * x) ≤ 84 / 65 :=
          (div_le_iff₀ (by linarith [hx.2])).mpr (by linarith [hx.2])
        have hq : 24 * u ^ 2 - 10 * u ≤ 0 := by nlinarith
        exact tildeBetaLam_upper_split u x 1 (84 / 65) 0 hx.1 (hx.2.trans (by norm_num)) hu0 hp1 hp2 hq
      · intro x hx; exact tildeBetaLam_fifth_pos x hx.1 (hx.2.trans (by norm_num))
      · dsimp only [M1]; rw [hlam0]; norm_num
    have hmid := hpart1 (1 / 14) ⟨by norm_num, le_rfl⟩
    have hderiv2 : ∀ x ∈ Set.Icc (1 / 14 : ℝ) (1 / 7),
        HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x := fun x hx =>
      hderiv x ⟨(by norm_num : (0 : ℝ) ≤ 1 / 14).trans hx.1, hx.2⟩
    have hpart2 : ∀ x ∈ Set.Icc (1 / 14 : ℝ) (1 / 7), 0 < lam x ∧ lam x ≤ 1 / 5 := by
      have hM2_nn : 0 ≤ M2 := by dsimp only [M2]; norm_num
      have hLa2 : (0 : ℝ) < lam (1 / 14) := by linarith [hmid.1]
      refine barrier_lower_bound lam (1 / 14) (1 / 7) (1 / 5) M2 0 (by norm_num)
        le_rfl hM2_nn hderiv2 hmid.2 hLa2 le_rfl ?_ ?_ ?_
      · intro u x hu0 huU hx
        have hx0 : (0 : ℝ) ≤ x := (by norm_num : (0 : ℝ) ≤ 1 / 14).trans hx.1
        have hp1 : (1 : ℝ) / (1 + (41 / 10 : ℝ) * x) ≤ 140 / 181 :=
          (div_le_iff₀ (by linarith)).mpr (by linarith [hx.1])
        have hp2 : (1 : ℝ) / (1 - (19 / 6 : ℝ) * x) ≤ 42 / 23 :=
          (div_le_iff₀ (by linarith [hx.2])).mpr (by linarith [hx.2])
        have hq : 24 * u ^ 2 - 10 * u ≤ 0 := by nlinarith
        exact tildeBetaLam_upper_split u x (140 / 181) (42 / 23) 0 hx0 hx.2 hu0 hp1 hp2 hq
      · intro x hx; exact tildeBetaLam_fifth_pos x ((by norm_num : (0 : ℝ) ≤ 1 / 14).trans hx.1) hx.2
      · have hdrop2 : (1 / 2 : ℝ) * (M2 * (1 / 7 - 1 / 14) +
            (9 / 8 : ℝ) * ((1 / 7) / (1 - (19 / 6 : ℝ) * (1 / 7)) -
              (1 / 14) / (1 - (19 / 6 : ℝ) * (1 / 14)))) < 61 / 500 := by
          dsimp only [M2]; norm_num
        linarith [hmid.1]
    intro x hx
    by_cases hx_mid : x ≤ 1 / 14
    · have hp := hpart1 x ⟨hx.1, hx_mid⟩
      exact ⟨by linarith [hp.1], hp.2⟩
    · push Not at hx_mid
      exact hpart2 x ⟨hx_mid.le, hx.2⟩
  exact ⟨h0_vals, h_half, h_fifth⟩

/-- **Headline Theorem 3 (`E8_RootSummed_Betas_PoleInvariant_And_ScaleObstruction`, `shape, not a result`):**
Directly from `E_8` root lists (`d5GluonRoots6`, `d5WRoots2`, `copy1`, `copyList3`, `copyList4`, `higgsDoubletRoots`,
`e8Exotic3x10`, `e8Roots`), proves:
1. Root-summed Dynkin indices (`T(e8Roots) = (30, 30, 30)`, `T_3(d5GluonRoots6) = 3`, `T_2(d5WRoots2) = 2`,
   `T(copy1) = (2, 2, 2)`, `T(copyList3) = (6, 6, 6)`, `T(copyList4) = (8, 8, 8)`, `T(e8Exotic3x10) = (3, 3, 3)`,
   and `(3/10 * n_H, 1/2 * n_H, 0)` for all `n_H : Fin 7`) and exact 1-loop beta agreement `(b1FromRoots, b2FromRoots, b3FromRoots) = (beta1, beta2, beta3)`
   across `copyList3` (`n_H = 0..6`, yielding `(41/10, -19/6, -7)` at `n_H = 1`), `copyList4` (`n_H = 1`),
   `copyList3 ++ copy4 ++ copy4.map Neg.neg` (`n_H = 1`), and `copyList3 ++ e8Exotic3x10` (`n_H = 1`).
2. Dimensionless RG flow `sin2_xR b1 b2 x` at `x = a0 * log(mu0 / mu) / (2 * pi)` (for `a0 != 0`), with the SM reduction
   `(6 - 19 * x) / (16 + 22 * x)` stated in the headline theorem for `sin2_x` over `ℚ` (see `sin2_xR_SM` for the `ℝ` form);
   the universal QCD-pole invariant `sin2_x b1 b2 (-1 / b3) = 3 * B / (5 + 8 * B)` (`B = (b2 - b3) / (b1 - b2)`) for all
   `b3 < 0`, `b1 != b2`, `5 * b1 + 3 * b2 - 8 * b3 != 0`; and the exact value `23 / 134` for all `(k_16 k_10 : ℚ)` in
   `(beta1 (3 + k_16) 1 k_10, beta2 (3 + k_16) 1 k_10, beta3 (3 + k_16) k_10)` with `beta3 (3 + k_16) k_10 < 0`
   (complete `SO(10)`/`E_6` extensions with `n_H = 1`, including `x_QCD` in `{1/7, 3/17, 3/13, 1/5}`).
3. Exact `alpha_GUT` scale-generation obstruction: for all `0 < a0`, `0 < mu`, `0 < mu0`, `0 < c`, the rescaling
   `(a0, mu) -> (c * a0, mu0 * (mu / mu0) ^ c⁻¹)` preserves `x`, all coupling ratios `alpha_i / alpha_j`, and `sin^2(theta_W)`;
   any target `s in (23/134, 3/8)` determines a unique `x_* in (0, 1/7)` realized at distinct scales `mu_1 != mu_2` for any
   `a0_1 != a0_2 > 0`; and for `tildeBetaLam` (`tildeBetaLam (1/2) 0 = 231/100`, `tildeBetaLam (1/5) 0 = 51/100`), every
   `HasDerivAt` solution `lam` on `[0, 1/7]` with `lam 0 = 1/2` or `lam 0 = 1/5` satisfies `0 < lam x ∧ lam x ≤ lam 0`
   everywhere on `[0, 1/7]` (ODE existence is not proved in Lean). -/
theorem E8_RootSummed_Betas_PoleInvariant_And_ScaleObstruction :
    ((dynkinT1 e8Roots = 30 ∧ dynkinT2 e8Roots = 30 ∧ dynkinT3 e8Roots = 30) ∧
      (d5GluonRoots6.length = 6 ∧ (∀ r ∈ d5GluonRoots6, r ∈ d5RootsList) ∧
        (∀ r ∈ d5GluonRoots6, r ∈ e8Roots) ∧
        dynkinT1 d5GluonRoots6 = 0 ∧ dynkinT2 d5GluonRoots6 = 0 ∧ dynkinT3 d5GluonRoots6 = 3) ∧
      (d5WRoots2.length = 2 ∧ (∀ r ∈ d5WRoots2, r ∈ d5RootsList) ∧
        (∀ r ∈ d5WRoots2, r ∈ e8Roots) ∧
        dynkinT1 d5WRoots2 = 0 ∧ dynkinT2 d5WRoots2 = 2 ∧ dynkinT3 d5WRoots2 = 0) ∧
      (dynkinT1 EdgeAxes.copy1 = 2 ∧ dynkinT2 EdgeAxes.copy1 = 2 ∧ dynkinT3 EdgeAxes.copy1 = 2) ∧
      (dynkinT1 copyList3 = 6 ∧ dynkinT2 copyList3 = 6 ∧ dynkinT3 copyList3 = 6) ∧
      (dynkinT1 copyList4 = 8 ∧ dynkinT2 copyList4 = 8 ∧ dynkinT3 copyList4 = 8) ∧
      (e8Exotic3x10.length = 30 ∧ (∀ r ∈ e8Exotic3x10, r ∈ e8Roots ∧
          (WebMotion.pair8 r (Roof.node 6), WebMotion.pair8 r (Roof.node 7)) ∈ [(-1, 0), (1, -1), (0, 1)]) ∧
        dynkinT1 e8Exotic3x10 = 3 ∧ dynkinT2 e8Exotic3x10 = 3 ∧ dynkinT3 e8Exotic3x10 = 3) ∧
      (∀ n_H : Fin 7,
        (higgsDoubletRoots n_H.val).length = 2 * n_H.val ∧
        (∀ r ∈ higgsDoubletRoots n_H.val, r ∈ e8Roots) ∧
        dynkinT1 (higgsDoubletRoots n_H.val) = (3 / 10 : ℚ) * n_H.val ∧
        dynkinT2 (higgsDoubletRoots n_H.val) = (1 / 2 : ℚ) * n_H.val ∧
        dynkinT3 (higgsDoubletRoots n_H.val) = 0) ∧
      ((∀ n_H : Fin 7,
          b1FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta1 3 n_H.val 0 ∧
          b2FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta2 3 n_H.val 0 ∧
          b3FromRoots copyList3 (higgsDoubletRoots n_H.val) = beta3 3 0) ∧
        (b1FromRoots copyList3 (higgsDoubletRoots 1) = 41 / 10 ∧
          b2FromRoots copyList3 (higgsDoubletRoots 1) = -19 / 6 ∧
          b3FromRoots copyList3 (higgsDoubletRoots 1) = -7) ∧
        (b1FromRoots copyList4 (higgsDoubletRoots 1) = beta1 4 1 0 ∧
          b2FromRoots copyList4 (higgsDoubletRoots 1) = beta2 4 1 0 ∧
          b3FromRoots copyList4 (higgsDoubletRoots 1) = beta3 4 0) ∧
        (b1FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
            beta1 5 1 0 ∧
          b2FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
            beta2 5 1 0 ∧
          b3FromRoots (copyList3 ++ EdgeAxes.copy4 ++ EdgeAxes.copy4.map Neg.neg) (higgsDoubletRoots 1) =
            beta3 5 0) ∧
        (b1FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta1 3 1 3 ∧
          b2FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta2 3 1 3 ∧
          b3FromRoots (copyList3 ++ e8Exotic3x10) (higgsDoubletRoots 1) = beta3 3 3))) ∧
    ((∀ (a0 b1 b2 mu mu0 : ℝ), a0 ≠ 0 →
        let x := a0 * (Real.log (mu0 / mu) / (2 * Real.pi))
        let a1inv := invAlphaRG a0 b1 mu mu0
        let a2inv := invAlphaRG a0 b2 mu mu0
        ((5 / 3 : ℝ) * a1inv + a2inv ≠ 0 ↔ 8 + (5 * b1 + 3 * b2) * x ≠ 0) ∧
        (8 + (5 * b1 + 3 * b2) * x ≠ 0 →
          a2inv / ((5 / 3 : ℝ) * a1inv + a2inv) = sin2_xR b1 b2 x)) ∧
      (∀ x : ℚ, 16 + 22 * x ≠ 0 → sin2_x (41 / 10) (-19 / 6) x = (6 - 19 * x) / (16 + 22 * x)) ∧
      (∀ b1 b2 b3 : ℚ, b3 < 0 → b1 ≠ b2 → 5 * b1 + 3 * b2 - 8 * b3 ≠ 0 →
        let B := (b2 - b3) / (b1 - b2)
        5 + 8 * B ≠ 0 ∧ 8 + (5 * b1 + 3 * b2) * (-1 / b3) ≠ 0 ∧
        sin2_x b1 b2 (-1 / b3) = 3 * B / (5 + 8 * B)) ∧
      (∀ k_16 k_10 : ℚ, beta3 (3 + k_16) k_10 < 0 →
        sin2_x (beta1 (3 + k_16) 1 k_10) (beta2 (3 + k_16) 1 k_10) (-1 / beta3 (3 + k_16) k_10) = 23 / 134) ∧
      ((-1 / beta3 3 0 = (1 / 7 : ℚ) ∧ sin2_x (beta1 3 1 0) (beta2 3 1 0) (1 / 7) = 23 / 134) ∧
        (-1 / beta3 4 0 = (3 / 17 : ℚ) ∧ sin2_x (beta1 4 1 0) (beta2 4 1 0) (3 / 17) = 23 / 134) ∧
        (-1 / beta3 5 0 = (3 / 13 : ℚ) ∧ sin2_x (beta1 5 1 0) (beta2 5 1 0) (3 / 13) = 23 / 134) ∧
        (-1 / beta3 3 3 = (1 / 5 : ℚ) ∧ sin2_x (beta1 3 1 3) (beta2 3 1 3) (1 / 5) = 23 / 134))) ∧
    ((∀ a0 b1 b2 bi bj mu mu0 c : ℝ, 0 < a0 → 0 < mu → 0 < mu0 → 0 < c →
        let a0' := c * a0
        let mu' := mu0 * (mu / mu0) ^ c⁻¹
        0 < a0' ∧ 0 < mu' ∧
        a0' * (Real.log (mu0 / mu') / (2 * Real.pi)) = a0 * (Real.log (mu0 / mu) / (2 * Real.pi)) ∧
        invAlphaRG a0' bi mu' mu0 = c⁻¹ * invAlphaRG a0 bi mu mu0 ∧
        (invAlphaRG a0' bi mu' mu0)⁻¹ / (invAlphaRG a0' bj mu' mu0)⁻¹ =
          (invAlphaRG a0 bi mu mu0)⁻¹ / (invAlphaRG a0 bj mu mu0)⁻¹ ∧
        invAlphaRG a0' b2 mu' mu0 / ((5 / 3 : ℝ) * invAlphaRG a0' b1 mu' mu0 + invAlphaRG a0' b2 mu' mu0) =
          invAlphaRG a0 b2 mu mu0 / ((5 / 3 : ℝ) * invAlphaRG a0 b1 mu mu0 + invAlphaRG a0 b2 mu mu0)) ∧
      (∀ s : ℝ, (23 / 134 : ℝ) < s → s < 3 / 8 →
        (∃! x_star : ℝ, x_star ∈ Set.Ioo (0 : ℝ) (1 / 7) ∧ sin2_xR (41 / 10) (-19 / 6) x_star = s) ∧
        (∀ x_star mu0 a0_1 a0_2 : ℝ,
          x_star ∈ Set.Ioo (0 : ℝ) (1 / 7) → sin2_xR (41 / 10) (-19 / 6) x_star = s →
          0 < mu0 → 0 < a0_1 → 0 < a0_2 → a0_1 ≠ a0_2 →
          let mu_1 := mu0 * Real.exp (-2 * Real.pi * x_star / a0_1)
          let mu_2 := mu0 * Real.exp (-2 * Real.pi * x_star / a0_2)
          0 < mu_1 ∧ 0 < mu_2 ∧ mu_1 ≠ mu_2 ∧
          invAlphaRG a0_1 (-19 / 6) mu_1 mu0 /
              ((5 / 3 : ℝ) * invAlphaRG a0_1 (41 / 10) mu_1 mu0 + invAlphaRG a0_1 (-19 / 6) mu_1 mu0) = s ∧
          invAlphaRG a0_2 (-19 / 6) mu_2 mu0 /
              ((5 / 3 : ℝ) * invAlphaRG a0_2 (41 / 10) mu_2 mu0 + invAlphaRG a0_2 (-19 / 6) mu_2 mu0) = s)) ∧
      ((tildeBetaLam (1 / 2 : ℝ) 0 = 231 / 100 ∧ tildeBetaLam (1 / 5 : ℝ) 0 = 51 / 100) ∧
        (∀ lam : ℝ → ℝ, lam 0 = 1 / 2 →
          (∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x) →
          ∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), 0 < lam x ∧ lam x ≤ 1 / 2) ∧
        (∀ lam : ℝ → ℝ, lam 0 = 1 / 5 →
          (∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), HasDerivAt lam (-(1 / 2 : ℝ) * tildeBetaLam (lam x) x) x) →
          ∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), 0 < lam x ∧ lam x ≤ 1 / 5))) := by
  exact ⟨E8_rootSummed_dynkin_and_betas,
    ⟨fun a0 b1 b2 mu mu0 ha0 => invAlphaRG_sin2_eq_sin2_xR a0 b1 b2 mu mu0 ha0,
      sin2_x_SM,
      sin2_x_universal_QCD_pole_invariant,
      sin2_x_complete_extensions_pole_invariant.1,
      sin2_x_complete_extensions_pole_invariant.2⟩,
    ⟨RG_scaling_degeneracy,
      fun s hsl hsh => sin2_xR_SM_target_unique_and_scale_degeneracy s hsl hsh,
      tildeBetaLam_no_zero_crossing⟩⟩



/-! ## Axiom verification -/

#print axioms WeinbergAngle_ThreeEighths_AcrossE8_And_OneLoopBetas
#print axioms E8_RootSummed_Betas_PoleInvariant_And_ScaleObstruction

end Physics.Particles.WeinbergAngle
