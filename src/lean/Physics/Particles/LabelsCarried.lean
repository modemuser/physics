import Mathlib
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.CountsOfARoot
import Physics.Tick.ClassesInTheTicksFrame

/-!
# Labels Carried Between Frames (`LabelsCarried`)

**Records:** CRY-1642
**Shows:**
- Proves the main results (gNMat_eq_gNTab, reflE8_preserves_E8, reflE8_sq, gNMat_preserves_E8, y5Direct6_eq, gNMulV8_eq, gN_all_240_fast, reflE8_mulVec_inv) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.LabelsCarried

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.CountsOfARoot
open Physics.Tick.ClassesInTheTicksFrame

/-- Bourbaki simple reflection matrix `s_k` (`k : Fin 8`, i.e., Bourbaki nodes `1..8`). -/
def reflE8 (k : Fin 8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then E8 k j else 0)

/-- Explicit `33`-reflection Weyl word carrying tick-frame labels (`r`) to old labels (`gN *ᵥ r`). -/
def gNWord : List (Fin 8) :=
  [3, 0, 2, 1, 3, 4, 5, 6, 7,
   2, 3, 0, 2, 1, 3, 4, 5, 6,
   2, 3, 0, 2, 1, 3, 4, 5,
   3, 0, 2, 1, 3, 4, 3]

/-- Matrix of the Weyl word `gNWord` (`word(L)` applies the first entry on the right). -/
def gNMat : Mat8 :=
  gNWord.foldl (fun acc k => reflE8 k * acc) 1

private def gNTab : Mat8 :=
  !![-1, -1,  1,  0,  0,  0,  1,  0;
     -2, -1,  1,  0,  0,  1,  0,  1;
     -2, -2,  1,  0,  1,  0,  1,  1;
     -4, -3,  2,  0,  1,  1,  1,  1;
     -3, -2,  2, -1,  1,  1,  1,  1;
     -2, -1,  1, -1,  1,  1,  1,  0;
     -1, -1,  1, -1,  1,  1,  0,  0;
     -1,  0,  1, -1,  1,  0,  0,  0]

private lemma gNMat_eq_gNTab : gNMat = gNTab := by
  decide +kernel

private lemma reflE8_preserves_E8 (k : Fin 8) :
    (reflE8 k)ᵀ * E8 * reflE8 k = E8 := by
  fin_cases k <;> decide +kernel

private lemma reflE8_sq (k : Fin 8) : reflE8 k * reflE8 k = 1 := by
  fin_cases k <;> decide +kernel

private lemma gNMat_preserves_E8 : gNMatᵀ * E8 * gNMat = E8 := by
  have hfold : ∀ (w : List (Fin 8)) (A : Mat8),
      Aᵀ * E8 * A = E8 →
      let B := w.foldl (fun acc k => reflE8 k * acc) A
      Bᵀ * E8 * B = E8 := by
    intro w
    induction w with
    | nil => intro A hA; exact hA
    | cons k ks ih =>
      intro A hA
      apply ih
      rw [Matrix.transpose_mul]
      calc (Aᵀ * (reflE8 k)ᵀ) * E8 * (reflE8 k * A)
          = Aᵀ * ((reflE8 k)ᵀ * E8 * reflE8 k) * A := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * E8 * A := by rw [reflE8_preserves_E8]
        _ = E8 := hA
  exact hfold gNWord 1 (by simp)

/-- Old-label scaled hypercharge `6 * oldY r' = 6 * r' 4 - 5 * r' 3`. -/
def sixOldY (r' : Vec8) : ℤ := 6 * r' 4 - 5 * r' 3

/-- Old-label weak isospin doubled `2 * oldT3 r' = (E8 *ᵥ r') 1` (`p_2`). -/
def twoOldT3 (r' : Vec8) : ℤ := (E8 *ᵥ r') 1

/-- Old-label `SU(3)` colour weight `(p_1, p_3) = ((E8 *ᵥ r') 0, (E8 *ᵥ r') 2)`. -/
def oldColour (r' : Vec8) : ℤ × ℤ := ((E8 *ᵥ r') 0, (E8 *ᵥ r') 2)

private def y5Direct6 (u : V8) : Fin 5 → ℤ
  | 0 => -u.x0 + u.x1 + 4 * u.x2 - 2 * u.x3 - 3 * u.x4 + 2 * u.x5 + 2 * u.x6 - 3 * u.x7
  | 1 => -u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 2 => 4 * u.x0 + u.x1 - u.x2 - 2 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 + 2 * u.x7
  | 3 => -u.x0 + u.x1 - u.x2 + 3 * u.x3 - 3 * u.x4 + 2 * u.x5 - 3 * u.x6 + 2 * u.x7
  | 4 => -u.x0 - 4 * u.x1 - u.x2 + 3 * u.x3 + 2 * u.x4 - 3 * u.x5 + 2 * u.x6 - 3 * u.x7

private lemma y5Direct6_eq (r : Vec8) (i : Fin 5) : y5Direct6 (toV8 r) i = y5 r i := by
  have hc : ∀ j : Fin 8, (E8 *ᵥ c5Tick i) j =
      match i with
      | 0 => (![-1, 1, 4, -2, -3, 2, 2, -3] : Vec8) j
      | 1 => (![-1, 1, -1, -2, 2, 2, -3, 2] : Vec8) j
      | 2 => (![4, 1, -1, -2, 2, -3, 2, 2] : Vec8) j
      | 3 => (![-1, 1, -1, 3, -3, 2, -3, 2] : Vec8) j
      | 4 => (![-1, -4, -1, 3, 2, -3, 2, -3] : Vec8) j := by
    intro j; fin_cases i <;> fin_cases j <;> decide
  rw [y5, pair]
  simp only [dotProduct, Fin.sum_univ_eight, hc]
  fin_cases i <;> simp [y5Direct6, toV8] <;> ring

private def tickColourCodeV8 (u : V8) : ℤ :=
  let y0 := y5Direct6 u 0; let y1 := y5Direct6 u 1; let y2 := y5Direct6 u 2
  let w0 := 3 * y0 - (y0 + y1 + y2)
  let w1 := 3 * y1 - (y0 + y1 + y2)
  let w2 := 3 * y2 - (y0 + y1 + y2)
  let wn := w0 * w0 + w1 * w1 + w2 * w2
  if wn = 0 then 1
  else if wn = 450 then 8
  else if max w0 (max w1 w2) = 10 then -3
  else 3

private def gNMulV8 (u : V8) : V8 :=
  ⟨-u.x0 - u.x1 + u.x2 + u.x6,
   -2 * u.x0 - u.x1 + u.x2 + u.x5 + u.x7,
   -2 * u.x0 - 2 * u.x1 + u.x2 + u.x4 + u.x6 + u.x7,
   -4 * u.x0 - 3 * u.x1 + 2 * u.x2 + u.x4 + u.x5 + u.x6 + u.x7,
   -3 * u.x0 - 2 * u.x1 + 2 * u.x2 - u.x3 + u.x4 + u.x5 + u.x6 + u.x7,
   -2 * u.x0 - u.x1 + u.x2 - u.x3 + u.x4 + u.x5 + u.x6,
   -u.x0 - u.x1 + u.x2 - u.x3 + u.x4 + u.x5,
   -u.x0 + u.x2 - u.x3 + u.x4⟩

private lemma gNMulV8_eq (r : Vec8) : gNMulV8 (toV8 r) = toV8 (gNMat *ᵥ r) := by
  rw [gNMat_eq_gNTab]
  have hrow : ∀ i j : Fin 8, gNTab i j =
      (!![-1, -1,  1,  0,  0,  0,  1,  0;
          -2, -1,  1,  0,  0,  1,  0,  1;
          -2, -2,  1,  0,  1,  0,  1,  1;
          -4, -3,  2,  0,  1,  1,  1,  1;
          -3, -2,  2, -1,  1,  1,  1,  1;
          -2, -1,  1, -1,  1,  1,  1,  0;
          -1, -1,  1, -1,  1,  1,  0,  0;
          -1,  0,  1, -1,  1,  0,  0,  0] : Mat8) i j := fun i j => rfl
  simp only [gNMulV8, toV8, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, gNTab]
  congr 1 <;> norm_num <;> ring

private def rlV8 : List V8 := rl.map toV8

private def oldColourCodeV8 (u' : V8) : ℤ :=
  let p1 := 2 * u'.x0 - u'.x2
  let p3 := -u'.x0 + 2 * u'.x2 - u'.x3
  if p1 = 0 ∧ p3 = 0 then 1
  else if (p1 = 1 ∧ p3 = 0) ∨ (p1 = -1 ∧ p3 = 1) ∨ (p1 = 0 ∧ p3 = -1) then 3
  else if (p1 = -1 ∧ p3 = 0) ∨ (p1 = 1 ∧ p3 = -1) ∨ (p1 = 0 ∧ p3 = 1) then -3
  else if (p1 = -2 ∧ p3 = 1) ∨ (p1 = -1 ∧ p3 = -1) ∨ (p1 = -1 ∧ p3 = 2) ∨
          (p1 = 1 ∧ p3 = -2) ∨ (p1 = 1 ∧ p3 = 1) ∨ (p1 = 2 ∧ p3 = -1) then 8
  else 0

private def gNOkV8 (u : V8) : Bool :=
  let u' := gNMulV8 u
  let y34 := y5Direct6 u 3 - y5Direct6 u 4
  let sixY_t := -dotV8 u bDualV8
  let sixY_o := 6 * u'.x4 - 5 * u'.x3
  let t3_o := 2 * u'.x1 - u'.x3
  decide (u' ∈ rlV8) &&
  decide (sixY_t = sixY_o) &&
  decide (y34 = 5 * t3_o) &&
  decide (tickColourCodeV8 u = oldColourCodeV8 u')

private lemma gN_all_240_fast :
    (rl.map toV8).all gNOkV8 = true := by
  decide +kernel

private lemma reflE8_mulVec_inv (k : Fin 8) (v : Vec8) :
    reflE8 k *ᵥ (reflE8 k *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, reflE8_sq, Matrix.one_mulVec]

/-- Inverse of `gNMat` built from the reversed Weyl word. -/
def gNInvMat : Mat8 :=
  gNWord.reverse.foldl (fun acc k => reflE8 k * acc) 1

private lemma gNInvMat_mul : gNInvMat * gNMat = 1 ∧ gNMat * gNInvMat = 1 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- Old-label colour classifier matching `(p_1, p_3)` weight classes `1, 3, -3 (3b), 8`. -/
def oldColourClass (c : ℤ × ℤ) : ℤ :=
  if c = (0, 0) then 1
  else if c = (1, 0) ∨ c = (-1, 1) ∨ c = (0, -1) then 3
  else if c = (-1, 0) ∨ c = (1, -1) ∨ c = (0, 1) then -3
  else if c = (-2, 1) ∨ c = (-1, -1) ∨ c = (-1, 2) ∨ c = (1, -2) ∨ c = (1, 1) ∨ c = (2, -1) then 8
  else 0

/-- Tick's-frame colour code of a root (`1`, `3`, `-3` for `3b`, `8`). -/
def tickColourClass (r : Vec8) : ℤ :=
  tickColourCodeV8 (toV8 r)

private lemma E8_row012 (r' : Vec8) :
    (E8 *ᵥ r') 0 = 2 * r' 0 - r' 2 ∧
    (E8 *ᵥ r') 1 = 2 * r' 1 - r' 3 ∧
    (E8 *ᵥ r') 2 = -r' 0 + 2 * r' 2 - r' 3 := by
  have hE0 : ∀ j : Fin 8, E8 0 j = ![(2 : ℤ), 0, -1, 0, 0, 0, 0, 0] j := by intro j; fin_cases j <;> decide
  have hE1 : ∀ j : Fin 8, E8 1 j = ![(0 : ℤ), 2, 0, -1, 0, 0, 0, 0] j := by intro j; fin_cases j <;> decide
  have hE2 : ∀ j : Fin 8, E8 2 j = ![(-1 : ℤ), 0, 2, -1, 0, 0, 0, 0] j := by intro j; fin_cases j <;> decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE0]; simp; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE1]; simp; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hE2]; simp; ring

private lemma ofV8_toV8_6 (v : Vec8) : ofV8 (toV8 v) = v := by
  funext i; fin_cases i <;> rfl

/-- **Main theorem (`Q6`, fills `B3` and `B9` partly, `CRY-1588`):**
    1. `gNMat` is a `33`-reflection element of `W(E8)` preserving the `E8` Cartan form
       (`gNMatᵀ * E8 * gNMat = E8`), invertible with `gNInvMat`, and bijecting `rl` onto `rl`.
    2. Across all `240` E8 roots `r ∈ rl`, `r' = gNMat *ᵥ r` satisfies:
       - `-daySum r = sixOldY r'` (`Y_tick r = oldY r'`);
       - `y5 r 3 - y5 r 4 = 5 * twoOldT3 r'` (`T3_tick r = oldT3 r'`);
       - `tickColourClass r = oldColourClass (oldColour r')`. -/
theorem labels_carried :
    (gNMat = gNWord.foldl (fun acc k => reflE8 k * acc) 1) ∧
    (gNMatᵀ * E8 * gNMat = E8) ∧
    (gNInvMat * gNMat = 1 ∧ gNMat * gNInvMat = 1) ∧
    (∀ r ∈ rl,
      (gNMat *ᵥ r) ∈ rl ∧
      -daySum r = sixOldY (gNMat *ᵥ r) ∧
      y5 r 3 - y5 r 4 = 5 * twoOldT3 (gNMat *ᵥ r) ∧
      tickColourClass r = oldColourClass (oldColour (gNMat *ᵥ r))) := by
  refine ⟨rfl, gNMat_preserves_E8, gNInvMat_mul, fun r hr => ?_⟩
  have hm := List.all_eq_true.mp gN_all_240_fast (toV8 r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  unfold gNOkV8 at hm
  simp only [Bool.and_eq_true] at hm
  rcases hm with ⟨⟨⟨hmem, hY⟩, hT3⟩, hcol⟩
  have hr' : gNMulV8 (toV8 r) = toV8 (gNMat *ᵥ r) := gNMulV8_eq r
  have hin : (gNMat *ᵥ r) ∈ rl := by
    have h1 := decide_eq_true_eq.mp hmem
    rw [hr', rlV8, List.mem_map] at h1
    obtain ⟨a, ha, ha_eq⟩ := h1
    have hia : a = gNMat *ᵥ r := by
      have := congrArg ofV8 ha_eq
      rwa [ofV8_toV8_6, ofV8_toV8_6] at this
    rwa [← hia]
  have hy_eq : -daySum r = sixOldY (gNMat *ᵥ r) := by
    have h1 := decide_eq_true_eq.mp hY
    rw [hr'] at h1
    simp only [toV8] at h1
    rw [← bDualV8_eq r]
    exact h1
  have ht3_eq : y5 r 3 - y5 r 4 = 5 * twoOldT3 (gNMat *ᵥ r) := by
    have h1 := decide_eq_true_eq.mp hT3
    rw [hr', y5Direct6_eq, y5Direct6_eq] at h1
    change y5 r 3 - y5 r 4 = 5 * (2 * (gNMat *ᵥ r) 1 - (gNMat *ᵥ r) 3) at h1
    unfold twoOldT3
    rw [(E8_row012 (gNMat *ᵥ r)).2.1]
    exact h1
  have hcol_eq : tickColourClass r = oldColourClass (oldColour (gNMat *ᵥ r)) := by
    have h1 := decide_eq_true_eq.mp hcol
    rw [hr'] at h1
    have hbridge : ∀ v : Vec8, oldColourCodeV8 (toV8 v) = oldColourClass (oldColour v) := by
      intro v
      unfold oldColourCodeV8 oldColourClass oldColour
      rw [(E8_row012 v).1, (E8_row012 v).2.2]
      dsimp only [toV8]
      simp only [Prod.mk.injEq]
    rw [hbridge] at h1
    exact h1
  exact ⟨hin, hy_eq, ht3_eq, hcol_eq⟩

end Physics.Particles.LabelsCarried