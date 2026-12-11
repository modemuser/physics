import Mathlib
import Physics.Stack.TheStoreysWeylGroups
import Physics.Tick.TickIsThreeClocks
import Physics.Tick.NoFamilySafeTickFrame
import Physics.Counts.HalfInTheTick

/-!
# The Latch Turns in Four (`TheLatchTurnsInFour`)

**Records:** CRY-1472
**Shows:**
- §1 `dayVec_eq`, `day Vec norm`, `W_fixes_dayVec`, `daySum_eq_pair_dayVec`: `dayVec = ![3, 6, 8, 15, 10, 6, 3, 1]`, `pair dayVec dayVec = 30`, `W *ᵥ dayVec = dayVec`, and `∀ v : Vec8, daySum v = pair v dayVec`.
- §2 `latchCycle`: `[1, sMat 0, sMat 0 * sMat 1, sMat 1]`, a closed cycle of four single flips; each `g` in `latchCycle` is an involution in `weylClosure 2` preserving `pair`; each conjugated model `g * W * g` has exact order `30` (`conj chain order 30`).
- §3 Fixed vectors `b_g := g *ᵥ dayVec`: each has squared length `30`, sum `120`, and exact Gram matrix `![![30, 26, 17, 21], ![26, 30, 21, 17], ![17, 21, 30, 26], ![21, 17, 26, 30]]`, with `c₁ = pair (node 0) dayVec = -2` and `c₂ = pair (node 1) dayVec = -3`.
- §4 Universal frame identity for ALL `v : Vec8`: `(F, F - p * c₁, F - p * c₁ - q * c₂, F - q * c₂)` and doubled coordinates `(2 * F, ..., 2 * (F - q * c₂)) = (twoA + twoX, twoA + twoY, twoA - twoX, twoA - twoY)`. Rank is `3` (`f₀ + f₂ = f₁ + f₃` identically, and `[node 0, node 1, node 4]` has `det = -24 ≠ 0`).
- §5 Orientation independence over all `256` entries of `NoFamilySafeTickFrame.entries256`: every orientation satisfies `c₁² = 4` and `c₂² = 9` and produces the exact same `4 × 4` latch Gram matrix `(30, 26, 17, 21)`.
**Does not show:**
- Bourbaki E8 and nodes `1, 2` (`E2` = `{node 0, node 1}`), outward tick `W` (`TickIsThreeClocks.W`), highest root `theta`, day vector `dayVec := -TickIsThreeClocks.b`.
- Exhaustive proof that `NoFamilySafeTickFrame.entries256` equals all `256` topological sorts of the affine E8 tree (inherited from `NoFamilySafeTickFrame`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheLatchTurnsInFour

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair node)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.TickIsThreeClocks (W theta b W_pow_30 W_pow_ne_one W_fixes_b pair_b_b)
open Physics.Tick.NoFamilySafeTickFrame
  (entries256 chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7
   all256_no_family_safe_tick_frame)
open Physics.Stack.TheStoreysWeylGroups

set_option maxHeartbeats 4000000

/-! ## §1 Day vector and forward day sum -/

/-- Forward day vector `dayVec = -TickIsThreeClocks.b = (3, 6, 8, 15, 10, 6, 3, 1)`. -/
def dayVec : Vec8 := -b

theorem dayVec_eq : dayVec = ![3, 6, 8, 15, 10, 6, 3, 1] := by
  ext i; fin_cases i <;> decide

theorem dayVec_norm : pair dayVec dayVec = 30 := by
  have h : pair (-b) (-b) = pair b b := by
    simp only [pair, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  rw [dayVec, h, pair_b_b]

theorem W_fixes_dayVec : W *ᵥ dayVec = dayVec := by
  rw [dayVec, Matrix.mulVec_neg, W_fixes_b]

/-- Forward day sum `f(v) = ∑_{t=1}^{30} ⟨W^t v, θ⟩`. -/
def daySum (v : Vec8) : ℤ :=
  ∑ t ∈ Finset.range 30, pair ((W ^ (t + 1)) *ᵥ v) theta

def daySumStep (k : ℕ) (cur : Vec8) : ℤ :=
  match k with
  | 0 => 0
  | n + 1 =>
    let nxt := mulVec8 W cur
    pair8 nxt theta + daySumStep n nxt

private lemma daySumStep_eq (k : ℕ) (cur : Vec8) :
    daySumStep k cur = ∑ t ∈ Finset.range k, pair ((W ^ (t + 1)) *ᵥ cur) theta := by
  induction k generalizing cur with
  | zero => simp [daySumStep]
  | succ n ih =>
    rw [daySumStep, Finset.sum_range_succ']
    rw [ih (mulVec8 W cur)]
    have h1 : pair8 (mulVec8 W cur) theta = pair ((W ^ (0 + 1)) *ᵥ cur) theta := by
      rw [← mulVec8_eq, ← pair_eq_pair8, pow_one]
    have h2 : ∀ t : ℕ, (W ^ (t + 1)) *ᵥ (mulVec8 W cur) = (W ^ (t + 1 + 1)) *ᵥ cur := by
      intro t
      rw [← mulVec8_eq, Matrix.mulVec_mulVec, ← pow_succ]
    simp only [h1, h2]
    ring

theorem daySum_eq_step (v : Vec8) : daySum v = daySumStep 30 v :=
  (daySumStep_eq 30 v).symm

private lemma basis_decomp (v : Vec8) : v = ∑ i : Fin 8, v i • node i := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, node, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma daySum_add (u v : Vec8) : daySum (u + v) = daySum u + daySum v := by
  simp only [daySum, pair, Matrix.mulVec_add, add_dotProduct, Finset.sum_add_distrib]

private lemma daySum_smul (c : ℤ) (v : Vec8) : daySum (c • v) = c * daySum v := by
  simp only [daySum, pair, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul, Finset.mul_sum]

private lemma daySum_sum {ι : Type*} (s : Finset ι) (f : ι → Vec8) :
    daySum (∑ i ∈ s, f i) = ∑ i ∈ s, daySum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [daySum, pair]
  | insert a s ha ih => rw [Finset.sum_insert ha, daySum_add, ih, Finset.sum_insert ha]

private lemma pair_left_add (u v w : Vec8) : pair (u + v) w = pair u w + pair v w := by
  simp only [pair, add_dotProduct]

private lemma pair_left_smul (c : ℤ) (u w : Vec8) : pair (c • u) w = c * pair u w := by
  simp only [pair, smul_dotProduct, smul_eq_mul]

private lemma pair_left_sum {ι : Type*} (s : Finset ι) (f : ι → Vec8) (w : Vec8) :
    pair (∑ i ∈ s, f i) w = ∑ i ∈ s, pair (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert a s ha ih => rw [Finset.sum_insert ha, pair_left_add, ih, Finset.sum_insert ha]

private lemma daySum_node (i : Fin 8) : daySum (node i) = pair (node i) dayVec := by
  rw [daySum_eq_step]
  fin_cases i <;> decide +kernel

theorem daySum_eq_pair_dayVec (v : Vec8) : daySum v = pair v dayVec := by
  conv_lhs => rw [basis_decomp v, daySum_sum]
  conv_rhs => rw [basis_decomp v, pair_left_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [daySum_smul, pair_left_smul, daySum_node]

/-! ## §2 The latch cycle and four conjugated towers -/

def latchCycle : List Mat8 := [1, sMat 0, mulMat8 (sMat 0) (sMat 1), sMat 1]

theorem latchCycle_props (g : Mat8) (hg : g ∈ latchCycle) :
    g ∈ weylClosure 2 ∧ g * g = 1 ∧ gᵀ * E8 * g = E8 := by
  have h12 : mulMat8 (sMat 0) (sMat 1) ∈ weylClosure 2 := by
    rw [← mulMat8_eq]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨0, by decide, rfl⟩)
      (Submonoid.subset_closure ⟨1, by decide, rfl⟩)
  simp only [latchCycle, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact ⟨Submonoid.one_mem _, one_mul 1, by simp⟩
  · exact ⟨Submonoid.subset_closure ⟨0, by decide, rfl⟩, sMat_sq 0, sMat_preserves_E8 0⟩
  · exact ⟨h12, by decide, by decide⟩
  · exact ⟨Submonoid.subset_closure ⟨1, by decide, rfl⟩, sMat_sq 1, sMat_preserves_E8 1⟩

def conjTower (g : Mat8) : Mat8 := g * W * g

private lemma conjTower_pow (g : Mat8) (hg : g * g = 1) (k : ℕ) :
    (conjTower g) ^ k = g * (W ^ k) * g := by
  induction k with
  | zero => simp [conjTower, hg]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc (g * W ^ n * g) * (g * W * g)
        = g * W ^ n * (g * g) * W * g := by simp only [Matrix.mul_assoc]
      _ = g * (W ^ n * W) * g := by rw [hg, mul_one]; simp only [Matrix.mul_assoc]

theorem conjTower_order_30 (g : Mat8) (hg : g ∈ latchCycle) :
    (conjTower g) ^ 30 = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < 30 → (conjTower g) ^ k ≠ 1 := by
  obtain ⟨_, hsq, _⟩ := latchCycle_props g hg
  refine ⟨?_, fun k hk1 hk30 heq => ?_⟩
  · rw [conjTower_pow g hsq 30, W_pow_30, mul_one, hsq]
  · rw [conjTower_pow g hsq k] at heq
    have hw : W ^ k = 1 := by
      calc W ^ k = (g * g) * W ^ k * (g * g) := by rw [hsq, one_mul, mul_one]
        _ = g * (g * W ^ k * g) * g := by simp only [Matrix.mul_assoc]
        _ = g * 1 * g := by rw [heq]
        _ = 1 := by rw [mul_one, hsq]
    exact W_pow_ne_one k hk1 hk30 hw

/-! ## §3 Fixed vectors and Gram matrix -/

def c1 : ℤ := pair (node 0) dayVec
def c2 : ℤ := pair (node 1) dayVec

theorem c1_c2_val : c1 = -2 ∧ c2 = -3 := ⟨by decide, by decide⟩

def fixedVecs : List Vec8 := latchCycle.map (fun g => g *ᵥ dayVec)

def latchGramExpected : Matrix (Fin 4) (Fin 4) ℤ :=
  !![30, 26, 17, 21;
     26, 30, 21, 17;
     17, 21, 30, 26;
     21, 17, 26, 30]

theorem fixedVecs_props :
    (∀ b_g ∈ fixedVecs, pair b_g b_g = 30) ∧
    (fixedVecs.map fun b_g => pair b_g b_g).sum = 120 ∧
    (∀ i : Fin 4, ∀ j : Fin 4,
      pair (fixedVecs[i.1]'(by simp [fixedVecs, latchCycle]))
           (fixedVecs[j.1]'(by simp [fixedVecs, latchCycle])) =
        latchGramExpected i j) := by
  refine ⟨?_, by decide, fun i j => ?_⟩
  · intro bg hbg
    simp only [fixedVecs, latchCycle, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hbg
    rcases hbg with rfl | rfl | rfl | rfl <;> decide
  · fin_cases i <;> fin_cases j <;> decide

/-! ## §4 Universal latch frame `(A + x, A + y, A - x, A - y)` and rank `3` -/

def latchFrame (v : Vec8) : Fin 4 → ℤ
  | 0 => daySum (1 *ᵥ v)
  | 1 => daySum (sMat 0 *ᵥ v)
  | 2 => daySum ((mulMat8 (sMat 0) (sMat 1)) *ᵥ v)
  | 3 => daySum (sMat 1 *ᵥ v)

theorem pair_symm (u v : Vec8) : pair u v = pair v u := by
  simp only [pair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hE : E8 j i = E8 i j := by fin_cases i <;> fin_cases j <;> decide
  rw [hE]; ring

theorem latchFrame_formula (v : Vec8) :
    let F := pair v dayVec
    let p := pair v (node 0)
    let q := pair v (node 1)
    latchFrame v 0 = F ∧
    latchFrame v 1 = F - p * c1 ∧
    latchFrame v 2 = F - p * c1 - q * c2 ∧
    latchFrame v 3 = F - q * c2 := by
  have hs0 : ∀ u : Vec8, pair (sMat 0 *ᵥ u) dayVec = pair u dayVec - pair u (node 0) * c1 := by
    intro u
    rw [sMat_mulVec_eq_refl]; simp only [Physics.E8.Storeys.refl]
    have hE0 : (E8 *ᵥ u) 0 = pair u (node 0) := by
      rw [pair_symm]; simp [pair, node, dotProduct, Pi.single_apply]
    have hsub : u - (E8 *ᵥ u) 0 • Pi.single 0 1 = u - pair u (node 0) • node 0 := by
      rw [hE0]; rfl
    rw [hsub, sub_eq_add_neg, pair_left_add, ← neg_smul, pair_left_smul, c1, pair_symm (node 0)]
    ring
  have hs1 : ∀ u : Vec8, pair (sMat 1 *ᵥ u) dayVec = pair u dayVec - pair u (node 1) * c2 := by
    intro u
    rw [sMat_mulVec_eq_refl]; simp only [Physics.E8.Storeys.refl]
    have hE1 : (E8 *ᵥ u) 1 = pair u (node 1) := by
      rw [pair_symm]; simp [pair, node, dotProduct, Pi.single_apply]
    have hsub : u - (E8 *ᵥ u) 1 • Pi.single 1 1 = u - pair u (node 1) • node 1 := by
      rw [hE1]; rfl
    rw [hsub, sub_eq_add_neg, pair_left_add, ← neg_smul, pair_left_smul, c2, pair_symm (node 1)]
    ring
  have hp1 : pair (sMat 1 *ᵥ v) (node 0) = pair v (node 0) := by
    have h := sMat_pair 1 v (node 0)
    have hfix : sMat 1 *ᵥ node 0 = node 0 := by decide
    rwa [hfix] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [latchFrame, daySum_eq_pair_dayVec]
  · simp [latchFrame, daySum_eq_pair_dayVec, hs0]
  · simp only [latchFrame, daySum_eq_pair_dayVec, ← mulMat8_eq, ← Matrix.mulVec_mulVec]
    rw [hs0, hp1, hs1]
    ring
  · simp [latchFrame, daySum_eq_pair_dayVec, hs1]

def twoA (v : Vec8) : ℤ := 2 * pair v dayVec - (pair v (node 0) * c1 + pair v (node 1) * c2)
def twoX (v : Vec8) : ℤ := pair v (node 0) * c1 + pair v (node 1) * c2
def twoY (v : Vec8) : ℤ := pair v (node 1) * c2 - pair v (node 0) * c1

theorem latchFrame_doubled_Axy (v : Vec8) :
    2 * latchFrame v 0 = twoA v + twoX v ∧
    2 * latchFrame v 1 = twoA v + twoY v ∧
    2 * latchFrame v 2 = twoA v - twoX v ∧
    2 * latchFrame v 3 = twoA v - twoY v := by
  obtain ⟨h0, h1, h2, h3⟩ := latchFrame_formula v
  unfold twoA twoX twoY
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem latchFrame_linear_dep (v : Vec8) :
    latchFrame v 0 + latchFrame v 2 = latchFrame v 1 + latchFrame v 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := latchFrame_formula v
  linarith

theorem latchFrame_rank3_witness :
    let W3 : Matrix (Fin 3) (Fin 3) ℤ :=
      ![![latchFrame (node 0) 0, latchFrame (node 0) 1, latchFrame (node 0) 2],
        ![latchFrame (node 1) 0, latchFrame (node 1) 1, latchFrame (node 1) 2],
        ![latchFrame (node 4) 0, latchFrame (node 4) 1, latchFrame (node 4) 2]]
    W3.det = -24 ∧ W3.det ≠ 0 := by
  have h0 : latchFrame (node 0) 0 = -2 ∧ latchFrame (node 0) 1 = 2 ∧ latchFrame (node 0) 2 = 2 := by
    obtain ⟨a, b, c, _⟩ := latchFrame_formula (node 0)
    simp only [c1_c2_val.1, c1_c2_val.2] at a b c
    have p0 : pair (node 0) dayVec = -2 := by decide
    have p1 : pair (node 0) (node 0) = 2 := by decide
    have p2 : pair (node 0) (node 1) = 0 := by decide
    omega
  have h1 : latchFrame (node 1) 0 = -3 ∧ latchFrame (node 1) 1 = -3 ∧ latchFrame (node 1) 2 = 3 := by
    obtain ⟨a, b, c, _⟩ := latchFrame_formula (node 1)
    simp only [c1_c2_val.1, c1_c2_val.2] at a b c
    have p0 : pair (node 1) dayVec = -3 := by decide
    have p1 : pair (node 1) (node 0) = 0 := by decide
    have p2 : pair (node 1) (node 1) = 2 := by decide
    omega
  have h4 : latchFrame (node 4) 0 = -1 ∧ latchFrame (node 4) 1 = -1 ∧ latchFrame (node 4) 2 = -1 := by
    obtain ⟨a, b, c, _⟩ := latchFrame_formula (node 4)
    simp only [c1_c2_val.1, c1_c2_val.2] at a b c
    have p0 : pair (node 4) dayVec = -1 := by decide
    have p1 : pair (node 4) (node 0) = 0 := by decide
    have p2 : pair (node 4) (node 1) = 0 := by decide
    omega
  dsimp only
  rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h4.1, h4.2.1, h4.2.2]
  exact ⟨by decide, by decide⟩

theorem perp_iff_twoX_twoY_zero (v : Vec8) :
    (pair v (node 0) = 0 ∧ pair v (node 1) = 0) ↔ (twoX v = 0 ∧ twoY v = 0) := by
  unfold twoX twoY
  rw [c1_c2_val.1, c1_c2_val.2]
  constructor
  · rintro ⟨hp, hq⟩; rw [hp, hq]; norm_num
  · rintro ⟨hx, hy⟩; constructor <;> linarith

theorem twoX_twoY_zero_iff_all_equal (v : Vec8) :
    (twoX v = 0 ∧ twoY v = 0) ↔
    (latchFrame v 0 = latchFrame v 1 ∧ latchFrame v 1 = latchFrame v 2 ∧ latchFrame v 2 = latchFrame v 3) := by
  obtain ⟨h0, h1, h2, h3⟩ := latchFrame_doubled_Axy v
  omega

def isPerpFast (v : Vec8) : Bool :=
  decide (pair8 v (node 0) == 0 && pair8 v (node 1) == 0)

def keyAxy (v : Vec8) : ℤ :=
  let F := pair8 v dayVec
  let p := pair8 v (node 0)
  let q := pair8 v (node 1)
  let tA := 2 * F - (p * (-2) + q * (-3))
  let tX := p * (-2) + q * (-3)
  let tY := q * (-3) - p * (-2)
  (tA + 32) + 64 * ((tX + 32) + 64 * (tY + 32))

theorem perp_roots_count :
    (rl.filter fun v => decide (pair v (node 0) = 0 ∧ pair v (node 1) = 0)).length = 60 := by
  have hf : (rl.filter fun v => decide (pair v (node 0) = 0 ∧ pair v (node 1) = 0)) =
      rl.filter isPerpFast := by
    apply List.filter_congr
    intro v _
    simp only [isPerpFast, pair_eq_pair8, Bool.decide_and, decide_eq_true_eq]
    rfl
  rw [hf]
  decide +kernel

theorem distinct_Axy_count : (rl.map keyAxy).eraseDup.length = 91 := by
  decide +kernel

/-! ## §5 Orientation independence across all `256` entries of `NoFamilySafeTickFrame` -/

def latchPairSqOK (e : List ℕ × Vec8) : Bool :=
  decide ((pair8 e.2 (node 0)) ^ 2 == 4 && (pair8 e.2 (node 1)) ^ 2 == 9)

private lemma c0_ok : (chunk0.all latchPairSqOK) = true := by decide +kernel
private lemma c1_ok : (chunk1.all latchPairSqOK) = true := by decide +kernel
private lemma c2_ok : (chunk2.all latchPairSqOK) = true := by decide +kernel
private lemma c3_ok : (chunk3.all latchPairSqOK) = true := by decide +kernel
private lemma c4_ok : (chunk4.all latchPairSqOK) = true := by decide +kernel
private lemma c5_ok : (chunk5.all latchPairSqOK) = true := by decide +kernel
private lemma c6_ok : (chunk6.all latchPairSqOK) = true := by decide +kernel
private lemma c7_ok : (chunk7.all latchPairSqOK) = true := by decide +kernel

theorem all256_c1_c2_squares (e : List ℕ × Vec8) (he : e ∈ entries256) :
    (pair e.2 (node 0)) ^ 2 = 4 ∧ (pair e.2 (node 1)) ^ 2 = 9 := by
  have hok : latchPairSqOK e = true := by
    simp only [entries256, List.mem_append] at he
    rcases he with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · exact List.all_eq_true.mp c0_ok e h0
    · exact List.all_eq_true.mp c1_ok e h1
    · exact List.all_eq_true.mp c2_ok e h2
    · exact List.all_eq_true.mp c3_ok e h3
    · exact List.all_eq_true.mp c4_ok e h4
    · exact List.all_eq_true.mp c5_ok e h5
    · exact List.all_eq_true.mp c6_ok e h6
    · exact List.all_eq_true.mp c7_ok e h7
  simp only [latchPairSqOK, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, pair_eq_pair8] at hok
  exact hok

theorem all256_latch_gram_invariant (e : List ℕ × Vec8) (he : e ∈ entries256) :
    let bm := e.2
    let fvs : Fin 4 → Vec8 := ![bm, sMat 0 *ᵥ bm, (mulMat8 (sMat 0) (sMat 1)) *ᵥ bm, sMat 1 *ᵥ bm]
    ∀ i j : Fin 4, pair (fvs i) (fvs j) = latchGramExpected i j := by
  have hnorm : pair e.2 e.2 = 30 := (all256_no_family_safe_tick_frame e he).2.1
  obtain ⟨hc1, hc2⟩ := all256_c1_c2_squares e he
  have h01 : pair (node 0) (node 1) = 0 := by decide
  have h00 : pair (node 0) (node 0) = 2 := by decide
  have h11 : pair (node 1) (node 1) = 2 := by decide
  have hp0sq : pair e.2 (node 0) * pair e.2 (node 0) = 4 := by simpa [sq] using hc1
  have hp1sq : pair e.2 (node 1) * pair e.2 (node 1) = 9 := by simpa [sq] using hc2
  have hs0 : ∀ u v : Vec8, pair (sMat 0 *ᵥ u) v = pair u v - pair u (node 0) * pair (node 0) v := by
    intro u v
    rw [sMat_mulVec_eq_refl]; simp only [Physics.E8.Storeys.refl]
    have hE0 : (E8 *ᵥ u) 0 = pair u (node 0) := by rw [pair_symm]; simp [pair, node, dotProduct, Pi.single_apply]
    have hsub : u - (E8 *ᵥ u) 0 • Pi.single 0 1 = u - pair u (node 0) • node 0 := by rw [hE0]; rfl
    rw [hsub, sub_eq_add_neg, pair_left_add, ← neg_smul, pair_left_smul]
    ring
  have hs1 : ∀ u v : Vec8, pair (sMat 1 *ᵥ u) v = pair u v - pair u (node 1) * pair (node 1) v := by
    intro u v
    rw [sMat_mulVec_eq_refl]; simp only [Physics.E8.Storeys.refl]
    have hE1 : (E8 *ᵥ u) 1 = pair u (node 1) := by rw [pair_symm]; simp [pair, node, dotProduct, Pi.single_apply]
    have hsub : u - (E8 *ᵥ u) 1 • Pi.single 1 1 = u - pair u (node 1) • node 1 := by rw [hE1]; rfl
    rw [hsub, sub_eq_add_neg, pair_left_add, ← neg_smul, pair_left_smul]
    ring
  have hs01_eq : ∀ u : Vec8, (mulMat8 (sMat 0) (sMat 1)) *ᵥ u = sMat 0 *ᵥ (sMat 1 *ᵥ u) := by
    intro u; rw [← mulMat8_eq, ← Matrix.mulVec_mulVec]
  have hs1_p0 : ∀ u : Vec8, pair (sMat 1 *ᵥ u) (node 0) = pair u (node 0) := by
    intro u; rw [hs1, pair_symm (node 1) (node 0), h01]; ring
  have hs0_p1 : ∀ u : Vec8, pair (sMat 0 *ᵥ u) (node 1) = pair u (node 1) := by
    intro u; rw [hs0, h01]; ring
  have p00 : pair e.2 e.2 = 30 := hnorm
  have p11 : pair (sMat 0 *ᵥ e.2) (sMat 0 *ᵥ e.2) = 30 := by rw [sMat_pair 0]; exact hnorm
  have p33 : pair (sMat 1 *ᵥ e.2) (sMat 1 *ᵥ e.2) = 30 := by rw [sMat_pair 1]; exact hnorm
  have p22 : pair ((mulMat8 (sMat 0) (sMat 1)) *ᵥ e.2) ((mulMat8 (sMat 0) (sMat 1)) *ᵥ e.2) = 30 := by
    rw [hs01_eq, sMat_pair 0, sMat_pair 1]; exact hnorm
  have p01 : pair e.2 (sMat 0 *ᵥ e.2) = 26 := by
    rw [pair_symm e.2 (sMat 0 *ᵥ e.2), hs0, pair_symm (node 0) e.2]; linarith [hnorm, hp0sq]
  have p03 : pair e.2 (sMat 1 *ᵥ e.2) = 21 := by
    rw [pair_symm e.2 (sMat 1 *ᵥ e.2), hs1, pair_symm (node 1) e.2]; linarith [hnorm, hp1sq]
  have p13 : pair (sMat 0 *ᵥ e.2) (sMat 1 *ᵥ e.2) = 17 := by
    rw [hs0, pair_symm (node 0) (sMat 1 *ᵥ e.2), hs1_p0,
      pair_symm e.2 (sMat 1 *ᵥ e.2), hs1, pair_symm (node 1) e.2]
    linarith [hnorm, hp0sq, hp1sq]
  have p02 : pair e.2 ((mulMat8 (sMat 0) (sMat 1)) *ᵥ e.2) = 17 := by
    rw [hs01_eq, pair_symm e.2 (sMat 0 *ᵥ (sMat 1 *ᵥ e.2)), hs0, hs1_p0,
      hs1, pair_symm (node 1) e.2, pair_symm (node 0) e.2]
    linarith [hnorm, hp0sq, hp1sq]
  have p12 : pair (sMat 0 *ᵥ e.2) ((mulMat8 (sMat 0) (sMat 1)) *ᵥ e.2) = 21 := by
    rw [hs01_eq, sMat_pair 0]; exact p03
  have p23 : pair ((mulMat8 (sMat 0) (sMat 1)) *ᵥ e.2) (sMat 1 *ᵥ e.2) = 26 := by
    rw [hs01_eq, hs0, pair_symm (node 0) (sMat 1 *ᵥ e.2), hs1_p0]
    linarith [p33, hp0sq]
  dsimp only
  rintro ⟨_ | _ | _ | _ | i, hi⟩ ⟨_ | _ | _ | _ | j, hj⟩
  · exact p00
  · exact p01
  · exact p02
  · exact p03
  · omega
  · rw [pair_symm]; exact p01
  · exact p11
  · exact p12
  · exact p13
  · omega
  · rw [pair_symm]; exact p02
  · rw [pair_symm]; exact p12
  · exact p22
  · exact p23
  · omega
  · rw [pair_symm]; exact p03
  · rw [pair_symm]; exact p13
  · rw [pair_symm]; exact p23
  · exact p33
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

end Physics.Stack.TheLatchTurnsInFour
