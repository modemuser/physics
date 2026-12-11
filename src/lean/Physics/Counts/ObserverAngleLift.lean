import Physics.Stack.Nine
import Physics.Particles.Families
import Physics.Particles.FamilyHelix

/-!
# Stack-level helix lift `t_θ P` on `E9`

**Records:** CRY-883
**Shows:**
- §1 `E8_eq_helixC`, `theta_eq_helixTheta`, `omega6_eq`, `E8_mulVec_omega6`, `pair_omega6`: bridges `Physics/Nine` and `Physics/FamilyHelix` (`⟨x, ω₆⟩ = x 5`, node 6 coefficient).
- §2 `reflMat9_mulVec`, `s_theta9_mulVec`, `shiftMat_mulVec`, `t_theta9_eq_s_theta9_s9`, `helixStep9_eq_refls`, `t_theta9_mulVec_eq`: `9 × 9` matrix realizations of `mirror9`, `mirrorRoot θ`, `shiftBy β`, and `t_theta9 = s_theta9 * reflMat9 8` (`t_θ P = s_θ s_9 P`).
- §3 `P9_cube`, `P9_wOf_frameOf`, `P9_ofPair`, `helixStep9_ofPair`, `helixStep9_cube`, `helixStep9_cube_ofPair`, `helixStep9_cube_frame`, `helixStep9_cube_mulVec`, `helixStep9_form9`, `helixStep9_isRoot9`: `(t_theta9 * P9) ^ 3 = shiftMat omega6`, sending `ofPair α n` to `ofPair α (n + α 5)`, and preserving `form9` and.
- §4 `P_upper`, `P_lower`, `P_trip`, `P_isRoot`, `helixStep9_copy1`, `helixStep9_copy2`, `helixStep9_copy3`, `helixStep9_cube_copies123`, `copies123_round_counts`: on copies `1..3`, `t_theta9 * P9` cycles `Copy (1,0,0) → Copy (1,1,0) → Copy (1,1,1) → Copy (1,0,0)` with step gains `(0, 1, 0)` (up to cyclic shift), so **1.
- §5 `helixStep9_mirror1`, `helixStep9_mirror2`, `helixStep9_mirror3`, `helixStep9_cube_mirrors123`, `mirrors123_round_counts`, `helixStep9_copy4`, `helixStep9_mirror4`, `helixStep9_storey5`: on mirrors of copies `1..3`, step gains are `(0, -1, 0)` and `(t_theta9 * P9) ^ 3` shifts `n ↦ n - 1`; on copy `4`.
**Does not show:**
- The E8/E9 diagram, Bourbaki node order, copies `1..3` (`(1,0,0), (1,1,0), (1,1,1)`), mirrors (`(-1,0,0), (-1,-1,0), (-1,-1,-1)`), copy `4` (`(-3,-2,-1)`), mirror `4` (`(3,2,1)`), and the choice of lift `t_θ P` (`k = 1`; `CRY-674` notes every integer `k` gives a lift of `P`).
- Not derived here: the observer-tick identification ("the observer's tick is the family step"), the radian reading (`BOT-126`), or anything about Koide's `δ = 2/9` or lepton masses.
- Uniqueness of the `θ`-orbit among all 240 roots giving `N β = ±ω₆` (computed in `run 1694`, not re-proved here; `FamilyHelix.beta_table` checks simple roots only).
- That the day's turn `T_9^30` is not the family holonomy in any of the 256 orientations.
**Rests on:** none (mathematics only)
-/

namespace Physics.Counts.ObserverAngleLift

open Matrix
open Physics.E8.Storeys
open Physics.E8.Ground
open Physics.E8.Roof
open Physics.Stack.Nine
open Physics.E8 Physics.Stack Physics.Particles
open Physics.Particles.Families (Trip trip Copy lab)

/-! ## §1 Bridge between `Storeys/Nine` and `Storeys/FamilyHelix` -/

/-- `E8Storeys.E8` equals `FamilyHelix.C`. -/
theorem E8_eq_helixC : E8 = FamilyHelix.C := by decide +kernel

/-- `E8Storeys.θ` equals `FamilyHelix.theta`. -/
theorem theta_eq_helixTheta : θ = FamilyHelix.theta := rfl

/-- The fundamental weight `ω₆ = N θ = θ + P θ + P² θ` in root coordinates. -/
abbrev omega6 : Fin 8 → ℤ := FamilyHelix.Ntheta

theorem omega6_eq : omega6 = ![6, 9, 12, 18, 15, 12, 8, 4] := FamilyHelix.Ntheta_eq

theorem E8_mulVec_omega6 : E8 *ᵥ omega6 = Pi.single 5 1 := by
  rw [E8_eq_helixC]
  exact FamilyHelix.Ntheta_is_omega6

/-- Pairing any vector `x : Fin 8 → ℤ` with `ω₆` extracts its coefficient on node 6 (`x 5`). -/
theorem pair_omega6 (x : Fin 8 → ℤ) : pair x omega6 = x 5 := by
  have h : pair x omega6 = FamilyHelix.pair x FamilyHelix.Ntheta := by
    unfold pair FamilyHelix.pair
    rw [E8_eq_helixC]
  rw [h]
  exact FamilyHelix.pitch_eq x

theorem refl_eq_helixMirror (j : Fin 8) (w : Fin 8 → ℤ) :
    refl E8 j w = FamilyHelix.mirror j *ᵥ w := by
  rw [FamilyHelix.mirror_formula, Nine.refl_def, ← pair_single_left]
  unfold pair FamilyHelix.pair
  rw [E8_eq_helixC]

/-! ## §2 Matrix realizations on `Fin 9 → ℤ` -/

/-- The `9 × 9` matrix of `Nine.mirror9 i`. -/
def reflMat9 (i : Fin 9) : Matrix (Fin 9) (Fin 9) ℤ :=
  1 - Matrix.of fun a b => if a = i then C9 i b else 0

theorem reflMat9_mulVec (i : Fin 9) (v : Fin 9 → ℤ) : reflMat9 i *ᵥ v = mirror9 i v := by
  funext a
  simp only [reflMat9, mirror9, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, Pi.single_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero]
  by_cases h : a = i
  · subst h; simp
  · simp [h]

/-- The `9 × 9` matrix of `Nine.mirrorRoot θ` (`s_θ` acting on the E8 part, keeping frame `n`). -/
def s_theta9 : Matrix (Fin 9) (Fin 9) ℤ :=
  1 - Matrix.of (fun i j => if j = 7 then ofPair θ 0 i else 0) +
    Matrix.of (fun i j => if j = 8 then 2 * ofPair θ 0 i else 0)

theorem s_theta9_mulVec (v : Fin 9 → ℤ) : s_theta9 *ᵥ v = mirrorRoot θ v := by
  funext i
  rw [s_theta9, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    mirrorRoot, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    pair_theta, wOf_apply, theta_seven]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h7 : Fin.castSucc (7 : Fin 8) = (7 : Fin 9) := rfl
  rw [h7]
  ring

private theorem pair_wOf_expand (v : Fin 9 → ℤ) (β : Fin 8 → ℤ) :
    pair (wOf v) β = (∑ k : Fin 8, (E8 *ᵥ β) k * v k.castSucc) - β 7 * v 8 := by
  have hθ : (∑ k : Fin 8, (E8 *ᵥ β) k * θ k) = β 7 := by
    have h : pair θ β = β 7 := (pair_comm θ β).trans (pair_theta β)
    rw [← h]
    unfold pair dotProduct
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hsum : pair (wOf v) β =
      (∑ k : Fin 8, (E8 *ᵥ β) k * v k.castSucc) - v 8 * ∑ k : Fin 8, (E8 *ᵥ β) k * θ k := by
    unfold pair
    simp only [dotProduct, wOf_apply]
    calc ∑ k : Fin 8, (v k.castSucc - v 8 * θ k) * (E8 *ᵥ β) k
        = ∑ k : Fin 8, ((E8 *ᵥ β) k * v k.castSucc - v 8 * ((E8 *ᵥ β) k * θ k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_; ring
      _ = (∑ k : Fin 8, (E8 *ᵥ β) k * v k.castSucc) -
            ∑ k : Fin 8, v 8 * ((E8 *ᵥ β) k * θ k) := by rw [Finset.sum_sub_distrib]
      _ = (∑ k : Fin 8, (E8 *ᵥ β) k * v k.castSucc) -
            v 8 * ∑ k : Fin 8, (E8 *ᵥ β) k * θ k := by rw [← Finset.mul_sum]
  rw [hsum, hθ]
  ring

/-- The `9 × 9` matrix of `Nine.shiftBy β`: sends `α + n δ` to `α + (n + ⟨α, β⟩) δ`. -/
def shiftMat (β : Fin 8 → ℤ) : Matrix (Fin 9) (Fin 9) ℤ :=
  (1 : Matrix (Fin 9) (Fin 9) ℤ) + Matrix.of fun (i j : Fin 9) =>
    delta i * (if h : (j : ℕ) < 8 then (E8 *ᵥ β) ⟨j, h⟩ else -β 7)

theorem shiftMat_mulVec (β : Fin 8 → ℤ) (v : Fin 9 → ℤ) : shiftMat β *ᵥ v = shiftBy β v := by
  funext i
  rw [shiftMat, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, shiftBy, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, pair_wOf_expand]
  change v i + ∑ j : Fin 9, (delta i * if h : (j : ℕ) < 8 then (E8 *ᵥ β) ⟨j, h⟩ else -β 7) * v j =
    v i + ((∑ k : Fin 8, (E8 *ᵥ β) k * v k.castSucc) - β 7 * v 8) * delta i
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ k : Fin 8,
      (if h : (k.castSucc : ℕ) < 8 then (E8 *ᵥ β) ⟨k.castSucc, h⟩ else -β 7) = (E8 *ᵥ β) k := by
    intro k
    simp [k.isLt]
  have hlast :
      (if h : (Fin.last 8 : ℕ) < 8 then (E8 *ᵥ β) ⟨Fin.last 8, h⟩ else -β 7) = -β 7 := by
    simp
  have hsum :
      (∑ k : Fin 8, (delta i * if h : (k.castSucc : ℕ) < 8 then (E8 *ᵥ β) ⟨k.castSucc, h⟩ else -β 7) *
          v k.castSucc) =
        delta i * ∑ k : Fin 8, (E8 *ᵥ β) k * v k.castSucc := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcast k, mul_assoc]
  have hv8 : v (Fin.last 8) = v 8 := rfl
  rw [hsum, hlast, hv8]
  ring

/-- `A78` lifted to `Fin 9 → ℤ`: mirror of node 7 first, then node 8. -/
def A78_9 : Matrix (Fin 9) (Fin 9) ℤ := reflMat9 7 * reflMat9 6

/-- The family three-cycle `P = A78^2` acting on `Fin 9 → ℤ` (frame count fixed). -/
def P9 : Matrix (Fin 9) (Fin 9) ℤ := A78_9 * A78_9

/-- The top-root translation lift `t_θ = shiftMat θ` on `Fin 9 → ℤ`. -/
def t_theta9 : Matrix (Fin 9) (Fin 9) ℤ := shiftMat θ

/-- One step of the family helix on `Fin 9 → ℤ`: `t_θ P`. -/
def helixStep9 : Matrix (Fin 9) (Fin 9) ℤ := t_theta9 * P9

/-- `t_θ = s_θ s_9` as `9 × 9` integer matrices (`CRY-674`). -/
theorem t_theta9_eq_s_theta9_s9 : t_theta9 = s_theta9 * reflMat9 8 := by decide +kernel

/-- `t_θ P = s_θ s_9 P` as `9 × 9` integer matrices. -/
theorem helixStep9_eq_refls : t_theta9 * P9 = s_theta9 * reflMat9 8 * P9 := by
  rw [t_theta9_eq_s_theta9_s9]

theorem t_theta9_mulVec_eq (v : Fin 9 → ℤ) : t_theta9 *ᵥ v = mirrorRoot θ (mirror9 8 v) := by
  rw [t_theta9, shiftMat_mulVec, shiftBy_theta]

/-! ## §3 Cubing `(t_theta9 * P9)` to `shiftMat omega6` -/

theorem P9_cube : P9 ^ 3 = 1 := by decide +kernel

theorem P9_wOf_frameOf (v : Fin 9 → ℤ) :
    wOf (P9 *ᵥ v) = FamilyHelix.P *ᵥ wOf v ∧ frameOf (P9 *ᵥ v) = frameOf v := by
  have h6 : ∀ u : Fin 9 → ℤ,
      wOf (reflMat9 6 *ᵥ u) = FamilyHelix.mirror 6 *ᵥ wOf u ∧
        frameOf (reflMat9 6 *ᵥ u) = frameOf u := by
    intro u
    rw [reflMat9_mulVec]
    have hm := mirror_node 6 u
    change wOf (mirror9 (Fin.castSucc 6) u) = FamilyHelix.mirror 6 *ᵥ wOf u ∧
      frameOf (mirror9 (Fin.castSucc 6) u) = frameOf u
    rw [hm.1, hm.2, refl_eq_helixMirror]
    exact ⟨rfl, rfl⟩
  have h7 : ∀ u : Fin 9 → ℤ,
      wOf (reflMat9 7 *ᵥ u) = FamilyHelix.mirror 7 *ᵥ wOf u ∧
        frameOf (reflMat9 7 *ᵥ u) = frameOf u := by
    intro u
    rw [reflMat9_mulVec]
    have hm := mirror_node 7 u
    change wOf (mirror9 (Fin.castSucc 7) u) = FamilyHelix.mirror 7 *ᵥ wOf u ∧
      frameOf (mirror9 (Fin.castSucc 7) u) = frameOf u
    rw [hm.1, hm.2, refl_eq_helixMirror]
    exact ⟨rfl, rfl⟩
  simp only [P9, A78_9, FamilyHelix.P, FamilyHelix.A78, ← Matrix.mulVec_mulVec]
  refine ⟨?_, ?_⟩
  · rw [(h7 _).1, (h6 _).1, (h7 _).1, (h6 _).1]
  · rw [(h7 _).2, (h6 _).2, (h7 _).2, (h6 _).2]

theorem P9_ofPair (α : Fin 8 → ℤ) (n : ℤ) : P9 *ᵥ ofPair α n = ofPair (FamilyHelix.P *ᵥ α) n := by
  apply ext9
  · rw [(P9_wOf_frameOf _).1, wOf_ofPair, wOf_ofPair]
  · rw [(P9_wOf_frameOf _).2, frameOf_ofPair, frameOf_ofPair]

/-- Frames gained in a single step `t_θ P` starting at E8 root `α`: `⟨P α, θ⟩ = (P α) 7`. -/
def stepGain (α : Fin 8 → ℤ) : ℤ := (FamilyHelix.P *ᵥ α) 7

/-- One step of `t_θ P` on `α + n δ` gives `(P α) + (n + (P α) 7) δ`. -/
theorem helixStep9_ofPair (α : Fin 8 → ℤ) (n : ℤ) :
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair (FamilyHelix.P *ᵥ α) (n + stepGain α) := by
  rw [← Matrix.mulVec_mulVec, P9_ofPair, t_theta9, shiftMat_mulVec, shiftBy_ofPair, pair_theta]
  rfl

/-- **Main cube identity (`HL-03.5`, `CRY-674`)**: `(t_θ P)³ = shiftMat ω₆` on `Fin 9 → ℤ`. -/
theorem helixStep9_cube : (t_theta9 * P9) ^ 3 = shiftMat omega6 := by decide +kernel

/-- Cubing `t_θ P` shifts `α + n δ` to `α + (n + α 5) δ` (`α_6` in 1-based node numbering). -/
theorem helixStep9_cube_ofPair (α : Fin 8 → ℤ) (n : ℤ) :
    ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n + α 5) := by
  rw [helixStep9_cube, shiftMat_mulVec, shiftBy_ofPair, pair_omega6]

theorem helixStep9_cube_frame (α : Fin 8 → ℤ) (n : ℤ) :
    frameOf (((t_theta9 * P9) ^ 3) *ᵥ ofPair α n) = n + α 5 := by
  rw [helixStep9_cube_ofPair, frameOf_ofPair]

theorem helixStep9_cube_wOf (α : Fin 8 → ℤ) (n : ℤ) :
    wOf (((t_theta9 * P9) ^ 3) *ᵥ ofPair α n) = α := by
  rw [helixStep9_cube_ofPair, wOf_ofPair]

/-- For every `v : Fin 9 → ℤ`, `(t_θ P)³ v = v + (wOf v 5) • δ`. -/
theorem helixStep9_cube_mulVec (v : Fin 9 → ℤ) :
    ((t_theta9 * P9) ^ 3) *ᵥ v = v + (wOf v 5) • delta := by
  rw [helixStep9_cube, shiftMat_mulVec]
  simp only [shiftBy, pair_omega6]

theorem t_theta9_form9 (v : Fin 9 → ℤ) : form9 (t_theta9 *ᵥ v) = form9 v := by
  rw [t_theta9, shiftMat_mulVec, shiftBy]
  rw [form9_eq, form9_eq, wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]

theorem P9_form9 (v : Fin 9 → ℤ) : form9 (P9 *ᵥ v) = form9 v := by
  simp only [P9, A78_9, ← Matrix.mulVec_mulVec, reflMat9_mulVec, mirror9_form]

theorem helixStep9_form9 (v : Fin 9 → ℤ) : form9 ((t_theta9 * P9) *ᵥ v) = form9 v := by
  rw [← Matrix.mulVec_mulVec, t_theta9_form9, P9_form9]

theorem helixStep9_isRoot9 {v : Fin 9 → ℤ} (hv : IsRoot9 v) : IsRoot9 ((t_theta9 * P9) *ᵥ v) := by
  unfold IsRoot9 at hv ⊢
  rw [helixStep9_form9, hv]

/-! ## §4 Copies 1 to 3: step-by-step cycle and counts one and two of three -/

theorem P_upper (α : Fin 8 → ℤ) :
    (FamilyHelix.P *ᵥ α) 5 = α 5 ∧
    (FamilyHelix.P *ᵥ α) 6 = α 5 - α 7 ∧
    (FamilyHelix.P *ᵥ α) 7 = α 6 - α 7 := by
  rw [FamilyHelix.P_eq]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

theorem P_lower (α : Fin 8 → ℤ) (i : Fin 8) (hi : (i : ℕ) ≤ 5) :
    (FamilyHelix.P *ᵥ α) i = α i := by
  rw [FamilyHelix.P_eq]
  fin_cases i <;> first | (exfalso; revert hi; decide) |
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

theorem P_trip (α : Fin 8 → ℤ) :
    trip (FamilyHelix.P *ᵥ α) = (α 5, α 5 - α 7, α 6 - α 7) := by
  have h := P_upper α
  simp [trip, ceiling, h.1, h.2.1, h.2.2]

theorem stepGain_eq (α : Fin 8 → ℤ) : stepGain α = α 6 - α 7 :=
  (P_upper α).2.2

theorem P_cube_mulVec (α : Fin 8 → ℤ) :
    FamilyHelix.P *ᵥ (FamilyHelix.P *ᵥ (FamilyHelix.P *ᵥ α)) = α := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, FamilyHelix.P_cube, Matrix.one_mulVec]

theorem P_isRoot {α : Fin 8 → ℤ} (hα : IsRoot E8 α) : IsRoot E8 (FamilyHelix.P *ᵥ α) := by
  simp only [FamilyHelix.P, FamilyHelix.A78, ← Matrix.mulVec_mulVec, ← refl_eq_helixMirror]
  exact IsRoot.refl 7 (IsRoot.refl 6 (IsRoot.refl 7 (IsRoot.refl 6 hα)))

theorem P_fixes_of_trip {α : Fin 8 → ℤ} (h6 : α 5 - α 7 = α 6) (h7 : α 6 - α 7 = α 7) :
    FamilyHelix.P *ᵥ α = α := by
  funext i
  by_cases hi : (i : ℕ) ≤ 5
  · exact P_lower α i hi
  · have h67 : (i : ℕ) = 6 ∨ (i : ℕ) = 7 := by omega
    rcases h67 with h | h
    · have hi6 : i = 6 := Fin.ext h
      rw [hi6, (P_upper α).2.1, h6]
    · have hi7 : i = 7 := Fin.ext h
      rw [hi7, (P_upper α).2.2, h7]

/-- List of per-step frame gains over one round of three steps of `t_θ P`. -/
def roundGains (α : Fin 8 → ℤ) (n : ℤ) : List ℤ :=
  let v₀ := ofPair α n
  let v₁ := (t_theta9 * P9) *ᵥ v₀
  let v₂ := (t_theta9 * P9) *ᵥ v₁
  let v₃ := (t_theta9 * P9) *ᵥ v₂
  [frameOf v₁ - frameOf v₀, frameOf v₂ - frameOf v₁, frameOf v₃ - frameOf v₂]

theorem roundGains_eq (α : Fin 8 → ℤ) (n : ℤ) :
    roundGains α n = [stepGain α, stepGain (FamilyHelix.P *ᵥ α),
      stepGain (FamilyHelix.P *ᵥ (FamilyHelix.P *ᵥ α))] := by
  unfold roundGains
  dsimp only
  rw [helixStep9_ofPair, helixStep9_ofPair, helixStep9_ofPair]
  simp only [frameOf_ofPair]
  refine congrArg₂ List.cons (by ring) (congrArg₂ List.cons (by ring) (congrArg₂ List.cons (by ring) rfl))

theorem helixStep9_copy1 {α : Fin 8 → ℤ} (hα : α ∈ Copy (1, 0, 0)) (n : ℤ) :
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair (FamilyHelix.P *ᵥ α) n ∧
    FamilyHelix.P *ᵥ α ∈ Copy (1, 1, 0) := by
  have ht := hα.2
  simp only [trip, ceiling, Prod.mk.injEq] at ht
  refine ⟨?_, ⟨P_isRoot hα.1, ?_⟩⟩
  · rw [helixStep9_ofPair, stepGain_eq, ht.2.1, ht.2.2]; simp
  · rw [P_trip, ht.1, ht.2.1, ht.2.2]; rfl

theorem helixStep9_copy2 {α : Fin 8 → ℤ} (hα : α ∈ Copy (1, 1, 0)) (n : ℤ) :
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair (FamilyHelix.P *ᵥ α) (n + 1) ∧
    FamilyHelix.P *ᵥ α ∈ Copy (1, 1, 1) := by
  have ht := hα.2
  simp only [trip, ceiling, Prod.mk.injEq] at ht
  refine ⟨?_, ⟨P_isRoot hα.1, ?_⟩⟩
  · rw [helixStep9_ofPair, stepGain_eq, ht.2.1, ht.2.2]; norm_num
  · rw [P_trip, ht.1, ht.2.1, ht.2.2]; rfl

theorem helixStep9_copy3 {α : Fin 8 → ℤ} (hα : α ∈ Copy (1, 1, 1)) (n : ℤ) :
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair (FamilyHelix.P *ᵥ α) n ∧
    FamilyHelix.P *ᵥ α ∈ Copy (1, 0, 0) := by
  have ht := hα.2
  simp only [trip, ceiling, Prod.mk.injEq] at ht
  refine ⟨?_, ⟨P_isRoot hα.1, ?_⟩⟩
  · rw [helixStep9_ofPair, stepGain_eq, ht.2.1, ht.2.2]; simp
  · rw [P_trip, ht.1, ht.2.1, ht.2.2]; rfl

/-- On every root of copies `1..3`, `(t_θ P)³` gains `+1` frame per round of three steps. -/
theorem helixStep9_cube_copies123 {α : Fin 8 → ℤ}
    (hα : α ∈ Copy (1, 0, 0) ∨ α ∈ Copy (1, 1, 0) ∨ α ∈ Copy (1, 1, 1)) (n : ℤ) :
    ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n + 1) := by
  have h5 : α 5 = 1 := by
    rcases hα with h | h | h <;>
      (have ht := h.2; simp only [trip, ceiling, Prod.mk.injEq] at ht; exact ht.1)
  rw [helixStep9_cube_ofPair, h5]

/-- **Counts one and two of three (`1/3` and `2/3`)**: on every root of copies `1..3`, a round
of three steps of `t_θ P` has one step gaining `+1` frame and two steps gaining `0` frames. -/
theorem copies123_round_counts {α : Fin 8 → ℤ}
    (hα : α ∈ Copy (1, 0, 0) ∨ α ∈ Copy (1, 1, 0) ∨ α ∈ Copy (1, 1, 1)) (n : ℤ) :
    (roundGains α n).length = 3 ∧
    (roundGains α n).count 1 = 1 ∧
    (roundGains α n).count 0 = 2 ∧
    (roundGains α n).sum = 1 := by
  rcases hα with h1 | h2 | h3
  · have ht1 := h1.2
    have ht2 := (helixStep9_copy1 h1 n).2.2
    have ht3 := (helixStep9_copy2 (helixStep9_copy1 h1 n).2 n).2.2
    simp only [trip, ceiling, Prod.mk.injEq] at ht1 ht2 ht3
    have hg : roundGains α n = [0, 1, 0] := by
      rw [roundGains_eq, stepGain_eq, stepGain_eq, stepGain_eq,
        ht1.2.1, ht1.2.2, ht2.2.1, ht2.2.2, ht3.2.1, ht3.2.2]
      norm_num
    rw [hg]
    decide
  · have ht2 := h2.2
    have ht3 := (helixStep9_copy2 h2 n).2.2
    have ht1 := (helixStep9_copy3 (helixStep9_copy2 h2 n).2 n).2.2
    simp only [trip, ceiling, Prod.mk.injEq] at ht1 ht2 ht3
    have hg : roundGains α n = [1, 0, 0] := by
      rw [roundGains_eq, stepGain_eq, stepGain_eq, stepGain_eq,
        ht2.2.1, ht2.2.2, ht3.2.1, ht3.2.2, ht1.2.1, ht1.2.2]
      norm_num
    rw [hg]
    decide
  · have ht3 := h3.2
    have ht1 := (helixStep9_copy3 h3 n).2.2
    have ht2 := (helixStep9_copy1 (helixStep9_copy3 h3 n).2 n).2.2
    simp only [trip, ceiling, Prod.mk.injEq] at ht1 ht2 ht3
    have hg : roundGains α n = [0, 0, 1] := by
      rw [roundGains_eq, stepGain_eq, stepGain_eq, stepGain_eq,
        ht3.2.1, ht3.2.2, ht1.2.1, ht1.2.2, ht2.2.1, ht2.2.2]
      norm_num
    rw [hg]
    decide

/-! ## §5 Mirrors of copies 1 to 3, copy 4, mirror 4, and storey 5 -/

theorem helixStep9_mirror1 {α : Fin 8 → ℤ} (hα : α ∈ Copy (-1, 0, 0)) (n : ℤ) :
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair (FamilyHelix.P *ᵥ α) n ∧
    FamilyHelix.P *ᵥ α ∈ Copy (-1, -1, 0) := by
  have ht := hα.2
  simp only [trip, ceiling, Prod.mk.injEq] at ht
  refine ⟨?_, ⟨P_isRoot hα.1, ?_⟩⟩
  · rw [helixStep9_ofPair, stepGain_eq, ht.2.1, ht.2.2]; simp
  · rw [P_trip, ht.1, ht.2.1, ht.2.2]; rfl

theorem helixStep9_mirror2 {α : Fin 8 → ℤ} (hα : α ∈ Copy (-1, -1, 0)) (n : ℤ) :
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair (FamilyHelix.P *ᵥ α) (n - 1) ∧
    FamilyHelix.P *ᵥ α ∈ Copy (-1, -1, -1) := by
  have ht := hα.2
  simp only [trip, ceiling, Prod.mk.injEq] at ht
  refine ⟨?_, ⟨P_isRoot hα.1, ?_⟩⟩
  · rw [helixStep9_ofPair, stepGain_eq, ht.2.1, ht.2.2]
    exact congrArg (ofPair _) (by ring)
  · rw [P_trip, ht.1, ht.2.1, ht.2.2]; rfl

theorem helixStep9_mirror3 {α : Fin 8 → ℤ} (hα : α ∈ Copy (-1, -1, -1)) (n : ℤ) :
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair (FamilyHelix.P *ᵥ α) n ∧
    FamilyHelix.P *ᵥ α ∈ Copy (-1, 0, 0) := by
  have ht := hα.2
  simp only [trip, ceiling, Prod.mk.injEq] at ht
  refine ⟨?_, ⟨P_isRoot hα.1, ?_⟩⟩
  · rw [helixStep9_ofPair, stepGain_eq, ht.2.1, ht.2.2]; simp
  · rw [P_trip, ht.1, ht.2.1, ht.2.2]; rfl

/-- On every root of the mirrors of copies `1..3`, `(t_θ P)³` loses `1` frame per round (`-1`). -/
theorem helixStep9_cube_mirrors123 {α : Fin 8 → ℤ}
    (hα : α ∈ Copy (-1, 0, 0) ∨ α ∈ Copy (-1, -1, 0) ∨ α ∈ Copy (-1, -1, -1)) (n : ℤ) :
    ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n - 1) := by
  have h5 : α 5 = -1 := by
    rcases hα with h | h | h <;>
      (have ht := h.2; simp only [trip, ceiling, Prod.mk.injEq] at ht; exact ht.1)
  rw [helixStep9_cube_ofPair, h5]
  exact congrArg (ofPair α) (by ring)

/-- On mirrors of copies `1..3`, one step of three gains `-1` and two steps of three gain `0`. -/
theorem mirrors123_round_counts {α : Fin 8 → ℤ}
    (hα : α ∈ Copy (-1, 0, 0) ∨ α ∈ Copy (-1, -1, 0) ∨ α ∈ Copy (-1, -1, -1)) (n : ℤ) :
    (roundGains α n).length = 3 ∧
    (roundGains α n).count (-1) = 1 ∧
    (roundGains α n).count 0 = 2 ∧
    (roundGains α n).sum = -1 := by
  rcases hα with h1 | h2 | h3
  · have ht1 := h1.2
    have ht2 := (helixStep9_mirror1 h1 n).2.2
    have ht3 := (helixStep9_mirror2 (helixStep9_mirror1 h1 n).2 n).2.2
    simp only [trip, ceiling, Prod.mk.injEq] at ht1 ht2 ht3
    have hg : roundGains α n = [0, -1, 0] := by
      rw [roundGains_eq, stepGain_eq, stepGain_eq, stepGain_eq,
        ht1.2.1, ht1.2.2, ht2.2.1, ht2.2.2, ht3.2.1, ht3.2.2]
      norm_num
    rw [hg]
    decide
  · have ht2 := h2.2
    have ht3 := (helixStep9_mirror2 h2 n).2.2
    have ht1 := (helixStep9_mirror3 (helixStep9_mirror2 h2 n).2 n).2.2
    simp only [trip, ceiling, Prod.mk.injEq] at ht1 ht2 ht3
    have hg : roundGains α n = [-1, 0, 0] := by
      rw [roundGains_eq, stepGain_eq, stepGain_eq, stepGain_eq,
        ht2.2.1, ht2.2.2, ht3.2.1, ht3.2.2, ht1.2.1, ht1.2.2]
      norm_num
    rw [hg]
    decide
  · have ht3 := h3.2
    have ht1 := (helixStep9_mirror3 h3 n).2.2
    have ht2 := (helixStep9_mirror1 (helixStep9_mirror3 h3 n).2 n).2.2
    simp only [trip, ceiling, Prod.mk.injEq] at ht1 ht2 ht3
    have hg : roundGains α n = [0, 0, -1] := by
      rw [roundGains_eq, stepGain_eq, stepGain_eq, stepGain_eq,
        ht3.2.1, ht3.2.2, ht1.2.1, ht1.2.2, ht2.2.1, ht2.2.2]
      norm_num
    rw [hg]
    decide

/-- On every root of copy `4` (`(-3, -2, -1)`), `P` fixes `α` root-by-root, each step of
`t_θ P` shifts `n ↦ n - 1`, and `(t_θ P)³` shifts `n ↦ n - 3`. -/
theorem helixStep9_copy4 {α : Fin 8 → ℤ} (hα : α ∈ Copy (-3, -2, -1)) (n : ℤ) :
    FamilyHelix.P *ᵥ α = α ∧
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair α (n - 1) ∧
    ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n - 3) := by
  have ht := hα.2
  simp only [trip, ceiling, Prod.mk.injEq] at ht
  have hP : FamilyHelix.P *ᵥ α = α :=
    P_fixes_of_trip (by rw [ht.1, ht.2.1, ht.2.2]; ring) (by rw [ht.2.1, ht.2.2]; ring)
  refine ⟨hP, ?_, ?_⟩
  · rw [helixStep9_ofPair, hP, stepGain_eq, ht.2.1, ht.2.2]
    exact congrArg (ofPair α) (by ring)
  · rw [helixStep9_cube_ofPair, ht.1]
    exact congrArg (ofPair α) (by ring)

/-- On every root of mirror `4` (`(3, 2, 1)`), `P` fixes `α` root-by-root, each step shifts
`n ↦ n + 1`, and `(t_θ P)³` shifts `n ↦ n + 3`. -/
theorem helixStep9_mirror4 {α : Fin 8 → ℤ} (hα : α ∈ Copy (3, 2, 1)) (n : ℤ) :
    FamilyHelix.P *ᵥ α = α ∧
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair α (n + 1) ∧
    ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n + 3) := by
  have ht := hα.2
  simp only [trip, ceiling, Prod.mk.injEq] at ht
  have hP : FamilyHelix.P *ᵥ α = α :=
    P_fixes_of_trip (by rw [ht.1, ht.2.1, ht.2.2]; ring) (by rw [ht.2.1, ht.2.2]; ring)
  refine ⟨hP, ?_, ?_⟩
  · rw [helixStep9_ofPair, hP, stepGain_eq, ht.2.1, ht.2.2]; norm_num
  · rw [helixStep9_cube_ofPair, ht.1]

/-- On every force root of `Storey 5`, `P` fixes `α` root-by-root and `t_θ P` preserves `n` (`0`). -/
theorem helixStep9_storey5 {α : Fin 8 → ℤ} (hα : α ∈ Storey 5) (n : ℤ) :
    FamilyHelix.P *ᵥ α = α ∧
    (t_theta9 * P9) *ᵥ ofPair α n = ofPair α n ∧
    ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α n := by
  have h5 : α 5 = 0 := hα.2 5 (by decide)
  have h6 : α 6 = 0 := hα.2 6 (by decide)
  have h7 : α 7 = 0 := hα.2 7 (by decide)
  have hP : FamilyHelix.P *ᵥ α = α :=
    P_fixes_of_trip (by rw [h5, h6, h7]; ring) (by rw [h6, h7]; ring)
  refine ⟨hP, ?_, ?_⟩
  · rw [helixStep9_ofPair, hP, stepGain_eq, h6, h7]; simp
  · rw [helixStep9_cube_ofPair, h5]; simp

/-! ## §6 Finite verification over all 240 certified roots (`E8Storeys.rootList`) -/

/-- The certified list of all 240 roots of E8. -/
abbrev rl8 : List (Fin 8 → ℤ) := rootList (k := 8) P8

def copies123Trips : List Trip := [(1, 0, 0), (1, 1, 0), (1, 1, 1)]
def mirrors123Trips : List Trip := [(-1, 0, 0), (-1, -1, 0), (-1, -1, -1)]
def copy4Trip : Trip := (-3, -2, -1)
def mirror4Trip : Trip := (3, 2, 1)

/-- Finite check over all 240 certified roots: counts (`48`, `48`, `16`, `16`, `40`) and node-6
coefficients (`+1` on copies `1..3`, `-1` on mirrors, `-3` on copy `4`, `+3` on mirror `4`, `0` on
storey `5`). -/
theorem all_roots_pitch_check :
    (rl8.filter (fun α => decide (trip α ∈ copies123Trips))).length = 48 ∧
    (rl8.filter (fun α => decide (trip α ∈ mirrors123Trips))).length = 48 ∧
    (rl8.filter (fun α => decide (trip α = copy4Trip))).length = 16 ∧
    (rl8.filter (fun α => decide (trip α = mirror4Trip))).length = 16 ∧
    (rl8.filter (fun α => decide (trip α = (0, 0, 0)))).length = 40 ∧
    (∀ α ∈ rl8, trip α ∈ copies123Trips → α 5 = 1) ∧
    (∀ α ∈ rl8, trip α ∈ mirrors123Trips → α 5 = -1) ∧
    (∀ α ∈ rl8, trip α = copy4Trip → α 5 = -3) ∧
    (∀ α ∈ rl8, trip α = mirror4Trip → α 5 = 3) ∧
    (∀ α ∈ rl8, trip α = (0, 0, 0) → α 5 = 0) := by
  decide +kernel

/-- Over all 240 certified roots, `(t_θ P)³` shifts every root of copies `1..3` by `+1`, mirrors
by `-1`, copy `4` by `-3`, mirror `4` by `+3`, and storey `5` by `0`. -/
theorem helixStep9_cube_on_copies {α : Fin 8 → ℤ} (hα : IsRoot E8 α) (n : ℤ) :
    (trip α ∈ copies123Trips → ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n + 1)) ∧
    (trip α ∈ mirrors123Trips → ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n - 1)) ∧
    (trip α = copy4Trip → ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n - 3)) ∧
    (trip α = mirror4Trip → ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α (n + 3)) ∧
    (trip α = (0, 0, 0) → ((t_theta9 * P9) ^ 3) *ᵥ ofPair α n = ofPair α n) := by
  have hm : α ∈ rl8 := cert8.mem_rootList.1 hα
  obtain ⟨_, _, _, _, _, h1, h2, h3, h4, h5⟩ := all_roots_pitch_check
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · rw [helixStep9_cube_ofPair, h1 α hm ht]
  · rw [helixStep9_cube_ofPair, h2 α hm ht]; exact congrArg (ofPair α) (by ring)
  · rw [helixStep9_cube_ofPair, h3 α hm ht]; exact congrArg (ofPair α) (by ring)
  · rw [helixStep9_cube_ofPair, h4 α hm ht]
  · rw [helixStep9_cube_ofPair, h5 α hm ht]; simp

/-- Sum rule across the four copies (`48 * 1 + 16 * (-3) = 0`, matching `1 + 1 + 1 - 3 = 0` of
`CRY-217`, `CRY-058`, and `CRY-674`). -/
theorem four_copies_pitch_sum_zero :
    ((rl8.filter (fun α => decide (trip α ∈ [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]))).map
      (fun α => α 5)).sum = 0 := by
  decide +kernel

end Physics.Counts.ObserverAngleLift
