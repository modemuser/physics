import Mathlib
import Physics.PutIns
import Mixed.Gravity.EhrenfestWithField
import Mixed.Gravity.CowOnTheTowerPair
import Physics.SpaceTime.RuleInTimeOnLinks

/-!
# Aharonov-Bohm on the model's links

**Records:** CRY-807
**Shows:**
- **Gauge transformations on links (`gaugePsi`, `gaugeTurn`, `covBondRe`, `covBondIm`, `covDiff`):**
- Transforming site states `ψ(x) ↦ rot K (χ x) (ψ x)` alone shifts each link's effective turn by `-(χ (dst l) - χ (src l))` in `covBondRe` and `covBondIm` (`covBond_gaugePsi`), directly generalizing `EhrenfestWithField.bond_after_field` to any `Net V L`.
- Compensating each link's turn by `θ'(l) = θ l + χ (dst l) - χ (src l)` (`gaugeTurn`) intertwines link transport (`rot K (θ' l) * rot K (χ (src l)) = rot K (χ (dst l)) * rot K (θ l)`), keeps `covBondRe`, `covBondIm`, and `‖covDiff‖²` strictly invariant, transforms `covDiff` covariantly, and preserves `IsSkewTurn` (`θ.
- Conversely (`gauge Turn forced on chain`), on `EuclideanSpace ℝ DP.P16` with `K = toEuclideanLin Kp`, intertwining `rot K (θ' l) * rot K (χ (src l)) = rot K (χ (dst l)) * rot K (θ l)` forces `cos(θ' l - (θ l + χ(dst l) - χ(src l))) = 1` and `sin(...) = 0` (uniqueness mod `2π`).
- **Chains and closed-chain invariance (`NetChain`, `LinkChain`, `chainTurn`, `chainOp`):**
**Does not show:**
- `hn : 2 ≤ n` (with `[NeZero n]`, from `Rule In Time On Links.chain Net`).
- `hskew Turn : Is Skew Turn (chain Net n hn) θ` for the two-way loop-sum identity (`θ (rev l) = -θ l`).
- All operator hypotheses on `K = Matrix.toEuclideanLin DP.Kp` (`K² = -1`, skew-adjointness) and `U₀ = Matrix.toEuclideanLin DP.U0` (`[K, U₀] = 0`, isometric) are **discharged** via `stage.Cow On The chain Pair`.
- Deriving the link turns `rot Kp (θ l)` from `scatter (chain Net n hn) 8` (which acts on `Link n → ℝ` without `Kp`) or from a moving-body tick `DP.Utick(k)` at `k ≠ 0` (where `Kp * U ≠ U * Kp`).
**Rests on:** LinkGaugeAngle
-/

namespace Mixed.Matter.AharonovBohmOnTheLinks

open scoped BigOperators
open Real Finset Matrix
open Physics.PutIns
open Physics.Util.FiniteNet
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.Masses.ThreeFamiliesOneClock (rot rot_zero rot_add)
open Physics.Gravity.MatterWaveInGravity (fringe norm_pow_apply)
open Physics.SpaceTime.DiracOnThePair (P16 Kp U0)
open Mixed.Gravity.EhrenfestWithField
open Mixed.Gravity.CowOnTheTowerPair

set_option linter.unusedSectionVars false

noncomputable section

/-! ### 1. Link turns, gauge transformations, and covariant bonds on any `Net` -/

section GaugeOnNet

variable {V L : Type*} (N : Net V L)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local gauge transformation on site states: `ψ(x) ↦ rot K (χ x) (ψ x)`. -/
def gaugePsi (K : Module.End ℝ E) (χ : V → ℝ) (ψ : V → E) : V → E :=
  fun x => rot K (χ x) (ψ x)

/-- Gauge transformation on link turns: `θ l ↦ θ l + χ (dst l) - χ (src l)`. -/
def gaugeTurn (χ : V → ℝ) (θ : L → ℝ) : L → ℝ :=
  fun l => θ l + χ (N.dst l) - χ (N.src l)

/-- A link-turn assignment is `rev`-antisymmetric when traversing backwards negates the turn. -/
def IsSkewTurn (θ : L → ℝ) : Prop :=
  LinkGaugeAngle N.rev θ

/-- Parallel-transport operator on link `l`: `rot K (θ l)`. -/
def linkTransport (K : Module.End ℝ E) (θ : L → ℝ) (l : L) : Module.End ℝ E :=
  rot K (θ l)

/-- Real covariant link bond: `⟨rot K (θ l) (ψ (src l)), ψ (dst l)⟩`. -/
def covBondRe (K : Module.End ℝ E) (θ : L → ℝ) (ψ : V → E) (l : L) : ℝ :=
  inner ℝ (rot K (θ l) (ψ (N.src l))) (ψ (N.dst l))

/-- Imaginary covariant link bond: `⟨K (rot K (θ l) (ψ (src l))), ψ (dst l)⟩`. -/
def covBondIm (K : Module.End ℝ E) (θ : L → ℝ) (ψ : V → E) (l : L) : ℝ :=
  inner ℝ (K (rot K (θ l) (ψ (N.src l)))) (ψ (N.dst l))

/-- Covariant link difference: `ψ (dst l) - rot K (θ l) (ψ (src l))`. -/
def covDiff (K : Module.End ℝ E) (θ : L → ℝ) (ψ : V → E) (l : L) : E :=
  ψ (N.dst l) - rot K (θ l) (ψ (N.src l))

theorem gaugeTurn_skew {χ : V → ℝ} {θ : L → ℝ} (hθ : IsSkewTurn N θ) :
    IsSkewTurn N (gaugeTurn N χ θ) := by
  intro l
  unfold gaugeTurn
  rw [hθ l, N.dst_rev, N.src_rev]
  ring

theorem gaugeTurn_add (χ₁ χ₂ : V → ℝ) (θ : L → ℝ) :
    gaugeTurn N χ₁ (gaugeTurn N χ₂ θ) = gaugeTurn N (fun x => χ₁ x + χ₂ x) θ := by
  funext l
  unfold gaugeTurn
  ring

theorem gaugeTurn_zero (θ : L → ℝ) : gaugeTurn N (fun _ => 0) θ = θ := by
  funext l
  unfold gaugeTurn
  ring

variable (K : Module.End ℝ E) (hK : K * K = -1)
  (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))

include hK hskew in
/-- Every rotation `rot K a` is an isometry on `E`. -/
theorem norm_rot (a : ℝ) (v : E) : ‖rot K a v‖ = ‖v‖ := by
  have hsq : ‖rot K a v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_rot_rot K hK hskew a a v v]
    simp
  have h1 : 0 ≤ ‖rot K a v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

include hK in
/-- Link transport intertwines with `ψ(x) ↦ rot K (χ x) (ψ x)` when `θ` shifts by `χ(end) - χ(start)`. -/
theorem linkTransport_gauge_cov (χ : V → ℝ) (θ : L → ℝ) (l : L) :
    linkTransport K (gaugeTurn N χ θ) l * rot K (χ (N.src l)) =
      rot K (χ (N.dst l)) * linkTransport K θ l := by
  unfold linkTransport gaugeTurn
  rw [rot_add K hK, rot_add K hK]
  congr 1
  ring

include hK in
/-- Vector form of link-transport gauge covariance. -/
theorem rot_gaugeTurn_apply (χ : V → ℝ) (θ : L → ℝ) (ψ : V → E) (l : L) :
    rot K (gaugeTurn N χ θ l) (gaugePsi K χ ψ (N.src l)) =
      rot K (χ (N.dst l)) (rot K (θ l) (ψ (N.src l))) := by
  unfold gaugePsi
  rw [← Module.End.mul_apply, ← Module.End.mul_apply]
  exact congrArg (fun f : Module.End ℝ E => f (ψ (N.src l)))
    (linkTransport_gauge_cov N K hK χ θ l)

include hK hskew in
/-- Changing `ψ(x) ↦ rot K (χ x) (ψ x)` alone changes each link's effective turn by
`-(χ(end) - χ(start))` in both `covBondRe` and `covBondIm`. -/
theorem covBond_gaugePsi (χ : V → ℝ) (θ : L → ℝ) (ψ : V → E) (l : L) :
    covBondRe N K θ (gaugePsi K χ ψ) l =
      covBondRe N K (fun l' => θ l' - (χ (N.dst l') - χ (N.src l'))) ψ l ∧
    covBondIm N K θ (gaugePsi K χ ψ) l =
      covBondIm N K (fun l' => θ l' - (χ (N.dst l') - χ (N.src l'))) ψ l := by
  unfold covBondRe covBondIm gaugePsi
  have hL : rot K (θ l) (rot K (χ (N.src l)) (ψ (N.src l))) =
      rot K (θ l + χ (N.src l)) (ψ (N.src l)) := by
    rw [← Module.End.mul_apply, rot_add K hK]
  have h1 : inner ℝ (rot K (θ l + χ (N.src l)) (ψ (N.src l))) (rot K (χ (N.dst l)) (ψ (N.dst l))) =
      inner ℝ (rot K (θ l - (χ (N.dst l) - χ (N.src l))) (ψ (N.src l))) (ψ (N.dst l)) := by
    rw [inner_rot_rot K hK hskew]
    have h0 : inner ℝ (rot K (θ l - (χ (N.dst l) - χ (N.src l))) (ψ (N.src l)))
        (rot K 0 (ψ (N.dst l))) =
        Real.cos (0 - (θ l - (χ (N.dst l) - χ (N.src l)))) * inner ℝ (ψ (N.src l)) (ψ (N.dst l)) +
        Real.sin (0 - (θ l - (χ (N.dst l) - χ (N.src l)))) * inner ℝ (K (ψ (N.src l))) (ψ (N.dst l)) :=
      inner_rot_rot K hK hskew _ _ _ _
    rw [rot_zero, Module.End.one_apply] at h0
    rw [h0]
    congr 2 <;> ring_nf
  have h2 : inner ℝ (K (rot K (θ l + χ (N.src l)) (ψ (N.src l)))) (rot K (χ (N.dst l)) (ψ (N.dst l))) =
      inner ℝ (K (rot K (θ l - (χ (N.dst l) - χ (N.src l))) (ψ (N.src l)))) (ψ (N.dst l)) := by
    rw [inner_K_rot_rot K hK hskew]
    have h0 : inner ℝ (K (rot K (θ l - (χ (N.dst l) - χ (N.src l))) (ψ (N.src l))))
        (rot K 0 (ψ (N.dst l))) =
        Real.cos (0 - (θ l - (χ (N.dst l) - χ (N.src l)))) * inner ℝ (K (ψ (N.src l))) (ψ (N.dst l)) -
        Real.sin (0 - (θ l - (χ (N.dst l) - χ (N.src l)))) * inner ℝ (ψ (N.src l)) (ψ (N.dst l)) :=
      inner_K_rot_rot K hK hskew _ _ _ _
    rw [rot_zero, Module.End.one_apply] at h0
    rw [h0]
    congr 2 <;> ring_nf
  exact ⟨by rw [hL]; exact h1, by rw [hL]; exact h2⟩

include hK hskew in
/-- **Gauge invariance of covariant bonds and covariant link differences** under simultaneous
`(ψ, θ) ↦ (gaugePsi K χ ψ, gaugeTurn N χ θ)`. -/
theorem covBond_gauge_inv (χ : V → ℝ) (θ : L → ℝ) (ψ : V → E) (l : L) :
    covBondRe N K (gaugeTurn N χ θ) (gaugePsi K χ ψ) l = covBondRe N K θ ψ l ∧
    covBondIm N K (gaugeTurn N χ θ) (gaugePsi K χ ψ) l = covBondIm N K θ ψ l ∧
    covDiff N K (gaugeTurn N χ θ) (gaugePsi K χ ψ) l = rot K (χ (N.dst l)) (covDiff N K θ ψ l) ∧
    ‖covDiff N K (gaugeTurn N χ θ) (gaugePsi K χ ψ) l‖ ^ 2 = ‖covDiff N K θ ψ l‖ ^ 2 := by
  have hcov : covDiff N K (gaugeTurn N χ θ) (gaugePsi K χ ψ) l =
      rot K (χ (N.dst l)) (covDiff N K θ ψ l) := by
    unfold covDiff
    rw [rot_gaugeTurn_apply N K hK χ θ ψ l]
    change rot K (χ (N.dst l)) (ψ (N.dst l)) - rot K (χ (N.dst l)) (rot K (θ l) (ψ (N.src l))) =
      rot K (χ (N.dst l)) (ψ (N.dst l) - rot K (θ l) (ψ (N.src l)))
    rw [map_sub]
  refine ⟨?_, ?_, hcov, ?_⟩
  · unfold covBondRe
    rw [rot_gaugeTurn_apply N K hK χ θ ψ l]
    change inner ℝ (rot K (χ (N.dst l)) (rot K (θ l) (ψ (N.src l))))
        (rot K (χ (N.dst l)) (ψ (N.dst l))) = _
    rw [inner_rot_rot K hK hskew]
    simp
  · unfold covBondIm
    rw [rot_gaugeTurn_apply N K hK χ θ ψ l]
    change inner ℝ (K (rot K (χ (N.dst l)) (rot K (θ l) (ψ (N.src l)))))
        (rot K (χ (N.dst l)) (ψ (N.dst l))) = _
    rw [inner_K_rot_rot K hK hskew]
    simp
  · rw [hcov, norm_rot K hK hskew]

include hskew in
/-- On a nontrivial space (`∃ v : E, v ≠ 0`), `rot K α = 1` forces `cos α = 1` and `sin α = 0`. -/
theorem rot_eq_one_forces_angle {v : E} (hv : v ≠ 0) {α : ℝ} (h : rot K α v = v) :
    Real.cos α = 1 ∧ Real.sin α = 0 := by
  have h0 : inner ℝ v (K v) = 0 := by
    have hs := hskew v v
    have hc := real_inner_comm (K v) v
    linarith
  have hvv : inner ℝ v v ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hi : inner ℝ v (rot K α v) = inner ℝ v v := by rw [h]
  have hcos_mul : Real.cos α * inner ℝ v v = inner ℝ v v := by
    have e : rot K α v = Real.cos α • v - Real.sin α • K v := by simp [rot]
    rw [e, inner_sub_right, inner_smul_right, inner_smul_right] at hi
    simp only [h0, mul_zero, sub_zero] at hi
    exact hi
  have hcos : Real.cos α = 1 := by
    apply mul_right_cancel₀ hvv
    linarith
  have hsin_sq : Real.sin α ^ 2 = 0 := by
    have := Real.sin_sq_add_cos_sq α
    rw [hcos] at this
    linarith
  exact ⟨hcos, sq_eq_zero_iff.mp hsin_sq⟩

include hK hskew in
/-- **Necessity of `χ(end) - χ(start)`:** if link transport with `θ'` intertwines the gauge
transformation `ψ(x) ↦ rot K (χ x) (ψ x)` on a nontrivial space, then `θ' l` must equal
`θ l + χ(dst l) - χ(src l)` modulo `2π` (`cos Δ = 1, sin Δ = 0`). -/
theorem gaugeTurn_forced {v : E} (hv : v ≠ 0) (χ : V → ℝ) (θ θ' : L → ℝ) (l : L)
    (hcov : rot K (θ' l) * rot K (χ (N.src l)) = rot K (χ (N.dst l)) * rot K (θ l)) :
    Real.cos (θ' l - (θ l + χ (N.dst l) - χ (N.src l))) = 1 ∧
    Real.sin (θ' l - (θ l + χ (N.dst l) - χ (N.src l))) = 0 := by
  have h1 : rot K (θ' l + χ (N.src l)) = rot K (χ (N.dst l) + θ l) := by
    rw [← rot_add K hK, ← rot_add K hK, hcov]
  have h2 : rot K (θ' l - (θ l + χ (N.dst l) - χ (N.src l))) = 1 := by
    calc rot K (θ' l - (θ l + χ (N.dst l) - χ (N.src l)))
        = rot K ((θ' l + χ (N.src l)) + -(χ (N.dst l) + θ l)) := by congr 1; ring
      _ = rot K (θ' l + χ (N.src l)) * rot K (-(χ (N.dst l) + θ l)) := (rot_add K hK _ _).symm
      _ = rot K (χ (N.dst l) + θ l) * rot K (-(χ (N.dst l) + θ l)) := by rw [h1]
      _ = rot K ((χ (N.dst l) + θ l) + -(χ (N.dst l) + θ l)) := rot_add K hK _ _
      _ = 1 := by simp [rot_zero]
  exact rot_eq_one_forces_angle K hskew hv (congrArg (fun f : Module.End ℝ E => f v) h2)

end GaugeOnNet

/-! ### 2. Chains of links, `chainTurn`, `chainOp`, and closed-chain invariance -/

section Chains

/-- A chain of directed links on `N : Net V L` from `x` to `y`. -/
inductive NetChain {V L : Type*} (N : Net V L) : V → V → Type _ where
  | nil (x : V) : NetChain N x x
  | cons {x y z : V} (l : L) (hsrc : N.src l = x) (hdst : N.dst l = y)
      (c : NetChain N y z) : NetChain N x z

variable {V L : Type*} {N : Net V L}

/-- Concatenation of two chains. -/
def NetChain.append : ∀ {x y z : V}, NetChain N x y → NetChain N y z → NetChain N x z
  | _, _, _, NetChain.nil _, c₂ => c₂
  | _, _, _, NetChain.cons l hs hd c₁, c₂ => NetChain.cons l hs hd (NetChain.append c₁ c₂)

/-- Reversal of a chain using `N.rev`. -/
def NetChain.rev : ∀ {x y : V}, NetChain N x y → NetChain N y x
  | _, _, NetChain.nil x => NetChain.nil x
  | _, _, NetChain.cons l hs hd c =>
      NetChain.append (NetChain.rev c) (NetChain.cons (N.rev l)
        (by rw [N.src_rev, hd])
        (by rw [N.dst_rev, hs])
        (NetChain.nil _))

/-- Number of link steps in a chain. -/
def NetChain.length : ∀ {x y : V}, NetChain N x y → ℕ
  | _, _, NetChain.nil _ => 0
  | _, _, NetChain.cons _ _ _ c => c.length + 1

/-- List of directed links traversed by a chain. -/
def NetChain.links : ∀ {x y : V}, NetChain N x y → List L
  | _, _, NetChain.nil _ => []
  | _, _, NetChain.cons l _ _ c => l :: c.links

/-- List of vertices visited by a chain (including both endpoints). -/
def NetChain.vertices : ∀ {x y : V}, NetChain N x y → List V
  | x, _, NetChain.nil _ => [x]
  | x, _, NetChain.cons _ _ _ c => x :: c.vertices

/-- Closed loop formed by two ways `c₁, c₂` from `A` to `B`: `A →c₁→ B →rev c₂→ A`. -/
def loopOf {A B : V} (c₁ c₂ : NetChain N A B) : NetChain N A A :=
  NetChain.append c₁ (NetChain.rev c₂)

/-- Sum of link turns along a chain. -/
def chainTurn (N : Net V L) (θ : L → ℝ) : ∀ {x y : V}, NetChain N x y → ℝ
  | _, _, NetChain.nil _ => 0
  | _, _, NetChain.cons l _ _ c => θ l + chainTurn N θ c

section Op

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Accumulated rotation operator along a chain: applying `rot K (θ l)` step by step. -/
def chainOp (N : Net V L) (K : Module.End ℝ E) (θ : L → ℝ) :
    ∀ {x y : V}, NetChain N x y → Module.End ℝ E
  | _, _, NetChain.nil _ => 1
  | _, _, NetChain.cons l _ _ c => chainOp N K θ c * rot K (θ l)

theorem chainOp_eq_rot (K : Module.End ℝ E) (hK : K * K = -1) (θ : L → ℝ) :
    ∀ {x y : V} (c : NetChain N x y), chainOp N K θ c = rot K (chainTurn N θ c)
  | _, _, NetChain.nil _ => by simp [chainOp, chainTurn, rot_zero]
  | _, _, NetChain.cons l _ _ c => by
      simp only [chainOp, chainTurn, chainOp_eq_rot K hK θ c, rot_add K hK]
      congr 1
      ring

end Op

theorem chainTurn_append (θ : L → ℝ) :
    ∀ {x y z : V} (c₁ : NetChain N x y) (c₂ : NetChain N y z),
      chainTurn N θ (NetChain.append c₁ c₂) = chainTurn N θ c₁ + chainTurn N θ c₂
  | _, _, _, NetChain.nil _, _ => by simp [NetChain.append, chainTurn]
  | _, _, _, NetChain.cons l _ _ c₁, c₂ => by
      simp [NetChain.append, chainTurn, chainTurn_append θ c₁ c₂, add_assoc]

theorem chainTurn_rev {θ : L → ℝ} (hθ : IsSkewTurn N θ) :
    ∀ {x y : V} (c : NetChain N x y),
      chainTurn N θ (NetChain.rev c) = -chainTurn N θ c
  | _, _, NetChain.nil _ => by simp [NetChain.rev, chainTurn]
  | _, _, NetChain.cons l _ _ c => by
      simp only [NetChain.rev, chainTurn_append, chainTurn, hθ l, chainTurn_rev hθ c]
      ring

theorem chainTurn_loopOf {θ : L → ℝ} (hθ : IsSkewTurn N θ) {A B : V}
    (c₁ c₂ : NetChain N A B) :
    chainTurn N θ (loopOf c₁ c₂) = chainTurn N θ c₁ - chainTurn N θ c₂ := by
  unfold loopOf
  rw [chainTurn_append, chainTurn_rev hθ]
  ring

theorem chainTurn_add (θ₁ θ₂ : L → ℝ) :
    ∀ {x y : V} (c : NetChain N x y),
      chainTurn N (fun l => θ₁ l + θ₂ l) c = chainTurn N θ₁ c + chainTurn N θ₂ c
  | _, _, NetChain.nil _ => by simp [chainTurn]
  | _, _, NetChain.cons l _ _ c => by
      simp only [chainTurn, chainTurn_add θ₁ θ₂ c]
      ring

theorem chainTurn_sub (θ₁ θ₂ : L → ℝ) :
    ∀ {x y : V} (c : NetChain N x y),
      chainTurn N (fun l => θ₁ l - θ₂ l) c = chainTurn N θ₁ c - chainTurn N θ₂ c
  | _, _, NetChain.nil _ => by simp [chainTurn]
  | _, _, NetChain.cons l _ _ c => by
      simp only [chainTurn, chainTurn_sub θ₁ θ₂ c]
      ring

/-- Under a gauge change `θ' l = θ l + χ (dst l) - χ (src l)`, the chain sum shifts by
`χ B - χ A` (endpoints only). -/
theorem chainTurn_gauge (χ : V → ℝ) (θ : L → ℝ) :
    ∀ {A B : V} (c : NetChain N A B),
      chainTurn N (gaugeTurn N χ θ) c = chainTurn N θ c + χ B - χ A
  | A, _, NetChain.nil _ => by simp [chainTurn]
  | A, _, NetChain.cons (y := y) (z := B) l hs hd c => by
      have ih := chainTurn_gauge χ θ c
      dsimp only [chainTurn]
      rw [ih]
      unfold gaugeTurn
      rw [hs, hd]
      ring

/-- **Closed-chain invariance:** the sum of turns round any closed chain is unchanged by a gauge
transformation `θ l ↦ θ l + χ (dst l) - χ (src l)`. -/
theorem closed_chainTurn_gauge_inv (χ : V → ℝ) (θ : L → ℝ) {A : V} (c : NetChain N A A) :
    chainTurn N (gaugeTurn N χ θ) c = chainTurn N θ c := by
  rw [chainTurn_gauge]
  ring

/-- Operator gauge invariance around a closed chain, and covariance around an open chain. -/
theorem chainOp_gauge_cov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Module.End ℝ E) (hK : K * K = -1) (χ : V → ℝ) (θ : L → ℝ) {A B : V}
    (c : NetChain N A B) :
    chainOp N K (gaugeTurn N χ θ) c * rot K (χ A) = rot K (χ B) * chainOp N K θ c := by
  rw [chainOp_eq_rot K hK, chainOp_eq_rot K hK, chainTurn_gauge, rot_add K hK, rot_add K hK]
  congr 1
  ring

theorem closed_chainOp_gauge_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Module.End ℝ E) (hK : K * K = -1) (χ : V → ℝ) (θ : L → ℝ) {A : V}
    (c : NetChain N A A) :
    chainOp N K (gaugeTurn N χ θ) c = chainOp N K θ c := by
  rw [chainOp_eq_rot K hK, chainOp_eq_rot K hK, closed_chainTurn_gauge_inv]

end Chains

/-! ### 3. Two-way interference `2 ‖v‖² (1 + cos Φ)` depending only on the loop sum `Φ` -/

section Interference

variable {V L : Type*} {N : Net V L}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Two-way Aharonov-Bohm interference on any net:** two ways `c₁, c₂` from `A` to `B`
interfere with `2 ‖v‖² (1 + cos Φ)` where `Φ = chainTurn N θ (loopOf c₁ c₂)` is the sum of turns
round the closed loop `c₁ ++ rev c₂`, invariant under gauge transformations `χ` and unchanged by
a common `K`-commuting isometry `U₀^m` along equal-length paths. -/
theorem two_ways_interfere_net (K : Module.End ℝ E) (hK : K * K = -1)
    (hskew : ∀ v w : E, inner ℝ (K v) w = - inner ℝ v (K w))
    {θ : L → ℝ} (hθ : IsSkewTurn N θ) {A B : V} (c₁ c₂ : NetChain N A B) :
    let Φ := chainTurn N θ (loopOf c₁ c₂)
    chainOp N K θ c₁ = rot K Φ * chainOp N K θ c₂ ∧
    (∀ v : E, ‖(chainOp N K θ c₁ + chainOp N K θ c₂) v‖ ^ 2 =
      2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) ∧
    (∀ (χ : V → ℝ) (v : E),
      ‖(chainOp N K (gaugeTurn N χ θ) c₁ + chainOp N K (gaugeTurn N χ θ) c₂) (rot K (χ A) v)‖ ^ 2 =
        2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) ∧
    (∀ (U₀ : Module.End ℝ E), (∀ u : E, ‖U₀ u‖ = ‖u‖) →
      ∀ (m : ℕ) (v : E),
        ‖((U₀ ^ m * chainOp N K θ c₁) + (U₀ ^ m * chainOp N K θ c₂)) v‖ ^ 2 =
          2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) := by
  intro Φ
  have hΦ : Φ = chainTurn N θ c₁ - chainTurn N θ c₂ := chainTurn_loopOf hθ c₁ c₂
  have hsplit : chainOp N K θ c₁ = rot K Φ * chainOp N K θ c₂ := by
    rw [chainOp_eq_rot K hK, chainOp_eq_rot K hK, rot_add K hK, hΦ]
    congr 1
    ring
  have hinterf : ∀ v : E, ‖(chainOp N K θ c₁ + chainOp N K θ c₂) v‖ ^ 2 =
      2 * ‖v‖ ^ 2 * (1 + Real.cos Φ) := by
    intro v
    rw [chainOp_eq_rot K hK, chainOp_eq_rot K hK, fringe K hK hskew, ← hΦ]
  have hgauge : ∀ (χ : V → ℝ) (v : E),
      ‖(chainOp N K (gaugeTurn N χ θ) c₁ + chainOp N K (gaugeTurn N χ θ) c₂) (rot K (χ A) v)‖ ^ 2 =
        2 * ‖v‖ ^ 2 * (1 + Real.cos Φ) := by
    intro χ v
    have hc1 := congrArg (fun f : Module.End ℝ E => f v) (chainOp_gauge_cov K hK χ θ c₁)
    have hc2 := congrArg (fun f : Module.End ℝ E => f v) (chainOp_gauge_cov K hK χ θ c₂)
    simp only [Module.End.mul_apply] at hc1 hc2
    have hsum : (chainOp N K (gaugeTurn N χ θ) c₁ + chainOp N K (gaugeTurn N χ θ) c₂) (rot K (χ A) v) =
        rot K (χ B) ((chainOp N K θ c₁ + chainOp N K θ c₂) v) := by
      simp only [LinearMap.add_apply, hc1, hc2, map_add]
    rw [hsum, norm_rot K hK hskew, hinterf v]
  have hU0 : ∀ (U₀ : Module.End ℝ E), (∀ u : E, ‖U₀ u‖ = ‖u‖) → ∀ (m : ℕ) (v : E),
      ‖((U₀ ^ m * chainOp N K θ c₁) + (U₀ ^ m * chainOp N K θ c₂)) v‖ ^ 2 =
        2 * ‖v‖ ^ 2 * (1 + Real.cos Φ) := by
    intro U₀ hiso m v
    have hsum : ((U₀ ^ m * chainOp N K θ c₁) + (U₀ ^ m * chainOp N K θ c₂)) v =
        (U₀ ^ m) ((chainOp N K θ c₁ + chainOp N K θ c₂) v) := by
      simp only [LinearMap.add_apply, Module.End.mul_apply, map_add]
    rw [hsum, norm_pow_apply U₀ hiso, hinterf v]
  exact ⟨hsplit, hinterf, hgauge, hU0⟩

/-- **Local removal on any vertex-simple chain:** if `c : NetChain N A B` visits no vertex twice
(`c.vertices.Nodup`), there exists a gauge function `χ : V → ℝ` making `gaugeTurn N χ θ l = 0` on
every link `l` in `c.links`. -/
theorem remove_turn_on_simple_chain (θ : L → ℝ) :
    ∀ {A B : V} (c : NetChain N A B), c.vertices.Nodup →
      ∃ χ : V → ℝ, ∀ l ∈ c.links, gaugeTurn N χ θ l = 0 := by
  classical
  have hmem_src_dst : ∀ {x y : V} (w : NetChain N x y) {l : L},
      l ∈ w.links → N.src l ∈ w.vertices ∧ N.dst l ∈ w.vertices := by
    intro x y w
    induction w with
    | nil x =>
      intro l hl
      simp [NetChain.links] at hl
    | @cons x y z l₀ hs hd w ih =>
      intro l hl
      simp only [NetChain.links, List.mem_cons] at hl
      rcases hl with rfl | hl'
      · refine ⟨?_, ?_⟩
        · simp [NetChain.vertices, hs]
        · rw [hd]
          cases w <;> simp [NetChain.vertices]
      · obtain ⟨h1, h2⟩ := ih hl'
        exact ⟨by simp [NetChain.vertices, h1], by simp [NetChain.vertices, h2]⟩
  intro A B c hnodup
  induction c with
  | nil x =>
    exact ⟨fun _ => 0, fun l hl => by simp [NetChain.links] at hl⟩
  | @cons x y z l hs hd c ih =>
    simp only [NetChain.vertices, List.nodup_cons] at hnodup
    obtain ⟨hx_not_mem, hc_nodup⟩ := hnodup
    obtain ⟨χ', hχ'⟩ := ih hc_nodup
    refine ⟨fun u => if u = x then χ' y + θ l else χ' u, fun l' hl' => ?_⟩
    simp only [NetChain.links, List.mem_cons] at hl'
    rcases hl' with rfl | hl'_mem
    · have hy_mem : y ∈ c.vertices := by cases c <;> simp [NetChain.vertices]
      have hy_ne_x : y ≠ x := fun h => hx_not_mem (h ▸ hy_mem)
      unfold gaugeTurn
      rw [hs, hd]
      simp [hy_ne_x]
      ring
    · obtain ⟨hsrc_mem, hdst_mem⟩ := hmem_src_dst c hl'_mem
      have hsrc_ne_x : N.src l' ≠ x := fun h => hx_not_mem (h ▸ hsrc_mem)
      have hdst_ne_x : N.dst l' ≠ x := fun h => hx_not_mem (h ▸ hdst_mem)
      have hold := hχ' l' hl'_mem
      unfold gaugeTurn at hold ⊢
      simp [hdst_ne_x, hsrc_ne_x, hold]

end Interference

/-! ### 4. Connectedness, pure-gauge iff, and local link removal on `towerNet n hn` -/

section TowerNetGauge

/-- Chains of directed links on the tower's own net `towerNet n hn`. -/
abbrev LinkChain (n : ℕ) [NeZero n] (hn : 2 ≤ n) : Place n → Place n → Type :=
  NetChain (towerNet n hn)

/-- Walk `k` forward steps along coordinate axis `i : Fin 4` starting at `x`. -/
def walkAxis {n : ℕ} [NeZero n] {hn : 2 ≤ n} (i : Fin 4) :
    (k : ℕ) → (x : Place n) → LinkChain n hn x (x + k • ei n i)
  | 0, x => by simpa [zero_smul, add_zero] using NetChain.nil (N := towerNet n hn) x
  | k + 1, x =>
      NetChain.append (walkAxis i k x)
        (NetChain.cons (i, true, x + k • ei n i) rfl
          (by
            change x + k • ei n i + step n true i = x + (k + 1) • ei n i
            rw [show step n true i = ei n i from rfl, add_nsmul, one_nsmul, add_assoc])
          (NetChain.nil _))

/-- Walk `k` backward steps along coordinate axis `i : Fin 4` starting at `x`. -/
def walkNegAxis {n : ℕ} [NeZero n] {hn : 2 ≤ n} (i : Fin 4) :
    (k : ℕ) → (x : Place n) → LinkChain n hn x (x - k • ei n i)
  | 0, x =>
      have h0 : x = x - (0 : ℕ) • ei n i := by simp
      h0 ▸ NetChain.nil (N := towerNet n hn) x
  | k + 1, x =>
      NetChain.append (walkNegAxis i k x)
        (NetChain.cons (i, false, x - k • ei n i) rfl
          (by
            change x - k • ei n i + step n false i = x - (k + 1) • ei n i
            rw [show step n false i = -ei n i from rfl, add_nsmul, one_nsmul]
            abel)
          (NetChain.nil _))

/-- **Connectedness of `towerNet n hn`** (proven, not assumed): every two places `x, y : Place n`
are joined by a concrete `LinkChain`. -/
theorem towerNet_connected (n : ℕ) [NeZero n] (hn : 2 ≤ n) (x y : Place n) :
    Nonempty (LinkChain n hn x y) := by
  let d : Place n := y - x
  let c0 := walkAxis (hn := hn) 0 (d 0).val x
  let c1 := walkAxis (hn := hn) 1 (d 1).val (x + (d 0).val • ei n 0)
  let c2 := walkAxis (hn := hn) 2 (d 2).val
    (x + (d 0).val • ei n 0 + (d 1).val • ei n 1)
  let c3 := walkAxis (hn := hn) 3 (d 3).val
    (x + (d 0).val • ei n 0 + (d 1).val • ei n 1 + (d 2).val • ei n 2)
  have hend : x + (d 0).val • ei n 0 + (d 1).val • ei n 1 + (d 2).val • ei n 2 +
      (d 3).val • ei n 3 = y := by
    ext j
    have hval : ∀ k : Fin 4, (d k).val • (1 : ZMod n) = y k - x k := fun k => by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
    fin_cases j <;>
      simp only [Pi.add_apply, Pi.smul_apply, ei, Pi.single_apply] <;>
      simp [hval]
  exact ⟨hend ▸ NetChain.append (NetChain.append (NetChain.append c0 c1) c2) c3⟩

/-- **Complete loop-sum iff on `towerNet n hn`:** two link-turn assignments `θ₁, θ₂ : Link n → ℝ`
differ by a local gauge transformation `χ (dst l) - χ (src l)` if and only if they have the same
turn sum around every closed chain. -/
theorem link_turns_pure_gauge_iff (n : ℕ) [NeZero n] (hn : 2 ≤ n) (θ₁ θ₂ : Link n → ℝ) :
    (∃ χ : Place n → ℝ, θ₁ = gaugeTurn (towerNet n hn) χ θ₂) ↔
      ∀ (x : Place n) (c : LinkChain n hn x x),
        chainTurn (towerNet n hn) θ₁ c = chainTurn (towerNet n hn) θ₂ c := by
  constructor
  · rintro ⟨χ, rfl⟩ x c
    exact closed_chainTurn_gauge_inv χ θ₂ c
  · intro hloop
    let α : Link n → ℝ := fun l => θ₁ l - θ₂ l
    have hα_loop : ∀ (x : Place n) (c : LinkChain n hn x x),
        chainTurn (towerNet n hn) α c = 0 := by
      intro x c
      change chainTurn (towerNet n hn) (fun l => θ₁ l - θ₂ l) c = 0
      rw [chainTurn_sub, hloop x c, sub_self]
    have hα_skew : IsSkewTurn (towerNet n hn) α := by
      intro l
      let c2 : LinkChain n hn ((towerNet n hn).src l) ((towerNet n hn).src l) :=
        NetChain.cons l rfl rfl
          (NetChain.cons ((towerNet n hn).rev l)
            ((towerNet n hn).src_rev l) ((towerNet n hn).dst_rev l)
            (NetChain.nil _))
      have h0 : chainTurn (towerNet n hn) α c2 = 0 := hα_loop _ c2
      simp only [c2, chainTurn, add_zero] at h0
      linarith
    let p : ∀ x : Place n, LinkChain n hn 0 x :=
      fun x => Classical.choice (towerNet_connected n hn 0 x)
    let χ : Place n → ℝ := fun x => chainTurn (towerNet n hn) α (p x)
    refine ⟨χ, funext fun l => ?_⟩
    set x := (towerNet n hn).src l
    set y := (towerNet n hn).dst l
    let c : LinkChain n hn 0 0 :=
      NetChain.append (p x) (NetChain.cons l rfl rfl (NetChain.rev (p y)))
    have h0 : chainTurn (towerNet n hn) α c = 0 := hα_loop 0 c
    simp only [c, chainTurn_append, chainTurn, chainTurn_rev hα_skew] at h0
    have hα_eq : α l = χ y - χ x := by
      change α l = chainTurn (towerNet n hn) α (p y) - chainTurn (towerNet n hn) α (p x)
      linarith
    unfold gaugeTurn
    have hθ : θ₁ l - θ₂ l = α l := rfl
    linarith

/-- Every link `l` of `towerNet n hn` (`n ≥ 2`) has distinct endpoints `src l ≠ dst l`. -/
theorem towerNet_src_ne_dst (n : ℕ) [NeZero n] (hn : 2 ≤ n) (l : Link n) :
    (towerNet n hn).src l ≠ (towerNet n hn).dst l := by
  intro h
  have hdst : (towerNet n hn).dst l = (towerNet n hn).src l + step n l.2.1 l.1 := rfl
  rw [hdst] at h
  have hstep : step n l.2.1 l.1 = 0 := by
    calc step n l.2.1 l.1 = ((towerNet n hn).src l + step n l.2.1 l.1) - (towerNet n hn).src l := by abel
      _ = (towerNet n hn).src l - (towerNet n hn).src l := by rw [← h]
      _ = 0 := sub_self _
  exact step_ne n hn l.2.1 l.1 hstep

/-- **Single-link local removal:** for ANY link-turn assignment `θ : Link n → ℝ` and ANY link
`l : Link n`, there exists a gauge `χ : Place n → ℝ` removing the turn on `l` (and on `rev l` too
when `IsSkewTurn`). -/
theorem remove_turn_on_single_link (n : ℕ) [NeZero n] (hn : 2 ≤ n) (θ : Link n → ℝ) (l : Link n) :
    ∃ χ : Place n → ℝ,
      gaugeTurn (towerNet n hn) χ θ l = 0 ∧
      (IsSkewTurn (towerNet n hn) θ → gaugeTurn (towerNet n hn) χ θ ((towerNet n hn).rev l) = 0) := by
  let χ : Place n → ℝ := fun x => if x = (towerNet n hn).dst l then -θ l else 0
  have hne : (towerNet n hn).src l ≠ (towerNet n hn).dst l := towerNet_src_ne_dst n hn l
  have hl : gaugeTurn (towerNet n hn) χ θ l = 0 := by
    unfold gaugeTurn
    simp only [χ, ↓reduceIte, hne]
    ring
  refine ⟨χ, hl, fun hskew => ?_⟩
  have hrev := gaugeTurn_skew (towerNet n hn) (χ := χ) hskew l
  rw [hl, neg_zero] at hrev
  exact hrev

end TowerNetGauge

/-! ### 5. Explicit Aharonov-Bohm witnesses on `towerNet n hn` and `(P16, Kp)` -/

section Witnesses

/-- Elementary 4-link plaquette `x → x + e_i → x + e_i + e_j → x + e_j → x` on `towerNet n hn`. -/
def plaquetteChain (n : ℕ) [NeZero n] (hn : 2 ≤ n) (x : Place n) (i j : Fin 4) :
    LinkChain n hn x x :=
  NetChain.cons (i, true, x) rfl (by simp [towerNet, step])
    (NetChain.cons (j, true, x + ei n i) rfl (by simp [towerNet, step])
      (NetChain.cons (i, false, x + ei n i + ei n j) rfl
        (by
          change x + ei n i + ei n j + step n false i = x + ei n j
          simp [step]
          abel)
        (NetChain.cons (j, false, x + ei n j) rfl
          (by
            change x + ei n j + step n false j = x
            simp [step])
          (NetChain.nil x))))

/-- **Witness 1: Flat torus connection** on `towerNet n hn` (`n ≥ 2`): constant turn `Φ / n`
along `+e₀`, `-Φ / n` along `-e₀`, `0` on `i ≠ 0`. -/
def flatTorusTurn (n : ℕ) (Φ : ℝ) : Link n → ℝ
  | (0, true, _) => Φ / n
  | (0, false, _) => -(Φ / n)
  | (_, _, _) => 0

theorem flatTorusTurn_skew (n : ℕ) [NeZero n] (hn : 2 ≤ n) (Φ : ℝ) :
    IsSkewTurn (towerNet n hn) (flatTorusTurn n Φ) := by
  intro ⟨i, b, x⟩
  fin_cases i <;> cases b <;> simp [towerNet, flatTorusTurn]

/-- **Zero local flux everywhere:** every elementary 4-link plaquette anywhere in `towerNet n hn`
has zero turn sum under `flatTorusTurn n Φ`. -/
theorem flatTorusTurn_plaquette_zero (n : ℕ) [NeZero n] (hn : 2 ≤ n) (Φ : ℝ)
    (x : Place n) (i j : Fin 4) :
    chainTurn (towerNet n hn) (flatTorusTurn n Φ) (plaquetteChain n hn x i j) = 0 := by
  dsimp only [plaquetteChain, chainTurn]
  fin_cases i <;> fin_cases j <;> simp [flatTorusTurn]

/-- Way 1 on the flat torus: `1` step along `+e₀` from `0` to `ei n 0`. -/
def torusWay1 (n : ℕ) [NeZero n] (hn : 2 ≤ n) : LinkChain n hn 0 (ei n 0) :=
  NetChain.cons (0, true, 0) rfl (by simp [towerNet, step]) (NetChain.nil _)

/-- Way 2 on the flat torus: `n - 1` steps along `-e₀` from `0` to `ei n 0`. -/
def torusWay2 (n : ℕ) [NeZero n] (hn : 2 ≤ n) : LinkChain n hn 0 (ei n 0) :=
  have hend : (0 : Place n) - (n - 1) • ei n 0 = ei n 0 := by
    ext i
    have hcast : ((n - 1 : ℕ) : ZMod n) = (-1 : ZMod n) := by
      have h1 : (n - 1 : ℕ) + 1 = n := by omega
      have h2 : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
        calc ((n - 1 : ℕ) : ZMod n) + 1 = ((n : ℕ) : ZMod n) := by rw [← h1]; push_cast; rfl
          _ = 0 := ZMod.natCast_self n
      exact eq_neg_of_add_eq_zero_left h2
    fin_cases i
    · simp [ei, hcast]
    · simp [ei]
    · simp [ei]
    · simp [ei]
  hend ▸ walkNegAxis (hn := hn) 0 (n - 1) 0

private lemma chainTurn_eqRec {V L : Type*} (N : Net V L) (θ : L → ℝ) {x y y' : V}
    (h : y = y') (c : NetChain N x y) : chainTurn N θ (h ▸ c) = chainTurn N θ c := by
  subst h; rfl

private lemma links_eqRec {V L : Type*} (N : Net V L) {x y y' : V}
    (h : y = y') (c : NetChain N x y) : (h ▸ c).links = c.links := by
  subst h; rfl

theorem walkNegAxis_flatTorusTurn (n : ℕ) [NeZero n] (hn : 2 ≤ n) (Φ : ℝ) (k : ℕ) (x : Place n) :
    chainTurn (towerNet n hn) (flatTorusTurn n Φ) (walkNegAxis (hn := hn) 0 k x) =
      -(k : ℝ) * (Φ / n) := by
  induction k with
  | zero =>
      unfold walkNegAxis
      rw [chainTurn_eqRec]
      simp [chainTurn]
  | succ k ih =>
      simp only [walkNegAxis, chainTurn_append, ih, chainTurn, flatTorusTurn, add_zero]
      push_cast
      ring

/-- On `flatTorusTurn`, `torusWay1` and `torusWay2` enclose total turn `Φ`, yet every link on
`torusWay1` (simultaneously) and every link on `torusWay2` (simultaneously) can be gauged to `0`. -/
theorem flatTorusTurn_ways_and_local_removal (n : ℕ) [NeZero n] (hn : 2 ≤ n) (Φ : ℝ) :
    chainTurn (towerNet n hn) (flatTorusTurn n Φ) (loopOf (torusWay1 n hn) (torusWay2 n hn)) = Φ ∧
    (∃ χ₁ : Place n → ℝ, ∀ l ∈ (torusWay1 n hn).links,
      gaugeTurn (towerNet n hn) χ₁ (flatTorusTurn n Φ) l = 0) ∧
    (∃ χ₂ : Place n → ℝ, ∀ l ∈ (torusWay2 n hn).links,
      gaugeTurn (towerNet n hn) χ₂ (flatTorusTurn n Φ) l = 0) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hw1 : chainTurn (towerNet n hn) (flatTorusTurn n Φ) (torusWay1 n hn) = Φ / n := by
    simp [torusWay1, chainTurn, flatTorusTurn]
  have hw2 : chainTurn (towerNet n hn) (flatTorusTurn n Φ) (torusWay2 n hn) =
      -((n - 1 : ℕ) : ℝ) * (Φ / n) := by
    unfold torusWay2
    rw [chainTurn_eqRec, walkNegAxis_flatTorusTurn]
  have hloop : chainTurn (towerNet n hn) (flatTorusTurn n Φ)
      (loopOf (torusWay1 n hn) (torusWay2 n hn)) = Φ := by
    rw [chainTurn_loopOf (flatTorusTurn_skew n hn Φ), hw1, hw2]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hcast]
    field_simp
    ring
  have hrem1 : ∃ χ₁ : Place n → ℝ, ∀ l ∈ (torusWay1 n hn).links,
      gaugeTurn (towerNet n hn) χ₁ (flatTorusTurn n Φ) l = 0 := by
    obtain ⟨χ, hχ, _⟩ := remove_turn_on_single_link n hn (flatTorusTurn n Φ) (0, true, 0)
    refine ⟨χ, fun l hl => ?_⟩
    simp only [torusWay1, NetChain.links, List.mem_singleton] at hl
    subst hl
    exact hχ
  have hrem2 : ∃ χ₂ : Place n → ℝ, ∀ l ∈ (torusWay2 n hn).links,
      gaugeTurn (towerNet n hn) χ₂ (flatTorusTurn n Φ) l = 0 := by
    let χ₂ : Place n → ℝ := fun x => ((-x 0 : ZMod n).val : ℝ) * (Φ / n)
    have hlinks_walk : ∀ (k : ℕ) (hk : k ≤ n - 1),
        ∀ l ∈ (walkNegAxis (hn := hn) 0 k 0).links,
          gaugeTurn (towerNet n hn) χ₂ (flatTorusTurn n Φ) l = 0 := by
      intro k hk
      induction k with
      | zero =>
        intro l hl
        unfold walkNegAxis at hl
        rw [links_eqRec] at hl
        simp [NetChain.links] at hl
      | succ k ih =>
        have hlinks_app : ∀ {x y z : Place n} (a : LinkChain n hn x y) (b : LinkChain n hn y z),
            (NetChain.append a b).links = a.links ++ b.links := by
          intro x y z a b
          induction a with
          | nil _ => rfl
          | cons l hs hd a iha => simp [NetChain.append, NetChain.links, iha]
        intro l hl
        simp only [walkNegAxis, hlinks_app, NetChain.links, List.mem_append,
          List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact ih (by omega) l hl
        · unfold gaugeTurn flatTorusTurn
          have hsrc : (towerNet n hn).src (0, false, 0 - k • ei n 0) = 0 - k • ei n 0 := rfl
          have hdst : (towerNet n hn).dst (0, false, 0 - k • ei n 0) =
              0 - k • ei n 0 + step n false 0 := rfl
          rw [hsrc, hdst]
          have hs0 : -((0 - k • ei n 0) 0) = (k : ZMod n) := by
            simp [ei]
          have hd0 : -((0 - k • ei n 0 + step n false 0) 0) = ((k + 1 : ℕ) : ZMod n) := by
            simp [step, ei]
            ring
          have hvk : ((k : ZMod n).val : ℝ) = (k : ℝ) := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hvk1 : (((k + 1 : ℕ) : ZMod n).val : ℝ) = (k : ℝ) + 1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            simp [Nat.cast_add]
          simp only [χ₂, hs0, hd0, hvk, hvk1]
          ring
    refine ⟨χ₂, fun l hl => ?_⟩
    unfold torusWay2 at hl
    rw [links_eqRec] at hl
    exact hlinks_walk (n - 1) le_rfl l hl
  exact ⟨hloop, hrem1, hrem2⟩

/-- **Witness 2: Localized solenoid plaquette** on `towerNet n hn` (`n ≥ 2`): turn `+Φ` on
`(1, true, x)` when `x 0 = 1 ∧ x 1 = 0`, `-Φ` on its reverse `(1, false, x)` when `x 0 = 1 ∧ x 1 = 1`,
and `0` elsewhere. -/
def solenoidTurn (n : ℕ) (Φ : ℝ) : Link n → ℝ
  | (1, true, x) => if x 0 = 1 ∧ x 1 = 0 then Φ else 0
  | (1, false, x) => if x 0 = 1 ∧ x 1 = 1 then -Φ else 0
  | (_, _, _) => 0

theorem solenoidTurn_skew (n : ℕ) [NeZero n] (hn : 2 ≤ n) (Φ : ℝ) :
    IsSkewTurn (towerNet n hn) (solenoidTurn n Φ) := by
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  intro ⟨i, b, x⟩
  fin_cases i
  · cases b <;> simp [towerNet, solenoidTurn]
  · cases b
    · have h0 : (x + step n false 1) 0 = x 0 := by simp [step, ei]
      have h1 : (x + step n false 1) 1 = 0 ↔ x 1 = 1 := by
        simp [step, ei]
        constructor
        · intro h; linear_combination h
        · intro h; rw [h, add_neg_cancel]
      change solenoidTurn n Φ (1, true, x + step n false 1) = -solenoidTurn n Φ (1, false, x)
      simp only [solenoidTurn, h0, h1]
      split_ifs <;> ring
    · have h0 : (x + step n true 1) 0 = x 0 := by simp [step, ei]
      have h1 : (x + step n true 1) 1 = 1 ↔ x 1 = 0 := by simp [step, ei]
      change solenoidTurn n Φ (1, false, x + step n true 1) = -solenoidTurn n Φ (1, true, x)
      simp only [solenoidTurn, h0, h1]
      split_ifs <;> ring
  · cases b <;> simp [towerNet, solenoidTurn]
  · cases b <;> simp [towerNet, solenoidTurn]

/-- Right arm around the `(0, 1)` plaquette: `0 → e₀ → e₀ + e₁`. -/
def armRight (n : ℕ) [NeZero n] (hn : 2 ≤ n) : LinkChain n hn 0 (ei n 0 + ei n 1) :=
  NetChain.cons (0, true, 0) rfl (by simp [towerNet, step])
    (NetChain.cons (1, true, ei n 0) rfl (by simp [towerNet, step]) (NetChain.nil _))

/-- Left arm around the `(0, 1)` plaquette: `0 → e₁ → e₀ + e₁`. -/
def armLeft (n : ℕ) [NeZero n] (hn : 2 ≤ n) : LinkChain n hn 0 (ei n 0 + ei n 1) :=
  NetChain.cons (1, true, 0) rfl (by simp [towerNet, step])
    (NetChain.cons (0, true, ei n 1) rfl (by simp [towerNet, step, add_comm]) (NetChain.nil _))

/-- On `solenoidTurn`, `armRight` and `armLeft` enclose flux `Φ`, every plaquette outside the two
adjacent `(0, 1)` plaquettes `(0, 0)` and `(1, 0)` has zero flux, and both arms are locally
trivializable (`χ₁` kills all turns on `armRight`, `χ₂ = 0` already has zero turns on `armLeft`). -/
theorem solenoidTurn_props (n : ℕ) [NeZero n] (hn : 2 ≤ n) (Φ : ℝ) :
    chainTurn (towerNet n hn) (solenoidTurn n Φ) (loopOf (armRight n hn) (armLeft n hn)) = Φ ∧
    (∀ (x : Place n) (i j : Fin 4),
      ((i ≠ 0 ∨ j ≠ 1) ∧ (i ≠ 1 ∨ j ≠ 0)) ∨ x 1 ≠ 0 ∨ (x 0 ≠ 0 ∧ x 0 ≠ 1) →
      chainTurn (towerNet n hn) (solenoidTurn n Φ) (plaquetteChain n hn x i j) = 0) ∧
    (∃ χ₁ : Place n → ℝ, ∀ l ∈ (armRight n hn).links,
      gaugeTurn (towerNet n hn) χ₁ (solenoidTurn n Φ) l = 0) ∧
    (∀ l ∈ (armLeft n hn).links,
      gaugeTurn (towerNet n hn) (fun _ => 0) (solenoidTurn n Φ) l = 0) := by
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have hr : chainTurn (towerNet n hn) (solenoidTurn n Φ) (armRight n hn) = Φ := by
    simp [armRight, chainTurn, solenoidTurn, ei]
  have hl : chainTurn (towerNet n hn) (solenoidTurn n Φ) (armLeft n hn) = 0 := by
    simp [armLeft, chainTurn, solenoidTurn, ei, h1ne0.symm]
  have hloop : chainTurn (towerNet n hn) (solenoidTurn n Φ)
      (loopOf (armRight n hn) (armLeft n hn)) = Φ := by
    rw [chainTurn_loopOf (solenoidTurn_skew n hn Φ), hr, hl, sub_zero]
  have hflat : ∀ (x : Place n) (i j : Fin 4),
      ((i ≠ 0 ∨ j ≠ 1) ∧ (i ≠ 1 ∨ j ≠ 0)) ∨ x 1 ≠ 0 ∨ (x 0 ≠ 0 ∧ x 0 ≠ 1) →
      chainTurn (towerNet n hn) (solenoidTurn n Φ) (plaquetteChain n hn x i j) = 0 := by
    intro x i j hcond
    dsimp only [plaquetteChain, chainTurn]
    fin_cases i <;> fin_cases j
    · simp [solenoidTurn, ei]
    · simp [solenoidTurn, ei]
      have hc : x 1 ≠ 0 ∨ (x 0 ≠ 0 ∧ x 0 ≠ 1) := by
        rcases hcond with ⟨h1, _⟩ | h
        · exfalso; rcases h1 with h1 | h1 <;> exact h1 rfl
        · exact h
      rcases hc with hx1 | ⟨hx0, hx0'⟩
      · simp [hx1]
      · simp [hx0, hx0']
    · simp [solenoidTurn, ei]
    · simp [solenoidTurn, ei]
    · simp [solenoidTurn, ei]
      have hc : x 1 ≠ 0 ∨ (x 0 ≠ 0 ∧ x 0 ≠ 1) := by
        rcases hcond with ⟨_, h2⟩ | h
        · exfalso; rcases h2 with h2 | h2 <;> exact h2 rfl
        · exact h
      rcases hc with hx1 | ⟨hx0, hx0'⟩
      · simp [hx1]
      · simp [hx0, hx0']
    · simp [solenoidTurn, ei]; split_ifs <;> ring
    · simp [solenoidTurn, ei]; split_ifs <;> ring
    · simp [solenoidTurn, ei]; split_ifs <;> ring
    · simp [solenoidTurn, ei]
    · simp [solenoidTurn, ei]; split_ifs <;> ring
    · simp [solenoidTurn, ei]
    · simp [solenoidTurn, ei]
    · simp [solenoidTurn, ei]
    · simp [solenoidTurn, ei]; split_ifs <;> ring
    · simp [solenoidTurn, ei]
    · simp [solenoidTurn, ei]
  have hremR : ∃ χ₁ : Place n → ℝ, ∀ l ∈ (armRight n hn).links,
      gaugeTurn (towerNet n hn) χ₁ (solenoidTurn n Φ) l = 0 := by
    let χ₁ : Place n → ℝ := fun x => if x = ei n 0 + ei n 1 then -Φ else 0
    refine ⟨χ₁, fun l hl => ?_⟩
    have he1_ne0 : ei n 1 ≠ 0 := fun h => by
      have := congrFun h 1
      simp [ei] at this
      exact h1ne0 this
    have h01_ne_0 : ei n 0 ≠ ei n 0 + ei n 1 := fun h => he1_ne0 (by
      have := congrFun h 1
      simp [ei] at this
      exact absurd this h1ne0.symm)
    have h0_ne_01 : (0 : Place n) ≠ ei n 0 + ei n 1 := fun h => by
      have := congrFun h 0
      simp [ei] at this
      exact h1ne0 this.symm
    simp only [armRight, NetChain.links, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · unfold gaugeTurn solenoidTurn
      have hs : (towerNet n hn).src (0, true, 0) = 0 := rfl
      have hd : (towerNet n hn).dst (0, true, 0) = ei n 0 := by simp [towerNet, step]
      simp only [χ₁, hs, hd, h01_ne_0, h0_ne_01, ↓reduceIte]
      ring
    · unfold gaugeTurn
      have hs : (towerNet n hn).src (1, true, ei n 0) = ei n 0 := rfl
      have hd : (towerNet n hn).dst (1, true, ei n 0) = ei n 0 + ei n 1 := by
        simp [towerNet, step]
      have hsol : solenoidTurn n Φ (1, true, ei n 0) = Φ := by
        simp [solenoidTurn, ei]
      rw [hs, hd, hsol]
      simp [χ₁, he1_ne0]
  have hremL : ∀ l ∈ (armLeft n hn).links,
      gaugeTurn (towerNet n hn) (fun _ => 0) (solenoidTurn n Φ) l = 0 := by
    intro l hl
    simp only [armLeft, NetChain.links, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;>
      simp [gaugeTurn, solenoidTurn, ei, h1ne0.symm]
  exact ⟨hloop, hflat, hremR, hremL⟩

end Witnesses

/-! ### 6. On the tower's own pair `(EuclideanSpace ℝ DP.P16, Matrix.toEuclideanLin DP.Kp)` -/

section TowerPair

/-- Unit vector in `EuclideanSpace ℝ DP.P16`, showing the tower's interference is non-vacuous. -/
def unitPairVec : EuclideanSpace ℝ P16 :=
  EuclideanSpace.single (Sum.inl (Sum.inl 0)) (1 : ℝ)

theorem unitPairVec_norm : ‖unitPairVec‖ = 1 := by
  simp [unitPairVec]

theorem unitPairVec_ne_zero : unitPairVec ≠ 0 := by
  intro h
  have := unitPairVec_norm
  rw [h, norm_zero] at this
  norm_num at this

/-- Two-way interference instantiated directly on the tower's pair `(P16, Kp)` and `towerNet n hn`,
with optional common rest tick `U0_tower := Matrix.toEuclideanLin U0` on equal-length paths. -/
theorem two_ways_interfere_tower (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {θ : Link n → ℝ} (hθ : IsSkewTurn (towerNet n hn) θ) {A B : Place n}
    (c₁ c₂ : LinkChain n hn A B) :
    let K_tower := Matrix.toEuclideanLin Kp
    let U0_tower := Matrix.toEuclideanLin U0
    let Φ := chainTurn (towerNet n hn) θ (loopOf c₁ c₂)
    chainOp (towerNet n hn) K_tower θ c₁ = rot K_tower Φ * chainOp (towerNet n hn) K_tower θ c₂ ∧
    (∀ v : EuclideanSpace ℝ P16,
      ‖(chainOp (towerNet n hn) K_tower θ c₁ + chainOp (towerNet n hn) K_tower θ c₂) v‖ ^ 2 =
        2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) ∧
    (∀ (χ : Place n → ℝ) (v : EuclideanSpace ℝ P16),
      ‖(chainOp (towerNet n hn) K_tower (gaugeTurn (towerNet n hn) χ θ) c₁ +
          chainOp (towerNet n hn) K_tower (gaugeTurn (towerNet n hn) χ θ) c₂)
          (rot K_tower (χ A) v)‖ ^ 2 =
        2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) ∧
    (∀ (m : ℕ) (v : EuclideanSpace ℝ P16),
      ‖((U0_tower ^ m * chainOp (towerNet n hn) K_tower θ c₁) +
          (U0_tower ^ m * chainOp (towerNet n hn) K_tower θ c₂)) v‖ ^ 2 =
        2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) := by
  have h := two_ways_interfere_net (Matrix.toEuclideanLin Kp) Kp_lin_sq Kp_lin_skew hθ c₁ c₂
  refine ⟨h.1, h.2.1, h.2.2.1, fun m v => h.2.2.2 (Matrix.toEuclideanLin U0) U0_lin_isometry m v⟩

end TowerPair

/-! ### 7. Collecting theorem: `aharonov_bohm_on_the_links` -/

/-- **Aharonov-Bohm on the tower's links (`CRY-159`)** on `towerNet n hn` (`n ≥ 2`, `[NeZero n]`)
and the tower's pair `(E = EuclideanSpace ℝ DP.P16, K = Matrix.toEuclideanLin DP.Kp)`:

1. **Link gauge shift `χ(end) - χ(start)`:** changing `ψ(x) ↦ rot K (χ x) (ψ x)` shifts each
   link's effective turn by `-(χ(dst l) - χ(src l))`; compensating `θ l ↦ θ l + χ(dst l) - χ(src l)`
   intertwines link transport, preserves `covBondRe`, `covBondIm`, and `‖covDiff‖²`, and is
   uniquely forced mod `2π` on `EuclideanSpace ℝ DP.P16`.
2. **Closed-chain invariance & loop-sum completeness:** for every closed chain `c : LinkChain n hn A A`,
   `chainTurn (towerNet n hn) (gaugeTurn (towerNet n hn) χ θ) c = chainTurn (towerNet n hn) θ c`
   (and `chainOp` is unchanged); conversely, two link-turn assignments differ by `χ(dst l) - χ(src l)`
   iff they agree on all closed chains.
3. **Two-way interference `2 ‖v‖² (1 + cos Φ)` depending only on the loop sum `Φ`:** for any
   `IsSkewTurn` assignment `θ` and any two ways `c₁, c₂` from `A` to `B` enclosing
   `Φ = chainTurn (towerNet n hn) θ (loopOf c₁ c₂)`, the recombined intensity is
   `2 ‖v‖² (1 + cos Φ)` for every `v : EuclideanSpace ℝ DP.P16` (and is gauge-invariant and
   preserved by equal-length `U0^m` evolution).
4. **Local removal + non-vacuous Aharonov-Bohm witnesses:** every single link's turn (and every
   vertex-simple chain's turns simultaneously) can be removed by a local gauge `χ`; both the
   globally flat torus connection `flatTorusTurn n Φ` (zero flux on EVERY elementary plaquette) and
   the localized solenoid `solenoidTurn n Φ` (arms individually pure-gauge) produce the fringe
   shift `2 ‖v‖² (1 + cos Φ)` (`4` at `Φ = 0` vs `0` at `Φ = π` on `unitPairVec`). -/
theorem aharonov_bohm_on_the_links (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    let N := towerNet n hn
    let K := Matrix.toEuclideanLin Kp
    let U₀ := Matrix.toEuclideanLin U0
    -- (1) Link gauge shift `χ(dst l) - χ(src l)`: sufficiency, invariance, and necessity mod 2π
    (∀ (χ : Place n → ℝ) (θ : Link n → ℝ) (ψ : Place n → EuclideanSpace ℝ P16) (l : Link n),
      covBondRe N K θ (gaugePsi K χ ψ) l =
        covBondRe N K (fun l' => θ l' - (χ (N.dst l') - χ (N.src l'))) ψ l ∧
      covBondIm N K θ (gaugePsi K χ ψ) l =
        covBondIm N K (fun l' => θ l' - (χ (N.dst l') - χ (N.src l'))) ψ l ∧
      covBondRe N K (gaugeTurn N χ θ) (gaugePsi K χ ψ) l = covBondRe N K θ ψ l ∧
      covBondIm N K (gaugeTurn N χ θ) (gaugePsi K χ ψ) l = covBondIm N K θ ψ l ∧
      ‖covDiff N K (gaugeTurn N χ θ) (gaugePsi K χ ψ) l‖ ^ 2 = ‖covDiff N K θ ψ l‖ ^ 2 ∧
      linkTransport K (gaugeTurn N χ θ) l * rot K (χ (N.src l)) =
        rot K (χ (N.dst l)) * linkTransport K θ l) ∧
    (∀ (χ : Place n → ℝ) (θ θ' : Link n → ℝ) (l : Link n),
      linkTransport K θ' l * rot K (χ (N.src l)) = rot K (χ (N.dst l)) * linkTransport K θ l →
      Real.cos (θ' l - (θ l + χ (N.dst l) - χ (N.src l))) = 1 ∧
      Real.sin (θ' l - (θ l + χ (N.dst l) - χ (N.src l))) = 0) ∧
    -- (2) Closed-chain invariance and complete loop-sum characterization
    (∀ (χ : Place n → ℝ) (θ : Link n → ℝ) (A : Place n) (c : LinkChain n hn A A),
      chainTurn N (gaugeTurn N χ θ) c = chainTurn N θ c ∧
      chainOp N K (gaugeTurn N χ θ) c = chainOp N K θ c) ∧
    (∀ (θ₁ θ₂ : Link n → ℝ),
      (∃ χ : Place n → ℝ, θ₁ = gaugeTurn N χ θ₂) ↔
        ∀ (x : Place n) (c : LinkChain n hn x x), chainTurn N θ₁ c = chainTurn N θ₂ c) ∧
    -- (3) Two-way interference `2 ‖v‖² (1 + cos Φ)` depending only on the loop sum `Φ`
    (∀ (θ : Link n → ℝ), IsSkewTurn N θ → ∀ {A B : Place n} (c₁ c₂ : LinkChain n hn A B),
      let Φ := chainTurn N θ (loopOf c₁ c₂)
      (∀ v : EuclideanSpace ℝ P16,
        ‖(chainOp N K θ c₁ + chainOp N K θ c₂) v‖ ^ 2 = 2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) ∧
      (∀ (χ : Place n → ℝ) (v : EuclideanSpace ℝ P16),
        ‖(chainOp N K (gaugeTurn N χ θ) c₁ + chainOp N K (gaugeTurn N χ θ) c₂) (rot K (χ A) v)‖ ^ 2 =
          2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) ∧
      (∀ (m : ℕ) (v : EuclideanSpace ℝ P16),
        ‖((U₀ ^ m * chainOp N K θ c₁) + (U₀ ^ m * chainOp N K θ c₂)) v‖ ^ 2 =
          2 * ‖v‖ ^ 2 * (1 + Real.cos Φ))) ∧
    -- (4) Local removal on every link and simple chain, plus flat-torus & solenoid witnesses
    (∀ (θ : Link n → ℝ) (l : Link n), ∃ χ : Place n → ℝ, gaugeTurn N χ θ l = 0) ∧
    (∀ (θ : Link n → ℝ) {A B : Place n} (c : LinkChain n hn A B), c.vertices.Nodup →
      ∃ χ : Place n → ℝ, ∀ l ∈ c.links, gaugeTurn N χ θ l = 0) ∧
    (∀ Φ : ℝ,
      (∀ x i j, chainTurn N (flatTorusTurn n Φ) (plaquetteChain n hn x i j) = 0) ∧
      chainTurn N (flatTorusTurn n Φ) (loopOf (torusWay1 n hn) (torusWay2 n hn)) = Φ ∧
      (∃ χ₁ : Place n → ℝ, ∀ l ∈ (torusWay1 n hn).links,
        gaugeTurn N χ₁ (flatTorusTurn n Φ) l = 0) ∧
      (∃ χ₂ : Place n → ℝ, ∀ l ∈ (torusWay2 n hn).links,
        gaugeTurn N χ₂ (flatTorusTurn n Φ) l = 0) ∧
      (∀ v : EuclideanSpace ℝ P16,
        ‖(chainOp N K (flatTorusTurn n Φ) (torusWay1 n hn) +
            chainOp N K (flatTorusTurn n Φ) (torusWay2 n hn)) v‖ ^ 2 =
          2 * ‖v‖ ^ 2 * (1 + Real.cos Φ)) ∧
      chainTurn N (solenoidTurn n Φ) (loopOf (armRight n hn) (armLeft n hn)) = Φ ∧
      (∃ χ₁ : Place n → ℝ, ∀ l ∈ (armRight n hn).links,
        gaugeTurn N χ₁ (solenoidTurn n Φ) l = 0) ∧
      (∀ l ∈ (armLeft n hn).links,
        gaugeTurn N (fun _ => 0) (solenoidTurn n Φ) l = 0) ∧
      (∀ v : EuclideanSpace ℝ P16,
        ‖(chainOp N K (solenoidTurn n Φ) (armRight n hn) +
            chainOp N K (solenoidTurn n Φ) (armLeft n hn)) v‖ ^ 2 =
          2 * ‖v‖ ^ 2 * (1 + Real.cos Φ))) ∧
    (‖(chainOp N K (flatTorusTurn n 0) (torusWay1 n hn) +
        chainOp N K (flatTorusTurn n 0) (torusWay2 n hn)) unitPairVec‖ ^ 2 = 4 ∧
     ‖(chainOp N K (flatTorusTurn n Real.pi) (torusWay1 n hn) +
        chainOp N K (flatTorusTurn n Real.pi) (torusWay2 n hn)) unitPairVec‖ ^ 2 = 0) := by
  intro N K U₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro χ θ ψ l
    have hb := covBond_gaugePsi N K Kp_lin_sq Kp_lin_skew χ θ ψ l
    have hi := covBond_gauge_inv N K Kp_lin_sq Kp_lin_skew χ θ ψ l
    have hc := linkTransport_gauge_cov N K Kp_lin_sq χ θ l
    exact ⟨hb.1, hb.2, hi.1, hi.2.1, hi.2.2.2, hc⟩
  · intro χ θ θ' l hcov
    exact gaugeTurn_forced N K Kp_lin_sq Kp_lin_skew unitPairVec_ne_zero χ θ θ' l hcov
  · intro χ θ A c
    exact ⟨closed_chainTurn_gauge_inv χ θ c, closed_chainOp_gauge_inv K Kp_lin_sq χ θ c⟩
  · exact link_turns_pure_gauge_iff n hn
  · intro θ hθ A B c₁ c₂
    have h := two_ways_interfere_tower n hn hθ c₁ c₂
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · intro θ l
    obtain ⟨χ, hχ, _⟩ := remove_turn_on_single_link n hn θ l
    exact ⟨χ, hχ⟩
  · intro θ A B c hc
    exact remove_turn_on_simple_chain θ c hc
  · intro Φ
    obtain ⟨htl, htr1, htr2⟩ := flatTorusTurn_ways_and_local_removal n hn Φ
    obtain ⟨hsl, _, hsr1, hsr2⟩ := solenoidTurn_props n hn Φ
    have hft := two_ways_interfere_tower n hn (flatTorusTurn_skew n hn Φ)
      (torusWay1 n hn) (torusWay2 n hn)
    have hst := two_ways_interfere_tower n hn (solenoidTurn_skew n hn Φ)
      (armRight n hn) (armLeft n hn)
    have hft_int : ∀ v : EuclideanSpace ℝ P16,
        ‖(chainOp N K (flatTorusTurn n Φ) (torusWay1 n hn) +
            chainOp N K (flatTorusTurn n Φ) (torusWay2 n hn)) v‖ ^ 2 =
          2 * ‖v‖ ^ 2 * (1 + Real.cos Φ) := by
      intro v
      have := hft.2.1 v
      rwa [htl] at this
    have hst_int : ∀ v : EuclideanSpace ℝ P16,
        ‖(chainOp N K (solenoidTurn n Φ) (armRight n hn) +
            chainOp N K (solenoidTurn n Φ) (armLeft n hn)) v‖ ^ 2 =
          2 * ‖v‖ ^ 2 * (1 + Real.cos Φ) := by
      intro v
      have := hst.2.1 v
      rwa [hsl] at this
    exact ⟨flatTorusTurn_plaquette_zero n hn Φ, htl, htr1, htr2, hft_int, hsl, hsr1, hsr2, hst_int⟩
  · have hft0 := (two_ways_interfere_tower n hn (flatTorusTurn_skew n hn 0)
      (torusWay1 n hn) (torusWay2 n hn)).2.1 unitPairVec
    have hftpi := (two_ways_interfere_tower n hn (flatTorusTurn_skew n hn Real.pi)
      (torusWay1 n hn) (torusWay2 n hn)).2.1 unitPairVec
    rw [(flatTorusTurn_ways_and_local_removal n hn 0).1] at hft0
    rw [(flatTorusTurn_ways_and_local_removal n hn Real.pi).1] at hftpi
    rw [unitPairVec_norm] at hft0 hftpi
    simp only [one_pow, mul_one, Real.cos_zero, Real.cos_pi] at hft0 hftpi
    constructor <;> linarith

#print axioms aharonov_bohm_on_the_links

end

end Mixed.Matter.AharonovBohmOnTheLinks
