import TopDown.Statics.Green.GreenFar

/-!
# The end theorems of runs 933, 934, 941 and 948 with F discharged (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** STA-034, STA-046, STA-047
**Shows:**
- Formalises top-down statements including schwarzschild_far_field', far_field_witness', pot_far', shape_independent', schwarzschild_extended', extended_not_vacuous'.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Statics.Bodies.StaticsEndTheorems

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential TopDown.Statics.Bodies.ExtendedMatter TopDown.Statics.Bodies.BindingEnergy
open TopDown.Statics.Green.LazyWalk TopDown.Statics.Green.LazyWalkCarry TopDown.Statics.Green.GreenFar
open Finset Filter Topology

noncomputable section

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : Z3 → ℝ}

/-- Run 933's end theorem, no hypothesis F. -/
theorem schwarzschild_far_field' (hs : BCCSteady k lam τ η) (hlam : 0 < lam)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : 0 ≤ k 0) (hτ : ∀ x, 0 ≤ τ x)
    {n₀ : ℝ} (hn₀ : 0 < n₀) :
    let Q := source k lam τ
    let M := cBCC * Q
    (∀ x, potential lam τ η x = Q * G x) ∧
    (∀ x, clockAt τ η x = Nr (potential lam τ η x) ∧
      rulerAt n₀ τ η x = Lr (potential lam τ η x)) ∧
    (∀ x, 0 < M → 0 < potential lam τ η x → potential lam τ η x < 2 →
      S1 M Nr Lr (potential lam τ η x) ∧ S2 M Lr (potential lam τ η x)) ∧
    (∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
      |potential lam τ η x * eucl x - M| ≤ ε ∧
      |clockAt τ η x - Nr (M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - Lr (M / eucl x)| ≤ ε / eucl x ∧
      |clockAt τ η x - (1 - M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - (1 + M / eucl x)| ≤ ε / eucl x) :=
  schwarzschild_far_field hs hlam hk hk0 hτ hn₀ F_proved

/-- Run 933's witness: the end theorem is not vacuous, no hypothesis F. -/
theorem far_field_witness' {k₀ lam n₀ : ℝ} (hk0 : 0 < k₀) (hk1 : k₀ < 1) (hlam : 0 < lam)
    (hn₀ : 0 < n₀) :
    0 < cBCC * Qw k₀ ∧
    ∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
      |potential lam (τw k₀ lam) (ηw k₀ lam) x * eucl x - cBCC * Qw k₀| ≤ ε ∧
      |clockAt (τw k₀ lam) (ηw k₀ lam) x - (1 - cBCC * Qw k₀ / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ (τw k₀ lam) (ηw k₀ lam) x - (1 + cBCC * Qw k₀ / eucl x)| ≤ ε / eucl x :=
  far_field_witness hk0 hk1 hlam hn₀ F_proved

/-- Run 934: superposed far field, no hypothesis F. -/
theorem pot_far' {S : Finset Z3} (hS : ∀ s ∈ S, BCC s) (Q : Z3 → ℝ) :
    Tendsto (fun x => pot S Q x * eucl x) far (𝓝 (cBCC * ∑ s ∈ S, Q s)) :=
  pot_far F_proved hS Q

/-- Run 934: shape independence, no hypothesis F. -/
theorem shape_independent' {S S' : Finset Z3} (hS : ∀ s ∈ S, BCC s) (hS' : ∀ s ∈ S', BCC s)
    (Q Q' : Z3 → ℝ) (hsum : ∑ s ∈ S, Q s = ∑ s ∈ S', Q' s) :
    ∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x → |pot S Q x - pot S' Q' x| ≤ ε / eucl x :=
  shape_independent F_proved hS hS' Q Q' hsum

/-- Run 934's end theorem (extended matter), no hypothesis F. -/
theorem schwarzschild_extended' (hs : BCCSteady k lam τ η) (hlam : 0 < lam) {S : Finset Z3}
    (hSB : ∀ s ∈ S, BCC s) (hk : ∀ x, x ∉ S → k x = 0) (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1)
    {n₀ : ℝ} (hn₀ : 0 < n₀) :
    let Q := srcAt k lam τ
    let M := cBCC * ∑ s ∈ S, Q s
    (∀ x, potential lam τ η x = pot S Q x) ∧
    (∀ s, 0 ≤ Q s) ∧
    (∀ x, 0 ≤ potential lam τ η x ∧ potential lam τ η x < 2) ∧
    (∀ x, clockAt τ η x = Nr (potential lam τ η x) ∧
      rulerAt n₀ τ η x = Lr (potential lam τ η x)) ∧
    (∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
      |potential lam τ η x * eucl x - M| ≤ ε ∧
      |clockAt τ η x - Nr (M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - Lr (M / eucl x)| ≤ ε / eucl x ∧
      |clockAt τ η x - (1 - M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - (1 + M / eucl x)| ≤ ε / eucl x) :=
  schwarzschild_extended hs hlam hSB hk hk0 hk1 hn₀ F_proved

/-- Run 934's witness, no hypothesis F. -/
theorem extended_not_vacuous' {S : Finset Z3} (hne : S.Nonempty) (hSB : ∀ s ∈ S, BCC s)
    {k : Z3 → ℝ} (hk0 : ∀ s ∈ S, 0 < k s) (hk1 : ∀ s ∈ S, k s < 1) (hlam : 0 < lam) :
    ∃ τ η : Z3 → ℝ, BCCSteady (kS S k) lam τ η ∧
      0 < cBCC * ∑ s ∈ S, srcAt (kS S k) lam τ s ∧
      ∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ eucl x →
        |potential lam τ η x * eucl x - cBCC * ∑ s ∈ S, srcAt (kS S k) lam τ s| ≤ ε :=
  extended_not_vacuous hne hSB hk0 hk1 hlam F_proved

/-- Run 941's binding energy, no hypothesis F. -/
theorem binding_energy' {κa κb : ℝ} (ha0 : 0 < κa) (ha1 : κa < 1) (hb0 : 0 < κb) (hb1 : κb < 1) :
    ∀ ε > 0, ∃ R, ∀ (a b : Z3) (k τ η : Z3 → ℝ) (lam : ℝ), 0 < lam → k a = κa → k b = κb →
      BCC (a - b) → R ≤ eucl (a - b) → BCCSteady (kS {a, b} k) lam τ η →
      |eucl (a - b) * (cBCC * ((Qw κa - srcAt (kS {a, b} k) lam τ a) +
          (Qw κb - srcAt (kS {a, b} k) lam τ b))) - cBCC * Qw κa * (cBCC * Qw κb)| ≤ ε ∧
      |eucl (a - b) * (cBCC * (Qw κa - srcAt (kS {a, b} k) lam τ a)) -
          cBCC * Qw κa * (cBCC * Qw κb) / 2| ≤ ε ∧
      |eucl (a - b) * (cBCC * (Qw κb - srcAt (kS {a, b} k) lam τ b)) -
          cBCC * Qw κa * (cBCC * Qw κb) / 2| ≤ ε :=
  binding_energy F_proved ha0 ha1 hb0 hb1

/-- Run 948: `Gz x = (1/π)/|x| + o(1/|x|)` on all of `ℤ³`, no hypothesis F. -/
theorem lazy_F' : ∀ ε > 0, ∃ R, ∀ x, R ≤ eucl x → |Gz x - cL / eucl x| ≤ ε / eucl x :=
  lazy_F F_proved

/-- Run 948's end theorem for the lazy walk, no hypothesis F. -/
theorem schwarzschild_lazy' (hs : LazySteady k lam τ η) (hlam : 0 < lam) {S : Finset Z3}
    (hk : ∀ x, x ∉ S → k x = 0) (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x < 1)
    {n₀ : ℝ} (hn₀ : 0 < n₀) :
    let Q := srcL k lam τ
    let M := cL * ∑ s ∈ S, Q s
    (∀ x, potential lam τ η x = potL S Q x) ∧
    (∀ s, 0 ≤ Q s) ∧
    (∀ x, 0 ≤ potential lam τ η x ∧ potential lam τ η x < 2) ∧
    (∀ x, clockAt τ η x = Nr (potential lam τ η x) ∧
      rulerAt n₀ τ η x = Lr (potential lam τ η x)) ∧
    (∀ x, 0 < M → 0 < potential lam τ η x → potential lam τ η x < 2 →
      S1 M Nr Lr (potential lam τ η x) ∧ S2 M Lr (potential lam τ η x)) ∧
    (∀ ε > 0, ∃ R, ∀ x, R ≤ eucl x →
      |potential lam τ η x * eucl x - M| ≤ ε ∧
      |clockAt τ η x - Nr (M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - Lr (M / eucl x)| ≤ ε / eucl x ∧
      |clockAt τ η x - (1 - M / eucl x)| ≤ ε / eucl x ∧
      |rulerAt n₀ τ η x - (1 + M / eucl x)| ≤ ε / eucl x) :=
  schwarzschild_lazy hs hlam hk hk0 hk1 hn₀ F_proved

/-- Run 948's binding energy for the lazy walk, no hypothesis F. -/
theorem lazy_binding_energy' {κa κb : ℝ} (ha0 : 0 < κa) (ha1 : κa < 1) (hb0 : 0 < κb)
    (hb1 : κb < 1) :
    ∀ ε > 0, ∃ R, ∀ (a b : Z3) (k τ η : Z3 → ℝ) (lam : ℝ), 0 < lam → k a = κa → k b = κb →
      R ≤ eucl (a - b) → LazySteady (kS {a, b} k) lam τ η →
      |eucl (a - b) * (cL * ((Qw κa - srcL (kS {a, b} k) lam τ a) +
          (Qw κb - srcL (kS {a, b} k) lam τ b))) - cL * Qw κa * (cL * Qw κb)| ≤ ε ∧
      |eucl (a - b) * (cL * (Qw κa - srcL (kS {a, b} k) lam τ a)) -
          cL * Qw κa * (cL * Qw κb) / 2| ≤ ε ∧
      |eucl (a - b) * (cL * (Qw κb - srcL (kS {a, b} k) lam τ b)) -
          cL * Qw κa * (cL * Qw κb) / 2| ≤ ε :=
  lazy_binding_energy F_proved ha0 ha1 hb0 hb1

end

end TopDown.Statics.Bodies.StaticsEndTheorems
