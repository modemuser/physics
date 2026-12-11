import Mathlib
import Physics.Stack.Nine
import Physics.Particles.ThreeAndFamilies
import Physics.Stack.CoilReturnsOneFrameOn
import Physics.Stack.TheCoil

/-!
# The coil is the stack

**Records:** CRY-1348
**Shows:**
- Proves the main results (realRoot9_proj_surjective, realRoot9_same_root_iff, closed_loop_at_rest, open_coil_screw_step, open_coil_never_returns, coil_and_loop_counts) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheCoilIsTheStack

open Physics.E8.Storeys
open Physics.Stack.Nine
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Tick.DayOutFromHub (turn9c)
open Physics.Tick.DayClosedForm (Tvec)
open Physics.Stack.TurnHoldsOneHop
open Physics.Stack.CoilReturnsOneFrameOn
open Physics.Stack.TheCoil

/-! ## §1 E9 real roots as a `ℤ`-covering over the 240 roots of E8 -/

/-- The bijection `stackRootEquiv` restricted to E9 real roots `{v // IsRoot9 v} ≃ {α // α ∈ rl} × ℤ`. -/
def realRoot9Equiv : {v : Fin 9 → ℤ // IsRoot9 v} ≃ {α : V // α ∈ rl} × ℤ where
  toFun v :=
    (⟨wOf v.1, cert8.mem_rootList.mp ((root9_iff v.1).mp v.2)⟩, frameOf v.1)
  invFun p :=
    ⟨ofPair p.1.1 p.2, (root9_iff _).mpr (by rw [wOf_ofPair]; exact cert8.mem_rootList.mpr p.1.2)⟩
  left_inv v := by
    ext i
    exact congrFun (ofPair_wOf v.1) i
  right_inv p := by
    ext
    · exact congrFun (wOf_ofPair p.1.1 p.2) _
    · exact frameOf_ofPair p.1.1 p.2

theorem realRoot9_proj_surjective (α : V) (hα : α ∈ rl) :
    ∃ v : {v : Fin 9 → ℤ // IsRoot9 v}, wOf v.1 = α :=
  ⟨realRoot9Equiv.symm (⟨α, hα⟩, 0), wOf_ofPair α 0⟩

/-- Every fibre `{v // IsRoot9 v ∧ wOf v = α}` over `α ∈ rl` is in bijection with `ℤ`. -/
def realRoot9_proj_fibre (α : V) (hα : α ∈ rl) :
    {v : Fin 9 → ℤ // IsRoot9 v ∧ wOf v = α} ≃ ℤ where
  toFun v := frameOf v.1
  invFun n :=
    ⟨ofPair α n,
      (root9_iff _).mpr (by rw [wOf_ofPair]; exact cert8.mem_rootList.mpr hα),
      wOf_ofPair α n⟩
  left_inv v := by
    ext i
    have hv := ofPair_wOf v.1
    rw [v.2.2] at hv
    exact congrFun hv i
  right_inv n := frameOf_ofPair α n

theorem realRoot9_same_root_iff (v₁ v₂ : {v : Fin 9 → ℤ // IsRoot9 v}) :
    wOf v₁.1 = wOf v₂.1 ↔ ∃ k : ℤ, v₁.1 = v₂.1 + k • delta := by
  constructor
  · intro hw
    refine ⟨frameOf v₁.1 - frameOf v₂.1, ?_⟩
    apply ext9
    · rw [wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero, hw]
    · rw [frameOf_add, frameOf_smul, frameOf_delta]; ring
  · rintro ⟨k, hk⟩
    rw [hk, wOf_add, wOf_smul, wOf_delta, smul_zero, add_zero]

/-! ## §2 Screw action on the covering: 28 closed loops and 212 open coils -/

theorem closed_loop_at_rest (α : V) (hα : α ∈ rl) (hf : pairD Tvec α = 0) (n : ℤ) :
    (ringLen α = 2 ∨ ringLen α = 3 ∨ ringLen α = 5) ∧
    turn9c^[ringLen α] (ofPair α n) = ofPair α n ∧
    turnBack^[ringLen α] (ofPair α n) = ofPair α n := by
  obtain ⟨h235, _, _, _, hloop⟩ := coil_at_rest_stays_in_frame α hα hf
  exact ⟨h235, (hloop n).1, (hloop n).2⟩

theorem open_coil_screw_step (α : V) (hα : α ∈ rl) (hf : pairD Tvec α ≠ 0) :
    let f := pairD Tvec α
    let k_rep := Nat.gcd f.natAbs 30
    let r := ringLen α
    (r = 30 / k_rep ∧ 1 ≤ r ∧ r ∣ 30) ∧
    (∀ n : ℤ,
      turn9c^[r] (ofPair α n) = ofPair α (n - f / (k_rep : ℤ)) ∧
      turnBack^[r] (ofPair α n) = ofPair α (n + f / (k_rep : ℤ))) :=
  day_acts_as_screw α hα hf

theorem open_coil_never_returns (α : V) (hα : α ∈ rl) (hf : pairD Tvec α ≠ 0)
    (n : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    turn9c^[k] (ofPair α n) ≠ ofPair α n ∧
    turnBack^[k] (ofPair α n) ≠ ofPair α n := by
  set f := pairD Tvec α
  set k_rep := Nat.gcd f.natAbs 30
  set r := ringLen α
  obtain ⟨⟨hr_eq, hr_ge, hr_dvd⟩, ⟨hWf_r, _, hlt⟩, hstep⟩ := coil_returns_one_frame_on α hα hf
  have hret : ∀ j : ℕ, 1 ≤ j → turn9c^[j * r] (ofPair α n) ≠ ofPair α n := by
    intro j hj heq
    have hq_ne : f / (k_rep : ℤ) ≠ 0 := by
      have hk_dvd : (k_rep : ℤ) ∣ f := Int.natCast_dvd.mpr (Nat.gcd_dvd_left f.natAbs 30)
      have hmul : (k_rep : ℤ) * (f / (k_rep : ℤ)) = f := Int.mul_ediv_cancel' hk_dvd
      intro hz
      rw [hz, mul_zero] at hmul
      exact hf hmul.symm
    have hδ : frameOf (turn9c^[r] (ofPair α 0)) = -(f / (k_rep : ℤ)) := by
      rw [(hstep 0).1, frameOf_ofPair]; ring
    have hmul_iter : turn9c^[j * r] (ofPair α n) = ofPair α (n + (j : ℤ) * (-(f / (k_rep : ℤ)))) := by
      have hm := turn9c_iter_return_mul hWf_r j n
      rwa [← hδ]
    rw [hmul_iter] at heq
    have hfr := (ofPair_inj heq).2
    have hjz : (j : ℤ) * (-(f / (k_rep : ℤ))) = 0 := by linarith
    have hj0 : (j : ℤ) = 0 := (mul_eq_zero.mp hjz).resolve_right (neg_ne_zero.mpr hq_ne)
    omega
  have hk_not_9c : turn9c^[k] (ofPair α n) ≠ ofPair α n := by
    intro heq
    have hwf : (Wf^[k]) α = α := by
      have := congrArg wOf heq
      rw [turn9c_iter_ofPair, wOf_ofPair, wOf_ofPair] at this
      exact this
    have hdvd : r ∣ k := by
      have hdiv_rem : k % r < r := Nat.mod_lt k hr_ge
      have hrem_fix : (Wf^[k % r]) α = α := by
        have hdecomp : k = r * (k / r) + k % r := (Nat.div_add_mod k r).symm
        have hmult : (Wf^[r * (k / r)]) α = α := by
          clear hwf hdiv_rem hdecomp
          induction (k / r) with
          | zero => simp
          | succ m ih =>
            rw [mul_add, mul_one, add_comm, Function.iterate_add_apply, ih]
            exact hWf_r
        have h1 : (Wf^[k]) α = (Wf^[k % r]) ((Wf^[r * (k / r)]) α) := by
          conv_lhs => rw [hdecomp, add_comm, Function.iterate_add_apply]
        rw [hmult] at h1
        exact h1.symm.trans hwf
      by_cases hmod0 : k % r = 0
      · exact Nat.dvd_of_mod_eq_zero hmod0
      · exfalso
        exact (hlt (k % r) (Nat.pos_of_ne_zero hmod0) hdiv_rem).1 hrem_fix
    obtain ⟨j, hj⟩ := hdvd
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      subst this; simp at hj; omega
    have hmul_eq : k = j * r := by linarith
    rw [hmul_eq] at heq
    exact hret j hj1 heq
  refine ⟨hk_not_9c, ?_⟩
  intro heq_back
  have hinv : ∀ m x, turn9c^[m] (turnBack^[m] x) = x := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', turn_turnBack, ih]
  have h1 := congrArg (turn9c^[k]) heq_back
  rw [hinv k (ofPair α n)] at h1
  exact hk_not_9c h1.symm

theorem coil_and_loop_counts :
    rl.length = 240 ∧
    (rl.filter fun α => decide (pairD Tvec α = 0)).length = 28 ∧
    (rl.filter fun α => decide (pairD Tvec α ≠ 0)).length = 212 ∧
    (rl.filter fun α =>
      decide (pairD Tvec α ≠ 0 ∧ (pairD Tvec α / ↑(Nat.gcd (pairD Tvec α).natAbs 30)).natAbs = 1)).length = 182 ∧
    (rl.filter fun α =>
      decide (pairD Tvec α ≠ 0 ∧ (pairD Tvec α / ↑(Nat.gcd (pairD Tvec α).natAbs 30)).natAbs = 2)).length = 30 := by
  have h240 : rl.length = 240 := by decide +kernel
  have h212 : (rl.filter fun α => decide (pairD Tvec α ≠ 0)).length = 212 := by decide +kernel
  obtain ⟨h182, h30, h28, _⟩ := coil_step_distribution
  exact ⟨h240, h28, h212, h182, h30⟩

end Physics.Stack.TheCoilIsTheStack

#print axioms Physics.Stack.TheCoilIsTheStack.realRoot9Equiv
#print axioms Physics.Stack.TheCoilIsTheStack.realRoot9_proj_surjective
#print axioms Physics.Stack.TheCoilIsTheStack.realRoot9_proj_fibre
#print axioms Physics.Stack.TheCoilIsTheStack.realRoot9_same_root_iff
#print axioms Physics.Stack.TheCoilIsTheStack.closed_loop_at_rest
#print axioms Physics.Stack.TheCoilIsTheStack.open_coil_screw_step
#print axioms Physics.Stack.TheCoilIsTheStack.open_coil_never_returns
#print axioms Physics.Stack.TheCoilIsTheStack.coil_and_loop_counts