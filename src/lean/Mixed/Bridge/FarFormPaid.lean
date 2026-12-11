import Mixed.Bridge.RestFromDays
import TopDown.Statics.Green.GreenFar

/-!
# The far hypothesis paid: the clean far field and the field from days with one hypothesis fewer

**Records:** CRY-210
**Shows:**
- `clean_far_field'`: `RestOnShifts.clean_far_field` with its hypothesis `hF : BCCGreenAsymptotics cBCC` filled in by `GreenFar.F_proved`. Same conclusions, one hypothesis fewer.
- `rest_from_days'`: `RestFromDays.rest_from_days` the same way. **A debt the records listed as put in was already paid on the old map.** CRY-121 and CRY-184 list `hF` as put in. On the old map it is a theorem: `GreenFar.F_proved` (run 950; it rests on LATTICE and MATH and takes no hypothesis).
**Does not show:**
- Nothing new about the net: the eight steps, the shifts, the fair shares, the form of the counts, `lam`, matter's share and the reals are as in the two files restated. **Where E8 does work.** Nowhere new in this file. It only names a paid debt.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.FarFormPaid

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential Mixed.Bridge.RestOnShifts
  Mixed.Bridge.RestFromDays Filter Topology

noncomputable section

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : (Fin 8 → ℤ) → ℝ}

/-- **The clean far field with no far hypothesis.** `RestOnShifts.clean_far_field` with `hF` paid by
`GreenFar.F_proved`. -/
theorem clean_far_field' (hs : CleanSteady k lam τ η) (hlam : 0 < lam)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : 0 ≤ k 0) (hτ : ∀ x, 0 ≤ τ (emb x))
    {n₀ : ℝ} (hn₀ : 0 < n₀) :
    (∀ x, U lam τ η (emb x) = source k lam (fun x => τ (emb x)) * G x) ∧
    (∀ x, 0 < cBCC * source k lam (fun x => τ (emb x)) → 0 < U lam τ η (emb x) →
      U lam τ η (emb x) < 2 →
      S1 (cBCC * source k lam (fun x => τ (emb x))) Nr Lr (U lam τ η (emb x)) ∧
      S2 (cBCC * source k lam (fun x => τ (emb x))) Lr (U lam τ η (emb x))) ∧
    (∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ reach x →
      |U lam τ η (emb x) * reach x - cBCC * source k lam (fun x => τ (emb x))| ≤ ε ∧
      |τ (emb x) / η (emb x) - Nr (cBCC * source k lam (fun x => τ (emb x)) / reach x)|
        ≤ ε / reach x ∧
      |nstar (1 / 6) ((1 / 4) / (6 * n₀)) (η (emb x)) (τ (emb x) + η (emb x)) / n₀
          - Lr (cBCC * source k lam (fun x => τ (emb x)) / reach x)| ≤ ε / reach x ∧
      |τ (emb x) / η (emb x) - (1 - cBCC * source k lam (fun x => τ (emb x)) / reach x)|
        ≤ ε / reach x ∧
      |nstar (1 / 6) ((1 / 4) / (6 * n₀)) (η (emb x)) (τ (emb x) + η (emb x)) / n₀
          - (1 + cBCC * source k lam (fun x => τ (emb x)) / reach x)| ≤ ε / reach x) :=
  clean_far_field hs hlam hk hk0 hτ hn₀ TopDown.Statics.Green.GreenFar.F_proved

/-- **The Schwarzschild far field from days, with no far store and no far hypothesis put in.**
`RestFromDays.rest_from_days` with `hF` paid by `GreenFar.F_proved`. -/
theorem rest_from_days' (hlam : 0 < lam) (Q : ℝ) (hQ : 0 ≤ Q) (hQG : Q * G 0 ≤ 2)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : 0 ≤ k 0)
    (hm : k 0 * (lam + (-(lam * Q / 2)) * avg G 0) = lam * Q / 2) :
    CleanSteady k lam (tauR lam Q) (etaR lam Q) ∧
    (∀ x, U lam (tauR lam Q) (etaR lam Q) (emb x) = Q * G x) ∧
    (∀ x, 0 < cBCC * Q → 0 < U lam (tauR lam Q) (etaR lam Q) (emb x) →
      U lam (tauR lam Q) (etaR lam Q) (emb x) < 2 →
      S1 (cBCC * Q) Nr Lr (U lam (tauR lam Q) (etaR lam Q) (emb x)) ∧
      S2 (cBCC * Q) Lr (U lam (tauR lam Q) (etaR lam Q) (emb x))) ∧
    (∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ reach x →
      |U lam (tauR lam Q) (etaR lam Q) (emb x) * reach x - cBCC * Q| ≤ ε) :=
  rest_from_days hlam Q hQ hQG hk hk0 hm TopDown.Statics.Green.GreenFar.F_proved

end

end Mixed.Bridge.FarFormPaid
