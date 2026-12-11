import Mixed.Bridge.RestOnShifts

/-!
# The transport of `RestOnShifts` is a relabelling of places, and proves nothing new about counts

**Records:** CRY-121
**Shows:**
- `clean_iff_old`: `CleanSteady k lam τ η` holds exactly when the old `BCCSteady k lam (τ ∘ emb) (η ∘ emb)` holds.
- `old_to_clean`: every old steady pair `τ'`, `η'` on `Z3` is the pull-back of a clean pair: there are counts `τ`, `η` on whole-number 8-vectors, with `CleanSteady`, and `τ (emb x) = τ' x`, `η (emb x) = η' x` for every place `x`.
- `steady_equiv`: so the clean steady pairs and the old steady pairs correspond, both ways, and the map from the clean to the old is `(τ, η) ↦ (τ ∘ emb, η ∘ emb)`.
**Does not show:**
- `emb` (a choice of three roots of one four); that counts sit on shifts; the far store; matter and its share; the real numbers: all as in `RestOnShifts`. Nothing is added here.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.RestIsRelabelling

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild Physics.E8 Physics.Stack TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential
  Mixed.Bridge.RestOnShifts Filter Topology

noncomputable section

/-- **The converse of `clean_to_old`.** For every `k`, `lam`, `τ`, `η`: the clean steady counts on
the labels `emb x` are exactly the old steady counts of the pulled-back counts. -/
theorem clean_iff_old (k : Z3 → ℝ) (lam : ℝ) (τ η : (Fin 8 → ℤ) → ℝ) :
    CleanSteady k lam τ η ↔ BCCSteady k lam (fun x => τ (emb x)) (fun x => η (emb x)) := by
  constructor
  · exact clean_to_old
  · intro h
    exact
      { ticks := fun x => by have := h.ticks x; rw [avg_pullback] at this; exact this
        heat := fun x => by
          have := h.heat x; rw [avg_pullback, avg_pullback] at this; exact this
        far_ticks := h.far_ticks
        far_heat := h.far_heat }

/-- **Every old steady pair is the pull-back of a clean one.** The extension is nought off the image
of `emb`. -/
theorem old_to_clean (k : Z3 → ℝ) (lam : ℝ) (τ' η' : Z3 → ℝ) (h : BCCSteady k lam τ' η') :
    ∃ τ η : (Fin 8 → ℤ) → ℝ, CleanSteady k lam τ η ∧
      (∀ x, τ (emb x) = τ' x) ∧ (∀ x, η (emb x) = η' x) := by
  classical
  let ext : (Z3 → ℝ) → (Fin 8 → ℤ) → ℝ := fun f β =>
    if hb : ∃ x, emb x = β then f (Classical.choose hb) else 0
  have hext : ∀ (f : Z3 → ℝ) (x : Z3), ext f (emb x) = f x := by
    intro f x
    have hb : ∃ y, emb y = emb x := ⟨x, rfl⟩
    simp only [ext, dif_pos hb]
    rw [emb_injective (Classical.choose_spec hb)]
  refine ⟨ext τ', ext η', ?_, hext τ', hext η'⟩
  rw [clean_iff_old]
  have e1 : (fun x => ext τ' (emb x)) = τ' := funext (hext τ')
  have e2 : (fun x => ext η' (emb x)) = η' := funext (hext η')
  rw [e1, e2]
  exact h

/-- **The clean and the old steady pairs correspond.** A clean pair is steady exactly when its
pull-back is, and every old steady pair has a clean one over it. -/
theorem steady_equiv (k : Z3 → ℝ) (lam : ℝ) :
    (∀ τ η : (Fin 8 → ℤ) → ℝ, CleanSteady k lam τ η ↔
      BCCSteady k lam (fun x => τ (emb x)) (fun x => η (emb x))) ∧
    (∀ τ' η' : Z3 → ℝ, BCCSteady k lam τ' η' →
      ∃ τ η : (Fin 8 → ℤ) → ℝ, CleanSteady k lam τ η ∧
        (∀ x, τ (emb x) = τ' x) ∧ (∀ x, η (emb x) = η' x)) :=
  ⟨fun τ η => clean_iff_old k lam τ η, fun τ' η' h => old_to_clean k lam τ' η' h⟩

end

end Mixed.Bridge.RestIsRelabelling
