import Mathlib

/-!
# What a net that reads only shares cannot do: no two-slit count with "closed = empty" (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-309
**Shows:**
- `no_two_slit`: if `f` is differentiable at nothing, `(0, 0)`, each path alone shows the same share `g p` with slope `k` at nothing, and with both paths at equal strength the share is nought (for every `p` in `[0, 1]`), then `k = 0`.
- `no_two_slit_linear`: the case `g p = k p`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.NoTwoSlitFromShares

open Set

/-- The slope of `f` along a direction `v`, from nothing. -/
lemma slope_along {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt f f' (0, 0))
    (v : ℝ × ℝ) : HasDerivAt (fun p : ℝ => f (p • v)) (f' v) 0 := by
  have hline : HasDerivAt (fun p : ℝ => p • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h0 : (0 : ℝ) • v = (0, 0) := by rw [zero_smul]; rfl
  have hf' : HasFDerivAt f f' ((fun p : ℝ => p • v) 0) := by simpa [h0] using hf
  exact hf'.comp_hasDerivAt (0 : ℝ) hline

lemma slope_eq {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt f f' (0, 0))
    (v : ℝ × ℝ) {g : ℝ → ℝ} {k : ℝ} (hg : HasDerivWithinAt g k (Icc 0 1) 0)
    (h : ∀ p ∈ Icc (0 : ℝ) 1, f (p • v) = g p) : f' v = k := by
  have h1 : HasDerivWithinAt (fun p : ℝ => f (p • v)) (f' v) (Icc 0 1) 0 :=
    (slope_along hf v).hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h2 : HasDerivWithinAt g (f' v) (Icc 0 1) 0 :=
    h1.congr (fun p hp => (h p hp).symm) (h 0 h0).symm
  exact (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _ h2 hg

/-- **No two-slit count from shares with "closed = empty".** -/
theorem no_two_slit {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt f f' (0, 0))
    {g : ℝ → ℝ} {k : ℝ} (hg : HasDerivWithinAt g k (Icc 0 1) 0)
    (h1 : ∀ p ∈ Icc (0 : ℝ) 1, f (p, 0) = g p)
    (h2 : ∀ p ∈ Icc (0 : ℝ) 1, f (0, p) = g p)
    (h3 : ∀ p ∈ Icc (0 : ℝ) 1, f (p, p) = 0) : k = 0 := by
  have e1 : f' (1, 0) = k := slope_eq hf (1, 0) hg (fun p hp => by simpa using h1 p hp)
  have e2 : f' (0, 1) = k := slope_eq hf (0, 1) hg (fun p hp => by simpa using h2 p hp)
  have e3 : f' (1, 1) = 0 :=
    slope_eq hf (1, 1) (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ))
      (fun p hp => by simpa using h3 p hp)
  have e4 : f' (1, 1) = f' (1, 0) + f' (0, 1) := by
    rw [← map_add]; simp
  linarith

/-- **At low strength shares add**: with the same hypotheses on each path alone (and nothing
assumed about both together), the share with both paths at equal strength `p` has slope `k + k`
at nothing: opening the second path doubles, to first order. -/
theorem low_strength_adds {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt f f' (0, 0))
    {g : ℝ → ℝ} {k : ℝ} (hg : HasDerivWithinAt g k (Icc 0 1) 0)
    (h1 : ∀ p ∈ Icc (0 : ℝ) 1, f (p, 0) = g p)
    (h2 : ∀ p ∈ Icc (0 : ℝ) 1, f (0, p) = g p) :
    HasDerivAt (fun p : ℝ => f (p, p)) (k + k) 0 := by
  have e1 : f' (1, 0) = k := slope_eq hf (1, 0) hg (fun p hp => by simpa using h1 p hp)
  have e2 : f' (0, 1) = k := slope_eq hf (0, 1) hg (fun p hp => by simpa using h2 p hp)
  have e4 : f' (1, 1) = f' (1, 0) + f' (0, 1) := by
    rw [← map_add]; simp
  have h := slope_along hf (1, 1)
  rw [e4, e1, e2] at h
  simpa using h

/-- The case where one path alone shows `k p`. -/
theorem no_two_slit_linear {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt f f' (0, 0))
    {k : ℝ} (h1 : ∀ p ∈ Icc (0 : ℝ) 1, f (p, 0) = k * p)
    (h2 : ∀ p ∈ Icc (0 : ℝ) 1, f (0, p) = k * p)
    (h3 : ∀ p ∈ Icc (0 : ℝ) 1, f (p, p) = 0) : k = 0 := by
  have hg : HasDerivWithinAt (fun p : ℝ => k * p) k (Icc 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul k).hasDerivWithinAt
  exact no_two_slit hf hg h1 h2 h3

/-- The weight of a pattern of `m` bits read unlinked: the product of the wires' shares. -/
noncomputable def weight {m : ℕ} (p : Fin m → ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i, if x i then p i else 1 - p i

/-- **An exactly empty stream cannot come from cancelling**: read unlinked at inner shares, a
share of nought handed on means the net hands on nought for every pattern. -/
theorem dark_means_constant {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (net : (Fin m → Bool) → Bool)
    (h : ∑ x : Fin m → Bool, (if net x then weight p x else 0) = 0) :
    ∀ x, net x = false := by
  have hw : ∀ x : Fin m → Bool, 0 < weight p x := fun x =>
    Finset.prod_pos (fun i _ => by
      by_cases hx : x i
      · simp [hx, (hp i).1]
      · simp [hx]; linarith [(hp i).2])
  have hnn : ∀ x ∈ (Finset.univ : Finset (Fin m → Bool)),
      0 ≤ (if net x then weight p x else 0) := fun x _ => by
    split_ifs
    · exact (hw x).le
    · exact le_refl _
  intro x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h x (Finset.mem_univ x)
  by_contra hne
  have : net x = true := by simpa using hne
  simp only [this, ite_true] at hx
  exact absurd hx (hw x).ne'

/-- A net of AND and OR gates on inputs named by `ι` (wires and copies are free). -/
inductive Mono (ι : Type) : Type
  | inp : ι → Mono ι
  | and : Mono ι → Mono ι → Mono ι
  | or : Mono ι → Mono ι → Mono ι

/-- What the net hands on. -/
def Mono.eval {ι : Type} : Mono ι → (ι → Bool) → Bool
  | .inp i, x => x i
  | .and c d, x => c.eval x && d.eval x
  | .or c d, x => c.eval x || d.eval x

/-- **With no NOT, opening a path never lowers anything.** -/
theorem mono_eval {ι : Type} (c : Mono ι) (x y : ι → Bool) (h : ∀ i, x i = true → y i = true) :
    c.eval x = true → c.eval y = true := by
  induction c with
  | inp i => exact h i
  | and c d ihc ihd =>
    intro hx
    simp only [Mono.eval, Bool.and_eq_true] at hx ⊢
    exact ⟨ihc hx.1, ihd hx.2⟩
  | or c d ihc ihd =>
    intro hx
    simp only [Mono.eval, Bool.or_eq_true] at hx ⊢
    exact hx.imp ihc ihd

end TopDown.Bridge.NoTwoSlitFromShares
