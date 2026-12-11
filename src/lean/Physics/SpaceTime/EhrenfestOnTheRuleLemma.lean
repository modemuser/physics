import Mathlib
import Physics.SpaceTime.WalkOnLinksLaw
import Physics.SpaceTime.WalkLawRates
import Physics.SpaceTime.DispersionFromRule
import Physics.SpaceTime.WaveEquationOnLinks
import Physics.SpaceTime.RuleInTimeOnLinks
import Physics.SpaceTime.ChainOnTheBox
import Physics.SpaceTime.EhrenfestOnTheRule

/-!
# Plancherel `ℓ²(ℤ⁴)` centroid velocity and box Parseval for Ehrenfest on the rule

**Records:** CRY-755
**Shows:**
- *Exact quadratic invariants of `DR.Rule` on `ℤ⁴` (`symplecticWronskian_conserved`, `ruleEnergy_conserved`).* For any finitely supported real solutions `p, q` of `DR.Rule`:
- the symplectic Wronskian `W(p, q, t) = ∑ᶠ v, (p (t+1) v * q t v - p t v * q (t+1) v)` is exact-conserved in `t`;
- the quadratic rule energy `E(p, t) = ∑ᶠ v, (p (t+1) v² + p t v² - 2 p (t+1) v · nbMean (p t) v)` is exact-conserved in `t`.
- *Finite periodic box `RT.Place n` (`(ZMod n)^4`) Parseval and conserved charges (`boxPacket_parseval`, `boxPacket_symplecticCharge`, `boxPacket_latticeMomentum`).* For any superposition `boxPacket n c ω t v = ∑ m : Place n, c m · boxModePhase n m v · exp(-i ω m t)` with `cos(ω m) = FP(Pm n m)`:
- its periodic lift to `ℤ⁴` has real part solving `DR.Rule`;
**Does not show:**
- Potential / force equation `d⟨p⟩/dt = -⟨∇V⟩` (no field/potential on the rule in time).
- That the model's 8×8 coin matrix produces `cos ω = F` (`WalkOnLinksLaw` NOT-shown list).
- Free `DR.Rule` / `torusOmega = arccos ∘ torusFP`; for the Plancherel centroid, `c` is `C¹` (`Continuous c`, `Continuous (dc j)`, `HasDerivAt` along each coordinate) with `|torusFP x| < 1` on `tsupport c` and `∫ ‖c‖² ≠ 0`; for the momentum-velocity bound, small-momentum support `H_torus(ε, ν_min, ν₀, δ)`.
- New definitions (all explicit expressions in the model's objects): `symplecticWronskian`, `ruleEnergy`, `boxModePhase`, `boxPacket`, `torusFP`, `torusOmega`, `torusVg`, `torusPacket`, `torusInitMoment`, `torusRepresentative`, `torusMomA`, `torusMassNu`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.EhrenfestOnTheRuleLemma

open Real Finset MeasureTheory
open scoped ComplexConjugate
open Physics.SpaceTime.WalkOnLinksLaw
open Physics.SpaceTime.DispersionFromRule
open Physics.SpaceTime.WaveEquationOnLinks
open Physics.SpaceTime.RuleInTimeOnLinks
open Physics.SpaceTime.ChainOnTheBox
open Physics.SpaceTime.EhrenfestOnTheRule

/-! ### 1. Exact quadratic invariants of `DR.Rule` on `ℤ⁴` -/

/-- Symplectic Wronskian of two `DR.Rule` solutions `p, q` on `ℤ⁴`. -/
noncomputable def symplecticWronskian (p q : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) : ℝ :=
  ∑ᶠ v : Fin 4 → ℤ, (p (t + 1) v * q t v - p t v * q (t + 1) v)

/-- Quadratic energy of a `DR.Rule` solution `p` on `ℤ⁴`. -/
noncomputable def ruleEnergy (p : ℤ → (Fin 4 → ℤ) → ℝ) (t : ℤ) : ℝ :=
  ∑ᶠ v : Fin 4 → ℤ, (p (t + 1) v ^ 2 + p t v ^ 2 - 2 * p (t + 1) v * nbMean (p t) v)

private lemma support_mul_finite {α : Type*} (f g : α → ℝ)
    (hf : (Function.support f).Finite) :
    (Function.support (fun x => f x * g x)).Finite :=
  hf.subset fun x hx => by
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx; rw [h0, zero_mul]

private lemma support_mul_right_finite {α : Type*} (f g : α → ℝ)
    (hg : (Function.support g).Finite) :
    (Function.support (fun x => f x * g x)).Finite :=
  hg.subset fun x hx => by
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx; rw [h0, mul_zero]

private lemma support_sub_finite {α : Type*} (f g : α → ℝ)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support (fun x => f x - g x)).Finite :=
  (hf.union hg).subset fun x hx => by
    rw [Function.mem_support] at hx
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    apply hx; rw [hnot.1, hnot.2, sub_zero]

private lemma support_add_fin {α : Type*} (f g : α → ℝ)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support (fun x => f x + g x)).Finite :=
  (hf.union hg).subset fun x hx => by
    rw [Function.mem_support] at hx
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
    apply hx; rw [hnot.1, hnot.2, add_zero]

private lemma support_sq_finite {α : Type*} (f : α → ℝ)
    (hf : (Function.support f).Finite) :
    (Function.support (fun x => f x ^ 2)).Finite :=
  hf.subset fun x hx => by
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx; rw [h0]; norm_num

private lemma finsum_const_mul_real (r : ℝ) {f : (Fin 4 → ℤ) → ℝ}
    (hf : (Function.support f).Finite) :
    ∑ᶠ v : Fin 4 → ℤ, r * f v = r * ∑ᶠ v : Fin 4 → ℤ, f v := by
  set S := hf.toFinset
  have h1 : ∑ᶠ v : Fin 4 → ℤ, r * f v = ∑ v ∈ S, r * f v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    dsimp [S]
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; apply hv; show r * f v = 0; rw [h0, mul_zero]
  have h2 : ∑ᶠ v : Fin 4 → ℤ, f v = ∑ v ∈ S, f v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv; dsimp [S]; rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hv
  rw [h1, h2, Finset.mul_sum]

theorem symplecticWronskian_step (p q : ℤ → (Fin 4 → ℤ) → ℝ)
    (hp : Rule p) (hq : Rule q)
    (hsp : ∀ t, (Function.support (p t)).Finite)
    (hsq : ∀ t, (Function.support (q t)).Finite) (t : ℤ) :
    symplecticWronskian p q (t + 1) = symplecticWronskian p q t := by
  unfold symplecticWronskian
  have hs1 : (Function.support (fun v => p (t + 1 + 1) v * q (t + 1) v -
      p (t + 1) v * q (t + 1 + 1) v)).Finite :=
    support_sub_finite _ _ (support_mul_finite _ _ (hsp _)) (support_mul_finite _ _ (hsp _))
  have hs0 : (Function.support (fun v => p (t + 1) v * q t v - p t v * q (t + 1) v)).Finite :=
    support_sub_finite _ _ (support_mul_finite _ _ (hsp _)) (support_mul_finite _ _ (hsp _))
  rw [← sub_eq_zero, ← finsum_sub_distrib hs1 hs0]
  have hdiff : (fun v => (p (t + 1 + 1) v * q (t + 1) v - p (t + 1) v * q (t + 1 + 1) v) -
      (p (t + 1) v * q t v - p t v * q (t + 1) v)) =
      fun v => 2 * (nbMean (p (t + 1)) v * q (t + 1) v - p (t + 1) v * nbMean (q (t + 1)) v) := by
    funext v
    have hp1 := hp (t + 1) v
    have hq1 := hq (t + 1) v
    have h1 : t + 1 - 1 = t := by ring
    rw [h1] at hp1 hq1
    linear_combination q (t + 1) v * hp1 - p (t + 1) v * hq1
  rw [hdiff]
  have hnb1 : (Function.support (fun v => nbMean (p (t + 1)) v * q (t + 1) v)).Finite :=
    support_mul_right_finite _ _ (hsq _)
  have hnb2 : (Function.support (fun v => p (t + 1) v * nbMean (q (t + 1)) v)).Finite :=
    support_mul_finite _ _ (hsp _)
  rw [finsum_const_mul_real 2 (support_sub_finite _ _ hnb1 hnb2), finsum_sub_distrib hnb1 hnb2]
  have hsa := finsum_mul_nbMean (p (t + 1)) (q (t + 1)) (hsq (t + 1))
  rw [hsa]
  ring

theorem symplecticWronskian_conserved (p q : ℤ → (Fin 4 → ℤ) → ℝ)
    (hp : Rule p) (hq : Rule q)
    (hsp : ∀ t, (Function.support (p t)).Finite)
    (hsq : ∀ t, (Function.support (q t)).Finite) (t : ℤ) :
    symplecticWronskian p q t = symplecticWronskian p q 0 := by
  have hstep := symplecticWronskian_step p q hp hq hsp hsq
  have hpos : ∀ n : ℕ, symplecticWronskian p q (n : ℤ) = symplecticWronskian p q 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [this, hstep n, ih]
  have hneg : ∀ n : ℕ, symplecticWronskian p q (-(n : ℤ)) = symplecticWronskian p q 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (-(n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      have hs := hstep (-(n + 1 : ℕ) : ℤ)
      rw [heq] at hs
      rw [hs.symm, ih]
  cases t with
  | ofNat n => exact hpos n
  | negSucc n =>
    have : Int.negSucc n = -(↑(n + 1) : ℤ) := rfl
    rw [this]
    exact hneg (n + 1)

theorem ruleEnergy_step (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) :
    ruleEnergy p (t + 1) = ruleEnergy p t := by
  unfold ruleEnergy
  have hterm : ∀ s, (Function.support (fun v =>
      p (s + 1) v ^ 2 + p s v ^ 2 - 2 * p (s + 1) v * nbMean (p s) v)).Finite := fun s =>
    support_sub_finite _ _
      (support_add_fin _ _ (support_sq_finite _ (hsp _)) (support_sq_finite _ (hsp _)))
      (support_mul_finite _ _ (support_mul_right_finite _ _ (hsp _)))
  rw [← sub_eq_zero, ← finsum_sub_distrib (hterm (t + 1)) (hterm t)]
  have hre : (fun v => (p (t + 1 + 1) v ^ 2 + p (t + 1) v ^ 2 -
        2 * p (t + 1 + 1) v * nbMean (p (t + 1)) v) -
      (p (t + 1) v ^ 2 + p t v ^ 2 - 2 * p (t + 1) v * nbMean (p t) v)) =
      fun v => (p (t + 1) v * 2 * nbMean (p t) v - 2 * p t v * nbMean (p (t + 1)) v) := by
    funext v
    have hp1 := hp (t + 1) v
    have h1 : t + 1 - 1 = t := by ring
    rw [h1] at hp1
    linear_combination (p (t + 1 + 1) v - p t v) * hp1
  rw [hre]
  have hs1 : (Function.support (fun v => p (t + 1) v * 2 * nbMean (p t) v)).Finite :=
    support_mul_finite _ _ (support_mul_finite _ _ (hsp _))
  have hs2 : (Function.support (fun v => 2 * p t v * nbMean (p (t + 1)) v)).Finite :=
    support_mul_finite _ _ (support_mul_right_finite _ _ (hsp _))
  rw [finsum_sub_distrib hs1 hs2]
  have h1eq : (fun v => p (t + 1) v * 2 * nbMean (p t) v) =
      fun v => 2 * (p (t + 1) v * nbMean (p t) v) := by funext v; ring
  have h2eq : (fun v => 2 * p t v * nbMean (p (t + 1)) v) =
      fun v => 2 * (p t v * nbMean (p (t + 1)) v) := by funext v; ring
  rw [h1eq, h2eq,
    finsum_const_mul_real 2 (support_mul_finite _ _ (hsp (t + 1))),
    finsum_const_mul_real 2 (support_mul_finite _ _ (hsp t)),
    finsum_mul_nbMean (p (t + 1)) (p t) (hsp t)]
  have hmul : (fun u => nbMean (p (t + 1)) u * p t u) =
      fun u => p t u * nbMean (p (t + 1)) u := by funext u; ring
  rw [hmul]
  ring

theorem ruleEnergy_conserved (p : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p)
    (hsp : ∀ t, (Function.support (p t)).Finite) (t : ℤ) :
    ruleEnergy p t = ruleEnergy p 0 := by
  have hstep := ruleEnergy_step p hp hsp
  have hpos : ∀ n : ℕ, ruleEnergy p (n : ℤ) = ruleEnergy p 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [this, hstep n, ih]
  have hneg : ∀ n : ℕ, ruleEnergy p (-(n : ℤ)) = ruleEnergy p 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (-(n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      have hs := hstep (-(n + 1 : ℕ) : ℤ)
      rw [heq] at hs
      rw [hs.symm, ih]
  cases t with
  | ofNat n => exact hpos n
  | negSucc n =>
    have : Int.negSucc n = -(↑(n + 1) : ℤ) := rfl
    rw [this]
    exact hneg (n + 1)

/-! ### 2. Finite periodic box `RT.Place n` (`(ZMod n)^4`) Parseval & conserved charges -/

section BoxParseval

variable (n : ℕ) [NeZero n]

/-- Spatial phase `exp(i Pm(m) · v)` on `RT.Place n` via `ZMod.stdAddChar`. -/
noncomputable def boxModePhase (m v : Place n) : ℂ :=
  ∏ j : Fin 4, ZMod.stdAddChar (m j * v j)

/-- Box momentum vector `CB.Pm n` associated to a mode `m : Place n`. -/
noncomputable def boxPm (m : Place n) : Fin 4 → ℝ :=
  Pm n (fun j => ((m j).val : ℤ))

lemma boxModePhase_eq_exp (m v : Place n) :
    boxModePhase n m v =
      Complex.exp (Complex.I * ∑ j : Fin 4, (boxPm n m j : ℂ) * ((v j).val : ℝ)) := by
  unfold boxModePhase boxPm
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hcoe : (m j * v j : ZMod n) = (((((m j).val : ℤ) * ((v j).val : ℤ)) : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcoe, ZMod.stdAddChar_coe]
  congr 1
  unfold Pm
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp

lemma boxModePhase_ei (m v : Place n) (i : Fin 4) :
    boxModePhase n m (v + ei n i) =
      Complex.exp (Complex.I * (boxPm n m i : ℂ)) * boxModePhase n m v ∧
    boxModePhase n m (v - ei n i) =
      Complex.exp (-Complex.I * (boxPm n m i : ℂ)) * boxModePhase n m v := by
  have hphase : ZMod.stdAddChar (m i) = Complex.exp (Complex.I * (boxPm n m i : ℂ)) := by
    have hcoe : (m i : ZMod n) = (((m i).val : ℤ) : ZMod n) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcoe, ZMod.stdAddChar_coe]
    unfold boxPm Pm
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    push_cast
    congr 1
    field_simp
  have hphase_neg : ZMod.stdAddChar (-m i) = Complex.exp (-Complex.I * (boxPm n m i : ℂ)) := by
    rw [AddChar.map_neg_eq_inv, hphase, ← Complex.exp_neg]
    congr 1
    ring
  constructor
  · unfold boxModePhase
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (ZMod.stdAddChar (m j * v j) : ℂ))
        (Finset.mem_univ i)]
    have hi : (ZMod.stdAddChar (m i * (v + ei n i) i) : ℂ) =
        (ZMod.stdAddChar (m i) : ℂ) * ZMod.stdAddChar (m i * v i) := by
      simp only [ei, Pi.add_apply, Pi.single_eq_same, mul_add, mul_one, AddChar.map_add_eq_mul]
      ring
    have hrest : ∏ j ∈ Finset.univ.erase i, (ZMod.stdAddChar (m j * (v + ei n i) j) : ℂ) =
        ∏ j ∈ Finset.univ.erase i, (ZMod.stdAddChar (m j * v j) : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [ei, Pi.add_apply, Pi.single_eq_of_ne hne]
    rw [hi, hrest, hphase]
    ring
  · unfold boxModePhase
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (ZMod.stdAddChar (m j * v j) : ℂ))
        (Finset.mem_univ i)]
    have hi : (ZMod.stdAddChar (m i * (v - ei n i) i) : ℂ) =
        (ZMod.stdAddChar (-m i) : ℂ) * ZMod.stdAddChar (m i * v i) := by
      simp only [ei, Pi.sub_apply, Pi.single_eq_same]
      rw [show m i * (v i - 1) = -m i + m i * v i by ring, AddChar.map_add_eq_mul]
    have hrest : ∏ j ∈ Finset.univ.erase i, (ZMod.stdAddChar (m j * (v - ei n i) j) : ℂ) =
        ∏ j ∈ Finset.univ.erase i, (ZMod.stdAddChar (m j * v j) : ℂ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [ei, Pi.sub_apply, Pi.single_eq_of_ne hne]
    rw [hi, hrest, hphase_neg]
    ring

lemma boxModePhase_ortho (m m' : Place n) :
    ∑ v : Place n, starRingEnd ℂ (boxModePhase n m v) * boxModePhase n m' v =
      if m = m' then (n : ℂ) ^ 4 else 0 := by
  have hterm : ∀ v : Place n,
      starRingEnd ℂ (boxModePhase n m v) * boxModePhase n m' v =
        ∏ j : Fin 4, (ZMod.stdAddChar ((m' j - m j) * v j) : ℂ) := by
    intro v
    unfold boxModePhase
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hconj : starRingEnd ℂ (ZMod.stdAddChar (m j * v j) : ℂ) =
        (ZMod.stdAddChar (-(m j * v j)) : ℂ) := by
      rw [AddChar.map_neg_eq_inv]
      exact (Circle.coe_inv_eq_conj _).symm
    rw [hconj, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [hterm]
  have hsplit : ∑ v : Place n, ∏ j : Fin 4, (ZMod.stdAddChar ((m' j - m j) * v j) : ℂ) =
      ∏ j : Fin 4, ∑ x : ZMod n, (ZMod.stdAddChar ((m' j - m j) * x) : ℂ) := by
    rw [Fintype.prod_sum (fun j x => (ZMod.stdAddChar ((m' j - m j) * x) : ℂ))]
  rw [hsplit]
  have h1 (t : ZMod n) : ∑ x : ZMod n, (ZMod.stdAddChar (t * x) : ℂ) =
      if t = 0 then (n : ℂ) else 0 := by
    split_ifs with h
    · simp [h, AddChar.map_zero_eq_one, ZMod.card]
    · exact_mod_cast AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
  by_cases heq : m = m'
  · subst heq
    simp [sub_self, AddChar.map_zero_eq_one, ZMod.card]
  · simp [heq]
    have hne : ∃ j : Fin 4, m' j - m j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply heq
      ext j
      exact (sub_eq_zero.mp (hall j)).symm
    obtain ⟨j₀, hj₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [h1, hj₀]

/-- Complex wavepacket on the periodic box `RT.Place n`. -/
noncomputable def boxPacket (c : Place n → ℂ) (ω : Place n → ℝ) (t : ℤ) (v : Place n) : ℂ :=
  ∑ m : Place n, c m * boxModePhase n m v * Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ))

/-- Lift of `ℤ⁴` coordinates to the periodic box `RT.Place n`. -/
def liftPlace (z : Fin 4 → ℤ) : Place n := fun j => (z j : ZMod n)

omit [NeZero n] in
lemma liftPlace_e (z : Fin 4 → ℤ) (j : Fin 4) :
    liftPlace n (z + e j) = liftPlace n z + ei n j ∧
    liftPlace n (z - e j) = liftPlace n z - ei n j := by
  constructor <;> ext i <;> by_cases h : i = j <;> simp [liftPlace, e, ei, h]

theorem boxPacket_re_obeys_rule (c : Place n → ℂ) (ω : Place n → ℝ)
    (hcos : ∀ m : Place n, Real.cos (ω m) = FP (boxPm n m)) :
    Rule (fun t z => (boxPacket n c ω t (liftPlace n z)).re) := by
  have hC : ∀ t v, boxPacket n c ω (t + 1) v + boxPacket n c ω (t - 1) v =
      (1 / 4 : ℂ) * ∑ i : Fin 4,
        (boxPacket n c ω t (v + ei n i) + boxPacket n c ω t (v - ei n i)) := by
    intro t v
    unfold boxPacket
    rw [← Finset.sum_add_distrib]
    have hL : ∑ m : Place n,
        (c m * boxModePhase n m v * Complex.exp (-Complex.I * (ω m : ℂ) * ((t + 1 : ℤ) : ℝ)) +
         c m * boxModePhase n m v * Complex.exp (-Complex.I * (ω m : ℂ) * ((t - 1 : ℤ) : ℝ))) =
        ∑ m : Place n,
          2 * (Real.cos (ω m) : ℂ) * (c m * boxModePhase n m v *
            Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ))) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have e1 : -Complex.I * (ω m : ℂ) * ((t + 1 : ℤ) : ℝ) =
          (-Complex.I * (ω m : ℂ) * (t : ℝ)) + (-((ω m : ℂ) * Complex.I)) := by
        push_cast; ring
      have e2 : -Complex.I * (ω m : ℂ) * ((t - 1 : ℤ) : ℝ) =
          (-Complex.I * (ω m : ℂ) * (t : ℝ)) + ((ω m : ℂ) * Complex.I) := by
        push_cast; ring
      rw [e1, e2, Complex.exp_add, Complex.exp_add]
      have hsum : Complex.exp (-((ω m : ℂ) * Complex.I)) + Complex.exp ((ω m : ℂ) * Complex.I) =
          2 * (Real.cos (ω m) : ℂ) := by
        rw [show -((ω m : ℂ) * Complex.I) = ((-ω m : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      linear_combination (c m * boxModePhase n m v * Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ))) * hsum
    have hR : (1 / 4 : ℂ) * ∑ i : Fin 4,
        ((∑ m : Place n, c m * boxModePhase n m (v + ei n i) *
            Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ))) +
         (∑ m : Place n, c m * boxModePhase n m (v - ei n i) *
            Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ)))) =
        ∑ m : Place n,
          2 * (FP (boxPm n m) : ℂ) * (c m * boxModePhase n m v *
            Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ))) := by
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hterm : ∀ i : Fin 4,
          c m * boxModePhase n m (v + ei n i) * Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ)) +
          c m * boxModePhase n m (v - ei n i) * Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ)) =
          2 * (Real.cos (boxPm n m i) : ℂ) *
            (c m * boxModePhase n m v * Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ))) := by
        intro i
        have hei := boxModePhase_ei n m v i
        rw [hei.1, hei.2]
        have hsum : Complex.exp (Complex.I * (boxPm n m i : ℂ)) +
            Complex.exp (-Complex.I * (boxPm n m i : ℂ)) =
            2 * (Real.cos (boxPm n m i) : ℂ) := by
          rw [show Complex.I * (boxPm n m i : ℂ) = (boxPm n m i : ℂ) * Complex.I by ring,
            show -Complex.I * (boxPm n m i : ℂ) = ((-boxPm n m i : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, Complex.exp_mul_I]
          simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        linear_combination (c m * boxModePhase n m v * Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ))) * hsum
      simp_rw [hterm, ← Finset.sum_mul]
      rw [show (∑ i : Fin 4, 2 * (Real.cos (boxPm n m i) : ℂ)) = 8 * (FP (boxPm n m) : ℂ) by
        unfold FP; simp only [Fin.sum_univ_four]; push_cast; ring]
      ring
    rw [hL, hR]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hcos m]
  intro t z
  have h := congrArg Complex.re (hC t (liftPlace n z))
  simp only [Complex.add_re] at h
  have hR : ((1 / 4 : ℂ) * ∑ i : Fin 4,
      (boxPacket n c ω t (liftPlace n z + ei n i) +
       boxPacket n c ω t (liftPlace n z - ei n i))).re =
      2 * nbMean (fun u => (boxPacket n c ω t (liftPlace n u)).re) z := by
    have hmul : ((1 / 4 : ℂ) * ∑ i : Fin 4,
        (boxPacket n c ω t (liftPlace n z + ei n i) +
         boxPacket n c ω t (liftPlace n z - ei n i))).re =
        (1 / 4 : ℝ) * ∑ i : Fin 4,
          ((boxPacket n c ω t (liftPlace n z + ei n i)).re +
           (boxPacket n c ω t (liftPlace n z - ei n i)).re) := by
      have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [h14, Complex.re_ofReal_mul, Complex.re_sum]
      exact congrArg ((1 / 4 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => Complex.add_re _ _)
    rw [hmul]
    unfold nbMean
    have hle : ∀ i : Fin 4,
        (boxPacket n c ω t (liftPlace n (z + e i))).re +
        (boxPacket n c ω t (liftPlace n (z - e i))).re =
        (boxPacket n c ω t (liftPlace n z + ei n i)).re +
        (boxPacket n c ω t (liftPlace n z - ei n i)).re := by
      intro i; rw [(liftPlace_e n z i).1, (liftPlace_e n z i).2]
    simp_rw [hle]
    ring
  rw [h, hR]

lemma boxPacket_bilinear (c₁ c₂ : Place n → ℂ) (ω₁ ω₂ : Place n → ℝ) (t₁ t₂ : ℤ) :
    ∑ v : Place n,
      starRingEnd ℂ (boxPacket n c₁ ω₁ t₁ v) * boxPacket n c₂ ω₂ t₂ v =
      (n : ℂ) ^ 4 * ∑ m : Place n,
        starRingEnd ℂ (c₁ m) * c₂ m *
          Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m : ℂ) * (t₂ : ℝ))) := by
  unfold boxPacket
  have h1 : ∀ v : Place n,
      starRingEnd ℂ (∑ m : Place n, c₁ m * boxModePhase n m v *
          Complex.exp (-Complex.I * (ω₁ m : ℂ) * (t₁ : ℝ))) *
        (∑ m' : Place n, c₂ m' * boxModePhase n m' v *
          Complex.exp (-Complex.I * (ω₂ m' : ℂ) * (t₂ : ℝ))) =
      ∑ m : Place n, ∑ m' : Place n,
        (starRingEnd ℂ (c₁ m) * c₂ m' *
          Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m' : ℂ) * (t₂ : ℝ)))) *
          (starRingEnd ℂ (boxModePhase n m v) * boxModePhase n m' v) := by
    intro v
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [map_mul, map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-Complex.I * (ω₁ m : ℂ) * (t₁ : ℝ)) =
        Complex.I * (ω₁ m : ℂ) * (t₁ : ℝ) := by
      simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, show starRingEnd ℂ (c₁ m) * starRingEnd ℂ (boxModePhase n m v) *
        Complex.exp (Complex.I * (ω₁ m : ℂ) * (t₁ : ℝ)) *
        (c₂ m' * boxModePhase n m' v * Complex.exp (-Complex.I * (ω₂ m' : ℂ) * (t₂ : ℝ))) =
      starRingEnd ℂ (c₁ m) * c₂ m' *
        (Complex.exp (Complex.I * (ω₁ m : ℂ) * (t₁ : ℝ)) *
          Complex.exp (-Complex.I * (ω₂ m' : ℂ) * (t₂ : ℝ))) *
        (starRingEnd ℂ (boxModePhase n m v) * boxModePhase n m' v) by ring,
      ← Complex.exp_add]
    have hexp : Complex.I * (ω₁ m : ℂ) * (t₁ : ℝ) + -Complex.I * (ω₂ m' : ℂ) * (t₂ : ℝ) =
        Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m' : ℂ) * (t₂ : ℝ)) := by ring
    rw [hexp]
  simp_rw [h1]
  have hinner : ∀ m m' : Place n,
      ∑ v : Place n,
        starRingEnd ℂ (c₁ m) * c₂ m' *
          Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m' : ℂ) * (t₂ : ℝ))) *
          (starRingEnd ℂ (boxModePhase n m v) * boxModePhase n m' v) =
      if m = m' then
        (n : ℂ) ^ 4 * (starRingEnd ℂ (c₁ m) * c₂ m *
          Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m : ℂ) * (t₂ : ℝ))))
      else 0 := by
    intro m m'
    rw [← Finset.mul_sum, boxModePhase_ortho]
    split_ifs with h
    · subst h; ring
    · ring
  calc ∑ v : Place n, ∑ m : Place n, ∑ m' : Place n,
        starRingEnd ℂ (c₁ m) * c₂ m' *
          Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m' : ℂ) * (t₂ : ℝ))) *
          (starRingEnd ℂ (boxModePhase n m v) * boxModePhase n m' v)
      = ∑ m : Place n, ∑ v : Place n, ∑ m' : Place n,
          starRingEnd ℂ (c₁ m) * c₂ m' *
            Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m' : ℂ) * (t₂ : ℝ))) *
            (starRingEnd ℂ (boxModePhase n m v) * boxModePhase n m' v) := Finset.sum_comm
    _ = ∑ m : Place n, ∑ m' : Place n, ∑ v : Place n,
          starRingEnd ℂ (c₁ m) * c₂ m' *
            Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m' : ℂ) * (t₂ : ℝ))) *
            (starRingEnd ℂ (boxModePhase n m v) * boxModePhase n m' v) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m : Place n, ∑ m' : Place n,
          if m = m' then
            (n : ℂ) ^ 4 * (starRingEnd ℂ (c₁ m) * c₂ m *
              Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m : ℂ) * (t₂ : ℝ))))
          else 0 := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => hinner m m'
    _ = ∑ m : Place n,
          (n : ℂ) ^ 4 * (starRingEnd ℂ (c₁ m) * c₂ m *
            Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m : ℂ) * (t₂ : ℝ)))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [Finset.sum_ite_eq]
    _ = (n : ℂ) ^ 4 * ∑ m : Place n,
          starRingEnd ℂ (c₁ m) * c₂ m *
            Complex.exp (Complex.I * ((ω₁ m : ℂ) * (t₁ : ℝ) - (ω₂ m : ℂ) * (t₂ : ℝ))) :=
        (Finset.mul_sum _ _ _).symm

theorem boxPacket_parseval (c : Place n → ℂ) (ω : Place n → ℝ) (t : ℤ) :
    ∑ v : Place n, ‖boxPacket n c ω t v‖ ^ 2 = (n : ℝ) ^ 4 * ∑ m : Place n, ‖c m‖ ^ 2 := by
  have hb := congrArg Complex.re (boxPacket_bilinear n c c ω ω t t)
  have hL : (∑ v : Place n, starRingEnd ℂ (boxPacket n c ω t v) * boxPacket n c ω t v).re =
      ∑ v : Place n, ‖boxPacket n c ω t v‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hR : ((n : ℂ) ^ 4 * ∑ m : Place n, starRingEnd ℂ (c m) * c m *
      Complex.exp (Complex.I * ((ω m : ℂ) * (t : ℝ) - (ω m : ℂ) * (t : ℝ)))).re =
      (n : ℝ) ^ 4 * ∑ m : Place n, ‖c m‖ ^ 2 := by
    have hn4 : ((n : ℂ) ^ 4) = (((n : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [hn4, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [sub_self, mul_zero, Complex.exp_zero, mul_one,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith

theorem boxPacket_symplecticCharge (c : Place n → ℂ) (ω : Place n → ℝ) (t : ℤ) :
    ∑ v : Place n, (starRingEnd ℂ (boxPacket n c ω t v) * boxPacket n c ω (t + 1) v).im =
      -((n : ℝ) ^ 4) * ∑ m : Place n, ‖c m‖ ^ 2 * Real.sin (ω m) := by
  have hb := congrArg Complex.im (boxPacket_bilinear n c c ω ω t (t + 1))
  rw [Complex.im_sum] at hb
  have hn4 : ((n : ℂ) ^ 4) = (((n : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; ring
  rw [hn4, Complex.im_ofReal_mul, Complex.im_sum] at hb
  rw [hb]
  have hterm : ∀ m : Place n,
      (starRingEnd ℂ (c m) * c m *
        Complex.exp (Complex.I * ((ω m : ℂ) * (t : ℝ) - (ω m : ℂ) * ((t + 1 : ℤ) : ℝ)))).im =
      -(‖c m‖ ^ 2 * Real.sin (ω m)) := by
    intro m
    have hexp : Complex.I * ((ω m : ℂ) * (t : ℝ) - (ω m : ℂ) * ((t + 1 : ℤ) : ℝ)) =
        ((-ω m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (((‖c m‖ ^ 2 : ℝ) : ℂ) * ((Real.cos (-ω m) : ℂ) + (Real.sin (-ω m) : ℂ) * Complex.I)).im =
        ‖c m‖ ^ 2 * Real.sin (-ω m) := by
      rw [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, Real.sin_neg]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

theorem boxPacket_latticeMomentum (c : Place n → ℂ) (ω : Place n → ℝ) (t : ℤ) (i : Fin 4) :
    (1 / 2 : ℝ) * ∑ v : Place n, (starRingEnd ℂ (boxPacket n c ω t v) *
        (boxPacket n c ω t (v + ei n i) - boxPacket n c ω t (v - ei n i))).im =
      (n : ℝ) ^ 4 * ∑ m : Place n, ‖c m‖ ^ 2 * Real.sin (boxPm n m i) := by
  have hshift : ∀ v : Place n,
      boxPacket n c ω t (v + ei n i) - boxPacket n c ω t (v - ei n i) =
      boxPacket n (fun m => (2 * Complex.I * (Real.sin (boxPm n m i) : ℂ)) * c m) ω t v := by
    intro v
    unfold boxPacket
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hei := boxModePhase_ei n m v i
    rw [hei.1, hei.2]
    have hsin : Complex.exp (Complex.I * (boxPm n m i : ℂ)) -
        Complex.exp (-Complex.I * (boxPm n m i : ℂ)) =
        2 * Complex.I * (Real.sin (boxPm n m i) : ℂ) := by
      rw [show Complex.I * (boxPm n m i : ℂ) = (boxPm n m i : ℂ) * Complex.I by ring,
        show -Complex.I * (boxPm n m i : ℂ) = ((-boxPm n m i : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    linear_combination (c m * boxModePhase n m v * Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℝ))) * hsin
  simp_rw [hshift]
  have hb := congrArg Complex.im
    (boxPacket_bilinear n c (fun m => (2 * Complex.I * (Real.sin (boxPm n m i) : ℂ)) * c m) ω ω t t)
  rw [Complex.im_sum] at hb
  have hn4 : ((n : ℂ) ^ 4) = (((n : ℝ) ^ 4 : ℝ) : ℂ) := by push_cast; ring
  rw [hn4, Complex.im_ofReal_mul, Complex.im_sum] at hb
  rw [hb]
  have hterm : ∀ m : Place n,
      (starRingEnd ℂ (c m) * ((2 * Complex.I * (Real.sin (boxPm n m i) : ℂ)) * c m) *
        Complex.exp (Complex.I * ((ω m : ℂ) * (t : ℝ) - (ω m : ℂ) * (t : ℝ)))).im =
      2 * (‖c m‖ ^ 2 * Real.sin (boxPm n m i)) := by
    intro m
    simp only [sub_self, mul_zero, Complex.exp_zero, mul_one]
    have hrearr : starRingEnd ℂ (c m) * ((2 * Complex.I * (Real.sin (boxPm n m i) : ℂ)) * c m) =
        ((2 * ‖c m‖ ^ 2 * Real.sin (boxPm n m i) : ℝ) : ℂ) * Complex.I := by
      have hns : starRingEnd ℂ (c m) * c m = ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [show starRingEnd ℂ (c m) * ((2 * Complex.I * (Real.sin (boxPm n m i) : ℂ)) * c m) =
          (2 * (Real.sin (boxPm n m i) : ℂ) * Complex.I) * (starRingEnd ℂ (c m) * c m) by ring, hns]
      push_cast; ring
    rw [hrearr]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

end BoxParseval

/-! ### 3. `ℓ²(ℤ⁴)` Plancherel centroid-velocity theorem on `UnitAddTorus (Fin 4)` -/

section TorusPlancherel

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The tower's walk factor `FP(2π x)` on `UnitAddTorus (Fin 4)`. -/
noncomputable def torusFP (x : UnitAddTorus (Fin 4)) : ℝ :=
  (∑ j : Fin 4, (fourier (1 : ℤ) (x j) : ℂ).re) / 4

/-- Walk dispersion frequency `ω(x) = arccos (FP(2π x))` on `UnitAddTorus (Fin 4)`. -/
noncomputable def torusOmega (x : UnitAddTorus (Fin 4)) : ℝ :=
  Real.arccos (torusFP x)

/-- Walk group velocity `∂_{P_j} ω(P)` at `P = 2π x` on `UnitAddTorus (Fin 4)`. -/
noncomputable def torusVg (j : Fin 4) (x : UnitAddTorus (Fin 4)) : ℝ :=
  (fourier (1 : ℤ) (x j) : ℂ).im / (4 * Real.sin (torusOmega x))

/-- `ℓ²(ℤ⁴)` wavepacket on `ℤ⁴` with Fourier amplitude `c : UnitAddTorus (Fin 4) → ℂ`
evolving under the walk dispersion `torusOmega`. -/
noncomputable def torusPacket (c : UnitAddTorus (Fin 4) → ℂ) (t : ℝ) (v : Fin 4 → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff
    (fun x : UnitAddTorus (Fin 4) => c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * (t : ℂ)))
    (-v)

/-- Initial (`t = 0`) first-moment expectation `∫ ((i/(2π)) c̄ ∂_j c).re`. -/
noncomputable def torusInitMoment (c : UnitAddTorus (Fin 4) → ℂ)
    (dc : Fin 4 → UnitAddTorus (Fin 4) → ℂ) (j : Fin 4) : ℝ :=
  ∫ x : UnitAddTorus (Fin 4), ((Complex.I / (2 * Real.pi)) * starRingEnd ℂ (c x) * dc j x).re

lemma continuous_torusFourierApply (j : Fin 4) :
    Continuous (fun x : UnitAddTorus (Fin 4) => (fourier (1 : ℤ) (x j) : ℂ)) :=
  (fourier (1 : ℤ)).continuous.comp (continuous_apply j)

lemma continuous_torusFP : Continuous torusFP := by
  unfold torusFP
  apply Continuous.div_const
  apply continuous_finsetSum
  intro j _
  exact Complex.continuous_re.comp (continuous_torusFourierApply j)

lemma torusFP_coe (y : Fin 4 → ℝ) :
    torusFP (fun i => (y i : UnitAddCircle)) = FP (fun i => 2 * Real.pi * y i) := by
  unfold torusFP FP
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourier_coe_apply]
  have heq : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(y j) / ↑(1 : ℝ)) =
      ((2 * Real.pi * y j : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

lemma abs_torusFP_le_one (x : UnitAddTorus (Fin 4)) : |torusFP x| ≤ 1 := by
  unfold torusFP
  have h1 : ∀ j : Fin 4, |(fourier (1 : ℤ) (x j) : ℂ).re| ≤ 1 := by
    intro j
    have hn : ‖(fourier (1 : ℤ) (x j) : ℂ)‖ = 1 := Circle.norm_coe _
    calc |(fourier (1 : ℤ) (x j) : ℂ).re| ≤ ‖(fourier (1 : ℤ) (x j) : ℂ)‖ := Complex.abs_re_le_norm _
      _ = 1 := hn
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num : (0 : ℝ) < 4)]
  calc |∑ j : Fin 4, (fourier (1 : ℤ) (x j) : ℂ).re|
      ≤ ∑ j : Fin 4, |(fourier (1 : ℤ) (x j) : ℂ).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun j _ => h1 j
    _ = 4 := by norm_num

lemma cos_torusOmega (x : UnitAddTorus (Fin 4)) : Real.cos (torusOmega x) = torusFP x := by
  unfold torusOmega
  have h := abs_le.1 (abs_torusFP_le_one x)
  exact Real.cos_arccos h.1 h.2

lemma torusOmega_mem_Icc (x : UnitAddTorus (Fin 4)) :
    torusOmega x ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

lemma continuous_torusOmega : Continuous torusOmega :=
  Real.continuous_arccos.comp continuous_torusFP

lemma torusFP_hasDerivAt (j : Fin 4) (y : Fin 4 → ℝ) :
    HasDerivAt (fun s : ℝ => torusFP (fun i => (Function.update y j s i : UnitAddCircle)))
      (-Real.pi / 2 * (fourier (1 : ℤ) ((y j : UnitAddCircle)) : ℂ).im) (y j) := by
  have hfun : (fun s : ℝ => torusFP (fun i => (Function.update y j s i : UnitAddCircle))) =
      fun s : ℝ => ((fourier (1 : ℤ) (s : UnitAddCircle) : ℂ).re +
        ∑ i ∈ Finset.univ.erase j, (fourier (1 : ℤ) ((y i : UnitAddCircle)) : ℂ).re) / 4 := by
    ext s
    unfold torusFP
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    dsimp only
    rw [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hfun]
  have hf := (hasDerivAt_fourier (1 : ℝ) (1 : ℤ) (y j))
  have hre : HasDerivAt (fun s : ℝ => (fourier (1 : ℤ) (s : UnitAddCircle) : ℂ).re)
      ((2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) / ↑(1 : ℝ) *
        (fourier (1 : ℤ) (y j : UnitAddCircle) : ℂ)).re) (y j) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (y j) hf
  have hre_val : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) / ↑(1 : ℝ) *
      (fourier (1 : ℤ) (y j : UnitAddCircle) : ℂ)).re =
      -(2 * Real.pi) * (fourier (1 : ℤ) (y j : UnitAddCircle) : ℂ).im := by
    have hcoeff : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) / ↑(1 : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcoeff]
    simp [Complex.mul_re]
  rw [hre_val] at hre
  have hsum := (hre.add_const (∑ i ∈ Finset.univ.erase j, (fourier (1 : ℤ) ((y i : UnitAddCircle)) : ℂ).re)).div_const 4
  convert hsum using 1
  ring

lemma torusOmega_hasDerivAt (j : Fin 4) (y : Fin 4 → ℝ)
    (hFP : |torusFP (fun i => (y i : UnitAddCircle))| < 1) :
    HasDerivAt (fun s : ℝ => torusOmega (fun i => (Function.update y j s i : UnitAddCircle)))
      (2 * Real.pi * torusVg j (fun i => (y i : UnitAddCircle))) (y j) := by
  have hlt := abs_lt.1 hFP
  have hne1 : torusFP (fun i => (y i : UnitAddCircle)) ≠ -1 := by linarith
  have hne2 : torusFP (fun i => (y i : UnitAddCircle)) ≠ 1 := by linarith
  have harc := Real.hasDerivAt_arccos hne1 hne2
  have hy_eq : (fun i => (Function.update y j (y j) i : UnitAddCircle)) =
      fun i => (y i : UnitAddCircle) := by simp
  have harc' : HasDerivAt Real.arccos
      (-(1 / Real.sqrt (1 - torusFP (fun i => (Function.update y j (y j) i : UnitAddCircle)) ^ 2)))
      (torusFP (fun i => (Function.update y j (y j) i : UnitAddCircle))) := by
    simpa [hy_eq] using harc
  have hcomp := harc'.comp (y j) (torusFP_hasDerivAt j y)
  have hsin_pos : 0 < Real.sin (torusOmega (fun i => (y i : UnitAddCircle))) := by
    have hmem := torusOmega_mem_Icc (fun i => (y i : UnitAddCircle))
    apply Real.sin_pos_of_pos_of_lt_pi
    · by_contra hle
      have h0 : torusOmega (fun i => (y i : UnitAddCircle)) = 0 := le_antisymm (not_lt.mp hle) hmem.1
      have hc := cos_torusOmega (fun i => (y i : UnitAddCircle))
      rw [h0, Real.cos_zero] at hc
      exact hne2 hc.symm
    · by_contra hge
      have hπ : torusOmega (fun i => (y i : UnitAddCircle)) = Real.pi := le_antisymm hmem.2 (not_lt.mp hge)
      have hc := cos_torusOmega (fun i => (y i : UnitAddCircle))
      rw [hπ, Real.cos_pi] at hc
      exact hne1 hc.symm
  have hsqrt : Real.sqrt (1 - torusFP (fun i => (y i : UnitAddCircle)) ^ 2) =
      Real.sin (torusOmega (fun i => (y i : UnitAddCircle))) := by
    rw [← cos_torusOmega]
    have hs : 1 - Real.cos (torusOmega (fun i => (y i : UnitAddCircle))) ^ 2 =
        Real.sin (torusOmega (fun i => (y i : UnitAddCircle))) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (torusOmega (fun i => (y i : UnitAddCircle)))]
    rw [hs, Real.sqrt_sq hsin_pos.le]
  convert hcomp using 1
  · rfl
  · unfold torusVg
    rw [hy_eq, hsqrt]
    field_simp
    ring

theorem torusPacket_re_obeys_rule (c : UnitAddTorus (Fin 4) → ℂ) (hc : Continuous c) :
    Rule (fun t v => (torusPacket c (t : ℝ) v).re) := by
  have hint : ∀ (t : ℝ) (v : Fin 4 → ℤ) (g : UnitAddTorus (Fin 4) → ℂ), Continuous g →
      Integrable (fun x : UnitAddTorus (Fin 4) =>
        UnitAddTorus.mFourier v x * g x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * (t : ℂ))) := by
    intro t v g hg
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((UnitAddTorus.mFourier v).continuous.mul hg).mul
        ((Complex.continuous_ofReal.comp continuous_torusOmega).const_mul (-Complex.I) |>.mul_const (t : ℂ) |>.cexp)
    · exact HasCompactSupport.of_compactSpace _
  have hC : ∀ (t : ℤ) (v : Fin 4 → ℤ),
      torusPacket c ((t + 1 : ℤ) : ℝ) v + torusPacket c ((t - 1 : ℤ) : ℝ) v =
      (1 / 4 : ℂ) * ∑ j : Fin 4,
        (torusPacket c (t : ℝ) (v + e j) + torusPacket c (t : ℝ) (v - e j)) := by
    intro t v
    unfold torusPacket UnitAddTorus.mFourierCoeff
    simp only [neg_neg, smul_eq_mul]
    have hL : (∫ x, UnitAddTorus.mFourier v x *
          (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * (((t + 1 : ℤ) : ℝ) : ℂ)))) +
        (∫ x, UnitAddTorus.mFourier v x *
          (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * (((t - 1 : ℤ) : ℝ) : ℂ)))) =
        ∫ x, (2 * (torusFP x : ℂ)) *
          (UnitAddTorus.mFourier v x * c x *
            Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ))) := by
      have hi1 : Integrable (fun x => UnitAddTorus.mFourier v x *
          (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * (((t + 1 : ℤ) : ℝ) : ℂ)))) := by
        simpa [mul_assoc] using hint ((t + 1 : ℤ) : ℝ) v c hc
      have hi2 : Integrable (fun x => UnitAddTorus.mFourier v x *
          (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * (((t - 1 : ℤ) : ℝ) : ℂ)))) := by
        simpa [mul_assoc] using hint ((t - 1 : ℤ) : ℝ) v c hc
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have e1 : -Complex.I * (torusOmega x : ℂ) * (((t + 1 : ℤ) : ℝ) : ℂ) =
          (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ)) + (-((torusOmega x : ℂ) * Complex.I)) := by
        push_cast; ring
      have e2 : -Complex.I * (torusOmega x : ℂ) * (((t - 1 : ℤ) : ℝ) : ℂ) =
          (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ)) + ((torusOmega x : ℂ) * Complex.I) := by
        push_cast; ring
      rw [e1, e2, Complex.exp_add, Complex.exp_add]
      have hsum : Complex.exp (-((torusOmega x : ℂ) * Complex.I)) +
          Complex.exp ((torusOmega x : ℂ) * Complex.I) = 2 * (torusFP x : ℂ) := by
        rw [show -((torusOmega x : ℂ) * Complex.I) = ((-torusOmega x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        rw [cos_torusOmega]
        push_cast; ring
      linear_combination (UnitAddTorus.mFourier v x * c x *
        Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ))) * hsum
    have hR : (1 / 4 : ℂ) * ∑ j : Fin 4,
        ((∫ x, UnitAddTorus.mFourier (v + e j) x *
            (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ)))) +
         (∫ x, UnitAddTorus.mFourier (v - e j) x *
            (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ))))) =
        ∫ x, (2 * (torusFP x : ℂ)) *
          (UnitAddTorus.mFourier v x * c x *
            Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ))) := by
      have hij : ∀ j : Fin 4,
          (∫ x, UnitAddTorus.mFourier (v + e j) x *
              (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ)))) +
          (∫ x, UnitAddTorus.mFourier (v - e j) x *
              (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ)))) =
          ∫ x, (2 * ((fourier (1 : ℤ) (x j) : ℂ).re : ℂ)) *
            (UnitAddTorus.mFourier v x * c x *
              Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ))) := by
        intro j
        have hi1 : Integrable (fun x => UnitAddTorus.mFourier (v + e j) x *
            (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ)))) := by
          apply Continuous.integrable_of_hasCompactSupport
          · exact ((UnitAddTorus.mFourier (v + e j)).continuous.mul
              (hc.mul ((Complex.continuous_ofReal.comp continuous_torusOmega).const_mul (-Complex.I) |>.mul_const (t : ℂ) |>.cexp)))
          · exact HasCompactSupport.of_compactSpace _
        have hi2 : Integrable (fun x => UnitAddTorus.mFourier (v - e j) x *
            (c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ)))) := by
          apply Continuous.integrable_of_hasCompactSupport
          · exact ((UnitAddTorus.mFourier (v - e j)).continuous.mul
              (hc.mul ((Complex.continuous_ofReal.comp continuous_torusOmega).const_mul (-Complex.I) |>.mul_const (t : ℂ) |>.cexp)))
          · exact HasCompactSupport.of_compactSpace _
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        have hadd : UnitAddTorus.mFourier (v + e j) x =
            (fourier (1 : ℤ) (x j) : ℂ) * UnitAddTorus.mFourier v x := by
          rw [UnitAddTorus.mFourier_add, mul_comm]
          congr 1
          exact UnitAddTorus.mFourier_single (d := Fin 4) x j
        have hsub : UnitAddTorus.mFourier (v - e j) x =
            starRingEnd ℂ (fourier (1 : ℤ) (x j) : ℂ) * UnitAddTorus.mFourier v x := by
          rw [sub_eq_add_neg, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg, mul_comm]
          congr 1
          exact congrArg (starRingEnd ℂ) (UnitAddTorus.mFourier_single (d := Fin 4) x j)
        rw [hadd, hsub]
        have hre : (fourier (1 : ℤ) (x j) : ℂ) + starRingEnd ℂ (fourier (1 : ℤ) (x j) : ℂ) =
            2 * ((fourier (1 : ℤ) (x j) : ℂ).re : ℂ) := by
          rw [Complex.add_conj]
          push_cast; ring
        linear_combination (UnitAddTorus.mFourier v x * c x *
          Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ))) * hre
      simp_rw [hij]
      have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
          Integrable (fun x : UnitAddTorus (Fin 4) =>
            (2 * ((fourier (1 : ℤ) (x j) : ℂ).re : ℂ)) *
            (UnitAddTorus.mFourier v x * c x *
              Complex.exp (-Complex.I * (torusOmega x : ℂ) * ((t : ℝ) : ℂ)))) := by
        intro j _
        apply Continuous.integrable_of_hasCompactSupport
        · exact ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp
              (continuous_torusFourierApply j))).const_mul 2).mul
            (((UnitAddTorus.mFourier v).continuous.mul hc).mul
              ((Complex.continuous_ofReal.comp continuous_torusOmega).const_mul (-Complex.I) |>.mul_const (t : ℂ) |>.cexp))
        · exact HasCompactSupport.of_compactSpace _
      rw [← integral_finsetSum _ hint_j, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      unfold torusFP
      push_cast
      ring
    rw [hL, hR]
  intro t v
  have h := congrArg Complex.re (hC t v)
  simp only [Complex.add_re] at h
  have hR : ((1 / 4 : ℂ) * ∑ j : Fin 4,
      (torusPacket c (t : ℝ) (v + e j) + torusPacket c (t : ℝ) (v - e j))).re =
      2 * nbMean (fun u => (torusPacket c (t : ℝ) u).re) v := by
    have h14 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h14, Complex.re_ofReal_mul, Complex.re_sum]
    unfold nbMean
    have hsum : ∑ j : Fin 4, (torusPacket c (t : ℝ) (v + e j) + torusPacket c (t : ℝ) (v - e j)).re =
        ∑ j : Fin 4, ((torusPacket c (t : ℝ) (v + e j)).re + (torusPacket c (t : ℝ) (v - e j)).re) :=
      Finset.sum_congr rfl fun j _ => Complex.add_re _ _
    rw [hsum]
    ring
  rw [h, hR]

theorem torusPacket_parseval (c : UnitAddTorus (Fin 4) → ℂ) (hc : Continuous c) (t : ℝ) :
    HasSum (fun v : Fin 4 → ℤ => ‖torusPacket c t v‖ ^ 2)
      (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2) := by
  let fC : C(UnitAddTorus (Fin 4), ℂ) :=
    ⟨fun x => c x * Complex.exp (-Complex.I * (torusOmega x : ℂ) * (t : ℂ)),
     hc.mul ((Complex.continuous_ofReal.comp continuous_torusOmega).const_mul (-Complex.I) |>.mul_const (t : ℂ) |>.cexp)⟩
  have hL2 := UnitAddTorus.hasSum_sq_mFourierCoeff (fC.toLp 2 volume ℂ)
  have hcoeff : ∀ n : Fin 4 → ℤ,
      ‖UnitAddTorus.mFourierCoeff (fC.toLp 2 volume ℂ) n‖ ^ 2 = ‖UnitAddTorus.mFourierCoeff fC n‖ ^ 2 := by
    intro n; rw [UnitAddTorus.mFourierCoeff_toLp]
  simp_rw [hcoeff] at hL2
  have hreidx : HasSum (fun v : Fin 4 → ℤ => ‖UnitAddTorus.mFourierCoeff fC (-v)‖ ^ 2)
      (∫ x : UnitAddTorus (Fin 4), ‖(fC.toLp 2 volume ℂ) x‖ ^ 2) :=
    (Equiv.neg (Fin 4 → ℤ)).hasSum_iff.mpr hL2
  have hint : ∫ x : UnitAddTorus (Fin 4), ‖(fC.toLp 2 volume ℂ) x‖ ^ 2 =
      ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 := by
    have hcoe : (fC.toLp 2 volume ℂ : UnitAddTorus (Fin 4) → ℂ) =ᵐ[volume] fC :=
      ContinuousMap.coeFn_toLp volume fC
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [hx]
    dsimp [fC]
    have hnorm : ‖Complex.exp (-Complex.I * (torusOmega x : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show -Complex.I * (torusOmega x : ℂ) * (t : ℂ) =
        ((-(torusOmega x * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hnorm, mul_one]
  rw [hint] at hreidx
  exact hreidx

/-- Integration by parts on `UnitAddTorus (Fin 4)` along coordinate `j`:
`v_j · mFourierCoeff F (-v) = (i / (2π)) · mFourierCoeff (dF j) (-v)`. -/
lemma mFourierCoeff_coord_mul_eq (F dFj : UnitAddTorus (Fin 4) → ℂ)
    (hF : Continuous F) (hd : Continuous dFj) (j : Fin 4)
    (hderiv : ∀ y : Fin 4 → ℝ,
      HasDerivAt (fun s : ℝ => F (fun i => (Function.update y j s i : UnitAddCircle)))
        (dFj (fun i => (y i : UnitAddCircle))) (y j))
    (v : Fin 4 → ℤ) :
    (v j : ℂ) * UnitAddTorus.mFourierCoeff F (-v) =
      (Complex.I / (2 * Real.pi)) * UnitAddTorus.mFourierCoeff dFj (-v) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => UnitAddCircle) j).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => UnitAddCircle) j).symm
  have hint_fn : ∀ (G : UnitAddTorus (Fin 4) → ℂ), Continuous G →
      UnitAddTorus.mFourierCoeff G (-v) =
        ∫ y : Fin 3 → UnitAddCircle,
          (∏ k : Fin 3, (fourier (v (j.succAbove k)) (y k) : ℂ)) *
            fourierCoeff (fun s : UnitAddCircle => G (Fin.insertNth j s y)) (-(v j)) := by
    intro G hG
    unfold UnitAddTorus.mFourierCoeff
    simp only [neg_neg, smul_eq_mul]
    rw [← he.integral_comp']
    have hint_prod : Integrable (fun p : UnitAddCircle × (Fin 3 → UnitAddCircle) =>
        UnitAddTorus.mFourier v (e p) * G (e p)) := by
      apply Continuous.integrable_of_hasCompactSupport
      · have hcont_e : Continuous (fun p : UnitAddCircle × (Fin 3 → UnitAddCircle) => e p) := by
          change Continuous (fun p : UnitAddCircle × (Fin 3 → UnitAddCircle) =>
            Fin.insertNth (α := fun _ : Fin 4 => UnitAddCircle) j p.1 p.2)
          exact Continuous.finInsertNth j continuous_fst continuous_snd
        exact ((UnitAddTorus.mFourier v).continuous.mul hG).comp hcont_e
      · exact HasCompactSupport.of_compactSpace _
    rw [integral_prod_symm _ hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hsplit : ∀ s : UnitAddCircle,
        UnitAddTorus.mFourier v (e (s, y)) * G (e (s, y)) =
        (∏ k : Fin 3, (fourier (v (j.succAbove k)) (y k) : ℂ)) *
          ((fourier (v j) s : ℂ) * G (Fin.insertNth j s y)) := by
      intro s
      have he_eq : e (s, y) = Fin.insertNth j s y := rfl
      rw [he_eq]
      unfold UnitAddTorus.mFourier
      simp only [ContinuousMap.coe_mk]
      rw [Fin.prod_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    simp_rw [hsplit, integral_const_mul]
    congr 1
    unfold fourierCoeff
    simp only [neg_neg, smul_eq_mul]
    rfl
  rw [hint_fn F hF, hint_fn dFj hd]
  have h1d : ∀ y : Fin 3 → UnitAddCircle,
      (v j : ℂ) * fourierCoeff (fun s : UnitAddCircle => F (Fin.insertNth j s y)) (-(v j)) =
        (Complex.I / (2 * Real.pi)) *
          fourierCoeff (fun s : UnitAddCircle => dFj (Fin.insertNth j s y)) (-(v j)) := by
    intro y
    have hy : ∃ y₀ : Fin 4 → ℝ, ∀ k : Fin 3, (y₀ (j.succAbove k) : UnitAddCircle) = y k := by
      have hsurj : ∀ z : UnitAddCircle, ∃ r : ℝ, (r : UnitAddCircle) = z :=
        fun z => QuotientAddGroup.mk_surjective z
      choose r hr using fun k => hsurj (y k)
      refine ⟨Fin.insertNth j 0 r, fun k => ?_⟩
      simp [hr k]
    obtain ⟨y₀, hy₀⟩ := hy
    have hfg : ∀ (G : UnitAddTorus (Fin 4) → ℂ) (s : ℝ),
        G (Fin.insertNth j (s : UnitAddCircle) y) =
          G (fun i => (Function.update y₀ j s i : UnitAddCircle)) := by
      intro G s
      congr 1
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        simp [Fin.insertNth_apply_succAbove, hy₀ k]
    have hderiv_1d : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ => F (Fin.insertNth j (r : UnitAddCircle) y))
          (dFj (Fin.insertNth j (s : UnitAddCircle) y)) s := by
      intro s
      have hfun : (fun r : ℝ => F (Fin.insertNth j (r : UnitAddCircle) y)) =
          fun r : ℝ => F (fun i => (Function.update (Function.update y₀ j s) j r i : UnitAddCircle)) := by
        ext r
        rw [hfg F r]
        congr 1
        ext i
        rw [Function.update_idem]
      rw [hfun, hfg dFj s]
      have hd_at := hderiv (Function.update y₀ j s)
      rw [Function.update_self] at hd_at
      convert hd_at using 1
    have hc_1d : Continuous (fun s : ℝ => dFj (Fin.insertNth j (s : UnitAddCircle) y)) :=
      hd.comp (Continuous.finInsertNth j (AddCircle.continuous_mk' 1) continuous_const)
    have hper : F (Fin.insertNth j ((1 : ℝ) : UnitAddCircle) y) =
        F (Fin.insertNth j ((0 : ℝ) : UnitAddCircle) y) := by
      have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_add_period 1 0, zero_add]
      rw [h10]
    by_cases hvj : v j = 0
    · simp only [hvj, Int.cast_zero, zero_mul, neg_zero]
      have hfc0 : fourierCoeff (fun s : UnitAddCircle => dFj (Fin.insertNth j (s : UnitAddCircle) y)) 0 =
          ∫ s in (0 : ℝ)..1, dFj (Fin.insertNth j (s : UnitAddCircle) y) := by
        rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add]
        simp [one_smul]
      rw [hfc0, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv_1d s)
        (hc_1d.intervalIntegrable 0 1), hper, sub_self, mul_zero]
    · have hfc_F : fourierCoeff (fun s : UnitAddCircle => F (Fin.insertNth j (s : UnitAddCircle) y)) (-(v j)) =
          fourierCoeffOn (zero_lt_one) (fun s : ℝ => F (Fin.insertNth j (s : UnitAddCircle) y)) (-(v j)) := by
        rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
        simp [one_smul]
      have hfc_dF : fourierCoeff (fun s : UnitAddCircle => dFj (Fin.insertNth j (s : UnitAddCircle) y)) (-(v j)) =
          fourierCoeffOn (zero_lt_one) (fun s : ℝ => dFj (Fin.insertNth j (s : UnitAddCircle) y)) (-(v j)) := by
        rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
        simp [one_smul]
      rw [hfc_F, hfc_dF]
      have hibp := fourierCoeffOn_of_hasDerivAt (zero_lt_one) (n := -(v j))
        (neg_ne_zero.mpr hvj) (fun s _ => hderiv_1d s) (hc_1d.intervalIntegrable 0 1)
      rw [hibp, hper, sub_self, mul_zero, zero_sub]
      have hvjC : (v j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hvj
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hvjC, hpiC, Complex.I_ne_zero]
      linear_combination -fourierCoeffOn zero_lt_one (fun s => dFj (Fin.insertNth j (↑s) y)) (-v j) * Complex.I_sq
  simp_rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hm := h1d y
  linear_combination (∏ k : Fin 3, (fourier (v (j.succAbove k)) (y k) : ℂ)) * hm

theorem torusPacket_first_moment_hasSum
    (c : UnitAddTorus (Fin 4) → ℂ) (dc : Fin 4 → UnitAddTorus (Fin 4) → ℂ)
    (hc : Continuous c) (hdc : ∀ j, Continuous (dc j))
    (hcderiv : ∀ j (y : Fin 4 → ℝ),
      HasDerivAt (fun s : ℝ => c (fun i => (Function.update y j s i : UnitAddCircle)))
        (dc j (fun i => (y i : UnitAddCircle))) (y j))
    (hsupport : ∀ x ∈ tsupport c, |torusFP x| < 1)
    (t : ℝ) (j : Fin 4) :
    HasSum (fun v : Fin 4 → ℤ => (v j : ℝ) * ‖torusPacket c t v‖ ^ 2)
      (torusInitMoment c dc j + t * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusVg j x) := by
  let phase : UnitAddTorus (Fin 4) → ℂ :=
    fun x => Complex.exp (-Complex.I * (torusOmega x : ℂ) * (t : ℂ))
  have hphase_cont : Continuous phase :=
    ((Complex.continuous_ofReal.comp continuous_torusOmega).const_mul (-Complex.I) |>.mul_const (t : ℂ)).cexp
  let F : UnitAddTorus (Fin 4) → ℂ := fun x => c x * phase x
  let dFj : UnitAddTorus (Fin 4) → ℂ := fun x =>
    (dc j x - Complex.I * ((2 * Real.pi * torusVg j x : ℝ) : ℂ) * (t : ℂ) * c x) * phase x
  have hF_cont : Continuous F := hc.mul hphase_cont
  -- Continuity of dFj via open cover `(tsupport c)ᶜ ∪ {x | |torusFP x| < 1}`
  have hd_on_U : ∀ x ∈ (tsupport c)ᶜ, c x = 0 ∧ dc j x = 0 := by
    intro x hx
    have hc0 : ∀ z ∈ (tsupport c)ᶜ, c z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport hz
    refine ⟨hc0 x hx, ?_⟩
    have hsurj : ∃ y : Fin 4 → ℝ, (fun i => (y i : UnitAddCircle)) = x := by
      have hs : ∀ i : Fin 4, ∃ r : ℝ, (r : UnitAddCircle) = x i :=
        fun i => QuotientAddGroup.mk_surjective (x i)
      choose y hy using hs
      exact ⟨y, funext hy⟩
    obtain ⟨y, hy⟩ := hsurj
    have hopen : IsOpen ((tsupport c)ᶜ) := (isClosed_tsupport c).isOpen_compl
    have hcont_line : Continuous (fun s : ℝ => (fun i => (Function.update y j s i : UnitAddCircle))) :=
      continuous_pi fun i => by
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]; exact AddCircle.continuous_mk' 1
        · simp only [Function.update_of_ne hi]; exact continuous_const
    have hpre_open : IsOpen ((fun s : ℝ => (fun i => (Function.update y j s i : UnitAddCircle))) ⁻¹' (tsupport c)ᶜ) :=
      hopen.preimage hcont_line
    have hy_in : y j ∈ (fun s : ℝ => (fun i => (Function.update y j s i : UnitAddCircle))) ⁻¹' (tsupport c)ᶜ := by
      simpa [hy] using hx
    have hzero_nhds : (fun s : ℝ => c (fun i => (Function.update y j s i : UnitAddCircle))) =ᶠ[nhds (y j)] 0 := by
      filter_upwards [hpre_open.mem_nhds hy_in] with s hs
      exact hc0 _ hs
    have hd0 := (hasDerivAt_const (y j) (0 : ℂ)).congr_of_eventuallyEq hzero_nhds
    have hdc := hcderiv j y
    rw [hy] at hdc
    exact hdc.unique hd0
  have hdFj_cont : Continuous dFj := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport c
    · have hlt := hsupport x hx
      have hopen : IsOpen {z : UnitAddTorus (Fin 4) | |torusFP z| < 1} :=
        isOpen_lt continuous_torusFP.abs continuous_const
      have hVg_cont : ContinuousOn (torusVg j) {z | |torusFP z| < 1} := by
        unfold torusVg
        apply ContinuousOn.div
        · exact (Complex.continuous_im.comp (continuous_torusFourierApply j)).continuousOn
        · exact (Real.continuous_sin.comp continuous_torusOmega).continuousOn.const_mul 4
        · intro z hz
          change |torusFP z| < 1 at hz
          have hltz := abs_lt.1 hz
          have hmem := torusOmega_mem_Icc z
          have hsin_pos : 0 < Real.sin (torusOmega z) := by
            apply Real.sin_pos_of_pos_of_lt_pi
            · by_contra hle
              have h0 : torusOmega z = 0 := le_antisymm (not_lt.mp hle) hmem.1
              have hcz := cos_torusOmega z; rw [h0, Real.cos_zero] at hcz; linarith [hltz.2]
            · by_contra hge
              have hπ : torusOmega z = Real.pi := le_antisymm hmem.2 (not_lt.mp hge)
              have hcz := cos_torusOmega z; rw [hπ, Real.cos_pi] at hcz; linarith [hltz.1]
          exact (mul_pos (by norm_num) hsin_pos).ne'
      have hVg_at : ContinuousAt (torusVg j) x := (hVg_cont x hlt).continuousAt (hopen.mem_nhds hlt)
      have hvg_c : ContinuousAt (fun z : UnitAddTorus (Fin 4) => ((2 * Real.pi * torusVg j z : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hVg_at)
      dsimp [dFj]
      exact ((hdc j).continuousAt.sub
        (((hvg_c.const_mul Complex.I).mul_const (t : ℂ)).mul hc.continuousAt)).mul hphase_cont.continuousAt
    · have hopen : IsOpen ((tsupport c)ᶜ) := (isClosed_tsupport c).isOpen_compl
      have hev : dFj =ᶠ[nhds x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with z hz
        obtain ⟨hc0, hdc0⟩ := hd_on_U z hz
        simp [dFj, hc0, hdc0]
      exact (continuousAt_const : ContinuousAt (fun _ => (0 : ℂ)) x).congr hev.symm
  -- Differentiability of F along every coordinate j everywhere on ℝ⁴
  have hF_deriv : ∀ y : Fin 4 → ℝ,
      HasDerivAt (fun s : ℝ => F (fun i => (Function.update y j s i : UnitAddCircle)))
        (dFj (fun i => (y i : UnitAddCircle))) (y j) := by
    intro y
    set x : UnitAddTorus (Fin 4) := fun i => (y i : UnitAddCircle)
    by_cases hx : x ∈ tsupport c
    · have hlt := hsupport x hx
      have hω := torusOmega_hasDerivAt j y hlt
      have hphase_d : HasDerivAt (fun s : ℝ => phase (fun i => (Function.update y j s i : UnitAddCircle)))
          ((-Complex.I * ((2 * Real.pi * torusVg j x : ℝ) : ℂ) * (t : ℂ)) * phase x) (y j) := by
        have h1 : HasDerivAt (fun s : ℝ => -Complex.I *
            ((torusOmega (fun i => (Function.update y j s i : UnitAddCircle)) : ℝ) : ℂ) * (t : ℂ))
            (-Complex.I * ((2 * Real.pi * torusVg j x : ℝ) : ℂ) * (t : ℂ)) (y j) := by
          exact ((hω.ofReal_comp).const_mul (-Complex.I)).mul_const (t : ℂ)
        convert h1.cexp using 1
        dsimp [phase, x]; simp only [Function.update_eq_self]; ring
      have hc_d := hcderiv j y
      convert hc_d.mul hphase_d using 1
      dsimp [dFj, x]
      simp only [Function.update_eq_self]
      ring
    · have hopen : IsOpen ((tsupport c)ᶜ) := (isClosed_tsupport c).isOpen_compl
      have hcont_line : Continuous (fun s : ℝ => (fun i => (Function.update y j s i : UnitAddCircle))) :=
        continuous_pi fun i => by
          by_cases hi : i = j
          · subst hi; simp only [Function.update_self]; exact AddCircle.continuous_mk' 1
          · simp only [Function.update_of_ne hi]; exact continuous_const
      have hpre_open : IsOpen ((fun s : ℝ => (fun i => (Function.update y j s i : UnitAddCircle))) ⁻¹' (tsupport c)ᶜ) :=
        hopen.preimage hcont_line
      have hy_in : y j ∈ (fun s : ℝ => (fun i => (Function.update y j s i : UnitAddCircle))) ⁻¹' (tsupport c)ᶜ := by
        simpa [x] using hx
      have hev : (fun s : ℝ => F (fun i => (Function.update y j s i : UnitAddCircle))) =ᶠ[nhds (y j)] 0 := by
        filter_upwards [hpre_open.mem_nhds hy_in] with s hs
        obtain ⟨hc0, _⟩ := hd_on_U _ hs
        simp [F, hc0]
      obtain ⟨hc0, hdc0⟩ := hd_on_U x hx
      have hd0 : dFj x = 0 := by simp [dFj, hc0, hdc0]
      rw [hd0]
      exact (hasDerivAt_const (y j) (0 : ℂ)).congr_of_eventuallyEq hev
  -- Apply Parseval to F and (I / (2π)) * dFj
  let FC : C(UnitAddTorus (Fin 4), ℂ) := ⟨F, hF_cont⟩
  let GC : C(UnitAddTorus (Fin 4), ℂ) :=
    ⟨fun x => (Complex.I / (2 * Real.pi)) * dFj x, hdFj_cont.const_mul _⟩
  have hP := UnitAddTorus.hasSum_prod_mFourierCoeff (FC.toLp 2 volume ℂ) (GC.toLp 2 volume ℂ)
  have hP_reidx : HasSum (fun v : Fin 4 → ℤ =>
      starRingEnd ℂ (UnitAddTorus.mFourierCoeff F (-v)) *
        UnitAddTorus.mFourierCoeff (fun x => (Complex.I / (2 * Real.pi)) * dFj x) (-v))
      (∫ x : UnitAddTorus (Fin 4),
        starRingEnd ℂ (F x) * ((Complex.I / (2 * Real.pi)) * dFj x)) := by
    have hcoeff : ∀ n : Fin 4 → ℤ,
        starRingEnd ℂ (UnitAddTorus.mFourierCoeff (FC.toLp 2 volume ℂ) n) *
          UnitAddTorus.mFourierCoeff (GC.toLp 2 volume ℂ) n =
        starRingEnd ℂ (UnitAddTorus.mFourierCoeff F n) *
          UnitAddTorus.mFourierCoeff (fun x => (Complex.I / (2 * Real.pi)) * dFj x) n := by
      intro n
      rw [UnitAddTorus.mFourierCoeff_toLp, UnitAddTorus.mFourierCoeff_toLp]
      rfl
    simp_rw [hcoeff] at hP
    have hint : ∫ x : UnitAddTorus (Fin 4),
        starRingEnd ℂ ((FC.toLp 2 volume ℂ) x) * (GC.toLp 2 volume ℂ) x =
        ∫ x : UnitAddTorus (Fin 4),
          starRingEnd ℂ (F x) * ((Complex.I / (2 * Real.pi)) * dFj x) := by
      have hcoe1 : (FC.toLp 2 volume ℂ : UnitAddTorus (Fin 4) → ℂ) =ᵐ[volume] FC :=
        ContinuousMap.coeFn_toLp volume FC
      have hcoe2 : (GC.toLp 2 volume ℂ : UnitAddTorus (Fin 4) → ℂ) =ᵐ[volume] GC :=
        ContinuousMap.coeFn_toLp volume GC
      refine integral_congr_ae ?_
      filter_upwards [hcoe1, hcoe2] with x hx1 hx2
      rw [hx1, hx2]
      rfl
    rw [hint] at hP
    exact (Equiv.neg (Fin 4 → ℤ)).hasSum_iff.mpr hP
  have hG_eq : ∀ v : Fin 4 → ℤ,
      UnitAddTorus.mFourierCoeff (fun x => (Complex.I / (2 * Real.pi)) * dFj x) (-v) =
        (v j : ℂ) * UnitAddTorus.mFourierCoeff F (-v) := by
    intro v
    have hcm : UnitAddTorus.mFourierCoeff (fun x => (Complex.I / (2 * Real.pi)) * dFj x) (-v) =
        (Complex.I / (2 * Real.pi)) * UnitAddTorus.mFourierCoeff dFj (-v) := by
      unfold UnitAddTorus.mFourierCoeff
      simp only [smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    rw [hcm, mFourierCoeff_coord_mul_eq F dFj hF_cont hdFj_cont j hF_deriv v]
  have hLHS : ∀ v : Fin 4 → ℤ,
      (starRingEnd ℂ (UnitAddTorus.mFourierCoeff F (-v)) *
        UnitAddTorus.mFourierCoeff (fun x => (Complex.I / (2 * Real.pi)) * dFj x) (-v)).re =
      (v j : ℝ) * ‖torusPacket c t v‖ ^ 2 := by
    intro v
    rw [hG_eq v]
    have htp : UnitAddTorus.mFourierCoeff F (-v) = torusPacket c t v := rfl
    rw [htp]
    have hconj : starRingEnd ℂ (torusPacket c t v) * ((v j : ℂ) * torusPacket c t v) =
        (((v j : ℝ) * ‖torusPacket c t v‖ ^ 2 : ℝ) : ℂ) := by
      have hns : starRingEnd ℂ (torusPacket c t v) * torusPacket c t v =
          ((‖torusPacket c t v‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ _) (v j : ℂ), mul_assoc, hns]
      push_cast; ring
    rw [hconj, Complex.ofReal_re]
  have hRHS : (∫ x : UnitAddTorus (Fin 4),
      starRingEnd ℂ (F x) * ((Complex.I / (2 * Real.pi)) * dFj x)).re =
      torusInitMoment c dc j + t * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusVg j x := by
    have hsplit : ∀ x : UnitAddTorus (Fin 4),
        starRingEnd ℂ (F x) * ((Complex.I / (2 * Real.pi)) * dFj x) =
          (Complex.I / (2 * Real.pi)) * starRingEnd ℂ (c x) * dc j x +
            ((t * (‖c x‖ ^ 2 * torusVg j x) : ℝ) : ℂ) := by
      intro x
      dsimp [F, dFj]
      rw [map_mul]
      have hconj_ph : starRingEnd ℂ (phase x) = Complex.exp (Complex.I * (torusOmega x : ℂ) * (t : ℂ)) := by
        dsimp [phase]
        rw [← Complex.exp_conj]
        congr 1
        simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hph1 : phase x * starRingEnd ℂ (phase x) = 1 := by
        rw [hconj_ph, ← Complex.exp_add]
        have : -Complex.I * (torusOmega x : ℂ) * (t : ℂ) +
            Complex.I * (torusOmega x : ℂ) * (t : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      have hns : starRingEnd ℂ (c x) * c x = ((‖c x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [show starRingEnd ℂ (c x) * starRingEnd ℂ (phase x) *
            (Complex.I / (2 * ↑Real.pi) *
              ((dc j x - Complex.I * ↑(2 * Real.pi * torusVg j x) * ↑t * c x) * phase x)) =
          (Complex.I / (2 * ↑Real.pi) * starRingEnd ℂ (c x) *
            (dc j x - Complex.I * ↑(2 * Real.pi * torusVg j x) * ↑t * c x)) *
            (phase x * starRingEnd ℂ (phase x)) by ring, hph1, mul_one]
      have hmid : Complex.I / (2 * ↑Real.pi) * starRingEnd ℂ (c x) *
            (dc j x - Complex.I * ↑(2 * Real.pi * torusVg j x) * ↑t * c x) =
          Complex.I / (2 * ↑Real.pi) * starRingEnd ℂ (c x) * dc j x +
            ((-(Complex.I ^ 2) * (t : ℂ) * (torusVg j x : ℂ)) * (starRingEnd ℂ (c x) * c x)) := by
        push_cast; field_simp [hpi]; ring
      rw [hmid, hns, Complex.I_sq]
      push_cast; ring
    simp_rw [hsplit]
    have hint1 : Integrable (fun x : UnitAddTorus (Fin 4) =>
        (Complex.I / (2 * Real.pi)) * starRingEnd ℂ (c x) * dc j x) := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact (((Complex.continuous_conj.comp hc).const_mul _).mul (hdc j))
      · exact HasCompactSupport.of_compactSpace _
    have hint2 : Integrable (fun x : UnitAddTorus (Fin 4) =>
        ((t * (‖c x‖ ^ 2 * torusVg j x) : ℝ) : ℂ)) := by
      apply Continuous.integrable_of_hasCompactSupport
      · have hcont_vg : Continuous (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * torusVg j x) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ tsupport c
          · have hlt := hsupport x hx
            have hopen : IsOpen {z : UnitAddTorus (Fin 4) | |torusFP z| < 1} :=
              isOpen_lt continuous_torusFP.abs continuous_const
            have hVg_cont : ContinuousOn (torusVg j) {z | |torusFP z| < 1} := by
              unfold torusVg
              apply ContinuousOn.div
              · exact (Complex.continuous_im.comp (continuous_torusFourierApply j)).continuousOn
              · exact (Real.continuous_sin.comp continuous_torusOmega).continuousOn.const_mul 4
              · intro z hz
                change |torusFP z| < 1 at hz
                have hltz := abs_lt.1 hz
                have hmem := torusOmega_mem_Icc z
                have hsin_pos : 0 < Real.sin (torusOmega z) := by
                  apply Real.sin_pos_of_pos_of_lt_pi
                  · by_contra hle
                    have h0 : torusOmega z = 0 := le_antisymm (not_lt.mp hle) hmem.1
                    have hcz := cos_torusOmega z; rw [h0, Real.cos_zero] at hcz; linarith [hltz.2]
                  · by_contra hge
                    have hπ : torusOmega z = Real.pi := le_antisymm hmem.2 (not_lt.mp hge)
                    have hcz := cos_torusOmega z; rw [hπ, Real.cos_pi] at hcz; linarith [hltz.1]
                exact (mul_pos (by norm_num) hsin_pos).ne'
            exact (hc.norm.pow 2).continuousAt.mul ((hVg_cont x hlt).continuousAt (hopen.mem_nhds hlt))
          · have hopen : IsOpen ((tsupport c)ᶜ) := (isClosed_tsupport c).isOpen_compl
            have hev : (fun z => ‖c z‖ ^ 2 * torusVg j z) =ᶠ[nhds x] 0 := by
              filter_upwards [hopen.mem_nhds hx] with z hz
              obtain ⟨hc0, _⟩ := hd_on_U z hz
              simp [hc0]
            exact (continuousAt_const : ContinuousAt (fun _ => (0 : ℝ)) x).congr hev.symm
        exact Complex.continuous_ofReal.comp (hcont_vg.const_mul t)
      · exact HasCompactSupport.of_compactSpace _
    rw [integral_add hint1 hint2, Complex.add_re]
    congr 1
    · change (∫ x : UnitAddTorus (Fin 4), (Complex.I / (2 * Real.pi)) * starRingEnd ℂ (c x) * dc j x).re =
        torusInitMoment c dc j
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint1]
      rfl
    · have hint2R : Integrable (fun x : UnitAddTorus (Fin 4) => t * (‖c x‖ ^ 2 * torusVg j x)) := by
        simpa [← Complex.ofReal_pow, Complex.ofReal_re] using Complex.reCLM.integrable_comp hint2
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint2]
      simp only [Complex.reCLM_apply, Complex.ofReal_re, integral_const_mul]
  have hre := Complex.reCLM.hasSum hP_reidx
  simp only [Complex.reCLM_apply] at hre
  simp_rw [hLHS] at hre
  rw [hRHS] at hre
  exact hre

theorem torusPacket_centroid_deriv
    (c : UnitAddTorus (Fin 4) → ℂ) (dc : Fin 4 → UnitAddTorus (Fin 4) → ℂ)
    (hc : Continuous c) (hdc : ∀ j, Continuous (dc j))
    (hcderiv : ∀ j (y : Fin 4 → ℝ),
      HasDerivAt (fun s : ℝ => c (fun i => (Function.update y j s i : UnitAddCircle)))
        (dc j (fun i => (y i : UnitAddCircle))) (y j))
    (hsupport : ∀ x ∈ tsupport c, |torusFP x| < 1)
    (_hnorm : ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 ≠ 0)
    (j : Fin 4) (t : ℝ) :
    let normSqT := fun s => ∑' v : Fin 4 → ℤ, ‖torusPacket c s v‖ ^ 2
    let centroidJ := fun s => (∑' v : Fin 4 → ℤ, (v j : ℝ) * ‖torusPacket c s v‖ ^ 2) / normSqT s
    let meanVgJ := (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusVg j x) /
      (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)
    normSqT t = ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 ∧
    centroidJ t = centroidJ 0 + t * meanVgJ ∧
    centroidJ (t + 1) - centroidJ t = meanVgJ ∧
    HasDerivAt centroidJ meanVgJ t := by
  intro normSqT centroidJ meanVgJ
  have hnorm_s : ∀ s : ℝ, normSqT s = ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 :=
    fun s => (torusPacket_parseval c hc s).tsum_eq
  have hmom_s : ∀ s : ℝ, ∑' v : Fin 4 → ℤ, (v j : ℝ) * ‖torusPacket c s v‖ ^ 2 =
      torusInitMoment c dc j + s * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusVg j x :=
    fun s => (torusPacket_first_moment_hasSum c dc hc hdc hcderiv hsupport s j).tsum_eq
  have hcent_s : ∀ s : ℝ, centroidJ s =
      torusInitMoment c dc j / (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2) + s * meanVgJ := by
    intro s
    dsimp [centroidJ, meanVgJ]
    rw [hnorm_s s, hmom_s s]
    ring
  refine ⟨hnorm_s t, ?_, ?_, ?_⟩
  · rw [hcent_s t, hcent_s 0]; ring
  · rw [hcent_s (t + 1), hcent_s t]; ring
  · have hfn : centroidJ = fun s =>
        torusInitMoment c dc j / (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2) + s * meanVgJ :=
      funext hcent_s
    rw [hfn]
    convert (hasDerivAt_const t
      (torusInitMoment c dc j / (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2))).add
      ((hasDerivAt_id t).mul_const meanVgJ) using 1
    · funext s; simp
    · ring

theorem torusPacket_space_centroid_deriv
    (c : UnitAddTorus (Fin 4) → ℂ) (dc : Fin 4 → UnitAddTorus (Fin 4) → ℂ)
    (hc : Continuous c) (hdc : ∀ j, Continuous (dc j))
    (hcderiv : ∀ j (y : Fin 4 → ℝ),
      HasDerivAt (fun s : ℝ => c (fun i => (Function.update y j s i : UnitAddCircle)))
        (dc j (fun i => (y i : UnitAddCircle))) (y j))
    (hsupport : ∀ x ∈ tsupport c, |torusFP x| < 1)
    (_hnorm : ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 ≠ 0)
    (k : Fin 3) (t : ℝ) :
    let normSqT := fun s => ∑' v : Fin 4 → ℤ, ‖torusPacket c s v‖ ^ 2
    let spaceCent := fun s => (∑' v : Fin 4 → ℤ, xx v k * ‖torusPacket c s v‖ ^ 2) / normSqT s
    let meanSpaceVg := (∫ x : UnitAddTorus (Fin 4),
        ‖c x‖ ^ 2 * ∑ j : Fin 4, s j k * torusVg j x) /
      (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)
    HasSum (fun v : Fin 4 → ℤ => xx v k * ‖torusPacket c t v‖ ^ 2)
      ((∑ j : Fin 4, s j k * torusInitMoment c dc j) +
        t * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * ∑ j : Fin 4, s j k * torusVg j x) ∧
    spaceCent (t + 1) - spaceCent t = meanSpaceVg ∧
    HasDerivAt spaceCent meanSpaceVg t := by
  intro normSqT spaceCent meanSpaceVg
  have hvg_int : ∀ j : Fin 4,
      Integrable (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * torusVg j x) := by
    intro j
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport c
      · have hlt := hsupport x hx
        have hopen : IsOpen {z : UnitAddTorus (Fin 4) | |torusFP z| < 1} :=
          isOpen_lt continuous_torusFP.abs continuous_const
        have hVg_cont : ContinuousOn (torusVg j) {z | |torusFP z| < 1} := by
          unfold torusVg
          apply ContinuousOn.div
          · exact (Complex.continuous_im.comp (continuous_torusFourierApply j)).continuousOn
          · exact (Real.continuous_sin.comp continuous_torusOmega).continuousOn.const_mul 4
          · intro z hz
            change |torusFP z| < 1 at hz
            have hltz := abs_lt.1 hz
            have hmem := torusOmega_mem_Icc z
            have hsin_pos : 0 < Real.sin (torusOmega z) := by
              apply Real.sin_pos_of_pos_of_lt_pi
              · by_contra hle
                have h0 : torusOmega z = 0 := le_antisymm (not_lt.mp hle) hmem.1
                have hcz := cos_torusOmega z; rw [h0, Real.cos_zero] at hcz; linarith [hltz.2]
              · by_contra hge
                have hπ : torusOmega z = Real.pi := le_antisymm hmem.2 (not_lt.mp hge)
                have hcz := cos_torusOmega z; rw [hπ, Real.cos_pi] at hcz; linarith [hltz.1]
            exact (mul_pos (by norm_num) hsin_pos).ne'
        exact (hc.norm.pow 2).continuousAt.mul ((hVg_cont x hlt).continuousAt (hopen.mem_nhds hlt))
      · have hopen : IsOpen ((tsupport c)ᶜ) := (isClosed_tsupport c).isOpen_compl
        have hev : (fun z => ‖c z‖ ^ 2 * torusVg j z) =ᶠ[nhds x] 0 := by
          filter_upwards [hopen.mem_nhds hx] with z hz
          have hc0 : c z = 0 := image_eq_zero_of_notMem_tsupport hz
          simp [hc0]
        exact (continuousAt_const : ContinuousAt (fun _ => (0 : ℝ)) x).congr hev.symm
    · exact HasCompactSupport.of_compactSpace _
  have hsum_s : ∀ u : ℝ,
      HasSum (fun v : Fin 4 → ℤ => xx v k * ‖torusPacket c u v‖ ^ 2)
        ((∑ j : Fin 4, s j k * torusInitMoment c dc j) +
          u * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * ∑ j : Fin 4, s j k * torusVg j x) := by
    intro u
    have hj : ∀ j : Fin 4,
        HasSum (fun v : Fin 4 → ℤ => s j k * ((v j : ℝ) * ‖torusPacket c u v‖ ^ 2))
          (s j k * (torusInitMoment c dc j + u * ∫ x, ‖c x‖ ^ 2 * torusVg j x)) := fun j =>
      (torusPacket_first_moment_hasSum c dc hc hdc hcderiv hsupport u j).mul_left (s j k)
    have hsum4 := ((hj 0).add (hj 1)).add ((hj 2).add (hj 3))
    have hfun : (fun v : Fin 4 → ℤ =>
        (s 0 k * ((v 0 : ℝ) * ‖torusPacket c u v‖ ^ 2) +
          s 1 k * ((v 1 : ℝ) * ‖torusPacket c u v‖ ^ 2)) +
        (s 2 k * ((v 2 : ℝ) * ‖torusPacket c u v‖ ^ 2) +
          s 3 k * ((v 3 : ℝ) * ‖torusPacket c u v‖ ^ 2))) =
        fun v => xx v k * ‖torusPacket c u v‖ ^ 2 := by
      ext v
      unfold xx
      simp only [Fin.sum_univ_four]
      ring
    rw [hfun] at hsum4
    have hrhs : (s 0 k * (torusInitMoment c dc 0 + u * ∫ x, ‖c x‖ ^ 2 * torusVg 0 x) +
          s 1 k * (torusInitMoment c dc 1 + u * ∫ x, ‖c x‖ ^ 2 * torusVg 1 x)) +
        (s 2 k * (torusInitMoment c dc 2 + u * ∫ x, ‖c x‖ ^ 2 * torusVg 2 x) +
          s 3 k * (torusInitMoment c dc 3 + u * ∫ x, ‖c x‖ ^ 2 * torusVg 3 x)) =
        (∑ j : Fin 4, s j k * torusInitMoment c dc j) +
          u * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * ∑ j : Fin 4, s j k * torusVg j x := by
      have hint_eq : ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * ∑ j : Fin 4, s j k * torusVg j x =
          ∑ j : Fin 4, s j k * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusVg j x := by
        have hfn_eq : (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * ∑ j : Fin 4, s j k * torusVg j x) =
            fun x => ∑ j : Fin 4, s j k * (‖c x‖ ^ 2 * torusVg j x) := by
          ext x
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfn_eq, integral_finsetSum _ fun j _ => (hvg_int j).const_mul (s j k)]
        refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      rw [hint_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      ring
    rw [hrhs] at hsum4
    exact hsum4
  have hnorm_s : ∀ u : ℝ, normSqT u = ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 :=
    fun u => (torusPacket_parseval c hc u).tsum_eq
  have hcent_s : ∀ u : ℝ, spaceCent u =
      (∑ j : Fin 4, s j k * torusInitMoment c dc j) / (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2) +
        u * meanSpaceVg := by
    intro u
    dsimp [spaceCent, meanSpaceVg]
    rw [hnorm_s u, (hsum_s u).tsum_eq]
    ring
  refine ⟨hsum_s t, ?_, ?_⟩
  · rw [hcent_s (t + 1), hcent_s t]; ring
  · have hfn : spaceCent = fun u =>
        (∑ j : Fin 4, s j k * torusInitMoment c dc j) / (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2) +
          u * meanSpaceVg := funext hcent_s
    rw [hfn]
    convert (hasDerivAt_const t
      ((∑ j : Fin 4, s j k * torusInitMoment c dc j) / (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2))).add
      ((hasDerivAt_id t).mul_const meanSpaceVg) using 1
    · funext u; simp
    · ring

/-! ### 4. Small-momentum `|ψ|²` momentum-velocity link (`⟨2 ẋ₀⟩ = ⟨a⟩ / ν₀ + O(ε³ + εδ)`) -/

/-- Representative in `(-π, π]⁴` of `P = 2π x` on `UnitAddTorus (Fin 4)`. -/
noncomputable def torusP (x : UnitAddTorus (Fin 4)) (j : Fin 4) : ℝ :=
  2 * Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x j)).1

/-- Half-angle `a`-momentum extracted from `P = 2π x`: `a(P) = (P₀ + P₁ - P₂ - P₃) / 4`. -/
noncomputable def torusMomA (x : UnitAddTorus (Fin 4)) : ℝ :=
  (torusP x 0 + torusP x 1 - torusP x 2 - torusP x 3) / 4

/-- Half-angle `b`-momentum extracted from `P = 2π x`. -/
noncomputable def torusMomB (x : UnitAddTorus (Fin 4)) : ℝ :=
  (torusP x 0 - torusP x 1 + torusP x 2 - torusP x 3) / 4

/-- Half-angle `d`-momentum extracted from `P = 2π x`. -/
noncomputable def torusMomD (x : UnitAddTorus (Fin 4)) : ℝ :=
  (torusP x 0 - torusP x 1 - torusP x 2 + torusP x 3) / 4

/-- Time-momentum (mass) extracted from `P = 2π x`: `ν(P) = -(P₀ + P₁ + P₂ + P₃) / 4`. -/
noncomputable def torusMassNu (x : UnitAddTorus (Fin 4)) : ℝ :=
  -(torusP x 0 + torusP x 1 + torusP x 2 + torusP x 3) / 4

lemma torusP_eq_Pw (x : UnitAddTorus (Fin 4)) :
    Pw (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) = torusP x := by
  ext j
  unfold Pw torusMomA torusMomB torusMomD torusMassNu p1 p2 p3 p4
  fin_cases j <;> simp <;> ring

lemma torusFP_eq_F (x : UnitAddTorus (Fin 4)) :
    torusFP x = F (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) := by
  have hcoe : (fun i : Fin 4 => ((AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i)).1 : UnitAddCircle)) = x := by
    ext i
    exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2))
  have hfp := torusFP_coe (fun i => (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x i)).1)
  rw [hcoe] at hfp
  change torusFP x = FP (torusP x) at hfp
  rw [hfp, ← FP_Pw, ← torusP_eq_Pw x]

lemma two_space_vg_eq_vgX (x : UnitAddTorus (Fin 4)) :
    2 * ∑ j : Fin 4, s j 0 * torusVg j x =
      vgX (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) (torusOmega x) := by
  have hsin : ∀ j : Fin 4,
      (fourier (1 : ℤ) (x j) : ℂ).im = Real.sin (torusP x j) := by
    intro j
    have hcoe : ((AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x j)).1 : UnitAddCircle) = x j :=
      AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2))
    rw [← hcoe, fourier_coe_apply]
    have heq : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) *
        ↑(AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x j)).1 / ↑(1 : ℝ)) =
        (torusP x j : ℂ) * Complex.I := by
      unfold torusP; push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_im]
  have hp : ∀ j : Fin 4, torusP x j = Pw (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) j :=
    fun j => (congrFun (torusP_eq_Pw x) j).symm
  unfold torusVg vgX s
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hsin, hp]
  unfold Pw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem torusPacket_momentum_velocity_bound
    (c : UnitAddTorus (Fin 4) → ℂ) (hc : Continuous c)
    (ε ν_min ν₀ δ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hν_min : 0 < ν_min) (hν₀ : 0 < ν₀) (hδ : 0 ≤ δ)
    (hsupport_mom : ∀ x, c x ≠ 0 →
      (∀ j : Fin 4, |torusP x j| ≤ ε) ∧
      0 < torusOmega x ∧ torusOmega x ≤ 1 ∧
      ν_min ≤ torusMassNu x ∧ |torusMassNu x - ν₀| ≤ δ)
    (hsupport : ∀ x ∈ tsupport c, |torusFP x| < 1)
    (hnorm : ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 ≠ 0) :
    let meanSpaceVg0 := (∫ x : UnitAddTorus (Fin 4),
        ‖c x‖ ^ 2 * ∑ j : Fin 4, s j 0 * torusVg j x) /
      (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)
    let meanMomA := (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusMomA x) /
      (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)
    |2 * meanSpaceVg0 - meanMomA / ν₀| ≤
      (3 / 5 : ℝ) * ε ^ 3 / ν_min + (3 / 4 : ℝ) * ε ^ 3 / ν_min ^ 3 + ε * δ / (ν_min * ν₀) := by
  intro meanSpaceVg0 meanMomA
  set N := ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2
  have hN_pos : 0 < N := by
    have hnn : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
    exact lt_of_le_of_ne hnn hnorm.symm
  have hvg_int : ∀ j : Fin 4,
      Integrable (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * torusVg j x) := by
    intro j
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport c
      · have hlt := hsupport x hx
        have hopen : IsOpen {z : UnitAddTorus (Fin 4) | |torusFP z| < 1} :=
          isOpen_lt continuous_torusFP.abs continuous_const
        have hVg_cont : ContinuousOn (torusVg j) {z | |torusFP z| < 1} := by
          unfold torusVg
          apply ContinuousOn.div
          · exact (Complex.continuous_im.comp (continuous_torusFourierApply j)).continuousOn
          · exact (Real.continuous_sin.comp continuous_torusOmega).continuousOn.const_mul 4
          · intro z hz
            change |torusFP z| < 1 at hz
            have hltz := abs_lt.1 hz
            have hmem := torusOmega_mem_Icc z
            have hsin_pos : 0 < Real.sin (torusOmega z) := by
              apply Real.sin_pos_of_pos_of_lt_pi
              · by_contra hle
                have h0 : torusOmega z = 0 := le_antisymm (not_lt.mp hle) hmem.1
                have hcz := cos_torusOmega z; rw [h0, Real.cos_zero] at hcz; linarith [hltz.2]
              · by_contra hge
                have hπ : torusOmega z = Real.pi := le_antisymm hmem.2 (not_lt.mp hge)
                have hcz := cos_torusOmega z; rw [hπ, Real.cos_pi] at hcz; linarith [hltz.1]
            exact (mul_pos (by norm_num) hsin_pos).ne'
        exact (hc.norm.pow 2).continuousAt.mul ((hVg_cont x hlt).continuousAt (hopen.mem_nhds hlt))
      · have hopen : IsOpen ((tsupport c)ᶜ) := (isClosed_tsupport c).isOpen_compl
        have hev : (fun z => ‖c z‖ ^ 2 * torusVg j z) =ᶠ[nhds x] 0 := by
          filter_upwards [hopen.mem_nhds hx] with z hz
          have hc0 : c z = 0 := image_eq_zero_of_notMem_tsupport hz
          simp [hc0]
        exact (continuousAt_const : ContinuousAt (fun _ => (0 : ℝ)) x).congr hev.symm
    · exact HasCompactSupport.of_compactSpace _
  have hS_int : Integrable (fun x : UnitAddTorus (Fin 4) =>
      ‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x)) := by
    have hfn : (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x)) =
        fun x => ∑ j : Fin 4, (2 * s j 0) * (‖c x‖ ^ 2 * torusVg j x) := by
      ext x; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfn]
    exact integrable_finsetSum _ fun j _ => (hvg_int j).const_mul _
  have hA_int : Integrable (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * (torusMomA x / ν₀)) := by
    have hA_meas : AEStronglyMeasurable (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * (torusMomA x / ν₀)) volume := by
      have hmP : ∀ j : Fin 4, Measurable (fun x : UnitAddTorus (Fin 4) => torusP x j) := fun j =>
        ((AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable.subtype_val.comp (measurable_pi_apply j)).const_mul _
      have hmA : Measurable torusMomA :=
        (((hmP 0).add (hmP 1)).sub (hmP 2) |>.sub (hmP 3)).div_const 4
      exact ((hc.norm.pow 2).measurable.mul (hmA.div_const ν₀)).aestronglyMeasurable
    refine Integrable.mono' (g := fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * ((2 * Real.pi) / ν₀))
      (((hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _)
      hA_meas (Filter.Eventually.of_forall fun x => ?_)
    have hP_bd : ∀ j : Fin 4, |torusP x j| ≤ 2 * Real.pi := fun j => by
      unfold torusP
      have hmem := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x j)).2
      have h2pi : 0 < 2 * Real.pi := by positivity
      have habs : |(AddCircle.equivIoc (1 : ℝ) (-1 / 2) (x j)).1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hmem.1, hmem.2]
      rw [abs_mul, abs_of_pos h2pi]
      nlinarith [Real.pi_pos]
    have hA_bd : |torusMomA x| ≤ 2 * Real.pi := by
      unfold torusMomA
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num : (0 : ℝ) < 4), abs_le]
      have b0 := abs_le.1 (hP_bd 0); have b1 := abs_le.1 (hP_bd 1)
      have b2 := abs_le.1 (hP_bd 2); have b3 := abs_le.1 (hP_bd 3)
      constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hν₀]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA_bd hν₀.le) (sq_nonneg _)
  set B := (3 / 5 : ℝ) * ε ^ 3 / ν_min + (3 / 4 : ℝ) * ε ^ 3 / ν_min ^ 3 + ε * δ / (ν_min * ν₀)
  have hB_nn : 0 ≤ B := by positivity
  have hpt : ∀ x : UnitAddTorus (Fin 4),
      |‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x) - ‖c x‖ ^ 2 * (torusMomA x / ν₀)| ≤
        ‖c x‖ ^ 2 * B := by
    intro x
    by_cases hcx : c x = 0
    · simp [hcx]
    · obtain ⟨hP, hω0, hω1, hν_ge, hν_del⟩ := hsupport_mom x hcx
      have hpw := torusP_eq_Pw x
      have hp1 : |p1 (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x)| ≤ ε := by
        simpa [Pw, ← congrFun hpw 0] using hP 0
      have hp2 : |p2 (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x)| ≤ ε := by
        simpa [Pw, ← congrFun hpw 1] using hP 1
      have hp3 : |p3 (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x)| ≤ ε := by
        simpa [Pw, ← congrFun hpw 2] using hP 2
      have hp4 : |p4 (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x)| ≤ ε := by
        simpa [Pw, ← congrFun hpw 3] using hP 3
      have hcos : Real.cos (torusOmega x) =
          F (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) := by
        rw [cos_torusOmega, torusFP_eq_F]
      have hν_pos : 0 < torusMassNu x := lt_of_lt_of_le hν_min hν_ge
      have hvg_bd := (vgX_sub_a_div_nu_bound (torusMomA x) (torusMomB x) (torusMomD x)
        (torusMassNu x) ε (torusOmega x) hν_pos hε0 hε1 hω0 hω1 hcos hp1 hp2 hp3 hp4).2
      have ha_bd : |torusMomA x| ≤ ε := by
        unfold torusMomA
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_iff₀ (by norm_num : (0 : ℝ) < 4), abs_le]
        have b0 := abs_le.1 (hP 0); have b1 := abs_le.1 (hP 1)
        have b2 := abs_le.1 (hP 2); have b3 := abs_le.1 (hP 3)
        constructor <;> linarith
      have h2_bd : |torusMomA x / torusMassNu x - torusMomA x / ν₀| ≤ ε * δ / (ν_min * ν₀) := by
        have heq : torusMomA x / torusMassNu x - torusMomA x / ν₀ =
            torusMomA x * ((ν₀ - torusMassNu x) / (torusMassNu x * ν₀)) := by
          field_simp [hν_pos.ne', hν₀.ne']
        rw [heq, abs_mul, abs_div, abs_of_pos (mul_pos hν_pos hν₀), abs_sub_comm]
        have hfrac : |torusMassNu x - ν₀| / (torusMassNu x * ν₀) ≤ δ / (ν_min * ν₀) := by
          calc |torusMassNu x - ν₀| / (torusMassNu x * ν₀)
              ≤ δ / (torusMassNu x * ν₀) := div_le_div_of_nonneg_right hν_del (mul_pos hν_pos hν₀).le
            _ ≤ δ / (ν_min * ν₀) :=
                div_le_div_of_nonneg_left hδ (mul_pos hν_min hν₀) (mul_le_mul_of_nonneg_right hν_ge hν₀.le)
        calc |torusMomA x| * (|torusMassNu x - ν₀| / (torusMassNu x * ν₀))
            ≤ ε * (δ / (ν_min * ν₀)) := mul_le_mul ha_bd hfrac (by positivity) hε0
          _ = ε * δ / (ν_min * ν₀) := by ring
      have h1_bd : |vgX (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) (torusOmega x) -
          torusMomA x / torusMassNu x| ≤ (3 / 5 : ℝ) * ε ^ 3 / ν_min + (3 / 4 : ℝ) * ε ^ 3 / ν_min ^ 3 := by
        refine le_trans hvg_bd ?_
        have hdiv1 : (3 / 5 : ℝ) * ε ^ 3 / torusMassNu x ≤ (3 / 5 : ℝ) * ε ^ 3 / ν_min :=
          div_le_div_of_nonneg_left (by positivity) hν_min hν_ge
        have hpow3 : ν_min ^ 3 ≤ torusMassNu x ^ 3 :=
          pow_le_pow_left₀ hν_min.le hν_ge 3
        have hdiv2 : (3 / 4 : ℝ) * ε ^ 3 / torusMassNu x ^ 3 ≤ (3 / 4 : ℝ) * ε ^ 3 / ν_min ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hν_min 3) hpow3
        linarith
      have hcomb : |2 * ∑ j : Fin 4, s j 0 * torusVg j x - torusMomA x / ν₀| ≤ B := by
        rw [two_space_vg_eq_vgX]
        have htri := abs_add_le
          (vgX (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) (torusOmega x) -
            torusMomA x / torusMassNu x)
          (torusMomA x / torusMassNu x - torusMomA x / ν₀)
        have hsub : vgX (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) (torusOmega x) -
            torusMomA x / ν₀ =
            (vgX (torusMomA x) (torusMomB x) (torusMomD x) (torusMassNu x) (torusOmega x) -
              torusMomA x / torusMassNu x) +
            (torusMomA x / torusMassNu x - torusMomA x / ν₀) := by ring
        rw [hsub]
        exact le_trans htri (by dsimp [B]; linarith)
      have hmul : ‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x) - ‖c x‖ ^ 2 * (torusMomA x / ν₀) =
          ‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x - torusMomA x / ν₀) := by ring
      rw [hmul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
  have hint_diff : ∫ x : UnitAddTorus (Fin 4),
      (‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x) - ‖c x‖ ^ 2 * (torusMomA x / ν₀)) =
      N * (2 * meanSpaceVg0 - meanMomA / ν₀) := by
    rw [integral_sub hS_int hA_int]
    have h1 : ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x) =
        N * (2 * meanSpaceVg0) := by
      have h2 : (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x)) =
          fun x => 2 * (‖c x‖ ^ 2 * ∑ j : Fin 4, s j 0 * torusVg j x) := by ext x; ring
      rw [h2, integral_const_mul]
      dsimp [meanSpaceVg0, N]
      have hNne : (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2) ≠ 0 := hnorm
      field_simp [hNne]
    have h2 : ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * (torusMomA x / ν₀) =
        N * (meanMomA / ν₀) := by
      have hdiv : (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * (torusMomA x / ν₀)) =
          fun x => (1 / ν₀) * (‖c x‖ ^ 2 * torusMomA x) := by ext x; ring
      rw [hdiv, integral_const_mul]
      dsimp [meanMomA, N]
      have hNne : (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2) ≠ 0 := hnorm
      field_simp [hNne, hν₀.ne']
    rw [h1, h2]
    ring
  have hB_int : Integrable (fun x : UnitAddTorus (Fin 4) => ‖c x‖ ^ 2 * B) :=
    ((hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const B
  have hnorm_le : ‖∫ x : UnitAddTorus (Fin 4),
      ‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x) - ‖c x‖ ^ 2 * (torusMomA x / ν₀)‖ ≤
      ∫ x : UnitAddTorus (Fin 4),
        ‖‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x) - ‖c x‖ ^ 2 * (torusMomA x / ν₀)‖ :=
    norm_integral_le_integral_norm _
  have hint_le : ∫ x : UnitAddTorus (Fin 4),
      ‖‖c x‖ ^ 2 * (2 * ∑ j : Fin 4, s j 0 * torusVg j x) - ‖c x‖ ^ 2 * (torusMomA x / ν₀)‖ ≤
      N * B := by
    have hle := integral_mono (hS_int.sub hA_int).norm hB_int (fun x => by
      rw [Real.norm_eq_abs]; exact hpt x)
    rw [integral_mul_const] at hle
    exact hle
  rw [hint_diff, Real.norm_eq_abs, abs_mul, abs_of_pos hN_pos] at hnorm_le
  have hle_NB : N * |2 * meanSpaceVg0 - meanMomA / ν₀| ≤ N * B := le_trans hnorm_le hint_le
  exact le_of_mul_le_mul_left hle_NB hN_pos

/-! ### 5. Collecting theorem `ehrenfest_plancherel_lemma` -/

/-- **Ehrenfest `ℓ²(ℤ⁴)` Plancherel and box Parseval lemma (CRY-092).**
Combines:
1. Exact conservation of the `DR.Rule` symplectic Wronskian and quadratic energy on `ℤ⁴`.
2. Finite periodic box `RT.Place n` (`(ZMod n)^4`): exact `DR.Rule` evolution, `ℓ²(Place n)`
   Parseval norm conservation `∑ |ψ|² = n⁴ ∑ |c_m|²`, conserved Klein-Gordon symplectic charge,
   and conserved lattice momentum.
3. Exact `ℓ²(ℤ⁴)` Plancherel theorem on `UnitAddTorus (Fin 4)` (`P = 2π x`, `cos ω = FP(2π x)`):
   `Re(torusPacket c t v)` obeys `DR.Rule`, `∑ |torusPacket|² = ∫ |c|²` for all `t`, and for
   `C¹` `c` supported away from `{|FP| = 1}` the quadratic `|ψ|²`-centroid `⟨v_j⟩_{|ψ|²}` and
   space centroid `⟨WE.xx · k⟩_{|ψ|²}` move linearly with exact velocity `∫ |c|² ∇_P ω / ∫ |c|²`
   (both in discrete step `t+1 - t` and `HasDerivAt`).
4. Small-momentum `|ψ|²` momentum-velocity bound linking `2 ⟨ẋ₀⟩_{|ψ|²}` to `⟨a⟩/ν₀` up to
   explicit `O(ε³/ν_min³ + ε δ / (ν_min ν₀))`. -/
theorem ehrenfest_plancherel_lemma
    (p q : ℤ → (Fin 4 → ℤ) → ℝ) (hp : Rule p) (hq : Rule q)
    (hsp : ∀ t, (Function.support (p t)).Finite)
    (hsq : ∀ t, (Function.support (q t)).Finite) :
    (∀ t, symplecticWronskian p q t = symplecticWronskian p q 0) ∧
    (∀ t, ruleEnergy p t = ruleEnergy p 0) ∧
    (∀ (n : ℕ) [NeZero n] (c : Place n → ℂ) (ω : Place n → ℝ),
      (∀ m, Real.cos (ω m) = FP (boxPm n m)) →
      Rule (fun t z => (boxPacket n c ω t (liftPlace n z)).re) ∧
      (∀ t, ∑ v : Place n, ‖boxPacket n c ω t v‖ ^ 2 = (n : ℝ) ^ 4 * ∑ m : Place n, ‖c m‖ ^ 2) ∧
      (∀ t, ∑ v : Place n, (starRingEnd ℂ (boxPacket n c ω t v) * boxPacket n c ω (t + 1) v).im =
        -((n : ℝ) ^ 4) * ∑ m : Place n, ‖c m‖ ^ 2 * Real.sin (ω m)) ∧
      (∀ t (i : Fin 4), (1 / 2 : ℝ) * ∑ v : Place n, (starRingEnd ℂ (boxPacket n c ω t v) *
          (boxPacket n c ω t (v + ei n i) - boxPacket n c ω t (v - ei n i))).im =
        (n : ℝ) ^ 4 * ∑ m : Place n, ‖c m‖ ^ 2 * Real.sin (boxPm n m i))) ∧
    (∀ (c : UnitAddTorus (Fin 4) → ℂ) (dc : Fin 4 → UnitAddTorus (Fin 4) → ℂ),
      Continuous c → (∀ j, Continuous (dc j)) →
      (∀ j (y : Fin 4 → ℝ),
        HasDerivAt (fun s : ℝ => c (fun i => (Function.update y j s i : UnitAddCircle)))
          (dc j (fun i => (y i : UnitAddCircle))) (y j)) →
      (∀ x ∈ tsupport c, |torusFP x| < 1) →
      (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 ≠ 0) →
      Rule (fun t v => (torusPacket c (t : ℝ) v).re) ∧
      (∀ t : ℝ, HasSum (fun v : Fin 4 → ℤ => ‖torusPacket c t v‖ ^ 2)
        (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)) ∧
      (∀ (t : ℝ) (j : Fin 4),
        HasSum (fun v : Fin 4 → ℤ => (v j : ℝ) * ‖torusPacket c t v‖ ^ 2)
          (torusInitMoment c dc j + t * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusVg j x) ∧
        ((∑' v : Fin 4 → ℤ, (v j : ℝ) * ‖torusPacket c (t + 1) v‖ ^ 2) /
          (∑' v : Fin 4 → ℤ, ‖torusPacket c (t + 1) v‖ ^ 2) -
         (∑' v : Fin 4 → ℤ, (v j : ℝ) * ‖torusPacket c t v‖ ^ 2) /
          (∑' v : Fin 4 → ℤ, ‖torusPacket c t v‖ ^ 2) =
          (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusVg j x) /
            (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)) ∧
        HasDerivAt (fun u : ℝ =>
          (∑' v : Fin 4 → ℤ, (v j : ℝ) * ‖torusPacket c u v‖ ^ 2) /
            (∑' v : Fin 4 → ℤ, ‖torusPacket c u v‖ ^ 2))
          ((∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusVg j x) /
            (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)) t) ∧
      (∀ (t : ℝ) (k : Fin 3),
        HasSum (fun v : Fin 4 → ℤ => xx v k * ‖torusPacket c t v‖ ^ 2)
          ((∑ j : Fin 4, s j k * torusInitMoment c dc j) +
            t * ∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * ∑ j : Fin 4, s j k * torusVg j x) ∧
        HasDerivAt (fun u : ℝ =>
          (∑' v : Fin 4 → ℤ, xx v k * ‖torusPacket c u v‖ ^ 2) /
            (∑' v : Fin 4 → ℤ, ‖torusPacket c u v‖ ^ 2))
          ((∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * ∑ j : Fin 4, s j k * torusVg j x) /
            (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)) t)) ∧
    (∀ (c : UnitAddTorus (Fin 4) → ℂ) (_hc : Continuous c)
      (ε ν_min ν₀ δ : ℝ),
      0 ≤ ε → ε ≤ 1 → 0 < ν_min → 0 < ν₀ → 0 ≤ δ →
      (∀ x, c x ≠ 0 →
        (∀ j : Fin 4, |torusP x j| ≤ ε) ∧
        0 < torusOmega x ∧ torusOmega x ≤ 1 ∧
        ν_min ≤ torusMassNu x ∧ |torusMassNu x - ν₀| ≤ δ) →
      (∀ x ∈ tsupport c, |torusFP x| < 1) →
      (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 ≠ 0) →
      |2 * ((∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * ∑ j : Fin 4, s j 0 * torusVg j x) /
            (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)) -
          ((∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2 * torusMomA x) /
            (∫ x : UnitAddTorus (Fin 4), ‖c x‖ ^ 2)) / ν₀| ≤
        (3 / 5 : ℝ) * ε ^ 3 / ν_min + (3 / 4 : ℝ) * ε ^ 3 / ν_min ^ 3 + ε * δ / (ν_min * ν₀)) := by
  refine ⟨symplecticWronskian_conserved p q hp hq hsp hsq,
    ruleEnergy_conserved p hp hsp, ?_, ?_, ?_⟩
  · intro n _ c ω hcos
    exact ⟨boxPacket_re_obeys_rule n c ω hcos,
      boxPacket_parseval n c ω,
      boxPacket_symplecticCharge n c ω,
      boxPacket_latticeMomentum n c ω⟩
  · intro c dc hc hdc hcderiv hsupport hnorm
    refine ⟨torusPacket_re_obeys_rule c hc,
      torusPacket_parseval c hc,
      fun t j => ?_,
      fun t k => ?_⟩
    · have hcd := torusPacket_centroid_deriv c dc hc hdc hcderiv hsupport hnorm j t
      exact ⟨torusPacket_first_moment_hasSum c dc hc hdc hcderiv hsupport t j, hcd.2.2.1, hcd.2.2.2⟩
    · have hsc := torusPacket_space_centroid_deriv c dc hc hdc hcderiv hsupport hnorm k t
      exact ⟨hsc.1, hsc.2.2⟩
  · intro c hc ε ν_min ν₀ δ hε0 hε1 hν_min hν₀ hδ hmom hsupp hnorm
    exact torusPacket_momentum_velocity_bound c hc ε ν_min ν₀ δ hε0 hε1 hν_min hν₀ hδ hmom hsupp hnorm

end TorusPlancherel

#print axioms ehrenfest_plancherel_lemma

end Physics.SpaceTime.EhrenfestOnTheRuleLemma
