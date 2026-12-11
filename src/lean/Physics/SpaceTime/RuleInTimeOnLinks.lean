import Mathlib
import Physics.Util.FiniteNet
import Physics.SpaceTime.MirrorLinks
import Physics.SpaceTime.NullLinksAllStoreys

/-!
# The old rule in time (BOT-024) on the net that E12 supplies

**Records:** CRY-064, CRY-080, CRY-089, CRY-575
**Shows:**
- the model's net: places `Fin 4 → ZMod n` (the lattice `M` in the basis of its four light-like links `n_1..n_4`, `FourNullLinks`, `NullLinksAllStoreys`, taken mod `n`), eight directed links `(i, b, x)` at each place, along `+e_i` (`b = true`) or `-e_i` (`b = false`); the reverse of `(i, true, x)` is `(i, false, x +.
- `chain rule in time` (`scatter_gives_the_rule`): three successive scattered states obey `p(t+1, x) + p(t-1, x) = 2 · (1/8) Σ_i (p(t, x+e_i) + p(t, x-e_i))`, exactly;
- `chain keeps total`, `chain keeps squares`, `chain runs backwards` (`scatter_keeps_total`, `scatter_keeps_squares`, `scatter_runs_backwards`);
- `chain scatter cell`: at a place the old scattering is `(1/4) J - 1` on the eight arriving amounts, entrywise `MirrorLinks.scatter8` (cast to ℝ) via the equivalence `Fin 4 × Bool ≃ Fin 4 ⊕ Fin 4`;
- `step_null`, `neg_step_null`: a step `±e_i` has interval `0` (`NullLinksAllStoreys.interval_formula`).
**Does not show:**
- The eigenphases `cos ω = (1/4) Σ cos p_i` (run 1628, computed; `WalkOnLinksLaw` has the algebra); that the tick count is coordinate time; counts (the amounts are signed reals); the infinite lattice `Z^4` itself (a finite box is used because the old `Net` is finite); that the four-link basis is the model's (taken from.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.RuleInTimeOnLinks

open Finset Matrix Physics.Util.FiniteNet

set_option linter.unusedSectionVars false

variable (n : ℕ) [NeZero n]

/-- Places: the lattice `M` in the link basis, mod `n`. -/
abbrev Place := Fin 4 → ZMod n

/-- Directed links: (direction `i`, forward or back, start place). -/
abbrev Link := Fin 4 × Bool × Place n

/-- The unit step `e_i`. -/
def ei (i : Fin 4) : Place n := Pi.single i 1

/-- The step along `(i, b)`: `+e_i` forward, `-e_i` back. -/
def step (b : Bool) (i : Fin 4) : Place n := if b then ei n i else - ei n i

lemma step_not (b : Bool) (i : Fin 4) : step n (!b) i = - step n b i := by
  cases b <;> simp [step]

lemma step_ne (hn : 2 ≤ n) (b : Bool) (i : Fin 4) : step n b i ≠ 0 := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have : ei n i ≠ 0 := by
    intro h
    have := congrFun h i
    simp [ei] at this
    exact h1 this
  cases b <;> simp [step, this]

/-- The tower's net on a periodic box. -/
def towerNet (hn : 2 ≤ n) : Net (Place n) (Link n) where
  src l := l.2.2
  dst l := l.2.2 + step n l.2.1 l.1
  rev l := (l.1, !l.2.1, l.2.2 + step n l.2.1 l.1)
  rev_rev := by
    intro l
    obtain ⟨i, b, x⟩ := l
    simp [step_not, add_assoc]
  src_rev := by intro l; rfl
  dst_rev := by
    intro l
    obtain ⟨i, b, x⟩ := l
    simp [step_not]
  rev_ne := by
    intro l h
    obtain ⟨i, b, x⟩ := l
    have h2 := congrArg (fun l : Link n => l.2.1) h
    simp at h2

variable (hn : 2 ≤ n)

/-- The links arriving at `v` are indexed by `(i, b)`: they start at `v - step b i`. -/
lemma sum_in (F : Link n → ℝ) (v : Place n) :
    ∑ e ∈ univ.filter (fun e => (towerNet n hn).dst e = v), F e =
      ∑ c : Fin 4 × Bool, F (c.1, c.2, v - step n c.2 c.1) := by
  refine Finset.sum_nbij' (fun e => (e.1, e.2.1)) (fun c => (c.1, c.2, v - step n c.2 c.1))
    ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro c _
    rw [Finset.mem_filter]
    simp [towerNet]
  · intro e he
    obtain ⟨i, b, x⟩ := e
    have he' : x + step n b i = v := by simpa [towerNet] using (Finset.mem_filter.1 he).2
    simp [eq_sub_of_add_eq he']
  · intro c _; simp
  · intro e he
    obtain ⟨i, b, x⟩ := e
    have he' : x + step n b i = v := by simpa [towerNet] using (Finset.mem_filter.1 he).2
    simp [eq_sub_of_add_eq he']

/-- Eight links arrive at every place. -/
theorem tower_deg (v : Place n) :
    (univ.filter (fun e => (towerNet n hn).dst e = v)).card = 8 := by
  have h := sum_in n hn (fun _ => (1 : ℝ)) v
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ] at h
  have h8 : (Fintype.card (Fin 4 × Bool) : ℝ) = 8 := by simp
  have : ((univ.filter (fun e => (towerNet n hn).dst e = v)).card : ℝ) = 8 := by
    rw [h]; simpa using h8
  exact_mod_cast this

/-- The mean over the eight neighbours `x ± e_i`. -/
lemma mean_eq (g : Place n → ℝ) (v : Place n) :
    (towerNet n hn).mean 8 g v = (1 / 8 : ℝ) * ∑ i : Fin 4, (g (v + ei n i) + g (v - ei n i)) := by
  unfold Net.mean
  rw [sum_in n hn (fun e => g ((towerNet n hn).src e)) v, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, towerNet]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [step, add_comm]

/-- The rule in time on the tower's net: `p(t+1) + p(t-1) = 2 · mean p(t)` over the eight
neighbours `x ± e_i`; the old `scatter_gives_the_rule` applied to `towerNet`, `q = 8`. -/
theorem tower_rule_in_time (f₀ f₁ f₂ : Link n → ℝ)
    (h₁ : f₁ = scatter (towerNet n hn) 8 f₀) (h₂ : f₂ = scatter (towerNet n hn) 8 f₁)
    (v : Place n) :
    (towerNet n hn).p f₂ v + (towerNet n hn).p f₀ v =
      2 * ((1 / 8 : ℝ) * ∑ i : Fin 4,
        ((towerNet n hn).p f₁ (v + ei n i) + (towerNet n hn).p f₁ (v - ei n i))) := by
  rw [← mean_eq]
  exact scatter_gives_the_rule (towerNet n hn) 8 (by norm_num) (tower_deg n hn) f₀ f₁ f₂ h₁ h₂ v

/-- The total over the net is kept (`scatter_keeps_total`). -/
theorem tower_keeps_total (f : Link n → ℝ) :
    ∑ e, scatter (towerNet n hn) 8 f e = ∑ e, f e :=
  scatter_keeps_total (towerNet n hn) 8 (by norm_num) (tower_deg n hn) f

/-- The sum of squares on links is kept (`scatter_keeps_squares`). -/
theorem tower_keeps_squares (f : Link n → ℝ) :
    ∑ e, (scatter (towerNet n hn) 8 f e) ^ 2 = ∑ e, (f e) ^ 2 :=
  scatter_keeps_squares (towerNet n hn) 8 (by norm_num) (tower_deg n hn) f

/-- The step runs backwards (`scatter_runs_backwards`). -/
theorem tower_runs_backwards (f : Link n → ℝ) :
    turn (towerNet n hn) (scatter (towerNet n hn) 8 (turn (towerNet n hn)
      (scatter (towerNet n hn) 8 f))) = f :=
  scatter_runs_backwards (towerNet n hn) 8 (by norm_num) (tower_deg n hn) f

/-- The scattering is a bijection of link states (`scatter_bijective`). -/
theorem tower_bijective : Function.Bijective (scatter (towerNet n hn) 8) :=
  scatter_bijective (towerNet n hn) 8 (by norm_num) (tower_deg n hn)

/-! ### Ties to the Storeys files -/

/-- The old scattering at a place, on the eight amounts that arrived (`x c = f (rev (c, v))`):
leaving link `c` carries `(1/4) Σ x - x c`, i.e. `((1/4) J - 1) x`. -/
theorem tower_scatter_cell (f : Link n → ℝ) (v : Place n) (c : Fin 4 × Bool) :
    scatter (towerNet n hn) 8 f (c.1, c.2, v) =
      (1 / 4 : ℝ) * ∑ c' : Fin 4 × Bool, f ((towerNet n hn).rev (c'.1, c'.2, v)) -
        f ((towerNet n hn).rev (c.1, c.2, v)) := by
  have hp : (towerNet n hn).p f v =
      ∑ c' : Fin 4 × Bool, f ((towerNet n hn).rev (c'.1, c'.2, v)) := by
    unfold Net.p
    rw [sum_in n hn f v, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, towerNet, step_not]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [step, sub_eq_add_neg, add_comm]
  unfold scatter
  have hs : (towerNet n hn).src (c.1, c.2, v) = v := rfl
  rw [hs, hp]
  ring

/-- Index of the eight links by `Fin 4 ⊕ Fin 4` (first four forward, last four back). -/
def toLink : Fin 4 ⊕ Fin 4 → Fin 4 × Bool := Sum.elim (fun i => (i, true)) (fun i => (i, false))

/-- The scattering at a place is `MirrorLinks.scatter8` (cast to ℝ) applied to the eight arriving
amounts, entrywise. -/
theorem tower_scatter_is_scatter8 (f : Link n → ℝ) (v : Place n) (w : Fin 4 ⊕ Fin 4) :
    scatter (towerNet n hn) 8 f ((toLink w).1, (toLink w).2, v) =
      ((Physics.SpaceTime.MirrorLinks.scatter8.map (fun q : ℚ => (q : ℝ))) *ᵥ
        (fun w' => f ((towerNet n hn).rev ((toLink w').1, (toLink w').2, v)))) w := by
  rw [tower_scatter_cell n hn f v (toLink w)]
  have hsum : ∑ c' : Fin 4 × Bool, f ((towerNet n hn).rev (c'.1, c'.2, v)) =
      ∑ w' : Fin 4 ⊕ Fin 4, f ((towerNet n hn).rev ((toLink w').1, (toLink w').2, v)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fintype.sum_bool, toLink, Finset.sum_add_distrib]
  rw [hsum]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  cases w <;>
  · simp [Physics.SpaceTime.MirrorLinks.scatter8, Physics.SpaceTime.MirrorLinks.J8, Matrix.one_apply,
      apply_ite (fun q : ℚ => (q : ℝ)), ite_mul, Finset.sum_ite_eq, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, add_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- A step `+e_i` is null: its interval is `0` (`NullLinksAllStoreys.interval_formula`). -/
theorem step_null (i : Fin 4) :
    (Pi.single i (1 : ℤ)) ⬝ᵥ (Physics.SpaceTime.NullLinksAllStoreys.N ℤ *ᵥ Pi.single i (1 : ℤ)) = 0 := by
  rw [Physics.SpaceTime.NullLinksAllStoreys.interval_formula]
  simp [Pi.single_apply]

/-- A step `-e_i` is null as well. -/
theorem neg_step_null (i : Fin 4) :
    (-Pi.single i (1 : ℤ)) ⬝ᵥ (Physics.SpaceTime.NullLinksAllStoreys.N ℤ *ᵥ (-Pi.single i (1 : ℤ))) = 0 := by
  rw [Physics.SpaceTime.NullLinksAllStoreys.interval_formula]
  simp [Pi.single_apply]

end Physics.SpaceTime.RuleInTimeOnLinks
