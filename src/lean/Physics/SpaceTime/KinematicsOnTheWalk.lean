import Mathlib
import Physics.SpaceTime.TwoTimes
import Physics.SpaceTime.CombinedTick
import Physics.SpaceTime.SumOverPathsOnLinks

/-!
# Kinematics on the walk: the light cone, boosts, no cloning, the finite Weyl relation

**Records:** CRY-065, CRY-075, CRY-102, CRY-733
**Shows:**
- *Light cone* (`support_chain`, `chain_lipschitz`, `light_cone_of_the_tick`). For the model's one-tick kernel on links `K` (`SumOverPathsOnLinks.K`, with `scatter = K *ᵥ`), every entry `K ℓ ℓ'` is `0` unless `ℓ'` arrives where `ℓ` leaves (`K_entry`).
- *Boosts of E12's form* (`boost_invariant`, `time_dilation`, `length_contraction`).
- *Velocity addition* (`boost_compose`, `tanh_add'`, `velocity_addition`, `velocity_addition_worldline`): two boosts are one boost with rapidity `φ + ψ`; `tanh(φ + ψ) = (u + v)/(1 + u v)`; an object with speed `u c` seen from a frame boosted by `ψ` has speed `(u + v) c/(1 + u v)`, `v = tanh ψ`.
- *No cloning* (`no_cloning_on_the_links`, `tick_pair_isometry`). Any linear map `U` of the two-copy link space (times any junk register) with `Uᵀ U = 1` (the tick keeps inner products: `CombinedTick.Vs_orthogonal`) cannot send `x ⊗ e ⊗ a` to `(x ⊗ x) ⊗ g(x)` for all unit `x` (`g(x)` a unit junk vector): two unit.
- *Finite Weyl relation* (`weyl_relation`, `weyl_root`): on a ring of `N` places, shift `S` and clock `Z`, `S Z = w Z S`, `w = e^{2πi/N}`.
**Does not show:**
- Item 1 is for the model's kernel `K` (the net's one-tick scatter on a finite periodic box, `SumOverPathsOnLinks`), not for the walk matrix `V*` of `CombinedTick`, which is given in momentum space only. No Lieb-Robinson tail bound for a general local Hamiltonian; no statement for complex phases.
- Items 2 and 3 are on the pair `(T, x)` of `TwoTimes`, in ONE space axis (the other two numbers stay), with the boost DEFINED here by its matrix: no file of `Physics/` has a boost, and `Reached/Targets target Second.boost invariant` and `Cosmos/SwellingWorld.boost_invariant` are about `(omega, a)` and the counts `(tau,.
- Item 4 is over the reals (the model's amounts are real); the cloner has no ancilla other than the junk register. Nothing about the Born rule or about complex quantum states.
- Item 5 is the commutation relation only: NOT the uncertainty inequality, and not the model's walk (its momentum is the half angle `k/2`). The inequality for a Hermitian pair is in the older `Quantum/Heisenberg`.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.KinematicsOnTheWalk

open Matrix Finset Kronecker Physics.Util.FiniteNet Physics.SpaceTime.RuleInTimeOnLinks
  Physics.SpaceTime.SumOverPathsOnLinks

/-! ### 1. The light cone -/

section LightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A chain of `t` allowed steps from `i` back to `j`: `i R m₁`, `m₁ R m₂`, …, `m_{t-1} R j`. -/
def Chain (R : ι → ι → Prop) : ℕ → ι → ι → Prop
  | 0, i, j => i = j
  | t + 1, i, j => ∃ m, R i m ∧ Chain R t m j

/-- If the one-step matrix is zero off a relation `R`, then the `t`-step matrix is zero off the
`t`-fold chain of `R`. -/
theorem support_chain (K : Matrix ι ι ℝ) (R : ι → ι → Prop) (hK : ∀ a b, K a b ≠ 0 → R a b) :
    ∀ (t : ℕ) (i j : ι), (K ^ t) i j ≠ 0 → Chain R t i j := by
  intro t
  induction t with
  | zero =>
    intro i j h
    by_contra hne
    apply h
    rw [pow_zero, Matrix.one_apply_ne hne]
  | succ t ih =>
    intro i j h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨m, hK _ _ (left_ne_zero_of_mul hm), ih m j (right_ne_zero_of_mul hm)⟩

/-- Along a chain of `t` steps that each change a real function `h` by at most `δ`, `h` changes by
at most `t δ`. -/
theorem chain_lipschitz (R : ι → ι → Prop) (h : ι → ℝ) (δ : ℝ)
    (hR : ∀ a b, R a b → |h a - h b| ≤ δ) :
    ∀ (t : ℕ) (i j : ι), Chain R t i j → |h i - h j| ≤ t * δ := by
  intro t
  induction t with
  | zero => intro i j hc; subst hc; simp [Chain]
  | succ t ih =>
    intro i j hc
    obtain ⟨m, hm, hc'⟩ := hc
    have h1 := hR _ _ hm
    have h2 := ih m j hc'
    have h3 : |h i - h j| ≤ |h i - h m| + |h m - h j| := by
      have := abs_add_le (h i - h m) (h m - h j)
      simpa using this
    push_cast
    nlinarith

end LightCone

section Tower

variable (n : ℕ) [NeZero n] (hn : 2 ≤ n)

/-- Every nonzero entry of the tower's kernel `K` is at a pair of links that meet: `ℓ'` arrives
where `ℓ` leaves. -/
theorem K_support (a b : Link n) (h : K n hn a b ≠ 0) : Ok n hn a b := by
  by_contra hne
  apply h
  rw [K_entry, if_neg hne]

/-- The unit step of a link changes any space coordinate of `TwoTimes.sv` by `1/2`. -/
theorem link_space_step (i : Fin 4) (k : Fin 3) : |TwoTimes.sv i k| = 1 / 2 := by
  fin_cases i <;> fin_cases k <;> simp [TwoTimes.sv] <;> norm_num

/-- **The light cone of the tick (CRY-065).** The tower's one-tick step on link amounts is
`scatter = K *ᵥ` on a finite periodic box. After `t` ticks an amount sits on link `ℓ` only if the
initial state had an amount on a link `ℓ'` such that `ℓ` is reached from `ℓ'` by a chain of `t`
links, each leaving where the last arrives; and then every real function `g` of places that changes
by at most `δ` across a link satisfies `|g(src ℓ) - g(src ℓ')| ≤ t δ`. One link a tick: for a
space coordinate of E12's form `δ = 1/2` (`link_space_step`), the tower's light speed. Assumed: the
tick is the kernel `K` (`SumOverPathsOnLinks.tower_iterate_eq_pow`, the premises LINKS, SCATTER). -/
theorem light_cone_of_the_tick (t : ℕ) (f : Link n → ℝ) (i : Link n)
    (h : (scatter (towerNet n hn) 8)^[t] f i ≠ 0) :
    ∃ j, f j ≠ 0 ∧ Chain (Ok n hn) t i j ∧
      ∀ (g : Place n → ℝ) (δ : ℝ),
        (∀ l : Link n, |g ((towerNet n hn).dst l) - g ((towerNet n hn).src l)| ≤ δ) →
        |g ((towerNet n hn).src i) - g ((towerNet n hn).src j)| ≤ t * δ := by
  rw [tower_iterate_eq_pow, Matrix.mulVec, dotProduct] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hK : (K n hn ^ t) i j ≠ 0 := left_ne_zero_of_mul hj
  have hf : f j ≠ 0 := right_ne_zero_of_mul hj
  have hc := support_chain (K n hn) (Ok n hn) (K_support n hn) t i j hK
  refine ⟨j, hf, hc, fun g δ hg => ?_⟩
  exact chain_lipschitz (Ok n hn) (fun l => g ((towerNet n hn).src l)) δ
    (fun a b hab => by
      have : (towerNet n hn).dst b = (towerNet n hn).src a := hab
      show |g ((towerNet n hn).src a) - g ((towerNet n hn).src b)| ≤ δ
      rw [← this]
      exact hg b) t i j hc

end Tower

/-! ### 2. Boosts of E12's form on `(T, x)` -/

/-- The form's light speed, space per unit of `T`: `c = √3/2`. -/
noncomputable def c : ℝ := Real.sqrt 3 / 2

theorem c_sq : c ^ 2 = 3 / 4 := by
  unfold c
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem c_pos : 0 < c := by unfold c; positivity

theorem c_ne : c ≠ 0 := c_pos.ne'

/-- E12's form on `(T, x)`: `Q = |x|² - (3/4) T²`. -/
noncomputable def Q (T : ℝ) (x : Fin 3 → ℝ) : ℝ := ∑ k, x k ^ 2 - 3 / 4 * T ^ 2

/-- `Q` of a link combination is `TwoTimes.QE`. -/
theorem Q_link (a : Fin 4 → ℝ) : Q (TwoTimes.T a) (TwoTimes.x a) = TwoTimes.QE a := by
  rw [TwoTimes.QE_eq]; rfl

/-- The time of the boost along axis `0` with rapidity `φ`. -/
noncomputable def boostT (φ T : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.cosh φ * T + Real.sinh φ * x 0 / c

/-- The space numbers of the boost: axis `0` mixes with `T`, axes `1, 2` stay. -/
noncomputable def boostX (φ T : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Function.update x 0 (c * Real.sinh φ * T + Real.cosh φ * x 0)

/-- **The boost keeps the form** (the interval `Q = |x|² - (3/4) T²`). -/
theorem boost_invariant (φ T : ℝ) (x : Fin 3 → ℝ) :
    Q (boostT φ T x) (boostX φ T x) = Q T x := by
  have h := Real.cosh_sq φ
  have hc := c_sq
  have hne := c_ne
  have h3 : (3 / 4 : ℝ) = c ^ 2 := hc.symm
  simp only [Q, boostT, boostX, Fin.sum_univ_three]
  simp only [Function.update_self, ne_eq, Fin.isValue, one_ne_zero, not_false_eq_true,
    Function.update_of_ne, Fin.reduceEq, OfNat.ofNat_ne_zero]
  rw [h3]
  have key : c ^ 2 * (Real.cosh φ * T + Real.sinh φ * x 0 / c) ^ 2 =
      (c * Real.cosh φ * T + Real.sinh φ * x 0) ^ 2 := by field_simp
  rw [key]
  linear_combination (x 0 ^ 2 - c ^ 2 * T ^ 2) * h

/-- A single link of the walk is null for E12's form, and stays null after any boost. -/
theorem link_stays_null (i : Fin 4) (φ : ℝ) :
    Q (boostT φ (TwoTimes.T (TwoTimes.e i)) (TwoTimes.x (TwoTimes.e i)))
      (boostX φ (TwoTimes.T (TwoTimes.e i)) (TwoTimes.x (TwoTimes.e i))) = 0 := by
  rw [boost_invariant, Q_link, TwoTimes.link_QE]

/-- `γ = cosh φ` is `1/√(1 - v²)` for `v = tanh φ`. -/
theorem cosh_eq_gamma (φ : ℝ) : Real.cosh φ = (Real.sqrt (1 - Real.tanh φ ^ 2))⁻¹ := by
  have hc := Real.cosh_pos φ
  have h : 1 - Real.tanh φ ^ 2 = (Real.cosh φ ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_sq φ
    field_simp
    linarith
  rw [h, Real.sqrt_inv, Real.sqrt_sq hc.le, inv_inv]

theorem one_le_cosh' (φ : ℝ) : 1 ≤ Real.cosh φ := Real.one_le_cosh φ

/-- **Time dilation.** A clock at rest (a lapse `T` of the lattice's own time, no space) is, in the
frame boosted by `φ` (speed `v = tanh φ`, in units of `c`), a lapse `T' = γ T`, `γ = cosh φ =
1/√(1 - v²) ≥ 1`, moving at `v c`; and the interval `Q = -(3/4) T²` is the same. -/
theorem time_dilation (φ T : ℝ) :
    boostT φ T 0 = Real.cosh φ * T ∧ Real.cosh φ = (Real.sqrt (1 - Real.tanh φ ^ 2))⁻¹ ∧
      1 ≤ Real.cosh φ ∧ boostX φ T 0 0 = c * Real.tanh φ * boostT φ T 0 ∧
      Q (boostT φ T 0) (boostX φ T 0) = Q T 0 := by
  have hcosh := (Real.cosh_pos φ).ne'
  refine ⟨?_, cosh_eq_gamma φ, Real.one_le_cosh φ, ?_, boost_invariant φ T 0⟩
  · simp [boostT]
  · simp only [boostX, boostT, Function.update_self, Pi.zero_apply, mul_zero, add_zero,
      zero_div, Real.tanh_eq_sinh_div_cosh]
    field_simp

/-- **Length contraction.** A rod at rest of length `L` along axis `0` has its ends at `x = 0`
and `x = L e₀` for all `T`. Take one event on each end that are simultaneous in the frame
boosted by `φ` (equal `T'`). Their distance in that frame is `L/γ = L √(1 - v²)`, `γ = cosh φ`,
`v = tanh φ`, so `≤ L` for `L ≥ 0`. -/
theorem length_contraction (φ L T₁ T₂ : ℝ)
    (hsim : boostT φ T₁ 0 = boostT φ T₂ (Pi.single 0 L)) :
    boostX φ T₂ (Pi.single 0 L) 0 - boostX φ T₁ 0 0 = L / Real.cosh φ ∧
      L / Real.cosh φ = L * Real.sqrt (1 - Real.tanh φ ^ 2) ∧
      (0 ≤ L → L / Real.cosh φ ≤ L) := by
  have hc := (Real.cosh_pos φ)
  have hcne := c_ne
  have h := Real.cosh_sq φ
  refine ⟨?_, ?_, fun hL => ?_⟩
  · simp only [boostT, Pi.zero_apply, mul_zero, zero_div, add_zero, Pi.single_eq_same] at hsim
    simp only [boostX, Function.update_self, Pi.zero_apply, mul_zero, add_zero,
      Pi.single_eq_same]
    have h1 : Real.cosh φ * T₁ = Real.cosh φ * T₂ + Real.sinh φ * L / c := hsim
    have h2 : T₁ = T₂ + Real.sinh φ * L / (c * Real.cosh φ) := by
      field_simp at h1 ⊢; linarith
    rw [h2]
    field_simp
    linear_combination L * h
  · rw [cosh_eq_gamma φ, div_inv_eq_mul]
  · exact div_le_self hL (Real.one_le_cosh φ)

/-! ### 3. Velocity addition -/

/-- **Two boosts are one boost** with the rapidities added. -/
theorem boost_compose (φ ψ T : ℝ) (x : Fin 3 → ℝ) :
    boostT ψ (boostT φ T x) (boostX φ T x) = boostT (φ + ψ) T x ∧
      boostX ψ (boostT φ T x) (boostX φ T x) = boostX (φ + ψ) T x := by
  have hcne := c_ne
  constructor
  · simp only [boostT, boostX, Function.update_self, Real.cosh_add, Real.sinh_add]
    field_simp
    ring
  · funext k
    by_cases hk : k = 0
    · subst hk
      simp only [boostT, boostX, Function.update_self, Real.cosh_add, Real.sinh_add]
      field_simp
      ring
    · simp [boostX, Function.update_of_ne hk]

/-- `tanh (φ + ψ) = (u + v)/(1 + u v)`, `u = tanh φ`, `v = tanh ψ`. -/
theorem tanh_add' (φ ψ : ℝ) :
    Real.tanh (φ + ψ) = (Real.tanh φ + Real.tanh ψ) / (1 + Real.tanh φ * Real.tanh ψ) := by
  have h1 := (Real.cosh_pos φ).ne'
  have h2 := (Real.cosh_pos ψ).ne'
  have h3 : 1 + Real.tanh φ * Real.tanh ψ =
      Real.cosh (φ + ψ) / (Real.cosh φ * Real.cosh ψ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_add]
    field_simp
  have h4 : Real.cosh (φ + ψ) ≠ 0 := (Real.cosh_pos _).ne'
  have hd : 1 + Real.tanh φ * Real.tanh ψ ≠ 0 := by rw [h3]; exact div_ne_zero h4 (mul_ne_zero h1 h2)
  rw [eq_div_iff hd, h3, Real.tanh_eq_sinh_div_cosh (φ + ψ), Real.tanh_eq_sinh_div_cosh φ,
    Real.tanh_eq_sinh_div_cosh ψ, Real.sinh_add]
  field_simp

/-- **Velocity addition for the boosts of E12's form.** Two boosts compose to the boost by
`φ + ψ`, the speeds `u = tanh φ`, `v = tanh ψ` (units of `c`) combine to
`(u + v)/(1 + u v)`, and the result is again below `c`. -/
theorem velocity_addition (φ ψ : ℝ) :
    (∀ (T : ℝ) (x : Fin 3 → ℝ),
      boostT ψ (boostT φ T x) (boostX φ T x) = boostT (φ + ψ) T x ∧
        boostX ψ (boostT φ T x) (boostX φ T x) = boostX (φ + ψ) T x) ∧
    Real.tanh (φ + ψ) = (Real.tanh φ + Real.tanh ψ) / (1 + Real.tanh φ * Real.tanh ψ) ∧
    |Real.tanh (φ + ψ)| < 1 :=
  ⟨fun T x => boost_compose φ ψ T x, tanh_add' φ ψ, Real.abs_tanh_lt_one _⟩

/-- **Velocity addition seen on a worldline.** An object that moves at `u c` along axis `0`
(`x₀ = c u T`) is, in the frame boosted by `ψ` (`v = tanh ψ`), at speed `(u + v) c/(1 + u v)`:
`x₀'/(c T') = (u + v)/(1 + u v)` (for `T ≠ 0`, `1 + u v ≠ 0`). -/
theorem velocity_addition_worldline (ψ u T : ℝ) (y : Fin 3 → ℝ) (hy : y 0 = c * u * T)
    (hT : T ≠ 0) (hu : 1 + u * Real.tanh ψ ≠ 0) :
    boostX ψ T y 0 / c / boostT ψ T y =
      (u + Real.tanh ψ) / (1 + u * Real.tanh ψ) := by
  have hcne := c_ne
  have hc := (Real.cosh_pos ψ).ne'
  have h5 : boostT ψ T y = Real.cosh ψ * T * (1 + u * Real.tanh ψ) := by
    simp only [boostT, hy, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have h6 : boostX ψ T y 0 = c * (Real.cosh ψ * T * (u + Real.tanh ψ)) := by
    simp only [boostX, Function.update_self, hy, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  rw [h5, h6]
  have : Real.cosh ψ * T * (1 + u * Real.tanh ψ) ≠ 0 := mul_ne_zero (mul_ne_zero hc hT) hu
  field_simp

/-! ### 4. No cloning -/

section NoCloning

/-- The tensor (Kronecker) product of two vectors. -/
def tens {α β : Type*} (x : α → ℝ) (y : β → ℝ) : α × β → ℝ := fun p => x p.1 * y p.2

theorem dot_tens {α β : Type*} [Fintype α] [Fintype β] (x x' : α → ℝ) (y y' : β → ℝ) :
    tens x y ⬝ᵥ tens x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  simp only [dotProduct, tens, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A matrix with `Uᵀ U = 1` keeps inner products. -/
theorem dot_isometry {m : Type*} [Fintype m] [DecidableEq m] (U : Matrix m m ℝ)
    (hU : Uᵀ * U = 1) (u v : m → ℝ) : (U *ᵥ u) ⬝ᵥ (U *ᵥ v) = u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- Two unit vectors have inner product at most `1`. -/
theorem dot_le_one {m : Type*} [Fintype m] (u v : m → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    u ⬝ᵥ v ≤ 1 := by
  have h : ∑ i, (u i - v i) ^ 2 = u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have : 0 ≤ ∑ i, (u i - v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- The tick's space of one copy: the eight links of `CombinedTick`. -/
abbrev W8 := CombinedTick.W8

/-- **No cloning on the links.** Let `U` be any linear map of two copies of the eight-link space
and a junk register `ι` that keeps inner products (`Uᵀ U = 1`: this is what the tick's
orthogonality, `CombinedTick.Vs_orthogonal`, gives to any product or power of ticks,
`tick_pair_isometry`). Let `e`, `a` be unit vectors (the blank and the junk's start). Then `U`
cannot send `x ⊗ e ⊗ a` to `(x ⊗ x) ⊗ g x` for all unit `x`, however the unit junk vectors `g x`
are chosen. Proof: `⟨x, y⟩ = ⟨x, y⟩² ⟨g x, g y⟩`; two unit vectors with `⟨x, y⟩ = 1/2` would
need `⟨g x, g y⟩ = 2 > 1`. Real amplitudes, as the tower's. -/
theorem no_cloning_on_the_links {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ((W8 × W8) × ι) ((W8 × W8) × ι) ℝ) (hU : Uᵀ * U = 1)
    (e : W8 → ℝ) (he : e ⬝ᵥ e = 1) (a : ι → ℝ) (ha : a ⬝ᵥ a = 1)
    (g : (W8 → ℝ) → (ι → ℝ)) (hg : ∀ x, x ⬝ᵥ x = 1 → g x ⬝ᵥ g x = 1) :
    ¬ ∀ x : W8 → ℝ, x ⬝ᵥ x = 1 →
      U *ᵥ tens (tens x e) a = tens (tens x x) (g x) := by
  intro hclone
  let i0 : W8 := Sum.inl 0
  let i1 : W8 := Sum.inl 1
  let x : W8 → ℝ := Pi.single i0 1
  let y : W8 → ℝ := Pi.single i0 (1 / 2) + Pi.single i1 (Real.sqrt 3 / 2)
  have hne : i0 ≠ i1 := by simp [i0, i1]
  have hxx : x ⬝ᵥ x = 1 := by simp [x]
  have hxy : x ⬝ᵥ y = 1 / 2 := by
    simp [x, y, dotProduct_add, hne]
  have hyy : y ⬝ᵥ y = 1 := by
    simp only [y, dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct,
      Pi.add_apply, Pi.single_apply, hne, hne.symm, ite_true, ite_false]
    have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hx := hclone x hxx
  have hy := hclone y hyy
  have h1 := dot_isometry U hU (tens (tens x e) a) (tens (tens y e) a)
  rw [hx, hy] at h1
  simp only [dot_tens] at h1
  rw [hxy, he, ha] at h1
  have hgg := dot_le_one _ _ (hg x hxx) (hg y hyy)
  nlinarith

/-- **The tick's isometry.** With `c_a² + s_a² = 1` the tick `V*` is orthogonal
(`CombinedTick.Vs_orthogonal`), hence so is `V* ⊗ V* ⊗ 1` on two copies and a junk register. -/
theorem tick_pair_isometry {cx sx cy sy cz sz : ℝ} (hx : cx ^ 2 + sx ^ 2 = 1)
    (hy : cy ^ 2 + sy ^ 2 = 1) (hz : cz ^ 2 + sz ^ 2 = 1) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    let V := CombinedTick.Vs cx sx cy sy cz sz
    let U : Matrix ((W8 × W8) × ι) ((W8 × W8) × ι) ℝ := (V ⊗ₖ V) ⊗ₖ (1 : Matrix ι ι ℝ)
    Uᵀ * U = 1 := by
  intro V U
  have ho := (CombinedTick.Vs_orthogonal hx hy hz).2
  show ((V ⊗ₖ V) ⊗ₖ (1 : Matrix ι ι ℝ))ᵀ * ((V ⊗ₖ V) ⊗ₖ (1 : Matrix ι ι ℝ)) = 1
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ho, Matrix.transpose_one, one_mul,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

end NoCloning

/-! ### 5. The finite Weyl relation -/

section Weyl

variable (N : ℕ) [NeZero N]

/-- The shift on a ring of `N` places: `(S f)(x) = f(x + 1)`. -/
def shiftS (f : ZMod N → ℂ) : ZMod N → ℂ := fun x => f (x + 1)

/-- The clock: `(Z f)(x) = e^{2πi x/N} f(x)`. -/
noncomputable def clockZ (f : ZMod N → ℂ) : ZMod N → ℂ := fun x => ZMod.stdAddChar x * f x

/-- The root `w = e^{2πi/N}`. -/
noncomputable def wN : ℂ := ZMod.stdAddChar (1 : ZMod N)

/-- `w = e^{2πi/N}` and `w^N = 1`. -/
theorem weyl_root : wN N = Complex.exp (2 * Real.pi * Complex.I / N) ∧ wN N ^ N = 1 := by
  constructor
  · unfold wN
    have := ZMod.stdAddChar_coe (N := N) 1
    simpa using this
  · unfold wN
    rw [← AddChar.map_nsmul_eq_pow]
    simp

/-- **The Weyl relation on a ring of `N` places:** `S Z = w Z S` (and so `S Z S⁻¹ Z⁻¹ = w`). -/
theorem weyl_relation (f : ZMod N → ℂ) : shiftS N (clockZ N f) = wN N • clockZ N (shiftS N f) := by
  funext x
  simp only [shiftS, clockZ, wN, Pi.smul_apply, smul_eq_mul]
  rw [AddChar.map_add_eq_mul]
  ring

end Weyl

end Physics.SpaceTime.KinematicsOnTheWalk
