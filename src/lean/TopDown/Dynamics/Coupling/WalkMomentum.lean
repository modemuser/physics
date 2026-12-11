import TopDown.Dynamics.Field.TickEnergy

/-!
# The momentum of a walk joined to the field it writes (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-014
**Shows:**
- Formalises top-down statements including B_add_left, B_smul_left, B_neg, B_K_left, B_J_self, move_mom.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Coupling.WalkMomentum

open Finset

/-! ## The abstract setting -/

/-- Fields `A`, amplitudes `V`, a sum over space, a derivative, the kernel of the rule in time, the
pairing of amplitudes at a site, the imaginary unit, the generator of the flip, and the move. -/
structure Setting (A V : Type*) [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V] where
  I : A →ₗ[ℝ] ℝ
  dA : A →+ A
  dA_mul : ∀ a b, dA (a * b) = dA a * b + a * dA b
  I_dA : ∀ a, I (dA a) = 0
  avg : A →+ A
  avg_symm : ∀ a b, I (avg a * b) = I (a * avg b)
  avg_dA : ∀ a, dA (avg a) = avg (dA a)
  B : V → V → A
  B_add : ∀ ψ φ χ, B ψ (φ + χ) = B ψ φ + B ψ χ
  B_smul : ∀ (a : A) ψ φ, B ψ (a • φ) = a * B ψ φ
  B_symm : ∀ ψ φ, B ψ φ = B φ ψ
  J : V →ₗ[A] V
  K : V →ₗ[A] V
  J_anti : ∀ ψ φ, B ψ (J φ) = -B (J ψ) φ
  K_anti : ∀ ψ φ, B ψ (K φ) = -B (K ψ) φ
  K_K : ∀ ψ, K (K ψ) = -ψ
  J_K : ∀ ψ, J (K ψ) = K (J ψ)
  dV : V →+ V
  dV_smul : ∀ (a : A) ψ, dV (a • ψ) = dA a • ψ + a • dV ψ
  dV_J : ∀ ψ, dV (J ψ) = J (dV ψ)
  dV_K : ∀ ψ, dV (K ψ) = K (dV ψ)
  move : V →+ V
  move_dV : ∀ ψ, dV (move ψ) = move (dV ψ)
  move_J : ∀ ψ, J (move ψ) = move (J ψ)
  move_B : ∀ ψ φ, I (B (move ψ) (move φ)) = I (B ψ φ)

variable {A V : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup V] [Module A V]

/-- The body's momentum, `⟨ψ, −i dψ⟩` summed over space. -/
def mom (S : Setting A V) (ψ : V) : ℝ := -S.I (S.B ψ (S.J (S.dV ψ)))

/-- The flip by an angle with cosine `c` and sine `s`. -/
def flip (S : Setting A V) (c s : A) (ψ : V) : V := c • ψ + s • S.K ψ

/-- The flip overlap at each site: the expectation of the generator of the flip. -/
def ov (S : Setting A V) (ψ : V) : A := S.B ψ (S.J (S.K ψ))

/-- The field's momentum between two successive field values. -/
noncomputable def Pf (S : Setting A V) (g : ℝ) (U₁ U₂ : A) : ℝ := -(1 / (2 * g)) * S.I (U₂ * S.dA U₁)

lemma B_add_left (S : Setting A V) (ψ φ χ : V) : S.B (ψ + φ) χ = S.B ψ χ + S.B φ χ := by
  rw [S.B_symm, S.B_add, S.B_symm χ ψ, S.B_symm χ φ]

lemma B_smul_left (S : Setting A V) (a : A) (ψ φ : V) : S.B (a • ψ) φ = a * S.B ψ φ := by
  rw [S.B_symm, S.B_smul, S.B_symm]

lemma B_neg (S : Setting A V) (ψ φ : V) : S.B ψ (-φ) = -S.B ψ φ := by
  have := S.B_smul (-1) ψ φ
  rwa [neg_one_smul, neg_one_mul] at this

lemma B_K_left (S : Setting A V) (ψ χ : V) : S.B (S.K ψ) χ = -S.B ψ (S.K χ) := by
  rw [S.K_anti, neg_neg]

lemma B_J_self (S : Setting A V) (φ : V) : S.B φ (S.J φ) = 0 := by
  have h : S.B φ (S.J φ) = -S.B φ (S.J φ) := by
    calc S.B φ (S.J φ) = -S.B (S.J φ) φ := S.J_anti φ φ
      _ = -S.B φ (S.J φ) := by rw [S.B_symm]
  have h2 : (2 : ℝ) • S.B φ (S.J φ) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  have h3 := congrArg (fun y => (1 / 2 : ℝ) • y) h2
  simpa [smul_smul] using h3

/-- **The move does not change the body's momentum.** -/
theorem move_mom (S : Setting A V) (ψ : V) : mom S (S.move ψ) = mom S ψ := by
  unfold mom
  rw [S.move_dV, S.move_J, S.move_B]

/-- **The flip changes the body's momentum by minus the derivative of the angle times the flip
overlap, summed over space.** -/
theorem flip_mom (S : Setting A V) (c s : A) (h : c * c + s * s = 1) (ψ : V) :
    mom S (flip S c s ψ) = mom S ψ - S.I ((c * S.dA s - s * S.dA c) * ov S ψ) := by
  have a1 : S.B ψ (S.J ψ) = 0 := B_J_self S ψ
  have a2 : S.B (S.K ψ) (S.J ψ) = -S.B ψ (S.J (S.K ψ)) := by rw [B_K_left, ← S.J_K]
  have a3 : S.B (S.K ψ) (S.J (S.dV ψ)) = -S.B ψ (S.J (S.K (S.dV ψ))) := by rw [B_K_left, ← S.J_K]
  have a4 : S.B (S.K ψ) (S.J (S.K ψ)) = 0 := by
    rw [B_K_left, S.J_K, S.K_K, B_neg, neg_neg, a1]
  have a5 : S.B (S.K ψ) (S.J (S.K (S.dV ψ))) = S.B ψ (S.J (S.dV ψ)) := by
    rw [B_K_left, S.J_K, S.K_K, B_neg, neg_neg]
  have key : S.B (flip S c s ψ) (S.J (S.dV (flip S c s ψ)))
      = S.B ψ (S.J (S.dV ψ)) + (c * S.dA s - s * S.dA c) * ov S ψ := by
    unfold flip ov
    simp only [map_add, map_smul, S.dV_smul, S.dV_K, B_add_left, S.B_add, S.B_smul, B_smul_left]
    rw [a1, a2, a3, a4, a5]
    linear_combination (S.B ψ (S.J (S.dV ψ))) * h
  unfold mom
  rw [key, map_add]
  ring

lemma I_anti (S : Setting A V) (a b : A) : S.I (a * S.dA b) = -S.I (S.dA a * b) := by
  have h := S.I_dA (a * b)
  rw [S.dA_mul, map_add] at h
  linarith

lemma I_avg_d (S : Setting A V) (U : A) : S.I (S.avg U * S.dA U) = 0 := by
  have h : S.I (S.avg U * S.dA U) = -S.I (S.avg U * S.dA U) := by
    calc S.I (S.avg U * S.dA U) = -S.I (S.dA (S.avg U) * U) := I_anti S _ _
      _ = -S.I (S.avg (S.dA U) * U) := by rw [S.avg_dA]
      _ = -S.I (S.dA U * S.avg U) := by rw [S.avg_symm]
      _ = -S.I (S.avg U * S.dA U) := by rw [mul_comm]
  linarith

/-- **One step of the rule in time changes the field's momentum by `−I(s·dU)`**, for any source. -/
theorem field_mom (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ src : A}
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • src) :
    Pf S g U₁ U₂ - Pf S g U₀ U₁ = -S.I (src * S.dA U₁) := by
  unfold Pf
  have e1 : S.I (U₁ * S.dA U₀) = -S.I (U₀ * S.dA U₁) := by rw [I_anti, mul_comm]
  have e2 : S.I (U₂ * S.dA U₁) + S.I (U₀ * S.dA U₁) = 2 * g * S.I (src * S.dA U₁) := by
    rw [← map_add, ← add_mul, h, add_mul, add_mul, map_add, map_add, I_avg_d, smul_mul_assoc,
      map_smul, smul_eq_mul]
    ring
  rw [e1]
  field_simp
  linear_combination -e2

/-- **The momentum of the joined system.** If at every step every body writes minus the slope of its
flip angle in the field times its flip overlap (read after the move), then the momenta of the bodies
after the step, plus the field's momentum counted between the field values on either side of the
step, equal the same sum one step before. `a i` is the slope of body `i`'s angle in the field:
`hchain` is the chain rule for an angle that is a function of the field. -/
theorem loop_momentum (S : Setting A V) {ι : Type*} (bodies : Finset ι) (ψ ψ' : ι → V)
    (c s a : ι → A) (U₀ U₁ U₂ : A) (g : ℝ) (hg : g ≠ 0)
    (hunit : ∀ i ∈ bodies, c i * c i + s i * s i = 1)
    (hchain : ∀ i ∈ bodies, c i * S.dA (s i) - s i * S.dA (c i) = a i * S.dA U₁)
    (hwalk : ∀ i ∈ bodies, ψ' i = flip S (c i) (s i) (S.move (ψ i)))
    (hfield : U₂ + U₀ = S.avg U₁ + S.avg U₁
      + (2 * g) • ∑ i ∈ bodies, -(a i * ov S (S.move (ψ i)))) :
    ∑ i ∈ bodies, mom S (ψ' i) + Pf S g U₁ U₂ = ∑ i ∈ bodies, mom S (ψ i) + Pf S g U₀ U₁ := by
  have hb : ∀ i ∈ bodies,
      mom S (ψ' i) = mom S (ψ i) - S.I (a i * S.dA U₁ * ov S (S.move (ψ i))) := by
    intro i hi
    rw [hwalk i hi, flip_mom S _ _ (hunit i hi), hchain i hi, move_mom]
  have hf := field_mom S g hg hfield
  have e : S.I ((∑ i ∈ bodies, -(a i * ov S (S.move (ψ i)))) * S.dA U₁)
      = -∑ i ∈ bodies, S.I (a i * S.dA U₁ * ov S (S.move (ψ i))) := by
    rw [sum_mul, map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_neg]
    congr 1
    ring
  rw [sum_congr rfl hb, sum_sub_distrib]
  rw [e] at hf
  linarith

/-! ## A body that reads the arriving field -/

/-- The field's momentum counted through the mean over the neighbours. -/
noncomputable def Pfa (S : Setting A V) (g : ℝ) (U₁ U₂ : A) : ℝ :=
  -(1 / (2 * g)) * S.I (U₂ * S.dA (S.avg U₁))

lemma I_self_d (S : Setting A V) (a : A) : S.I (a * S.dA a) = 0 := by
  have h := I_anti S a a
  rw [mul_comm (S.dA a) a] at h
  linarith

/-- **One step of the rule in time changes the field's momentum, counted through the mean, by
`−I(s·d(avg U))`**, for any source. -/
theorem field_mom_arriving (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ src : A}
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • src) :
    Pfa S g U₁ U₂ - Pfa S g U₀ U₁ = -S.I (src * S.dA (S.avg U₁)) := by
  unfold Pfa
  have e1 : S.I (U₁ * S.dA (S.avg U₀)) = -S.I (U₀ * S.dA (S.avg U₁)) := by
    calc S.I (U₁ * S.dA (S.avg U₀)) = S.I (S.avg (S.dA U₀) * U₁) := by rw [S.avg_dA, mul_comm]
      _ = S.I (S.dA U₀ * S.avg U₁) := S.avg_symm _ _
      _ = S.I (S.avg U₁ * S.dA U₀) := by rw [mul_comm]
      _ = -S.I (S.dA (S.avg U₁) * U₀) := I_anti S _ _
      _ = -S.I (U₀ * S.dA (S.avg U₁)) := by rw [mul_comm]
  have e2 : S.I (U₂ * S.dA (S.avg U₁)) + S.I (U₀ * S.dA (S.avg U₁))
      = 2 * g * S.I (src * S.dA (S.avg U₁)) := by
    rw [← map_add, ← add_mul, h, add_mul, add_mul, map_add, map_add, I_self_d, smul_mul_assoc,
      map_smul, smul_eq_mul]
    ring
  rw [e1]
  field_simp
  linear_combination -e2

/-- **The momentum of the joined system when the bodies read the arriving field.** The flip angle of
every body is a function of `avg U₁` (`hchain`), and the body writes minus the slope of that angle
times its flip overlap. Then the momenta of the bodies after the step, plus the field's momentum
counted through the mean, equal the same sum one step before. -/
theorem loop_momentum_arriving (S : Setting A V) {ι : Type*} (bodies : Finset ι) (ψ ψ' : ι → V)
    (c s a : ι → A) (U₀ U₁ U₂ : A) (g : ℝ) (hg : g ≠ 0)
    (hunit : ∀ i ∈ bodies, c i * c i + s i * s i = 1)
    (hchain : ∀ i ∈ bodies, c i * S.dA (s i) - s i * S.dA (c i) = a i * S.dA (S.avg U₁))
    (hwalk : ∀ i ∈ bodies, ψ' i = flip S (c i) (s i) (S.move (ψ i)))
    (hfield : U₂ + U₀ = S.avg U₁ + S.avg U₁
      + (2 * g) • ∑ i ∈ bodies, -(a i * ov S (S.move (ψ i)))) :
    ∑ i ∈ bodies, mom S (ψ' i) + Pfa S g U₁ U₂ = ∑ i ∈ bodies, mom S (ψ i) + Pfa S g U₀ U₁ := by
  have hb : ∀ i ∈ bodies,
      mom S (ψ' i) = mom S (ψ i) - S.I (a i * S.dA (S.avg U₁) * ov S (S.move (ψ i))) := by
    intro i hi
    rw [hwalk i hi, flip_mom S _ _ (hunit i hi), hchain i hi, move_mom]
  have hf := field_mom_arriving S g hg hfield
  have e : S.I ((∑ i ∈ bodies, -(a i * ov S (S.move (ψ i)))) * S.dA (S.avg U₁))
      = -∑ i ∈ bodies, S.I (a i * S.dA (S.avg U₁) * ov S (S.move (ψ i))) := by
    rw [sum_mul, map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_neg]
    congr 1
    ring
  rw [sum_congr rfl hb, sum_sub_distrib]
  rw [e] at hf
  linarith

/-! ## The energy of the field -/

/-- The field's energy between two successive field values,
`(1/4g)·I(U(t+1)² + U(t)² − 2·U(t+1)·avg U(t))`. For smooth fields it is `(1/4g)(U_t² + |∇U|²)`
summed over space: the energy that goes with the momentum `Pf`. -/
noncomputable def Ef (S : Setting A V) (g : ℝ) (U₁ U₂ : A) : ℝ :=
  (1 / (4 * g)) * S.I (U₂ * U₂ + U₁ * U₁ - (U₂ * S.avg U₁ + U₂ * S.avg U₁))

/-- **One step of the rule in time changes the field's energy by the work of the sources**,
`½·I(s(t)·(U(t+1) − U(t−1)))`, for any source. With no source the energy is kept. -/
theorem field_energy (S : Setting A V) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ src : A}
    (h : U₂ + U₀ = S.avg U₁ + S.avg U₁ + (2 * g) • src) :
    Ef S g U₁ U₂ - Ef S g U₀ U₁ = (1 / 2) * S.I (src * (U₂ - U₀)) := by
  unfold Ef
  have e1 : S.I (U₁ * S.avg U₀) = S.I (U₀ * S.avg U₁) := by
    rw [mul_comm, S.avg_symm]
  have h' : U₂ + U₀ - (S.avg U₁ + S.avg U₁) = (2 * g) • src := by rw [h]; abel
  have r : S.I ((U₂ - U₀) * (U₂ + U₀ - (S.avg U₁ + S.avg U₁)))
      = S.I (U₂ * U₂) - S.I (U₀ * U₀) - (S.I (U₂ * S.avg U₁) + S.I (U₂ * S.avg U₁))
        + (S.I (U₀ * S.avg U₁) + S.I (U₀ * S.avg U₁)) := by
    rw [show (U₂ - U₀) * (U₂ + U₀ - (S.avg U₁ + S.avg U₁))
        = U₂ * U₂ - U₀ * U₀ - (U₂ * S.avg U₁ + U₂ * S.avg U₁) + (U₀ * S.avg U₁ + U₀ * S.avg U₁) by ring]
    simp only [map_sub, map_add]
  have w : S.I ((U₂ - U₀) * (U₂ + U₀ - (S.avg U₁ + S.avg U₁))) = 2 * g * S.I (src * (U₂ - U₀)) := by
    rw [h', mul_smul_comm, map_smul, smul_eq_mul, mul_comm (U₂ - U₀) src]
  rw [r] at w
  simp only [map_sub, map_add]
  rw [e1]
  field_simp
  linarith

/-! ## The field's half on the lattice itself -/

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Field.WaveEnergyBound TopDown.Dynamics.Field.TickEnergy

noncomputable section

/-- The central difference along a lattice vector. -/
def Dc (e : Z3) (f : Z3 → ℝ) (x : Z3) : ℝ := (f (x + e) - f (x - e)) / 2

/-- `∑ₓ f·Dc g`. -/
def Q (e : Z3) (f g : Z3 → ℝ) : ℝ := ∑' x, f x * Dc e g x

lemma fs_Dc (e : Z3) {f : Z3 → ℝ} (hf : FS f) : FS (Dc e f) := by
  have h : Dc e f = (1 / 2 : ℝ) • ((fun x => f (x + e)) - fun x => f (x + -e)) := by
    funext x; simp only [Dc, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sub_eq_add_neg x e]; ring
  rw [h]
  exact ((hf.shift e).sub (hf.shift (-e))).smul _

lemma Q_eq (e : Z3) {f : Z3 → ℝ} (hf : FS f) (g : Z3 → ℝ) :
    Q e f g = (cor e f g - cor (-e) f g) / 2 := by
  unfold Q Dc cor
  have h : ∀ x, f x * ((g (x + e) - g (x - e)) / 2) = (f x * g (x + e) - f x * g (x + -e)) / 2 := by
    intro x; rw [sub_eq_add_neg x e]; ring
  simp_rw [h]
  rw [tsum_div_const, Summable.tsum_sub (hf.mul_left _).summable (hf.mul_left _).summable]

/-- The central difference is antisymmetric under the sum over the lattice. -/
lemma Q_anti (e : Z3) {f g : Z3 → ℝ} (hf : FS f) (hg : FS g) : Q e g f = -Q e f g := by
  rw [Q_eq e hg, Q_eq e hf]
  have h1 : cor (-e) g f = cor e f g := cor_neg e f g
  have h2 : cor e g f = cor (-e) f g := by
    have := cor_neg (-e) f g
    rwa [neg_neg] at this
  rw [h1, h2]; ring

lemma avg_Dc (e : Z3) (f : Z3 → ℝ) (x : Z3) : avg (Dc e f) x = Dc e (avg f) x := by
  unfold avg Dc
  have h1 : ∀ d, f (x + d + e) = f (x + e + d) := fun d => by rw [add_right_comm]
  have h2 : ∀ d, f (x + d - e) = f (x - e + d) := fun d => by rw [add_sub_right_comm]
  simp_rw [h1, h2]
  rw [← sum_div, sum_sub_distrib]
  ring

lemma Q_avg (e : Z3) {U : Z3 → ℝ} (hU : FS U) : Q e (avg U) U = 0 := by
  have h : Q e (avg U) U = -Q e (avg U) U := by
    calc Q e (avg U) U = Ba (Dc e U) U := by
          unfold Q Ba; exact tsum_congr fun x => mul_comm _ _
      _ = Ba U (Dc e U) := Ba_comm (fs_Dc e hU) hU
      _ = Q e U (avg U) := by
          unfold Q Ba; exact tsum_congr fun x => by rw [avg_Dc]
      _ = -Q e (avg U) U := Q_anti e (fs_avg hU) hU
  linarith

/-- **The field's momentum on the lattice.** For fields that vanish outside finitely many sites and
any source `s`, if `U₂ + U₀ = 2·avg U₁ + 2g·s` at every site, then `−(1/2g)·∑ₓ U(t+1)·Dc U(t)`
changes by `−∑ₓ s·Dc U₁` in the step. `Dc e` is the central difference along any lattice vector. -/
theorem field_momentum_lattice (e : Z3) (g : ℝ) (hg : g ≠ 0) {U₀ U₁ U₂ s : Z3 → ℝ}
    (h0 : FS U₀) (h1 : FS U₁) (hs : FS s)
    (h : ∀ x, U₂ x + U₀ x = 2 * avg U₁ x + 2 * g * s x) :
    -(1 / (2 * g)) * Q e U₂ U₁ - -(1 / (2 * g)) * Q e U₁ U₀ = -Q e s U₁ := by
  have e1 : Q e U₁ U₀ = -Q e U₀ U₁ := Q_anti e h0 h1
  have e2 : Q e U₂ U₁ = 2 * Q e (avg U₁) U₁ + 2 * g * Q e s U₁ - Q e U₀ U₁ := by
    unfold Q
    have hx : ∀ x, U₂ x * Dc e U₁ x
        = 2 * (avg U₁ x * Dc e U₁ x) + 2 * g * (s x * Dc e U₁ x) - U₀ x * Dc e U₁ x := by
      intro x
      have := h x
      have h2 : U₂ x = 2 * avg U₁ x + 2 * g * s x - U₀ x := by linarith
      rw [h2]; ring
    simp_rw [hx]
    have sa := ((fs_avg h1).mul_left (Dc e U₁)).summable
    have ss := (hs.mul_left (Dc e U₁)).summable
    have s0 := (h0.mul_left (Dc e U₁)).summable
    rw [Summable.tsum_sub ((sa.mul_left 2).add (ss.mul_left (2 * g))) s0,
      Summable.tsum_add (sa.mul_left 2) (ss.mul_left (2 * g)), tsum_mul_left, tsum_mul_left]
  rw [e1, e2, Q_avg e h1]
  field_simp
  ring

end

end TopDown.Dynamics.Coupling.WalkMomentum
