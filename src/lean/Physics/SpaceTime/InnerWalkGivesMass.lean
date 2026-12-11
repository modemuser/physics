import Mathlib
import Physics.E8.Basic

/-!
# The inner scattering walk has a two-line moving block, and the controlled meeting gives `cos ω = Θ cos φ`

**Records:** CRY-638
**Shows:**
- **Shown (exact algebra; run 1661's statements, checked numerically at 1e-15 on A2's 6 roots before they were written).** *Part 1, for ANY finite set `ι` of links with a reversal `rev` (an involution) and phases `d : ι → ℂ` with `d (rev i) = conj (d i)`, `d i * conj (d i) = 1`* (for roots `e`: `d_e = e^{i ξ·e}`, `-e`.
- `S_mul_S`, `Rev_mul_Rev`, `A_mul_Ainv`, `Ainv_mul_A`, `Ainv_eq_conjTranspose`: `S S = 1`, `Rev Rev = 1`, `A` is unitary with inverse `Aᴴ`; `S u = u` (`S_mulVec_one`); `Rev D Rev = D⁻¹` (`Rev_D_Rev`).
- `theta_real`: `Θ` is real (`conj Θ = Θ`), from the pairing.
- `A_u`, `A_w`, `Ainv_u`, `Ainv_w`: `A u = w`, `A w = 2Θ w - u`, `A⁻¹ u = 2Θ u - w`, `A⁻¹ w = u`.
- `moving_pair`: `(A + A⁻¹) u = 2Θ u`, `(A + A⁻¹) w = 2Θ w`: on `span{u, w}` the walk has trace `2Θ`, determinant 1, so `cos μ = Θ`.
**Does not show:**
- That the meeting IS this controlled step `e^{-iM ⊗ X}(1 ⊗ U0)` is PUT IN (run 1661's put-ins: the 240 roots as inner labels, reverse arrival, Grover coin, the coupling, the swap `X`).
- That the model's tick has such an `X` is `MeetingGivesMass.pair_mass` / `RightHandIsBackward`; not repeated here.
- The flat-band count 119 + 119 (trace of `Rev D` is zero: fixed-point free) is numerics, as are Θ's tables on the quotients `Q(E8)/N`, the zero set of Θ and the small-`ξ` law `μ = |ξ|/2` (needs `Σ_e (ξ·e)² = 60|ξ|²` over the 240 roots, not done here: no E8 root list is used).
- The Kronecker-product form `A ⊗ Π₊ + A⁻¹ ⊗ Π₋` is covered by taking `R` to be a matrix algebra over the product index type; no separate statement.
**Rests on:** none (mathematics only)
-/

namespace Physics.SpaceTime.InnerWalkGivesMass

open Matrix

/-! ### 1. The inner walk -/

section Walk

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The permutation matrix of `rev`: `(Rev v) i = v (rev i)`. -/
def Rev (rev : ι → ι) : Matrix ι ι ℂ := Matrix.of fun i j => if j = rev i then 1 else 0

/-- `S = (2/q) J - 1`. -/
noncomputable def Sm (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  (2 / (Fintype.card ι : ℂ)) • (Matrix.of fun _ _ => (1 : ℂ)) - 1

/-- `A = Rev D S`. -/
noncomputable def Aw (rev : ι → ι) (d : ι → ℂ) : Matrix ι ι ℂ :=
  Rev rev * diagonal d * Sm ι

/-- `A⁻¹ = S D⁻¹ Rev`, with `D⁻¹ = diag (d ∘ rev)`. -/
noncomputable def Awi (rev : ι → ι) (d : ι → ℂ) : Matrix ι ι ℂ :=
  Sm ι * diagonal (fun i => d (rev i)) * Rev rev

/-- The uniform vector. -/
def uvec (ι : Type*) : ι → ℂ := fun _ => 1

/-- `w = D⁻¹ u`. -/
def wvec (rev : ι → ι) (d : ι → ℂ) : ι → ℂ := fun i => d (rev i)

/-- `Θ = (1/q) Σ d i`. -/
noncomputable def Theta (d : ι → ℂ) : ℂ := (∑ i, d i) / (Fintype.card ι : ℂ)

theorem mat_ext (M N : Matrix ι ι ℂ) (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem Rev_mulVec (rev : ι → ι) (v : ι → ℂ) : Rev rev *ᵥ v = fun i => v (rev i) := by
  ext i
  simp [Rev, Matrix.mulVec, dotProduct]

theorem Sm_mulVec (v : ι → ℂ) :
    Sm ι *ᵥ v = (2 / (Fintype.card ι : ℂ) * ∑ i, v i) • uvec ι - v := by
  have hJ : (Matrix.of fun (_ : ι) (_ : ι) => (1 : ℂ)) *ᵥ v = (∑ i, v i) • uvec ι := by
    ext i; simp [Matrix.mulVec, dotProduct, uvec]
  rw [Sm, Matrix.sub_mulVec, Matrix.smul_mulVec, hJ, one_mulVec, smul_smul]

theorem diag_mulVec (f v : ι → ℂ) : diagonal f *ᵥ v = fun i => f i * v i := by
  ext i; simp [Matrix.mulVec_diagonal]

theorem sum_Sm (v : ι → ℂ) (hq : (Fintype.card ι : ℂ) ≠ 0) :
    ∑ i, (Sm ι *ᵥ v) i = ∑ i, v i := by
  rw [Sm_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, uvec, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem Sm_mul_Sm (hq : (Fintype.card ι : ℂ) ≠ 0) : Sm ι * Sm ι = 1 := by
  apply mat_ext
  intro v
  rw [← Matrix.mulVec_mulVec, Sm_mulVec (Sm ι *ᵥ v), sum_Sm v hq, Sm_mulVec v]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, uvec, smul_eq_mul, mul_one, one_mulVec]
  ring

theorem Rev_mul_Rev (rev : ι → ι) (hrev : ∀ i, rev (rev i) = i) : Rev rev * Rev rev = 1 := by
  apply mat_ext
  intro v
  rw [← Matrix.mulVec_mulVec, Rev_mulVec, Rev_mulVec, one_mulVec]
  ext i; simp [hrev]

theorem Rev_D_Rev (rev : ι → ι) (hrev : ∀ i, rev (rev i) = i) (d : ι → ℂ) :
    Rev rev * diagonal d * Rev rev = diagonal (fun i => d (rev i)) := by
  apply mat_ext
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Rev_mulVec, diag_mulVec, Rev_mulVec,
    diag_mulVec]
  ext i; simp [hrev]

/-! #### The pairing hypotheses and the two-line structure -/

theorem card_ne (hcard : 0 < Fintype.card ι) : (Fintype.card ι : ℂ) ≠ 0 := by
  exact_mod_cast hcard.ne'

theorem sum_rev (rev : ι → ι) (hrev : ∀ i, rev (rev i) = i) (f : ι → ℂ) :
    ∑ i, f (rev i) = ∑ i, f i :=
  Equiv.sum_comp (Function.Involutive.toPerm rev hrev) f

/-- `Θ` is real: `conj Θ = Θ`, from `d (rev i) = conj (d i)`. -/
theorem theta_real (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hc : ∀ i, d (rev i) = star (d i)) : star (Theta d) = Theta d := by
  have h1 : star (∑ i, d i) = ∑ i, d i := by
    rw [star_sum]
    have : ∀ i, star (d i) = d (rev i) := fun i => (hc i).symm
    simp only [this]
    exact sum_rev rev hrev d
  unfold Theta
  rw [star_div₀, h1]
  congr 1
  simp

theorem S_u (hq : (Fintype.card ι : ℂ) ≠ 0) : Sm ι *ᵥ uvec ι = uvec ι := by
  rw [Sm_mulVec]
  ext i
  simp [uvec]
  field_simp
  ring

theorem sum_w (rev : ι → ι) (hrev : ∀ i, rev (rev i) = i) (d : ι → ℂ) :
    ∑ i, wvec rev d i = ∑ i, d i := sum_rev rev hrev d

theorem S_w (rev : ι → ι) (hrev : ∀ i, rev (rev i) = i) (d : ι → ℂ)
    (hq : (Fintype.card ι : ℂ) ≠ 0) :
    Sm ι *ᵥ wvec rev d = (2 * Theta d) • uvec ι - wvec rev d := by
  rw [Sm_mulVec, sum_w rev hrev]
  unfold Theta
  congr 1
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem diag_mul_diag_inv (rev : ι → ι) (d : ι → ℂ) (hd : ∀ i, d i * d (rev i) = 1) :
    diagonal d * diagonal (fun i => d (rev i)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i; exact hd i

theorem diag_inv_mul_diag (rev : ι → ι) (d : ι → ℂ) (hd : ∀ i, d i * d (rev i) = 1) :
    diagonal (fun i => d (rev i)) * diagonal d = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i; rw [mul_comm]; exact hd i

/-- `A` is unitary: `A A⁻¹ = 1`. -/
theorem A_mul_Ainv (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hd : ∀ i, d i * d (rev i) = 1) (hq : (Fintype.card ι : ℂ) ≠ 0) :
    Aw rev d * Awi rev d = 1 := by
  unfold Aw Awi
  calc Rev rev * diagonal d * Sm ι * (Sm ι * diagonal (fun i => d (rev i)) * Rev rev)
      = Rev rev * diagonal d * (Sm ι * Sm ι) * diagonal (fun i => d (rev i)) * Rev rev := by
        simp only [mul_assoc]
    _ = 1 := by
        rw [Sm_mul_Sm hq, mul_one, mul_assoc (Rev rev), diag_mul_diag_inv rev d hd, mul_one,
          Rev_mul_Rev rev hrev]

theorem Ainv_mul_A (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hd : ∀ i, d i * d (rev i) = 1) (hq : (Fintype.card ι : ℂ) ≠ 0) :
    Awi rev d * Aw rev d = 1 := by
  unfold Aw Awi
  calc Sm ι * diagonal (fun i => d (rev i)) * Rev rev * (Rev rev * diagonal d * Sm ι)
      = Sm ι * diagonal (fun i => d (rev i)) * (Rev rev * Rev rev) * diagonal d * Sm ι := by
        simp only [mul_assoc]
    _ = 1 := by
        rw [Rev_mul_Rev rev hrev, mul_one, mul_assoc (Sm ι), diag_inv_mul_diag rev d hd, mul_one,
          Sm_mul_Sm hq]

/-- `A⁻¹ = Aᴴ` (so `A` is unitary in the usual sense). -/
theorem Ainv_eq_conjTranspose (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hc : ∀ i, d (rev i) = star (d i)) : (Aw rev d)ᴴ = Awi rev d := by
  have hS : (Sm ι)ᴴ = Sm ι := by
    ext i j
    simp [Sm, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  have hR : (Rev rev)ᴴ = Rev rev := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Rev, Matrix.of_apply]
    by_cases h : j = rev i
    · have : i = rev j := by rw [h, hrev]
      rw [if_pos this, if_pos h]; simp
    · have : ¬ i = rev j := fun h' => h (by rw [h', hrev])
      rw [if_neg this, if_neg h]; simp
  have hD : (diagonal d)ᴴ = diagonal (fun i => d (rev i)) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [hc i]
  unfold Aw Awi
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hR, hD, mul_assoc]

theorem A_u (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hq : (Fintype.card ι : ℂ) ≠ 0) : Aw rev d *ᵥ uvec ι = wvec rev d := by
  unfold Aw
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, S_u hq, diag_mulVec, Rev_mulVec]
  ext i; simp [wvec, uvec]

theorem A_w (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hd : ∀ i, d i * d (rev i) = 1) (hq : (Fintype.card ι : ℂ) ≠ 0) :
    Aw rev d *ᵥ wvec rev d = (2 * Theta d) • wvec rev d - uvec ι := by
  unfold Aw
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, S_w rev hrev d hq, diag_mulVec,
    Rev_mulVec]
  ext i
  have := hd (rev i)
  rw [hrev] at this
  simp only [wvec, uvec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hrev]
  linear_combination (-1 : ℂ) * this

theorem Ainv_u (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hq : (Fintype.card ι : ℂ) ≠ 0) :
    Awi rev d *ᵥ uvec ι = (2 * Theta d) • uvec ι - wvec rev d := by
  unfold Awi
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Rev_mulVec, diag_mulVec]
  have : (fun i => d (rev i) * uvec ι (rev i)) = wvec rev d := by
    ext i; simp [wvec, uvec]
  rw [this, S_w rev hrev d hq]

theorem Ainv_w (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hd : ∀ i, d i * d (rev i) = 1) (hq : (Fintype.card ι : ℂ) ≠ 0) :
    Awi rev d *ᵥ wvec rev d = uvec ι := by
  unfold Awi
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Rev_mulVec, diag_mulVec]
  have : (fun i => d (rev i) * wvec rev d (rev i)) = uvec ι := by
    ext i
    have := hd (rev i)
    rw [hrev] at this
    simp only [wvec, uvec, hrev]
    linear_combination this
  rw [this, S_u hq]

/-- **The moving pair.** `(A + A⁻¹)` acts as `2Θ` on `u` and on `w = D⁻¹ u`:
on `span{u, w}` the walk has trace `2Θ` and determinant 1, so `cos μ = Θ`. -/
theorem moving_pair (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hd : ∀ i, d i * d (rev i) = 1) (hq : (Fintype.card ι : ℂ) ≠ 0) :
    (Aw rev d + Awi rev d) *ᵥ uvec ι = (2 * Theta d) • uvec ι ∧
    (Aw rev d + Awi rev d) *ᵥ wvec rev d = (2 * Theta d) • wvec rev d := by
  constructor
  · rw [Matrix.add_mulVec, A_u rev d hrev hq, Ainv_u rev d hrev hq]; abel
  · rw [Matrix.add_mulVec, A_w rev d hrev hd hq, Ainv_w rev d hrev hd hq]; abel

/-! #### The flat states -/

/-- `Rev D` is an involution (from the pairing alone; no unit-modulus needed beyond it). -/
theorem RevD_sq (rev : ι → ι) (d : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hd : ∀ i, d i * d (rev i) = 1) :
    (Rev rev * diagonal d) * (Rev rev * diagonal d) = 1 := by
  apply mat_ext
  intro v
  simp only [← Matrix.mulVec_mulVec, diag_mulVec, Rev_mulVec, one_mulVec]
  ext i
  have := hd (rev i)
  rw [hrev] at this
  simp only [hrev]
  linear_combination (v i) * this

/-- On vectors with `Σ v = 0`: `S v = -v`, so `A v = - Rev D v`. -/
theorem flat_A (rev : ι → ι) (d v : ι → ℂ) (hv : ∑ i, v i = 0) :
    Aw rev d *ᵥ v = -((Rev rev * diagonal d) *ᵥ v) := by
  unfold Aw
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Sm_mulVec, hv]
  simp only [mul_zero, zero_smul, zero_sub, Matrix.mulVec_neg]

/-- If also `Σ d v = 0` (`v ⟂ u` and `v ⟂ w`): `A² v = v`. -/
theorem flat_A_sq (rev : ι → ι) (d v : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hd : ∀ i, d i * d (rev i) = 1) (hv : ∑ i, v i = 0) (hdv : ∑ i, d i * v i = 0) :
    Aw rev d *ᵥ (Aw rev d *ᵥ v) = v := by
  have hQ : ∑ i, ((Rev rev * diagonal d) *ᵥ v) i = 0 := by
    rw [← Matrix.mulVec_mulVec, diag_mulVec, Rev_mulVec]
    simp only
    rw [sum_rev rev hrev (fun i => d i * v i)]
    exact hdv
  rw [flat_A rev d v hv, Matrix.mulVec_neg, flat_A rev d _ hQ, neg_neg,
    Matrix.mulVec_mulVec, RevD_sq rev d hrev hd, one_mulVec]

/-- The flat subspace `{Σ v = 0, Σ d v = 0}` is `A`-invariant. -/
theorem flat_invariant (rev : ι → ι) (d v : ι → ℂ) (hrev : ∀ i, rev (rev i) = i)
    (hd : ∀ i, d i * d (rev i) = 1) (hv : ∑ i, v i = 0) (hdv : ∑ i, d i * v i = 0) :
    ∑ i, (Aw rev d *ᵥ v) i = 0 ∧ ∑ i, d i * (Aw rev d *ᵥ v) i = 0 := by
  rw [flat_A rev d v hv]
  have e : (Rev rev * diagonal d) *ᵥ v = fun i => d (rev i) * v (rev i) := by
    rw [← Matrix.mulVec_mulVec, diag_mulVec, Rev_mulVec]
  rw [e]
  constructor
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    rw [sum_rev rev hrev (fun i => d i * v i), hdv, neg_zero]
  · have : ∀ i, d i * -(d (rev i) * v (rev i)) = -(v (rev i)) := by
      intro i
      have := hd i
      linear_combination (-(v (rev i))) * this
    simp only [Pi.neg_apply, this, Finset.sum_neg_distrib]
    rw [sum_rev rev hrev v, hv, neg_zero]

end Walk

/-! ### 2. The controlled meeting -/

section Meeting

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `π₊ = (1 + x)/2`. -/
noncomputable def pP (x : R) : R := (1 / 2 : ℂ) • (1 + x)
/-- `π₋ = (1 - x)/2`. -/
noncomputable def pM (x : R) : R := (1 / 2 : ℂ) • (1 - x)

theorem pP_pM_facts (x : R) (hx : x * x = 1) :
    pP x * pP x = pP x ∧ pM x * pM x = pM x ∧ pP x * pM x = 0 ∧ pM x * pP x = 0 ∧
    pP x + pM x = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [pP, pM, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      hx]
    module

/-- **The controlled meeting.** `W = (a π₊ + a' π₋) u` has inverse `W' = u' (a' π₊ + a π₋)` and
`W + W' = ((a + a')/2)(u + u')`. -/
theorem controlled_meeting (x u u' a a' : R) (hx : x * x = 1) (hu : u * u' = 1)
    (hu' : u' * u = 1) (hxu : x * u * x = u') (haa : a * a' = 1) (ha'a : a' * a = 1)
    (hax : a * x = x * a) (hau : a * u = u * a) (hau' : a * u' = u' * a)
    (ha'x : a' * x = x * a') (ha'u : a' * u = u * a') (ha'u' : a' * u' = u' * a') :
    ((a * pP x + a' * pM x) * u) * (u' * (a' * pP x + a * pM x)) = 1 ∧
    (u' * (a' * pP x + a * pM x)) * ((a * pP x + a' * pM x) * u) = 1 ∧
    (a * pP x + a' * pM x) * u + u' * (a' * pP x + a * pM x) =
      (1 / 2 : ℂ) • ((a + a') * (u + u')) := by
  obtain ⟨hPP, hMM, hPM, hMP, hPMs⟩ := pP_pM_facts x hx
  -- a, a' commute with the projectors
  have cP : ∀ c : R, c * x = x * c → c * pP x = pP x * c := by
    intro c h
    simp only [pP, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, h]
  have cM : ∀ c : R, c * x = x * c → c * pM x = pM x * c := by
    intro c h
    simp only [pM, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, h]
  have aP := cP a hax
  have aM := cM a hax
  have a'P := cP a' ha'x
  have a'M := cM a' ha'x
  have key1 : (a * pP x + a' * pM x) * (a' * pP x + a * pM x) = 1 := by
    have e1 : a * pP x * (a' * pP x) = pP x := by
      calc a * pP x * (a' * pP x) = a * (pP x * a') * pP x := by simp only [mul_assoc]
        _ = a * (a' * pP x) * pP x := by rw [← a'P]
        _ = (a * a') * (pP x * pP x) := by simp only [mul_assoc]
        _ = pP x := by rw [haa, hPP, one_mul]
    have e2 : a * pP x * (a * pM x) = 0 := by
      calc a * pP x * (a * pM x) = a * (pP x * a) * pM x := by simp only [mul_assoc]
        _ = a * (a * pP x) * pM x := by rw [← aP]
        _ = (a * a) * (pP x * pM x) := by simp only [mul_assoc]
        _ = 0 := by rw [hPM, mul_zero]
    have e3 : a' * pM x * (a' * pP x) = 0 := by
      calc a' * pM x * (a' * pP x) = a' * (pM x * a') * pP x := by simp only [mul_assoc]
        _ = a' * (a' * pM x) * pP x := by rw [← a'M]
        _ = (a' * a') * (pM x * pP x) := by simp only [mul_assoc]
        _ = 0 := by rw [hMP, mul_zero]
    have e4 : a' * pM x * (a * pM x) = pM x := by
      calc a' * pM x * (a * pM x) = a' * (pM x * a) * pM x := by simp only [mul_assoc]
        _ = a' * (a * pM x) * pM x := by rw [← aM]
        _ = (a' * a) * (pM x * pM x) := by simp only [mul_assoc]
        _ = pM x := by rw [ha'a, hMM, one_mul]
    rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]
    simp [hPMs]
  have key2 : (a' * pP x + a * pM x) * (a * pP x + a' * pM x) = 1 := by
    have e1 : a' * pP x * (a * pP x) = pP x := by
      calc a' * pP x * (a * pP x) = a' * (pP x * a) * pP x := by simp only [mul_assoc]
        _ = a' * (a * pP x) * pP x := by rw [← aP]
        _ = (a' * a) * (pP x * pP x) := by simp only [mul_assoc]
        _ = pP x := by rw [ha'a, hPP, one_mul]
    have e2 : a' * pP x * (a' * pM x) = 0 := by
      calc a' * pP x * (a' * pM x) = a' * (pP x * a') * pM x := by simp only [mul_assoc]
        _ = a' * (a' * pP x) * pM x := by rw [← a'P]
        _ = (a' * a') * (pP x * pM x) := by simp only [mul_assoc]
        _ = 0 := by rw [hPM, mul_zero]
    have e3 : a * pM x * (a * pP x) = 0 := by
      calc a * pM x * (a * pP x) = a * (pM x * a) * pP x := by simp only [mul_assoc]
        _ = a * (a * pM x) * pP x := by rw [← aM]
        _ = (a * a) * (pM x * pP x) := by simp only [mul_assoc]
        _ = 0 := by rw [hMP, mul_zero]
    have e4 : a * pM x * (a' * pM x) = pM x := by
      calc a * pM x * (a' * pM x) = a * (pM x * a') * pM x := by simp only [mul_assoc]
        _ = a * (a' * pM x) * pM x := by rw [← a'M]
        _ = (a * a') * (pM x * pM x) := by simp only [mul_assoc]
        _ = pM x := by rw [haa, hMM, one_mul]
    rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]
    simp [hPMs]
  refine ⟨?_, ?_, ?_⟩
  · calc (a * pP x + a' * pM x) * u * (u' * (a' * pP x + a * pM x))
        = (a * pP x + a' * pM x) * (u * u') * (a' * pP x + a * pM x) := by simp only [mul_assoc]
      _ = 1 := by rw [hu, mul_one, key1]
  · calc u' * (a' * pP x + a * pM x) * ((a * pP x + a' * pM x) * u)
        = u' * ((a' * pP x + a * pM x) * (a * pP x + a' * pM x)) * u := by simp only [mul_assoc]
      _ = 1 := by rw [key2, mul_one, hu']
  · have hc : x * u = u' * x := by
      calc x * u = x * u * (x * x) := by rw [hx, mul_one]
        _ = (x * u * x) * x := by simp only [mul_assoc]
        _ = u' * x := by rw [hxu]
    have c1 : u' * a' = a' * u' := ha'u'.symm
    have c2 : u' * a = a * u' := hau'.symm
    simp only [pP, pM, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, mul_assoc]
    have t1 : u' * (a' * x) = a' * (u' * x) := by rw [← mul_assoc, ← mul_assoc, c1]
    have t2 : u' * (a * x) = a * (u' * x) := by rw [← mul_assoc, ← mul_assoc, c2]
    rw [hc, t1, t2, c1, c2]
    module

/-- The vector form: if `(a + a') v = 2c v` and `(u + u') v = 2γ v` then
`(W + W') v = 2 c γ v`; with `c = Θ` (Part 1) this is `cos ω = Θ cos φ`. -/
theorem controlled_meeting_eigen {n : Type*} [Fintype n] [DecidableEq n]
    (x u u' a a' : Matrix n n ℂ) (c γ : ℂ) (v : n → ℂ) (hx : x * x = 1) (hu : u * u' = 1)
    (hu' : u' * u = 1) (hxu : x * u * x = u') (haa : a * a' = 1) (ha'a : a' * a = 1)
    (hax : a * x = x * a) (hau : a * u = u * a) (hau' : a * u' = u' * a)
    (ha'x : a' * x = x * a') (ha'u : a' * u = u * a') (ha'u' : a' * u' = u' * a')
    (hv1 : (a + a') *ᵥ v = (2 * c) • v) (hv2 : (u + u') *ᵥ v = (2 * γ) • v) :
    ((a * pP x + a' * pM x) * u + u' * (a' * pP x + a * pM x)) *ᵥ v = (2 * c * γ) • v := by
  rw [(controlled_meeting x u u' a a' hx hu hu' hxu haa ha'a hax hau hau' ha'x ha'u ha'u').2.2,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv2, Matrix.mulVec_smul, hv1, smul_smul,
    smul_smul]
  congr 1; ring

end Meeting

end Physics.SpaceTime.InnerWalkGivesMass
