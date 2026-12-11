import Mixed.Particles.HandedSlabCount

/-!
# The slab as a gauge change, the chiral identity, and the face mode's algebra

**Records:** WAL-166
**Shows:**
- **Shown (all proven; the walk is the map's own `DiracWalk.latticeStep` on the sites `Z3` (the eight-neighbour step on Z^3, not any net), any angle profile, any state).**
- `slab_gauge_general`, `slab_gauge`: **the slab gauge identity.** Let `s` be a sign at every site (`s·s = 1`) and `Dh` the sign `s` on the second hand. Then the step with the flip angle `s·a` equals `Dh ∘ (step at angle a with the second hand's move conjugated by s) ∘ Dh`.
- `chiral_conj`, `chiral_inverse`, `symStep_conj`: **the chiral identity.** With `Us = Ch(a) · D · Ch(a)` (`Ch(a)` the turn by half the angle at each site, `D` the two hands' moves) and `Γ` the exchange of the two hands: `Γ · Us · Γ = Us⁻¹`, for any angle profile `a` and any state, hence at every momentum.
- `radicand_eq`, `radicand_nonneg`, `radicand_le_one`, `radicand_eq_zero_iff`, `radicand_eq_one_iff`, `radicand_one_iff_corner`: **the radicand facts.** For real `kx, ky`, `sin²kx cos²ky + sin²ky cos²kx = 1 − (cos²kx cos²ky + sin²kx sin²ky)`; it lies in `[0, 1]`; it is `0` exactly when (`sin kx = sin ky = 0`) or (`cos.
- `face_energy_cos_sq`, `face_energy_outside_band`, `bulk_half_trace_sq_le`, `decay_evanescent_bulk`, `decay_ratio_at_zero`, `radicand_at_zero`: **the bulk-gap identity as algebra.** With `A² = cos²kx cos²ky + sin²kx sin²ky` and a phase `E₁` with `sin E₁ = cos t · √(1 − A²)`: `cos²E₁ = sin²t + cos²t·A²`; for every `kz`.
**Does not show:**
- That a bound state exists, with this `E₁` or any other (the edge matching is a separate and harder step; here `E₁` and `κ` are only the numbers the second read found, and only their algebra is proven). That the decay constant `κ` is the decay of any state.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Particles.SlabGauge

open Quaternion TopDown.Dynamics.Body.DiracWalk TopDown.Statics.Green.GreenFunction

noncomputable section

/-- The two hands' amplitudes on the net. -/
abbrev State := (Z3 → ℍ[ℝ]) × (Z3 → ℍ[ℝ])

/-! ## The slab gauge identity -/

/-- The sign `s n` laid on an amplitude at every site. -/
def signAct (s : Z3 → ℝ) (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := fun n => s n • ψ n

/-- `Dh`: the sign `s` on the second hand, nothing on the first. -/
def Dh (s : Z3 → ℝ) (Ψ : State) : State := (Ψ.1, signAct s Ψ.2)

/-- The step with the first hand's move `M`, the second hand's move `W`, and the flip angle `a`;
`DiracWalk.latticeStep` is the case `M = weylMove`, `W = weylInv`. -/
def stepWith (M W : (Z3 → ℍ[ℝ]) → (Z3 → ℍ[ℝ])) (a : Z3 → ℝ) (Ψ : State) : State :=
  (fun n => Real.cos (a n) • M Ψ.1 n - Real.sin (a n) • W Ψ.2 n,
   fun n => Real.sin (a n) • M Ψ.1 n + Real.cos (a n) • W Ψ.2 n)

theorem latticeStep_eq (a : Z3 → ℝ) (Ψ : State) :
    latticeStep a Ψ = stepWith weylMove weylInv a Ψ := rfl

/-- The second hand's move with each link multiplied by `s n · s m`: `ψ ↦ s·W(s·ψ)`. -/
def conjW (s : Z3 → ℝ) (φ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := signAct s (weylInv (signAct s φ))

lemma signAct_signAct {s : Z3 → ℝ} (hs : ∀ n, s n * s n = 1) (ψ : Z3 → ℍ[ℝ]) :
    signAct s (signAct s ψ) = ψ := by
  funext n
  simp only [signAct, smul_smul, hs n, one_smul]

lemma conjW_sign {s : Z3 → ℝ} (hs : ∀ n, s n * s n = 1) (ψ : Z3 → ℍ[ℝ]) :
    conjW s (signAct s ψ) = signAct s (weylInv ψ) := by
  unfold conjW
  rw [signAct_signAct hs]

lemma sign_cases {x : ℝ} (h : x * x = 1) : x = 1 ∨ x = -1 := mul_self_eq_one_iff.1 h

/-- **The slab gauge identity, for any sign at each site.** Flipping the sign of the flip angle
where `s = −1` is the plain step conjugated by the sign of the second hand, with the second hand's
links across the edge of the sign flipped (`conjW`). -/
theorem slab_gauge_general (s : Z3 → ℝ) (hs : ∀ n, s n * s n = 1) (a : Z3 → ℝ) (Ψ : State) :
    latticeStep (fun n => s n * a n) Ψ = Dh s (stepWith weylMove (conjW s) a (Dh s Ψ)) := by
  rw [latticeStep_eq]
  unfold Dh stepWith
  simp only []
  rw [conjW_sign hs]
  refine Prod.ext ?_ ?_ <;> funext n <;> rcases sign_cases (hs n) with h | h <;>
    simp [signAct, h, Real.cos_neg, Real.sin_neg, smul_smul]

/-! ### The sign of a stretch of planes -/

/-- The sign of the stretch `S` of planes: `−1` on the planes whose `z` is in `S`, else `1`. -/
def sgn (S : Set ℤ) (n : Z3) : ℝ := by classical exact if n 2 ∈ S then -1 else 1

/-- The flip angle with its sign turned on the stretch `S`. -/
def flipOn (S : Set ℤ) (a : Z3 → ℝ) (n : Z3) : ℝ := sgn S n * a n

lemma sgn_mul_self (S : Set ℤ) (n : Z3) : sgn S n * sgn S n = 1 := by
  classical
  unfold sgn
  split_ifs <;> norm_num

lemma ax_apply_ne {i : Fin 3} (h : i ≠ 2) : ax i 2 = 0 := by
  unfold ax; exact Pi.single_eq_of_ne (Ne.symm h) _

lemma sgn_add_ax (S : Set ℤ) (n : Z3) {i : Fin 3} (h : i ≠ 2) : sgn S (n + ax i) = sgn S n := by
  have e : (n + ax i) 2 = n 2 := by simp [ax_apply_ne h]
  unfold sgn
  rw [e]

lemma sgn_sub_ax (S : Set ℤ) (n : Z3) {i : Fin 3} (h : i ≠ 2) : sgn S (n - ax i) = sgn S n := by
  have e : (n - ax i) 2 = n 2 := by simp [ax_apply_ne h]
  unfold sgn
  rw [e]

lemma ax_two : ax 2 2 = 1 := by unfold ax; simp

lemma sgn_add_z (S : Set ℤ) (n : Z3) :
    sgn S (n + ax 2) = by classical exact if n 2 + 1 ∈ S then -1 else 1 := by
  have e : (n + ax 2) 2 = n 2 + 1 := by simp [ax_two]
  unfold sgn
  rw [e]

lemma sgn_sub_z (S : Set ℤ) (n : Z3) :
    sgn S (n - ax 2) = by classical exact if n 2 - 1 ∈ S then -1 else 1 := by
  have e : (n - ax 2) 2 = n 2 - 1 := by simp [ax_two]
  unfold sgn
  rw [e]

/-- **A link along `z` that crosses an edge of `S`** (exactly one end in `S`) is sign-flipped. -/
theorem link_sign_cross (S : Set ℤ) (n : Z3) (h : ¬ (n 2 ∈ S ↔ n 2 + 1 ∈ S)) :
    sgn S n * sgn S (n + ax 2) = -1 := by
  classical
  rw [sgn_add_z]
  unfold sgn
  by_cases h1 : n 2 ∈ S <;> by_cases h2 : n 2 + 1 ∈ S <;> simp [h1, h2] at h ⊢

/-- A link along `z` with both ends in `S` or both out of it is not changed. -/
theorem link_sign_same (S : Set ℤ) (n : Z3) (h : n 2 ∈ S ↔ n 2 + 1 ∈ S) :
    sgn S n * sgn S (n + ax 2) = 1 := by
  classical
  rw [sgn_add_z]
  unfold sgn
  by_cases h1 : n 2 ∈ S <;> by_cases h2 : n 2 + 1 ∈ S <;> simp [h1, h2] at h ⊢

/-- The same for the link going down. -/
theorem link_sign_cross_down (S : Set ℤ) (n : Z3) (h : ¬ (n 2 ∈ S ↔ n 2 - 1 ∈ S)) :
    sgn S n * sgn S (n - ax 2) = -1 := by
  classical
  rw [sgn_sub_z]
  unfold sgn
  by_cases h1 : n 2 ∈ S <;> by_cases h2 : n 2 - 1 ∈ S <;> simp [h1, h2] at h ⊢

theorem link_sign_same_down (S : Set ℤ) (n : Z3) (h : n 2 ∈ S ↔ n 2 - 1 ∈ S) :
    sgn S n * sgn S (n - ax 2) = 1 := by
  classical
  rw [sgn_sub_z]
  unfold sgn
  by_cases h1 : n 2 ∈ S <;> by_cases h2 : n 2 - 1 ∈ S <;> simp [h1, h2] at h ⊢

/-- A move of an axis that is not `z` commutes with a sign that depends on `z` only. -/
lemma moveInv_signAct {q : ℍ[ℝ]} {i : Fin 3} {s : Z3 → ℝ}
    (hs : ∀ n, s (n + ax i) = s n ∧ s (n - ax i) = s n) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q i (signAct s ψ) = signAct s (moveInv q i ψ) := by
  funext n
  unfold moveInv signAct
  rw [(hs n).1, (hs n).2]
  simp only [mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
  module

lemma up_smul (q : ℍ[ℝ]) (c : ℝ) (χ : ℍ[ℝ]) : up q (c • χ) = c • up q χ := by
  unfold up
  simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  module

lemma dn_smul (q : ℍ[ℝ]) (c : ℝ) (χ : ℍ[ℝ]) : dn q (c • χ) = c • dn q χ := by
  unfold dn
  simp only [mul_smul_comm, smul_mul_assoc, smul_add]
  module

/-- The move along `z` with each link multiplied by `s n · s m`: the sign is `−1` exactly on the
links that join a plane of `S` to a plane outside. -/
def moveInvZ (s : Z3 → ℝ) (q : ℍ[ℝ]) (ψ : Z3 → ℍ[ℝ]) (n : Z3) : ℍ[ℝ] :=
  up q ((s n * s (n + ax 2)) • ψ (n + ax 2)) + dn q ((s n * s (n - ax 2)) • ψ (n - ax 2))

/-- **For a sign depending on `z` only, only the `z`-links change** (second hand's move). -/
theorem conjW_plane {s : Z3 → ℝ}
    (hp : ∀ i : Fin 3, i ≠ 2 → ∀ n, s (n + ax i) = s n ∧ s (n - ax i) = s n)
    (φ : Z3 → ℍ[ℝ]) :
    conjW s φ = moveInvZ s Kq (moveInv Jq 1 (moveInv Iq 0 φ)) := by
  unfold conjW weylInv
  rw [moveInv_signAct (hp 0 (by decide)), moveInv_signAct (hp 1 (by decide))]
  generalize moveInv Jq 1 (moveInv Iq 0 φ) = ψ'
  funext n
  show s n • (up Kq (s (n + ax 2) • ψ' (n + ax 2)) + dn Kq (s (n - ax 2) • ψ' (n - ax 2))) = _
  simp only [moveInvZ, up_smul, dn_smul, smul_add, smul_smul]

/-- **The slab gauge identity for a stretch of planes.** The step with the angle turned in sign on
`S` equals the plain step with the second hand's `z`-links across the edges of `S` sign-flipped,
conjugated by the sign of the second hand on `S`. -/
theorem slab_gauge (S : Set ℤ) (a : Z3 → ℝ) (Ψ : State) :
    latticeStep (flipOn S a) Ψ =
      Dh (sgn S) (stepWith weylMove
        (fun φ => moveInvZ (sgn S) Kq (moveInv Jq 1 (moveInv Iq 0 φ))) a (Dh (sgn S) Ψ)) := by
  have hp : ∀ i : Fin 3, i ≠ 2 → ∀ n, sgn S (n + ax i) = sgn S n ∧ sgn S (n - ax i) = sgn S n :=
    fun i hi n => ⟨sgn_add_ax S n hi, sgn_sub_ax S n hi⟩
  have e : (fun φ => moveInvZ (sgn S) Kq (moveInv Jq 1 (moveInv Iq 0 φ))) = conjW (sgn S) := by
    funext φ
    exact (conjW_plane hp φ).symm
  rw [e]
  exact slab_gauge_general (sgn S) (sgn_mul_self S) a Ψ

/-- **Away from the edge nothing changes**: at a site whose eight neighbours all carry its own
sign, the conjugated move is the plain second hand's move. -/
theorem conjW_far {s : Z3 → ℝ} (hs : ∀ n, s n * s n = 1) (φ : Z3 → ℍ[ℝ]) (n : Z3)
    (h : ∀ e ∈ steps, s (n + e) = s n) : conjW s φ n = weylInv φ n := by
  unfold conjW
  have hloc : weylInv (signAct s φ) n = weylInv (fun m => s n • φ m) n := by
    apply weylInv_local
    intro e he
    simp only [signAct, h e he]
  have hlin : ∀ (c : ℝ) (ψ : Z3 → ℍ[ℝ]), weylInv (fun m => c • ψ m) = fun m => c • weylInv ψ m := by
    intro c ψ
    unfold weylInv
    have h1 : ∀ (q : ℍ[ℝ]) (i : Fin 3) (χ : Z3 → ℍ[ℝ]),
        moveInv q i (fun m => c • χ m) = fun m => c • moveInv q i χ m := by
      intro q i χ
      funext m
      unfold moveInv
      simp only [mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
      module
    rw [h1, h1, h1]
  show s n • weylInv (signAct s φ) n = weylInv φ n
  rw [hloc, hlin]
  simp only [smul_smul, hs n, one_smul]

/-! ## The chiral identity -/

/-- The turn of the two hands into each other by the angle `b n` at site `n`. -/
def rot (b : Z3 → ℝ) (Ψ : State) : State :=
  (fun n => Real.cos (b n) • Ψ.1 n - Real.sin (b n) • Ψ.2 n,
   fun n => Real.sin (b n) • Ψ.1 n + Real.cos (b n) • Ψ.2 n)

/-- The two hands' moves. -/
def dMove (Ψ : State) : State := (weylMove Ψ.1, weylInv Ψ.2)

/-- The two hands' moves undone. -/
def dMoveInv (Ψ : State) : State := (weylInv Ψ.1, weylMove Ψ.2)

/-- `Γ`: the exchange of the two hands. -/
def swap (Ψ : State) : State := (Ψ.2, Ψ.1)

/-- The step in the symmetric frame: half the turn, the moves, half the turn. -/
def symStep (a : Z3 → ℝ) (Ψ : State) : State :=
  rot (fun n => a n / 2) (dMove (rot (fun n => a n / 2) Ψ))

/-- The inverse of `symStep`, written out: the turns backwards, the moves undone. -/
def symStepInv (a : Z3 → ℝ) (Ψ : State) : State :=
  rot (fun n => -(a n / 2)) (dMoveInv (rot (fun n => -(a n / 2)) Ψ))

theorem latticeStep_eq_rot (a : Z3 → ℝ) (Ψ : State) : latticeStep a Ψ = rot a (dMove Ψ) := rfl

lemma rot_comp (b c : Z3 → ℝ) (Ψ : State) : rot b (rot c Ψ) = rot (fun n => b n + c n) Ψ := by
  refine Prod.ext ?_ ?_ <;> funext n <;>
    simp only [rot, Real.cos_add, Real.sin_add, smul_sub, smul_add, smul_smul, sub_smul, add_smul] <;>
    module

lemma rot_zero (Ψ : State) : rot (fun _ => 0) Ψ = Ψ := by
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [rot]

lemma rot_neg_rot (b : Z3 → ℝ) (Ψ : State) : rot (fun n => -(b n)) (rot b Ψ) = Ψ := by
  rw [rot_comp]
  have : (fun n => -(b n) + b n) = fun _ => (0 : ℝ) := by funext n; ring
  rw [this, rot_zero]

lemma rot_rot_neg (b : Z3 → ℝ) (Ψ : State) : rot b (rot (fun n => -(b n)) Ψ) = Ψ := by
  have := rot_neg_rot (fun n => -(b n)) Ψ
  simpa using this

lemma swap_swap (Ψ : State) : swap (swap Ψ) = Ψ := rfl

/-- `Γ Ch(b) Γ = Ch(−b)`. -/
lemma swap_rot (b : Z3 → ℝ) (Φ : State) :
    swap (rot b Φ) = rot (fun n => -(b n)) (swap Φ) := by
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [swap, rot, Real.cos_neg, Real.sin_neg] <;> module

lemma swap_dMove (Φ : State) : swap (dMove Φ) = dMoveInv (swap Φ) := rfl

lemma dMoveInv_dMove (Ψ : State) : dMoveInv (dMove Ψ) = Ψ :=
  Prod.ext (weylInv_weylMove _) (weylMove_weylInv _)

lemma dMove_dMoveInv (Ψ : State) : dMove (dMoveInv Ψ) = Ψ :=
  Prod.ext (weylMove_weylInv _) (weylInv_weylMove _)

/-- **The chiral identity.** The exchange of the two hands turns the symmetric-frame step into
its inverse (written out as `symStepInv`), for any profile of the angle and any state. -/
theorem chiral_conj (a : Z3 → ℝ) (Ψ : State) : swap (symStep a (swap Ψ)) = symStepInv a Ψ := by
  unfold symStep symStepInv
  rw [swap_rot, swap_dMove, swap_rot, swap_swap]

/-- `symStepInv` is the inverse of `symStep`, on both sides. -/
theorem symStepInv_symStep (a : Z3 → ℝ) (Ψ : State) : symStepInv a (symStep a Ψ) = Ψ := by
  unfold symStep symStepInv
  rw [rot_neg_rot, dMoveInv_dMove, rot_neg_rot]

theorem symStep_symStepInv (a : Z3 → ℝ) (Ψ : State) : symStep a (symStepInv a Ψ) = Ψ := by
  unfold symStep symStepInv
  rw [rot_rot_neg, dMove_dMoveInv, rot_rot_neg]

/-- **`Γ Us Γ = Us⁻¹`**: the two-sided statement, for any angle profile and any state. -/
theorem chiral_inverse (a : Z3 → ℝ) (Ψ : State) :
    symStep a (swap (symStep a (swap Ψ))) = Ψ ∧ swap (symStep a (swap (symStep a Ψ))) = Ψ := by
  constructor
  · rw [chiral_conj, symStep_symStepInv]
  · have h := symStepInv_symStep a Ψ
    rw [← chiral_conj a (symStep a Ψ)] at h
    -- `h : swap (symStep a (swap (symStep a Ψ))) = Ψ` after unfolding the double swap
    exact h

/-- The symmetric frame is the lattice step conjugated by the half turn, so it has the same
spectrum. -/
theorem symStep_conj (a : Z3 → ℝ) (Ψ : State) :
    symStep a Ψ = rot (fun n => -(a n / 2)) (latticeStep a (rot (fun n => a n / 2) Ψ)) := by
  rw [latticeStep_eq_rot]
  unfold symStep
  rw [rot_comp]
  have : (fun n => -(a n / 2) + a n) = fun n => a n / 2 := by funext n; ring
  rw [this]

/-! ## The radicand -/

/-- `sin²kx cos²ky + sin²ky cos²kx`. -/
def radicand (kx ky : ℝ) : ℝ := Real.sin kx ^ 2 * Real.cos ky ^ 2 + Real.sin ky ^ 2 * Real.cos kx ^ 2

/-- `A²`: `cos²kx cos²ky + sin²kx sin²ky`. -/
def aSq (kx ky : ℝ) : ℝ := Real.cos kx ^ 2 * Real.cos ky ^ 2 + Real.sin kx ^ 2 * Real.sin ky ^ 2

theorem radicand_eq (kx ky : ℝ) : radicand kx ky = 1 - aSq kx ky := by
  unfold radicand aSq
  have h1 := Real.sin_sq_add_cos_sq kx
  have h2 := Real.sin_sq_add_cos_sq ky
  nlinarith [h1, h2]

theorem radicand_nonneg (kx ky : ℝ) : 0 ≤ radicand kx ky := by
  unfold radicand; positivity

theorem aSq_nonneg (kx ky : ℝ) : 0 ≤ aSq kx ky := by
  unfold aSq; positivity

theorem radicand_le_one (kx ky : ℝ) : radicand kx ky ≤ 1 := by
  rw [radicand_eq]; linarith [aSq_nonneg kx ky]

theorem radicand_in_unit (kx ky : ℝ) : 0 ≤ radicand kx ky ∧ radicand kx ky ≤ 1 :=
  ⟨radicand_nonneg kx ky, radicand_le_one kx ky⟩

/-- **Nought** exactly at the points with both sines nought or both cosines nought: `(0,0)`,
`(π/2, π/2)` and their images by half and whole turns. -/
theorem radicand_eq_zero_iff (kx ky : ℝ) :
    radicand kx ky = 0 ↔
      (Real.sin kx = 0 ∧ Real.sin ky = 0) ∨ (Real.cos kx = 0 ∧ Real.cos ky = 0) := by
  have hx := Real.sin_sq_add_cos_sq kx
  have hy := Real.sin_sq_add_cos_sq ky
  constructor
  · intro h
    unfold radicand at h
    have t1 : 0 ≤ Real.sin kx ^ 2 * Real.cos ky ^ 2 := by positivity
    have t2 : 0 ≤ Real.sin ky ^ 2 * Real.cos kx ^ 2 := by positivity
    have h1 : Real.sin kx ^ 2 * Real.cos ky ^ 2 = 0 := by linarith
    have h2 : Real.sin ky ^ 2 * Real.cos kx ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h1 with a | a
    · left
      have sx : Real.sin kx = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 a
      refine ⟨sx, ?_⟩
      have cx : Real.cos kx ^ 2 = 1 := by rw [sx] at hx; linarith
      rcases mul_eq_zero.1 h2 with b | b
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 b
      · rw [cx] at b; norm_num at b
    · right
      have cy : Real.cos ky = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 a
      refine ⟨?_, cy⟩
      have sy : Real.sin ky ^ 2 = 1 := by rw [cy] at hy; linarith
      rcases mul_eq_zero.1 h2 with b | b
      · rw [sy] at b; norm_num at b
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 b
  · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> simp [radicand, a, b]

/-- **One** exactly when `cos kx cos ky = 0` and `sin kx sin ky = 0`. -/
theorem radicand_eq_one_iff (kx ky : ℝ) :
    radicand kx ky = 1 ↔ Real.cos kx * Real.cos ky = 0 ∧ Real.sin kx * Real.sin ky = 0 := by
  rw [radicand_eq]
  have t1 : 0 ≤ (Real.cos kx * Real.cos ky) ^ 2 := by positivity
  have t2 : 0 ≤ (Real.sin kx * Real.sin ky) ^ 2 := by positivity
  have e : aSq kx ky = (Real.cos kx * Real.cos ky) ^ 2 + (Real.sin kx * Real.sin ky) ^ 2 := by
    unfold aSq; ring
  constructor
  · intro h
    have h0 : aSq kx ky = 0 := by linarith
    rw [e] at h0
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith),
      pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)⟩
  · rintro ⟨a, b⟩
    rw [e, a, b]; norm_num

/-- The points where it is one are `(±π/2, 0)` and `(0, ±π/2)` (and images): one cosine and the
other coordinate's sine are nought. -/
theorem radicand_one_iff_corner (kx ky : ℝ) :
    (Real.cos kx * Real.cos ky = 0 ∧ Real.sin kx * Real.sin ky = 0) ↔
      (Real.cos kx = 0 ∧ Real.sin ky = 0) ∨ (Real.cos ky = 0 ∧ Real.sin kx = 0) := by
  have hx := Real.sin_sq_add_cos_sq kx
  have hy := Real.sin_sq_add_cos_sq ky
  constructor
  · rintro ⟨a, b⟩
    rcases mul_eq_zero.1 a with c | c
    · left
      refine ⟨c, ?_⟩
      have : Real.sin kx ≠ 0 := by
        intro s; rw [s, c] at hx; norm_num at hx
      rcases mul_eq_zero.1 b with d | d
      · exact absurd d this
      · exact d
    · right
      refine ⟨c, ?_⟩
      have : Real.sin ky ≠ 0 := by
        intro s; rw [s, c] at hy; norm_num at hy
      rcases mul_eq_zero.1 b with d | d
      · exact d
      · exact absurd d this
  · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> simp [a, b]

theorem radicand_at_zero : radicand 0 0 = 0 ∧ aSq 0 0 = 1 := by
  simp [radicand, aSq]

/-! ## The bulk-gap identity, as algebra -/

/-- **`cos²E₁ = sin²t + cos²t·A²`** for a phase with `sin E₁ = cos t · √(radicand)`. -/
theorem face_energy_cos_sq (t kx ky E : ℝ)
    (hE : Real.sin E = Real.cos t * Real.sqrt (radicand kx ky)) :
    Real.cos E ^ 2 = Real.sin t ^ 2 + Real.cos t ^ 2 * aSq kx ky := by
  have h1 : Real.sin E ^ 2 = Real.cos t ^ 2 * radicand kx ky := by
    rw [hE, mul_pow, Real.sq_sqrt (radicand_nonneg kx ky)]
  have h2 := Real.sin_sq_add_cos_sq E
  have h3 := Real.sin_sq_add_cos_sq t
  rw [radicand_eq] at h1
  nlinarith [h1, h2, h3]

/-- For every `kz`, the half trace of the plain walk at `(kx, ky, kz)` has `r² ≤ A²`: the largest
`|r|` over `kz` is at most `A`. -/
theorem bulk_half_trace_sq_le (kx ky kz : ℝ) :
    (Real.cos kx * Real.cos ky * Real.cos kz + Real.sin kx * Real.sin ky * Real.sin kz) ^ 2 ≤
      aSq kx ky := by
  have h := Real.sin_sq_add_cos_sq kz
  have e : (Real.cos kx * Real.cos ky * Real.cos kz + Real.sin kx * Real.sin ky * Real.sin kz) ^ 2 +
      (Real.cos kx * Real.cos ky * Real.sin kz - Real.sin kx * Real.sin ky * Real.cos kz) ^ 2 =
      aSq kx ky * (Real.sin kz ^ 2 + Real.cos kz ^ 2) := by
    unfold aSq; ring
  rw [h, mul_one] at e
  nlinarith [sq_nonneg (Real.cos kx * Real.cos ky * Real.sin kz - Real.sin kx * Real.sin ky * Real.cos kz)]

/-- **The face energy is outside the bulk band of either region, and never touches it.** The bulk
energies of the plain walk at angle `±t` obey `cos E = cos t · r` (`DiracWalk.step_trace`); for
every `kz`, `cos²E₁ − cos²t·r² ≥ sin²t > 0` when `sin t ≠ 0`. -/
theorem face_energy_outside_band (t kx ky kz E : ℝ) (ht : Real.sin t ≠ 0)
    (hE : Real.sin E = Real.cos t * Real.sqrt (radicand kx ky)) :
    Real.cos t ^ 2 *
        (Real.cos kx * Real.cos ky * Real.cos kz + Real.sin kx * Real.sin ky * Real.sin kz) ^ 2 +
      Real.sin t ^ 2 ≤ Real.cos E ^ 2 ∧
    Real.cos t ^ 2 *
        (Real.cos kx * Real.cos ky * Real.cos kz + Real.sin kx * Real.sin ky * Real.sin kz) ^ 2 <
      Real.cos E ^ 2 := by
  have h := face_energy_cos_sq t kx ky E hE
  have hb := bulk_half_trace_sq_le kx ky kz
  have hc : 0 ≤ Real.cos t ^ 2 := by positivity
  have hs : 0 < Real.sin t ^ 2 := by positivity
  have h1 : Real.cos t ^ 2 *
      (Real.cos kx * Real.cos ky * Real.cos kz + Real.sin kx * Real.sin ky * Real.sin kz) ^ 2 ≤
      Real.cos t ^ 2 * aSq kx ky := mul_le_mul_of_nonneg_left hb hc
  constructor <;> nlinarith [h1, h, hs]

/-- **The decay constant is the evanescent bulk wave at the face energy.** If
`sinh κ = tan t / A` with `A > 0` and `cos t > 0`, and `cos²E = sin²t + cos²t·A²`, then
`cosh κ = |cos E| / (cos t · A)`. -/
theorem decay_evanescent_bulk (t κ E A : ℝ) (hA : 0 < A) (hc : 0 < Real.cos t)
    (hκ : Real.sinh κ = Real.tan t / A) (hE : Real.cos E ^ 2 = Real.sin t ^ 2 + Real.cos t ^ 2 * A ^ 2) :
    Real.cosh κ = |Real.cos E| / (Real.cos t * A) := by
  have hca : 0 < Real.cos t * A := mul_pos hc hA
  have h1 : Real.cosh κ ^ 2 = (|Real.cos E| / (Real.cos t * A)) ^ 2 := by
    have e : (|Real.cos E| / (Real.cos t * A)) ^ 2 =
        (Real.sin t ^ 2 + Real.cos t ^ 2 * A ^ 2) / (Real.cos t ^ 2 * A ^ 2) := by
      rw [div_pow, sq_abs, hE, mul_pow]
    rw [e, Real.cosh_sq, hκ, Real.tan_eq_sin_div_cos]
    field_simp
  have h2 : 0 ≤ Real.cosh κ := (Real.cosh_pos κ).le
  have h4 : 0 ≤ |Real.cos E| / (Real.cos t * A) := by positivity
  exact (sq_eq_sq₀ h2 h4).1 h1

/-- **At momentum nought** (`A = 1`): `sinh κ = tan t` gives `exp(−2κ) = (1 − sin t)/(1 + sin t)`
(for `cos t > 0`). -/
theorem decay_ratio_at_zero (t κ : ℝ) (hc : 0 < Real.cos t)
    (hκ : Real.sinh κ = Real.tan t / 1) :
    Real.exp (-2 * κ) = (1 - Real.sin t) / (1 + Real.sin t) := by
  rw [div_one] at hκ
  have hs := Real.sin_sq_add_cos_sq t
  have hlt : Real.sin t < 1 := by nlinarith
  have hgt : -1 < Real.sin t := by nlinarith
  have hch : Real.cosh κ = 1 / Real.cos t := by
    have h1 : Real.cosh κ ^ 2 = (1 / Real.cos t) ^ 2 := by
      rw [Real.cosh_sq, hκ, Real.tan_eq_sin_div_cos]
      field_simp
      nlinarith [hs]
    exact (sq_eq_sq₀ (Real.cosh_pos κ).le (by positivity)).1 h1
  have hem : Real.exp (-κ) = (1 - Real.sin t) / Real.cos t := by
    have : Real.exp (-κ) = Real.cosh κ - Real.sinh κ := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [this, hch, hκ, Real.tan_eq_sin_div_cos]
    field_simp
  have : Real.exp (-2 * κ) = Real.exp (-κ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [this, hem]
  have h1 : (1 - Real.sin t) ≠ 0 := by linarith
  have h2 : (1 + Real.sin t) ≠ 0 := by linarith
  have h3 : Real.cos t ^ 2 = (1 - Real.sin t) * (1 + Real.sin t) := by nlinarith [hs]
  rw [div_pow, h3]
  field_simp

/-! ## The speed form: algebra only -/

/-- **The second reader's speed form, as algebra.** For turns `t_out, t_in` in `(0, π)`:
`(cot t_out + cot t_in)/(csc t_out + csc t_in) = sin(t_out + t_in)/(sin t_out + sin t_in)`. This is
only the algebra of the formula; that it is the speed of a face mode is not shown. -/
theorem speed_form (to' ti : ℝ) (ho : 0 < to') (ho' : to' < Real.pi) (hi : 0 < ti)
    (hi' : ti < Real.pi) :
    (Real.cos to' / Real.sin to' + Real.cos ti / Real.sin ti) /
        (1 / Real.sin to' + 1 / Real.sin ti) =
      Real.sin (to' + ti) / (Real.sin to' + Real.sin ti) := by
  have so : 0 < Real.sin to' := Real.sin_pos_of_pos_of_lt_pi ho ho'
  have si : 0 < Real.sin ti := Real.sin_pos_of_pos_of_lt_pi hi hi'
  rw [Real.sin_add]
  have : Real.sin to' + Real.sin ti ≠ 0 := by positivity
  field_simp
  ring_nf

/-- Half-angle form: `= cos((t_out + t_in)/2) / cos((t_out − t_in)/2)`. -/
theorem speed_form_half_angle (to' ti : ℝ) (ho : 0 < to') (ho' : to' < Real.pi) (hi : 0 < ti)
    (hi' : ti < Real.pi) :
    (Real.cos to' / Real.sin to' + Real.cos ti / Real.sin ti) /
        (1 / Real.sin to' + 1 / Real.sin ti) =
      Real.cos ((to' + ti) / 2) / Real.cos ((to' - ti) / 2) := by
  rw [speed_form to' ti ho ho' hi hi']
  have hx : 0 < Real.sin ((to' + ti) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hy : 0 < Real.cos ((to' - ti) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : to' + ti = 2 * ((to' + ti) / 2) := by ring
  have e2 : Real.sin to' + Real.sin ti =
      2 * Real.sin ((to' + ti) / 2) * Real.cos ((to' - ti) / 2) := by
    have a : to' = (to' + ti) / 2 + (to' - ti) / 2 := by ring
    have b : ti = (to' + ti) / 2 - (to' - ti) / 2 := by ring
    conv_lhs => rw [a, b]
    rw [Real.sin_add, Real.sin_sub]; ring_nf
  rw [e2]
  conv_lhs => rw [e1, Real.sin_two_mul]
  field_simp

/-- **Equal turns give `cos t`.** -/
theorem speed_form_equal (t : ℝ) (h0 : 0 < t) (h1 : t < Real.pi) :
    (Real.cos t / Real.sin t + Real.cos t / Real.sin t) /
        (1 / Real.sin t + 1 / Real.sin t) = Real.cos t := by
  have so : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 h1
  field_simp

end

end Mixed.Particles.SlabGauge
