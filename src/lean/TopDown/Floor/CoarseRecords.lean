import Mathlib

/-!
# Why coarse records let a body fall (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** none
**Shows:**
- Formalises top-down statements including velOp_apply, trace_velOp_mul, hop_apply, sum_sum_ite_and, trace_velOp_hop, vel_formula_general.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

open Matrix Complex Finset

namespace TopDown.Floor.CoarseRecords

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Position-type observable `X = diag f`. -/
noncomputable def posOp (f : ι → ℝ) : Matrix ι ι ℂ := diagonal fun x => (f x : ℂ)

/-- Velocity operator `V = i [H, X]`. -/
noncomputable def velOp (H : Matrix ι ι ℂ) (f : ι → ℝ) : Matrix ι ι ℂ :=
  I • (H * posOp f - posOp f * H)

lemma velOp_apply (H : Matrix ι ι ℂ) (f : ι → ℝ) (x y : ι) :
    velOp H f x y = I * H x y * ((f y : ℂ) - f x) := by
  simp [velOp, posOp, mul_diagonal, diagonal_mul]; ring

lemma trace_velOp_mul (H : Matrix ι ι ℂ) (f : ι → ℝ) (ρ : Matrix ι ι ℂ) :
    trace (velOp H f * ρ) = ∑ x, ∑ y, I * H x y * ((f y : ℂ) - f x) * ρ y x := by
  simp [trace, mul_apply, velOp_apply]

variable {L : Type*} [Fintype L]

/-- Hopping `H = -∑_ℓ J_ℓ (|a_ℓ⟩⟨b_ℓ| + |b_ℓ⟩⟨a_ℓ|)`. -/
noncomputable def hop (a b : L → ι) (J : L → ℝ) : Matrix ι ι ℂ :=
  -∑ ℓ, (J ℓ : ℂ) • (single (a ℓ) (b ℓ) 1 + single (b ℓ) (a ℓ) 1)

/-- Current carried by link `ℓ` in state `ρ`, along coordinate `f`. -/
noncomputable def cur (a b : L → ι) (J : L → ℝ) (f : ι → ℝ) (ρ : Matrix ι ι ℂ)
    (ℓ : L) : ℝ :=
  2 * J ℓ * (f (b ℓ) - f (a ℓ)) * (ρ (b ℓ) (a ℓ)).im

omit [Fintype ι] in
lemma hop_apply (a b : L → ι) (J : L → ℝ) (x y : ι) :
    hop a b J x y = ∑ ℓ, -(J ℓ : ℂ) *
      ((if a ℓ = x ∧ b ℓ = y then 1 else 0) + (if b ℓ = x ∧ a ℓ = y then 1 else 0)) := by
  simp only [hop, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
    single_apply, smul_eq_mul, ← Finset.sum_neg_distrib, neg_mul]

lemma sum_sum_ite_and (c d : ι) (F : ι → ι → ℂ) :
    ∑ x, ∑ y, (if c = x ∧ d = y then F x y else 0) = F c d := by
  simp [ite_and, Finset.sum_ite_eq]

lemma trace_velOp_hop (a b : L → ι) (J : L → ℝ) (f : ι → ℝ) (ρ : Matrix ι ι ℂ) :
    trace (velOp (hop a b J) f * ρ) =
      ∑ ℓ, -(J ℓ : ℂ) * (I * ((f (b ℓ) : ℂ) - f (a ℓ)) * ρ (b ℓ) (a ℓ)
        + I * ((f (a ℓ) : ℂ) - f (b ℓ)) * ρ (a ℓ) (b ℓ)) := by
  rw [trace_velOp_mul]
  have hG : ∀ x y, I * hop a b J x y * ((f y : ℂ) - f x) * ρ y x =
      ∑ ℓ, ((if a ℓ = x ∧ b ℓ = y then -(J ℓ : ℂ) * (I * ((f y : ℂ) - f x) * ρ y x) else 0)
        + (if b ℓ = x ∧ a ℓ = y then -(J ℓ : ℂ) * (I * ((f y : ℂ) - f x) * ρ y x) else 0)) := by
    intro x y
    rw [hop_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> ring
  simp only [hG]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Finset.sum_add_distrib, sum_sum_ite_and]
  ring

/-- **Theorem 1 (general).** Velocity lives on the links. -/
theorem vel_formula_general (a b : L → ι) (J : L → ℝ) (f : ι → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    trace (velOp (hop a b J) f * ρ) = ((∑ ℓ, cur a b J f ρ ℓ : ℝ) : ℂ) := by
  rw [trace_velOp_hop]
  push_cast
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := hρ.apply (a ℓ) (b ℓ)
  rw [← h]
  apply Complex.ext
  · simp [cur]; ring
  · simp [cur]; right; ring

/-- Partial block record of strength `p`: off-block entries multiplied by `1 - p`.
`p = 1` is the full record `D_B`. -/
noncomputable def record {β : Type*} [DecidableEq β] (blk : ι → β) (p : ℝ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  of fun x y => if blk x = blk y then ρ x y else ((1 - p : ℝ) : ℂ) * ρ x y

variable {β : Type*} [DecidableEq β]

omit [Fintype ι] [DecidableEq ι] in
lemma record_one_apply (blk : ι → β) (ρ : Matrix ι ι ℂ) (x y : ι) :
    record blk 1 ρ x y = if blk x = blk y then ρ x y else 0 := by
  simp [record]

omit [Fintype ι] [DecidableEq ι] in
/-- The record leaves every diagonal entry (every position probability). -/
theorem record_diag (blk : ι → β) (p : ℝ) (ρ : Matrix ι ι ℂ) (x : ι) :
    record blk p ρ x x = ρ x x := by
  simp [record]

/-- **Theorem 2 (general).** The record leaves the mean of every position-type
observable (any diagonal `diag g`), in particular the mean position and the trace. -/
theorem record_keeps_position (blk : ι → β) (p : ℝ) (ρ : Matrix ι ι ℂ) (g : ι → ℝ) :
    trace (posOp g * record blk p ρ) = trace (posOp g * ρ) := by
  simp [trace, posOp, diagonal_mul, record_diag]

omit [DecidableEq ι] in
theorem record_keeps_trace (blk : ι → β) (p : ℝ) (ρ : Matrix ι ι ℂ) :
    trace (record blk p ρ) = trace ρ := by
  simp [trace, record_diag]

omit [Fintype ι] [DecidableEq ι] in
theorem record_isHermitian (blk : ι → β) (p : ℝ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) : (record blk p ρ).IsHermitian := by
  ext x y
  have h := hρ.apply x y
  simp only [conjTranspose_apply, record, of_apply]
  by_cases hxy : blk x = blk y
  · simp [hxy, h]
  · have hyx : ¬ blk y = blk x := fun e => hxy e.symm
    simp [hxy, hyx, ← h, Complex.conj_ofReal]

omit [Fintype ι] [DecidableEq ι] [Fintype L] in
lemma cur_record (a b : L → ι) (J : L → ℝ) (f : ι → ℝ) (blk : ι → β) (p : ℝ)
    (ρ : Matrix ι ι ℂ) (ℓ : L) :
    cur a b J f (record blk p ρ) ℓ =
      if blk (a ℓ) = blk (b ℓ) then cur a b J f ρ ℓ else (1 - p) * cur a b J f ρ ℓ := by
  have : (blk (b ℓ) = blk (a ℓ)) ↔ (blk (a ℓ) = blk (b ℓ)) := eq_comm
  by_cases h : blk (a ℓ) = blk (b ℓ)
  · simp [cur, record, h]
  · have h' : ¬ blk (b ℓ) = blk (a ℓ) := fun e => h e.symm
    simp [cur, record, h, h', Complex.mul_im]; ring

/-- **Theorem 3 (general, partial).** The record removes exactly `p` times the
current on links whose ends lie in different blocks; nothing else changes. -/
theorem record_cuts_edges_partial (a b : L → ι) (J : L → ℝ) (f : ι → ℝ)
    (blk : ι → β) (p : ℝ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    trace (velOp (hop a b J) f * record blk p ρ) =
      ((∑ ℓ, cur a b J f ρ ℓ
        - p * ∑ ℓ ∈ univ.filter (fun ℓ => blk (a ℓ) ≠ blk (b ℓ)), cur a b J f ρ ℓ : ℝ) : ℂ) := by
  rw [vel_formula_general a b J f (record_isHermitian blk p hρ)]
  congr 1
  simp only [cur_record]
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ
      (fun ℓ => blk (a ℓ) ≠ blk (b ℓ)) (cur a b J f ρ),
    ← Finset.sum_filter_add_sum_filter_not univ (fun ℓ => blk (a ℓ) ≠ blk (b ℓ))]
  have h1 : ∀ ℓ ∈ univ.filter (fun ℓ => blk (a ℓ) ≠ blk (b ℓ)),
      (if blk (a ℓ) = blk (b ℓ) then cur a b J f ρ ℓ else (1 - p) * cur a b J f ρ ℓ)
        = cur a b J f ρ ℓ - p * cur a b J f ρ ℓ := by
    intro ℓ hℓ; rw [Finset.mem_filter] at hℓ; simp only [hℓ.2, ite_false]; ring
  have h2 : ∀ ℓ ∈ univ.filter (fun ℓ => ¬ blk (a ℓ) ≠ blk (b ℓ)),
      (if blk (a ℓ) = blk (b ℓ) then cur a b J f ρ ℓ else (1 - p) * cur a b J f ρ ℓ)
        = cur a b J f ρ ℓ := by
    intro ℓ hℓ; rw [Finset.mem_filter, not_not] at hℓ; simp only [hℓ.2, ite_true]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib]
  ring

/-- **Theorem 3 (general, full record `D_B`).** Only links inside a block carry
velocity after the record. -/
theorem record_cuts_edges (a b : L → ι) (J : L → ℝ) (f : ι → ℝ)
    (blk : ι → β) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    trace (velOp (hop a b J) f * record blk 1 ρ) =
      ((∑ ℓ ∈ univ.filter (fun ℓ => blk (a ℓ) = blk (b ℓ)), cur a b J f ρ ℓ : ℝ) : ℂ) := by
  rw [record_cuts_edges_partial a b J f blk 1 hρ, one_mul]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun ℓ => blk (a ℓ) = blk (b ℓ))]
  simp only [ne_eq]
  ring

end General

section Channel

/-! ## The record is a dephasing channel (textbook)

`D_B ρ = ∑_b P_b ρ P_b` with `P_b` the projector on block `b`, and the strength-`p` record is
`(1 − p) ρ + p D_B ρ`; so for `0 ≤ p ≤ 1` it maps density matrices to density matrices. -/

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [DecidableEq β]

/-- Projector on block `b`. -/
noncomputable def blockProj (blk : ι → β) (b : β) : Matrix ι ι ℂ :=
  diagonal fun x => if blk x = b then 1 else 0

lemma record_one_eq_sum (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    record blk 1 ρ = ∑ b ∈ univ.image blk, blockProj blk b * ρ * blockProj blk b := by
  ext x y
  rw [record_one_apply, Matrix.sum_apply]
  simp only [blockProj, mul_diagonal, diagonal_mul]
  have : ∀ b, (if blk x = b then (1 : ℂ) else 0) * ρ x y * (if blk y = b then 1 else 0) =
      if b = blk x then (if blk x = blk y then ρ x y else 0) else 0 := by
    intro b
    by_cases h1 : blk x = b <;> by_cases h2 : blk y = b <;> simp [h1, h2, eq_comm] <;>
      simp_all [eq_comm]
  simp only [this, Finset.sum_ite_eq', Finset.mem_image, Finset.mem_univ, true_and]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma record_eq_mix (blk : ι → β) (p : ℝ) (ρ : Matrix ι ι ℂ) :
    record blk p ρ = (1 - p) • ρ + p • record blk 1 ρ := by
  ext x y
  simp only [record, of_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  split_ifs <;> push_cast <;> ring

/-- The block record (`0 ≤ p ≤ 1`) maps positive semidefinite matrices to positive
semidefinite matrices, and keeps the trace: it is a dephasing channel. -/
theorem record_posSemidef (blk : ι → β) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) : (record blk p ρ).PosSemidef := by
  rw [record_eq_mix, record_one_eq_sum]
  refine (hρ.smul (by linarith : (0 : ℝ) ≤ 1 - p)).add (PosSemidef.smul ?_ hp0)
  refine posSemidef_sum _ fun b _ => ?_
  have hP : (blockProj blk b)ᴴ = blockProj blk b := by
    simp only [blockProj, diagonal_conjTranspose]
    congr 1; funext x; split_ifs <;> simp_all
  simpa [hP] using hρ.mul_mul_conjTranspose_same (blockProj blk b)

end Channel

section Chain

/-! ## The chain: `N = n + 1` sites `0 … n`, links `x — x+1`, block map `x ↦ x / B` -/

variable {n : ℕ}

/-- Hopping on the open chain, `H = -J ∑_x (|x⟩⟨x+1| + |x+1⟩⟨x|)`. -/
noncomputable def chainH (n : ℕ) (J : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  hop (fun i : Fin n => i.castSucc) (fun i => i.succ) (fun _ => J)

/-- Site coordinate `x`. -/
def coord (x : Fin (n + 1)) : ℝ := ((x : ℕ) : ℝ)

/-- Velocity on the chain, `V = i [H, X]`. -/
noncomputable def chainV (n : ℕ) (J : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  velOp (chainH n J) coord

/-- Block label of a site: `x / B`. -/
def blk (B : ℕ) (x : Fin (n + 1)) : ℕ := (x : ℕ) / B

lemma cur_chain (J : ℝ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i : Fin n) :
    cur (fun i : Fin n => i.castSucc) (fun i => i.succ) (fun _ => J) coord ρ i =
      2 * J * (ρ i.succ i.castSucc).im := by
  simp [cur, coord]

/-- **Theorem 1 (`vel_formula`).** `tr(Vρ) = 2J ∑_x Im ρ_{x+1,x}`: velocity lives
on the links. -/
theorem vel_formula (J : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsHermitian) :
    trace (chainV n J * ρ) = ((2 * J * ∑ i : Fin n, (ρ i.succ i.castSucc).im : ℝ) : ℂ) := by
  rw [chainV, chainH, vel_formula_general _ _ _ _ hρ]
  simp only [cur_chain, Finset.mul_sum]

/-- The same, written with `ρ_{x,x+1}`: `tr(Vρ) = -2J ∑_x Im ρ_{x,x+1}`. -/
theorem vel_formula' (J : ℝ) {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hρ : ρ.IsHermitian) :
    trace (chainV n J * ρ) = ((-2 * J * ∑ i : Fin n, (ρ i.castSucc i.succ).im : ℝ) : ℂ) := by
  rw [vel_formula J hρ]
  congr 1
  have : ∀ i : Fin n, (ρ i.castSucc i.succ).im = -(ρ i.succ i.castSucc).im := by
    intro i
    rw [← hρ.apply i.castSucc i.succ]
    simp
  simp only [this, Finset.sum_neg_distrib]
  ring

/-- **Theorem 2 (`record_keeps_position`).** The block record (any strength) leaves
every position probability and the mean position unchanged. -/
theorem chain_record_keeps_position (B : ℕ) (p : ℝ)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (∀ x, record (blk B) p ρ x x = ρ x x) ∧
      trace (posOp coord * record (blk B) p ρ) = trace (posOp coord * ρ) :=
  ⟨record_diag (blk B) p ρ, record_keeps_position (blk B) p ρ coord⟩

/-- A link `x — x+1` crosses a block edge exactly when `B ∣ x + 1`. -/
lemma blk_link_ne (B : ℕ) (i : Fin n) :
    blk B i.castSucc ≠ blk B i.succ ↔ B ∣ (i : ℕ) + 1 := by
  simp only [blk, Fin.val_castSucc, Fin.val_succ, Nat.succ_div]
  split_ifs with h <;> simp [h]

/-- **Theorem 3 (`record_cuts_edges`, partial).** A record of strength `p` removes
exactly `p ×` (the current on block-edge links `B ∣ x+1`). -/
theorem chain_record_cuts_partial (J : ℝ) (B : ℕ) (p : ℝ)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsHermitian) :
    trace (chainV n J * record (blk B) p ρ) =
      ((2 * J * ∑ i : Fin n, (ρ i.succ i.castSucc).im
        - p * (2 * J * ∑ i ∈ univ.filter (fun i : Fin n => B ∣ (i : ℕ) + 1),
            (ρ i.succ i.castSucc).im) : ℝ) : ℂ) := by
  rw [chainV, chainH, record_cuts_edges_partial _ _ _ _ _ _ hρ]
  congr 2
  · simp only [cur_chain, Finset.mul_sum]
  · rw [Finset.filter_congr (fun i _ => blk_link_ne B i)]
    simp only [cur_chain, Finset.mul_sum]

/-- **Theorem 3 (`record_cuts_edges`, full record `D_B`).** After the record only the
links inside a block carry velocity: `tr(V D_B ρ) = 2J ∑_{x : B ∤ x+1} Im ρ_{x+1,x}`. -/
theorem chain_record_cuts (J : ℝ) (B : ℕ)
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsHermitian) :
    trace (chainV n J * record (blk B) 1 ρ) =
      ((2 * J * ∑ i ∈ univ.filter (fun i : Fin n => ¬ B ∣ (i : ℕ) + 1),
          (ρ i.succ i.castSucc).im : ℝ) : ℂ) := by
  rw [chain_record_cuts_partial J B 1 hρ]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => B ∣ (i : ℕ) + 1)]
  ring

end Chain

section Packet

/-! ## Theorem 4: smooth packets lose `1/B` of their current

Links `i = 0 … n-1` carry currents `j i`; `n = m·B` with `B = c + 1`, so the chain splits
into `m` windows of `B` links, each ending in exactly one block-edge link (`B ∣ i+1`).
Abel summation inside a window gives the exact identity
`B·j_edge − Σ_window j = Σ_{s<c} (s+1)(j_{s+1} − j_s)`, which yields both bounds. -/

/-- Abel summation in one window: `(c+1) g c − Σ_{r ≤ c} g r = Σ_{s < c} (s+1)(g(s+1) − g s)`. -/
lemma window_identity (g : ℕ → ℝ) (c : ℕ) :
    ((c : ℝ) + 1) * g c - ∑ r ∈ range (c + 1), g r =
      ∑ s ∈ range c, ((s : ℝ) + 1) * (g (s + 1) - g s) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun s => ((s : ℝ) + 1) * (g (s + 1) - g s)),
      ← ih]
    push_cast; ring

/-- Splitting `range (m·B)` into `m` windows of length `B`. -/
lemma sum_windows (F : ℕ → ℝ) (m B : ℕ) :
    ∑ i ∈ range (m * B), F i = ∑ k ∈ range m, ∑ r ∈ range B, F (k * B + r) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma dvd_window_iff (c k r : ℕ) : (c + 1) ∣ k * (c + 1) + r + 1 ↔ (c + 1) ∣ r + 1 := by
  rw [add_assoc]; exact (Nat.dvd_add_right (dvd_mul_left _ _))

lemma not_dvd_of_lt {c r : ℕ} (hr : r < c) : ¬ (c + 1) ∣ r + 1 := by
  intro h; have := Nat.le_of_dvd (Nat.succ_pos r) h; omega

/-- In each window only the last link is a block edge. -/
lemma edge_window (c k : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ range (c + 1), (if (c + 1) ∣ k * (c + 1) + r + 1 then F r else 0) = F c := by
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp [dvd_window_iff]
  · intro r hr
    rw [Finset.mem_range] at hr
    simp [dvd_window_iff, not_dvd_of_lt hr]

lemma inner_window (c k : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ range (c + 1), (if (c + 1) ∣ k * (c + 1) + r + 1 then 0 else F r) =
      ∑ r ∈ range c, F r := by
  rw [Finset.sum_range_succ]
  simp only [dvd_window_iff, dvd_refl, ite_true, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  simp [not_dvd_of_lt hr]

lemma sum_succ_id (c : ℕ) : ∑ s ∈ range c, ((s : ℝ) + 1) = (c : ℝ) * (c + 1) / 2 := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Total current on the links `0 … n-1`. -/
def total (j : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, j i

/-- Current on block-edge links (`B ∣ i+1`). -/
def edge (j : ℕ → ℝ) (B n : ℕ) : ℝ := ∑ i ∈ range n, if B ∣ i + 1 then j i else 0

/-- Variation of the current across non-edge links, i.e. inside the windows. -/
def innerVar (j : ℕ → ℝ) (B n : ℕ) : ℝ :=
  ∑ i ∈ range n, if B ∣ i + 1 then 0 else |j (i + 1) - j i|

/-- The full variation `Σ_{i+1<n} |j(i+1) − j i|`. -/
def totalVar (j : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n - 1), |j (i + 1) - j i|

lemma edge_identity (j : ℕ → ℝ) (m c : ℕ) :
    ((c : ℝ) + 1) * edge j (c + 1) (m * (c + 1)) - total j (m * (c + 1)) =
      ∑ k ∈ range m, ∑ s ∈ range c,
        ((s : ℝ) + 1) * (j (k * (c + 1) + s + 1) - j (k * (c + 1) + s)) := by
  rw [edge, total, sum_windows, sum_windows, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [edge_window c k (fun r => j (k * (c + 1) + r))]
  exact window_identity (fun r => j (k * (c + 1) + r)) c

/-- **Theorem 4 (variation form).** With `B = c+1` and `n = m·B` links,
`|B·edge − total| ≤ (B−1) · innerVar`, i.e. `|edge − total/B| ≤ (B−1)/B · innerVar`. -/
theorem edge_share_var (j : ℕ → ℝ) (m c : ℕ) :
    |((c : ℝ) + 1) * edge j (c + 1) (m * (c + 1)) - total j (m * (c + 1))| ≤
      (c : ℝ) * innerVar j (c + 1) (m * (c + 1)) := by
  rw [edge_identity, innerVar, sum_windows, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [inner_window c k (fun r => |j (k * (c + 1) + r + 1) - j (k * (c + 1) + r)|),
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [Finset.mem_range] at hs
  rw [abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have : (s : ℝ) + 1 ≤ c := by exact_mod_cast hs
  exact this

/-- **Theorem 4 (step form).** If neighbouring link currents differ by at most `δ`,
`|B·edge − total| ≤ m·B(B−1)/2·δ`, i.e. `|edge − total/B| ≤ m(B−1)δ/2 = n(B−1)δ/(2B)`. -/
theorem edge_share_step (j : ℕ → ℝ) (m c : ℕ) (δ : ℝ)
    (hδ : ∀ i, i + 1 < m * (c + 1) → |j (i + 1) - j i| ≤ δ) :
    |((c : ℝ) + 1) * edge j (c + 1) (m * (c + 1)) - total j (m * (c + 1))| ≤
      (m : ℝ) * ((c : ℝ) * (c + 1) / 2) * δ := by
  rw [edge_identity]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk : ∀ k ∈ range m, |∑ s ∈ range c,
      ((s : ℝ) + 1) * (j (k * (c + 1) + s + 1) - j (k * (c + 1) + s))| ≤
        (c : ℝ) * (c + 1) / 2 * δ := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← sum_succ_id, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
    rw [Finset.mem_range] at hs
    rw [abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hδ
    have : (k + 1) * (c + 1) ≤ m * (c + 1) := Nat.mul_le_mul_right _ hk
    nlinarith
  refine (Finset.sum_le_sum hk).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf; rfl

/-- The inner variation is at most the full variation. -/
theorem innerVar_le_totalVar (j : ℕ → ℝ) (m c : ℕ) :
    innerVar j (c + 1) (m * (c + 1)) ≤ totalVar j (m * (c + 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [innerVar, totalVar]
  obtain ⟨n', hn'⟩ : ∃ n', m * (c + 1) = n' + 1 := ⟨m * (c + 1) - 1, by
    have : 1 ≤ m * (c + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega⟩
  rw [innerVar, totalVar, hn', Finset.sum_range_succ, Nat.add_sub_cancel]
  have hlast : (c + 1) ∣ n' + 1 := by rw [← hn']; exact dvd_mul_left _ _
  simp only [hlast, ite_true, add_zero]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

end Packet

section PacketChain

/-! ## Theorem 4 on the chain: the record keeps `(1 − p/B)` of a smooth packet's velocity -/

variable {n : ℕ}

lemma chain_total (J : ℝ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (j : ℕ → ℝ)
    (hj : ∀ i : Fin n, j i = 2 * J * (ρ i.succ i.castSucc).im) :
    2 * J * ∑ i : Fin n, (ρ i.succ i.castSucc).im = total j n := by
  rw [total, ← Fin.sum_univ_eq_sum_range j n, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hj i).symm

lemma chain_edge (J : ℝ) (B : ℕ) (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (j : ℕ → ℝ)
    (hj : ∀ i : Fin n, j i = 2 * J * (ρ i.succ i.castSucc).im) :
    2 * J * ∑ i ∈ univ.filter (fun i : Fin n => B ∣ (i : ℕ) + 1), (ρ i.succ i.castSucc).im =
      edge j B n := by
  rw [edge, ← Fin.sum_univ_eq_sum_range (fun i => if B ∣ i + 1 then j i else 0) n,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [hj]

/-- **Theorem 4 on the chain.** For a chain of `n = m·B` links (`B = c+1`) with link
currents `j`, the record of strength `p` leaves velocity `total − p·edge`, and this is
`(1 − p/B)·total` up to `|p|·(B−1)/B·innerVar` (and `innerVar ≤ totalVar`). -/
theorem chain_smooth_packet (J : ℝ) (m c : ℕ) (p : ℝ) (hn : n = m * (c + 1))
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsHermitian)
    (j : ℕ → ℝ) (hj : ∀ i : Fin n, j i = 2 * J * (ρ i.succ i.castSucc).im) :
    trace (chainV n J * ρ) = (total j n : ℂ) ∧
      trace (chainV n J * record (blk (c + 1)) p ρ) =
        ((total j n - p * edge j (c + 1) n : ℝ) : ℂ) ∧
      |(total j n - p * edge j (c + 1) n) - (1 - p / ((c : ℝ) + 1)) * total j n| ≤
        |p| * ((c : ℝ) / ((c : ℝ) + 1)) * innerVar j (c + 1) n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [vel_formula J hρ, chain_total J ρ j hj]
  · rw [chain_record_cuts_partial J (c + 1) p hρ, chain_total J ρ j hj, chain_edge J _ ρ j hj]
  · subst hn
    have hB : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    have key := edge_share_var j m c
    have : (total j (m * (c + 1)) - p * edge j (c + 1) (m * (c + 1)))
        - (1 - p / ((c : ℝ) + 1)) * total j (m * (c + 1)) =
        -(p / ((c : ℝ) + 1)) * (((c : ℝ) + 1) * edge j (c + 1) (m * (c + 1))
          - total j (m * (c + 1))) := by
      field_simp; ring
    rw [this, abs_mul, abs_neg, abs_div, abs_of_pos hB]
    calc |p| / ((c : ℝ) + 1) * |((c : ℝ) + 1) * edge j (c + 1) (m * (c + 1))
          - total j (m * (c + 1))|
        ≤ |p| / ((c : ℝ) + 1) * ((c : ℝ) * innerVar j (c + 1) (m * (c + 1))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = |p| * ((c : ℝ) / ((c : ℝ) + 1)) * innerVar j (c + 1) (m * (c + 1)) := by ring

/-- **Theorem 4 on the chain, step form.** If neighbouring link currents differ by at most
`δ`, the retained velocity is `(1 − p/B)·total` up to `|p|·m(B−1)δ/2 = |p|·n(B−1)δ/(2B)`. -/
theorem chain_smooth_packet_step (J : ℝ) (m c : ℕ) (p δ : ℝ) (hn : n = m * (c + 1))
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hρ : ρ.IsHermitian)
    (j : ℕ → ℝ) (hj : ∀ i : Fin n, j i = 2 * J * (ρ i.succ i.castSucc).im)
    (hδ : ∀ i, i + 1 < n → |j (i + 1) - j i| ≤ δ) :
    trace (chainV n J * record (blk (c + 1)) p ρ) =
        ((total j n - p * edge j (c + 1) n : ℝ) : ℂ) ∧
      |(total j n - p * edge j (c + 1) n) - (1 - p / ((c : ℝ) + 1)) * total j n| ≤
        |p| * (m : ℝ) * (c : ℝ) / 2 * δ := by
  refine ⟨(chain_smooth_packet J m c p hn hρ j hj).2.1, ?_⟩
  subst hn
  have hB : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have key := edge_share_step j m c δ hδ
  have : (total j (m * (c + 1)) - p * edge j (c + 1) (m * (c + 1)))
      - (1 - p / ((c : ℝ) + 1)) * total j (m * (c + 1)) =
      -(p / ((c : ℝ) + 1)) * (((c : ℝ) + 1) * edge j (c + 1) (m * (c + 1))
        - total j (m * (c + 1))) := by
    field_simp; ring
  rw [this, abs_mul, abs_neg, abs_div, abs_of_pos hB]
  calc |p| / ((c : ℝ) + 1) * |((c : ℝ) + 1) * edge j (c + 1) (m * (c + 1))
        - total j (m * (c + 1))|
      ≤ |p| / ((c : ℝ) + 1) * ((m : ℝ) * ((c : ℝ) * (c + 1) / 2) * δ) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = |p| * (m : ℝ) * (c : ℝ) / 2 * δ := by field_simp

end PacketChain

section Cube

/-! ## Theorem 5: the cube `{0,…,n}³` with cubic blocks of side `B`

Links `(d, x)` join `x` to `x + e_d`; a link with `x_d = n` would leave the cube, so it is a
self-loop with amplitude `0` (it adds nothing to `H`). Velocity component `c` uses the
coordinate `x_c`; blocks are `x ↦ (x_0/B, x_1/B, x_2/B)`. -/

variable {n : ℕ}

/-- Sites of the cube. -/
abbrev Site (n : ℕ) := Fin 3 → Fin (n + 1)

/-- One step up along an axis (stays put at the far face). -/
def up (y : Fin (n + 1)) : Fin (n + 1) := ⟨min (y.val + 1) n, by omega⟩

/-- `x + e_d` (or `x` at the far face). -/
def step (d : Fin 3) (x : Site n) : Site n := Function.update x d (up (x d))

/-- Amplitude of link `(d, x)`: `J` inside the cube, `0` for the far-face self-loops. -/
noncomputable def cubeJ (J : ℝ) (ℓ : Fin 3 × Site n) : ℝ := if ((ℓ.2 ℓ.1 : ℕ) < n) then J else 0

/-- Hopping on the cube, `H = -J ∑_{x, d} (|x⟩⟨x+e_d| + h.c.)`. -/
noncomputable def cubeH (n : ℕ) (J : ℝ) : Matrix (Site n) (Site n) ℂ :=
  hop (fun ℓ : Fin 3 × Site n => ℓ.2) (fun ℓ => step ℓ.1 ℓ.2) (cubeJ J)

/-- Coordinate `x_c`. -/
def cc (c : Fin 3) (x : Site n) : ℝ := ((x c : ℕ) : ℝ)

/-- Velocity component `V_c = i [H, X_c]`. -/
noncomputable def cubeV (n : ℕ) (J : ℝ) (c : Fin 3) : Matrix (Site n) (Site n) ℂ :=
  velOp (cubeH n J) (cc c)

/-- Cubic block label. -/
def blk3 (B : ℕ) (x : Site n) : Fin 3 → ℕ := fun i => (x i : ℕ) / B

lemma up_val (y : Fin (n + 1)) : (up y).val = if y.val < n then y.val + 1 else y.val := by
  simp only [up]; split_ifs <;> omega

lemma cc_step (c d : Fin 3) (x : Site n) :
    cc c (step d x) - cc c x = if d = c ∧ (x c : ℕ) < n then 1 else 0 := by
  simp only [cc, step]
  by_cases hd : d = c
  · subst hd
    by_cases h : (x d).val < n <;> simp [Function.update_self, up_val, h]
  · simp [Function.update_of_ne (Ne.symm hd), hd]

lemma cur_cube (J : ℝ) (c : Fin 3) (ρ : Matrix (Site n) (Site n) ℂ) (d : Fin 3) (x : Site n) :
    cur (fun ℓ : Fin 3 × Site n => ℓ.2) (fun ℓ => step ℓ.1 ℓ.2) (cubeJ J) (cc c) ρ (d, x) =
      if d = c ∧ (x c : ℕ) < n then 2 * J * (ρ (step c x) x).im else 0 := by
  simp only [cur, cc_step, cubeJ]
  by_cases h : d = c ∧ (x c : ℕ) < n
  · obtain ⟨rfl, h2⟩ := h; simp [h2]
  · simp [h]

/-- **Theorem 5, the cut.** A link is cut by the cubic record exactly when it crosses a
block face: it lies inside the cube and `B ∣ x_d + 1`. -/
theorem cube_link_cut (B : ℕ) (d : Fin 3) (x : Site n) :
    blk3 B x ≠ blk3 B (step d x) ↔ (x d : ℕ) < n ∧ B ∣ (x d : ℕ) + 1 := by
  have hupd : blk3 B (step d x) = Function.update (blk3 B x) d ((up (x d)).val / B) := by
    funext i
    simp only [blk3, step, Function.update_apply]
    split_ifs <;> rfl
  rw [hupd, Ne, eq_comm, Function.update_eq_self_iff, up_val]
  simp only [blk3]
  split_ifs with h
  · rw [Nat.succ_div]; split_ifs with h' <;> simp [h, h']
  · simp [h]

lemma sum_links (F : Fin 3 → Site n → ℝ) (c : Fin 3) (P : Fin 3 → Site n → Prop)
    [∀ d x, Decidable (P d x)] (G : Site n → ℝ)
    (hF : ∀ d x, F d x = if d = c ∧ P d x then G x else 0) :
    ∑ ℓ : Fin 3 × Site n, F ℓ.1 ℓ.2 = ∑ x ∈ univ.filter (fun x => P c x), G x := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c, Finset.sum_filter]
  · exact Finset.sum_congr rfl fun x _ => by rw [hF]; simp
  · intro d _ hd
    exact Finset.sum_eq_zero fun x _ => by rw [hF]; simp [hd]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **Theorem 5 (velocity).** `tr(V_c ρ) = 2J ∑_{x : x_c < n} Im ρ_{x+e_c, x}`. -/
theorem cube_vel_formula (J : ℝ) (c : Fin 3) {ρ : Matrix (Site n) (Site n) ℂ}
    (hρ : ρ.IsHermitian) :
    trace (cubeV n J c * ρ) =
      ((∑ x ∈ univ.filter (fun x : Site n => (x c : ℕ) < n),
        2 * J * (ρ (step c x) x).im : ℝ) : ℂ) := by
  rw [cubeV, cubeH, vel_formula_general _ _ _ _ hρ]
  congr 1
  exact sum_links (fun d x => cur _ _ (cubeJ J) (cc c) ρ (d, x)) c
    (fun _ x => (x c : ℕ) < n) _ (fun d x => by rw [cur_cube])

/-- **Theorem 5 (record).** The cubic record of strength `p` removes exactly `p ×` the
`c`-current on links crossing a block face perpendicular to `c`; links along other axes
carry no `c`-velocity, and links inside blocks are untouched. -/
theorem cube_record_cuts_partial (J : ℝ) (c : Fin 3) (B : ℕ) (p : ℝ)
    {ρ : Matrix (Site n) (Site n) ℂ} (hρ : ρ.IsHermitian) :
    trace (cubeV n J c * record (blk3 B) p ρ) =
      ((∑ x ∈ univ.filter (fun x : Site n => (x c : ℕ) < n), 2 * J * (ρ (step c x) x).im
        - p * ∑ x ∈ univ.filter (fun x : Site n => (x c : ℕ) < n ∧ B ∣ (x c : ℕ) + 1),
            2 * J * (ρ (step c x) x).im : ℝ) : ℂ) := by
  rw [cubeV, cubeH, record_cuts_edges_partial _ _ _ _ _ _ hρ]
  congr 2
  · exact sum_links (fun d x => cur _ _ (cubeJ J) (cc c) ρ (d, x)) c
      (fun _ x => (x c : ℕ) < n) _ (fun d x => by rw [cur_cube])
  · rw [Finset.sum_filter]
    rw [sum_links (fun d x => if blk3 B x ≠ blk3 B (step d x)
        then cur _ _ (cubeJ J) (cc c) ρ (d, x) else 0) c
      (fun d x => blk3 B x ≠ blk3 B (step d x) ∧ (x c : ℕ) < n)
      (fun x => 2 * J * (ρ (step c x) x).im) (fun d x => by
        rw [cur_cube]
        split_ifs <;> first | rfl | (exfalso; tauto))]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cube_link_cut]; tauto

/-- **Theorem 5 (full record).** Only the `c`-links inside a block keep their current. -/
theorem cube_record_cuts (J : ℝ) (c : Fin 3) (B : ℕ)
    {ρ : Matrix (Site n) (Site n) ℂ} (hρ : ρ.IsHermitian) :
    trace (cubeV n J c * record (blk3 B) 1 ρ) =
      ((∑ x ∈ univ.filter (fun x : Site n => (x c : ℕ) < n ∧ ¬ B ∣ (x c : ℕ) + 1),
            2 * J * (ρ (step c x) x).im : ℝ) : ℂ) := by
  rw [cube_record_cuts_partial J c B 1 hρ, one_mul]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun x : Site n => (x c : ℕ) < n))
    (fun x : Site n => B ∣ (x c : ℕ) + 1), Finset.filter_filter, Finset.filter_filter]
  ring

end Cube

end TopDown.Floor.CoarseRecords
