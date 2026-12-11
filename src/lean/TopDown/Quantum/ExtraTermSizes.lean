import TopDown.Quantum.DiracInFieldOnSites

/-!
# Sizes: how large the extra terms are (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-010
**Shows:**
- Formalises top-down statements including fin_sm, fin_sub, fin_add, summ, fin_cmm, up_smul.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.ExtraTermSizes

open Quaternion TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Body.DiracWalk TopDown.Quantum.DiracInFieldOnSites

noncomputable section

/-- A number at every site times an amplitude. -/
def sm (c : Z3 → ℝ) (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] := fun n => c n • ψ n

/-- The number taken past the move along one axis: `c·M − M·c`. -/
def cmm (q : ℍ[ℝ]) (a : Fin 3) (c : Z3 → ℝ) (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] :=
  fun n => c n • move q a ψ n - move q a (sm c ψ) n

theorem fin_sm (c : Z3 → ℝ) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) : Fin0 (sm c ψ) :=
  hψ.subset fun n hn h0 => hn (by show c n • ψ n = 0; rw [show ψ n = 0 from h0, smul_zero])

theorem fin_sub {f g : Z3 → ℍ[ℝ]} (hf : Fin0 f) (hg : Fin0 g) : Fin0 (fun n => f n - g n) :=
  (hf.union hg).subset (Function.support_sub f g)

theorem fin_add {f g : Z3 → ℍ[ℝ]} (hf : Fin0 f) (hg : Fin0 g) : Fin0 (fun n => f n + g n) :=
  (hf.union hg).subset (Function.support_add f g)

theorem summ {f : Z3 → ℍ[ℝ]} (hf : Fin0 f) : Summable fun n => normSq (f n) :=
  summable_of_hasFiniteSupport
    (hf.subset fun n hn h0 => hn (by show normSq (f n) = 0; rw [show f n = 0 from h0, map_zero]))

theorem fin_cmm (q : ℍ[ℝ]) (a : Fin 3) (c : Z3 → ℝ) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    Fin0 (cmm q a c ψ) :=
  fin_sub (fin_sm c (move_fin q a hψ)) (move_fin q a (fin_sm c hψ))

theorem up_smul (q : ℍ[ℝ]) (r : ℝ) (χ : ℍ[ℝ]) : up q (r • χ) = r • up q χ := by
  simp only [up, mul_smul_comm, smul_mul_assoc]; module

theorem dn_smul (q : ℍ[ℝ]) (r : ℝ) (χ : ℍ[ℝ]) : dn q (r • χ) = r • dn q χ := by
  simp only [dn, mul_smul_comm, smul_mul_assoc]; module

theorem nsq_smul (r : ℝ) (χ : ℍ[ℝ]) : normSq (r • χ) = r ^ 2 * normSq χ := by
  simp only [normSq_def']; simp; ring

/-- **A number past the move along one axis.** -/
theorem comm_axis {q : ℍ[ℝ]} (hq : q = Iq ∨ q = Jq ∨ q = Kq) (a : Fin 3) (c : Z3 → ℝ) (δ : ℝ)
    (h1 : ∀ n, |c n - c (n - ax a)| ≤ δ) (h2 : ∀ n, |c n - c (n + ax a)| ≤ δ)
    {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (cmm q a c ψ n) ≤ δ ^ 2 * ∑' n, normSq (ψ n) := by
  have e : ∀ n, cmm q a c ψ n = up q ((c n - c (n - ax a)) • ψ (n - ax a))
      + dn q ((c n - c (n + ax a)) • ψ (n + ax a)) := by
    intro n
    simp only [cmm, sm, move_eq, up_smul, dn_smul]
    module
  have pt : ∀ n, normSq (cmm q a c ψ n) ≤ δ ^ 2 * normSq (move q a ψ n) := by
    intro n
    rw [e, split_sq hq, move_eq, split_sq hq, up_smul, dn_smul, nsq_smul, nsq_smul, mul_add]
    have b1 : (c n - c (n - ax a)) ^ 2 ≤ δ ^ 2 := by
      have := h1 n; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have b2 : (c n - c (n + ax a)) ^ 2 ≤ δ ^ 2 := by
      have := h2 n; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact add_le_add (mul_le_mul_of_nonneg_right b1 (normSq_nonneg))
      (mul_le_mul_of_nonneg_right b2 (normSq_nonneg))
  calc ∑' n, normSq (cmm q a c ψ n) ≤ ∑' n, δ ^ 2 * normSq (move q a ψ n) :=
        Summable.tsum_le_tsum pt (summ (fin_cmm q a c hψ)) ((summ (move_fin q a hψ)).mul_left _)
    _ = δ ^ 2 * ∑' n, normSq (move q a ψ n) := tsum_mul_left
    _ = δ ^ 2 * ∑' n, normSq (ψ n) := by rw [move_norm hq a hψ]

theorem three_sq (x y z : ℍ[ℝ]) :
    normSq (x + y + z) ≤ 3 * (normSq x + normSq y + normSq z) := by
  simp only [normSq_def']
  simp
  nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.re - z.re), sq_nonneg (y.re - z.re),
    sq_nonneg (x.imI - y.imI), sq_nonneg (x.imI - z.imI), sq_nonneg (y.imI - z.imI),
    sq_nonneg (x.imJ - y.imJ), sq_nonneg (x.imJ - z.imJ), sq_nonneg (y.imJ - z.imJ),
    sq_nonneg (x.imK - y.imK), sq_nonneg (x.imK - z.imK), sq_nonneg (y.imK - z.imK)]

theorem move_sub' (q : ℍ[ℝ]) (a : Fin 3) (f g : Z3 → ℍ[ℝ]) :
    move q a (fun n => f n - g n) = fun n => move q a f n - move q a g n := by
  have h : (fun n => f n - g n) = f + (-1 : ℝ) • g := by funext n; simp [sub_eq_add_neg]
  rw [h, move_add, move_smul]
  funext n; simp [sub_eq_add_neg]

/-- **A number past the whole move of a handedness.** If `c` changes by at most `δ` between
neighbouring sites along each axis, the size of `(c·S − S·c) ψ` is at most `9 δ²` times the size
of `ψ`. -/
theorem comm_move (c : Z3 → ℝ) (δ : ℝ)
    (h1 : ∀ a n, |c n - c (n - ax a)| ≤ δ) (h2 : ∀ a n, |c n - c (n + ax a)| ≤ δ)
    {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (c n • weylMove ψ n - weylMove (sm c ψ) n) ≤ 9 * δ ^ 2 * ∑' n, normSq (ψ n) := by
  have qI : Iq = Iq ∨ Iq = Jq ∨ Iq = Kq := Or.inl rfl
  have qJ : Jq = Iq ∨ Jq = Jq ∨ Jq = Kq := Or.inr (Or.inl rfl)
  have qK : Kq = Iq ∨ Kq = Jq ∨ Kq = Kq := Or.inr (Or.inr rfl)
  set ψ2 := move Kq 2 ψ with hψ2
  set ψ1 := move Jq 1 ψ2 with hψ1
  have f2 : Fin0 ψ2 := move_fin _ _ hψ
  have f1 : Fin0 ψ1 := move_fin _ _ f2
  set A := cmm Iq 0 c ψ1 with hA
  set B := move Iq 0 (cmm Jq 1 c ψ2) with hB
  set C := move Iq 0 (move Jq 1 (cmm Kq 2 c ψ)) with hC
  have fA : Fin0 A := fin_cmm _ _ _ f1
  have fB : Fin0 B := move_fin _ _ (fin_cmm _ _ _ f2)
  have fC : Fin0 C := move_fin _ _ (move_fin _ _ (fin_cmm _ _ _ hψ))
  have tele : ∀ n, c n • weylMove ψ n - weylMove (sm c ψ) n = A n + B n + C n := by
    intro n
    have eB : B = fun n => move Iq 0 (sm c ψ1) n - move Iq 0 (move Jq 1 (sm c ψ2)) n := by
      rw [hB]
      have : cmm Jq 1 c ψ2 = fun n => sm c ψ1 n - move Jq 1 (sm c ψ2) n := rfl
      rw [this, move_sub']
    have eC : C = fun n => move Iq 0 (move Jq 1 (sm c ψ2)) n
        - move Iq 0 (move Jq 1 (move Kq 2 (sm c ψ))) n := by
      rw [hC]
      have : cmm Kq 2 c ψ = fun n => sm c ψ2 n - move Kq 2 (sm c ψ) n := rfl
      rw [this, move_sub', move_sub']
    rw [eB, eC]
    show c n • move Iq 0 ψ1 n - move Iq 0 (move Jq 1 (move Kq 2 (sm c ψ))) n
      = (c n • move Iq 0 ψ1 n - move Iq 0 (sm c ψ1) n)
        + (move Iq 0 (sm c ψ1) n - move Iq 0 (move Jq 1 (sm c ψ2)) n)
        + (move Iq 0 (move Jq 1 (sm c ψ2)) n - move Iq 0 (move Jq 1 (move Kq 2 (sm c ψ))) n)
    module
  have sA := comm_axis qI 0 c δ (h1 0) (h2 0) f1
  have sB : ∑' n, normSq (B n) ≤ δ ^ 2 * ∑' n, normSq (ψ2 n) := by
    rw [hB, move_norm qI 0 (fin_cmm _ _ _ f2)]
    exact comm_axis qJ 1 c δ (h1 1) (h2 1) f2
  have sC : ∑' n, normSq (C n) ≤ δ ^ 2 * ∑' n, normSq (ψ n) := by
    rw [hC, move_norm qI 0 (move_fin _ _ (fin_cmm _ _ _ hψ)), move_norm qJ 1 (fin_cmm _ _ _ hψ)]
    exact comm_axis qK 2 c δ (h1 2) (h2 2) hψ
  have n2 : ∑' n, normSq (ψ2 n) = ∑' n, normSq (ψ n) := move_norm qK 2 hψ
  have n1 : ∑' n, normSq (ψ1 n) = ∑' n, normSq (ψ n) := by rw [hψ1, move_norm qJ 1 f2, n2]
  rw [n1] at sA
  rw [n2] at sB
  have hsum : Summable fun n => 3 * (normSq (A n) + normSq (B n) + normSq (C n)) :=
    (((summ fA).add (summ fB)).add (summ fC)).mul_left 3
  have hl : Summable fun n => normSq (c n • weylMove ψ n - weylMove (sm c ψ) n) := by
    have : (fun n => normSq (c n • weylMove ψ n - weylMove (sm c ψ) n))
        = fun n => normSq (A n + B n + C n) := by funext n; rw [tele]
    rw [this]
    exact summ (fin_add (fin_add fA fB) fC)
  calc ∑' n, normSq (c n • weylMove ψ n - weylMove (sm c ψ) n)
      ≤ ∑' n, 3 * (normSq (A n) + normSq (B n) + normSq (C n)) :=
        Summable.tsum_le_tsum (fun n => by rw [tele]; exact three_sq _ _ _) hl hsum
    _ = 3 * (∑' n, normSq (A n) + ∑' n, normSq (B n) + ∑' n, normSq (C n)) := by
        rw [tsum_mul_left, Summable.tsum_add ((summ fA).add (summ fB)) (summ fC),
          Summable.tsum_add (summ fA) (summ fB)]
    _ ≤ 3 * (δ ^ 2 * ∑' n, normSq (ψ n) + δ ^ 2 * ∑' n, normSq (ψ n)
          + δ ^ 2 * ∑' n, normSq (ψ n)) := by
        have := add_le_add (add_le_add sA sB) sC
        linarith
    _ = 9 * δ ^ 2 * ∑' n, normSq (ψ n) := by ring


/-! ## The same for the move undone, the move of the second handedness -/

/-- The number taken past the move undone along one axis. -/
def cmi (q : ℍ[ℝ]) (a : Fin 3) (c : Z3 → ℝ) (ψ : Z3 → ℍ[ℝ]) : Z3 → ℍ[ℝ] :=
  fun n => c n • moveInv q a ψ n - moveInv q a (sm c ψ) n

theorem fin_cmi (q : ℍ[ℝ]) (a : Fin 3) (c : Z3 → ℝ) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    Fin0 (cmi q a c ψ) :=
  fin_sub (fin_sm c (moveInv_fin q a hψ)) (moveInv_fin q a (fin_sm c hψ))

/-- **A number past the move along one axis.** -/
theorem comm_axis_inv {q : ℍ[ℝ]} (hq : q = Iq ∨ q = Jq ∨ q = Kq) (a : Fin 3) (c : Z3 → ℝ) (δ : ℝ)
    (h1 : ∀ n, |c n - c (n - ax a)| ≤ δ) (h2 : ∀ n, |c n - c (n + ax a)| ≤ δ)
    {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (cmi q a c ψ n) ≤ δ ^ 2 * ∑' n, normSq (ψ n) := by
  have e : ∀ n, cmi q a c ψ n = up q ((c n - c (n + ax a)) • ψ (n + ax a))
      + dn q ((c n - c (n - ax a)) • ψ (n - ax a)) := by
    intro n
    simp only [cmi, sm, moveInv_eq, up_smul, dn_smul]
    module
  have pt : ∀ n, normSq (cmi q a c ψ n) ≤ δ ^ 2 * normSq (moveInv q a ψ n) := by
    intro n
    rw [e, split_sq hq, moveInv_eq, split_sq hq, up_smul, dn_smul, nsq_smul, nsq_smul, mul_add]
    have b1 : (c n - c (n - ax a)) ^ 2 ≤ δ ^ 2 := by
      have := h1 n; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have b2 : (c n - c (n + ax a)) ^ 2 ≤ δ ^ 2 := by
      have := h2 n; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact add_le_add (mul_le_mul_of_nonneg_right b2 (normSq_nonneg))
      (mul_le_mul_of_nonneg_right b1 (normSq_nonneg))
  calc ∑' n, normSq (cmi q a c ψ n) ≤ ∑' n, δ ^ 2 * normSq (moveInv q a ψ n) :=
        Summable.tsum_le_tsum pt (summ (fin_cmi q a c hψ)) ((summ (moveInv_fin q a hψ)).mul_left _)
    _ = δ ^ 2 * ∑' n, normSq (moveInv q a ψ n) := tsum_mul_left
    _ = δ ^ 2 * ∑' n, normSq (ψ n) := by rw [moveInv_norm hq a hψ]

theorem moveInv_sub' (q : ℍ[ℝ]) (a : Fin 3) (f g : Z3 → ℍ[ℝ]) :
    moveInv q a (fun n => f n - g n) = fun n => moveInv q a f n - moveInv q a g n := by
  have h : (fun n => f n - g n) = f + (-1 : ℝ) • g := by funext n; simp [sub_eq_add_neg]
  rw [h, moveInv_add, moveInv_smul]
  funext n; simp [sub_eq_add_neg]

/-- **A number past the whole move of a handedness.** If `c` changes by at most `δ` between
neighbouring sites along each axis, the size of `(c·S − S·c) ψ` is at most `9 δ²` times the size
of `ψ`. -/
theorem comm_moveInv (c : Z3 → ℝ) (δ : ℝ)
    (h1 : ∀ a n, |c n - c (n - ax a)| ≤ δ) (h2 : ∀ a n, |c n - c (n + ax a)| ≤ δ)
    {ψ : Z3 → ℍ[ℝ]} (hψ : Fin0 ψ) :
    ∑' n, normSq (c n • weylInv ψ n - weylInv (sm c ψ) n) ≤ 9 * δ ^ 2 * ∑' n, normSq (ψ n) := by
  have qI : Iq = Iq ∨ Iq = Jq ∨ Iq = Kq := Or.inl rfl
  have qJ : Jq = Iq ∨ Jq = Jq ∨ Jq = Kq := Or.inr (Or.inl rfl)
  have qK : Kq = Iq ∨ Kq = Jq ∨ Kq = Kq := Or.inr (Or.inr rfl)
  set ψ2 := moveInv Iq 0 ψ with hψ2
  set ψ1 := moveInv Jq 1 ψ2 with hψ1
  have f2 : Fin0 ψ2 := moveInv_fin _ _ hψ
  have f1 : Fin0 ψ1 := moveInv_fin _ _ f2
  set A := cmi Kq 2 c ψ1 with hA
  set B := moveInv Kq 2 (cmi Jq 1 c ψ2) with hB
  set C := moveInv Kq 2 (moveInv Jq 1 (cmi Iq 0 c ψ)) with hC
  have fA : Fin0 A := fin_cmi _ _ _ f1
  have fB : Fin0 B := moveInv_fin _ _ (fin_cmi _ _ _ f2)
  have fC : Fin0 C := moveInv_fin _ _ (moveInv_fin _ _ (fin_cmi _ _ _ hψ))
  have tele : ∀ n, c n • weylInv ψ n - weylInv (sm c ψ) n = A n + B n + C n := by
    intro n
    have eB : B = fun n => moveInv Kq 2 (sm c ψ1) n - moveInv Kq 2 (moveInv Jq 1 (sm c ψ2)) n := by
      rw [hB]
      have : cmi Jq 1 c ψ2 = fun n => sm c ψ1 n - moveInv Jq 1 (sm c ψ2) n := rfl
      rw [this, moveInv_sub']
    have eC : C = fun n => moveInv Kq 2 (moveInv Jq 1 (sm c ψ2)) n
        - moveInv Kq 2 (moveInv Jq 1 (moveInv Iq 0 (sm c ψ))) n := by
      rw [hC]
      have : cmi Iq 0 c ψ = fun n => sm c ψ2 n - moveInv Iq 0 (sm c ψ) n := rfl
      rw [this, moveInv_sub', moveInv_sub']
    rw [eB, eC]
    show c n • moveInv Kq 2 ψ1 n - moveInv Kq 2 (moveInv Jq 1 (moveInv Iq 0 (sm c ψ))) n
      = (c n • moveInv Kq 2 ψ1 n - moveInv Kq 2 (sm c ψ1) n)
        + (moveInv Kq 2 (sm c ψ1) n - moveInv Kq 2 (moveInv Jq 1 (sm c ψ2)) n)
        + (moveInv Kq 2 (moveInv Jq 1 (sm c ψ2)) n - moveInv Kq 2 (moveInv Jq 1 (moveInv Iq 0 (sm c ψ))) n)
    module
  have sA := comm_axis_inv qK 2 c δ (h1 2) (h2 2) f1
  have sB : ∑' n, normSq (B n) ≤ δ ^ 2 * ∑' n, normSq (ψ2 n) := by
    rw [hB, moveInv_norm qK 2 (fin_cmi _ _ _ f2)]
    exact comm_axis_inv qJ 1 c δ (h1 1) (h2 1) f2
  have sC : ∑' n, normSq (C n) ≤ δ ^ 2 * ∑' n, normSq (ψ n) := by
    rw [hC, moveInv_norm qK 2 (moveInv_fin _ _ (fin_cmi _ _ _ hψ)), moveInv_norm qJ 1 (fin_cmi _ _ _ hψ)]
    exact comm_axis_inv qI 0 c δ (h1 0) (h2 0) hψ
  have n2 : ∑' n, normSq (ψ2 n) = ∑' n, normSq (ψ n) := moveInv_norm qI 0 hψ
  have n1 : ∑' n, normSq (ψ1 n) = ∑' n, normSq (ψ n) := by rw [hψ1, moveInv_norm qJ 1 f2, n2]
  rw [n1] at sA
  rw [n2] at sB
  have hsum : Summable fun n => 3 * (normSq (A n) + normSq (B n) + normSq (C n)) :=
    (((summ fA).add (summ fB)).add (summ fC)).mul_left 3
  have hl : Summable fun n => normSq (c n • weylInv ψ n - weylInv (sm c ψ) n) := by
    have : (fun n => normSq (c n • weylInv ψ n - weylInv (sm c ψ) n))
        = fun n => normSq (A n + B n + C n) := by funext n; rw [tele]
    rw [this]
    exact summ (fin_add (fin_add fA fB) fC)
  calc ∑' n, normSq (c n • weylInv ψ n - weylInv (sm c ψ) n)
      ≤ ∑' n, 3 * (normSq (A n) + normSq (B n) + normSq (C n)) :=
        Summable.tsum_le_tsum (fun n => by rw [tele]; exact three_sq _ _ _) hl hsum
    _ = 3 * (∑' n, normSq (A n) + ∑' n, normSq (B n) + ∑' n, normSq (C n)) := by
        rw [tsum_mul_left, Summable.tsum_add ((summ fA).add (summ fB)) (summ fC),
          Summable.tsum_add (summ fA) (summ fB)]
    _ ≤ 3 * (δ ^ 2 * ∑' n, normSq (ψ n) + δ ^ 2 * ∑' n, normSq (ψ n)
          + δ ^ 2 * ∑' n, normSq (ψ n)) := by
        have := add_le_add (add_le_add sA sB) sC
        linarith
    _ = 9 * δ ^ 2 * ∑' n, normSq (ψ n) := by ring

end

end TopDown.Quantum.ExtraTermSizes
