import TopDown.Quantum.ExtraTermSizes
import TopDown.Quantum.SchrodingerRemainder

/-!
# The sizes on the lattice, assembled (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-010, QUA-013
**Shows:**
- Formalises top-down statements including N_nonneg, two_sq, comp2, FS_add, N_add2, Q_mono.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.ExtraTermSizesOnSites

open Quaternion TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.DwellFlip TopDown.Quantum.DiracInField
  TopDown.Quantum.DiracInFieldOnSites TopDown.Quantum.ExtraTermSizes

noncomputable section

/-- The lattice's states. -/
abbrev L := DiracInFieldOnSites.Lat

/-- A state that vanishes outside finitely many sites. -/
def FS (Ψ : L) : Prop := Fin0 Ψ.1 ∧ Fin0 Ψ.2

/-- The size of a state: the sum of the squares of its numbers. -/
def N (Ψ : L) : ℝ := ∑' n, normSq (Ψ.1 n) + ∑' n, normSq (Ψ.2 n)

theorem N_nonneg (Ψ : L) : 0 ≤ N Ψ :=
  add_nonneg (tsum_nonneg fun _ => normSq_nonneg) (tsum_nonneg fun _ => normSq_nonneg)

theorem two_sq (x y : ℍ[ℝ]) : normSq (x + y) ≤ 2 * (normSq x + normSq y) := by
  simp only [normSq_def']
  simp
  nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.imI - y.imI), sq_nonneg (x.imJ - y.imJ),
    sq_nonneg (x.imK - y.imK)]

theorem comp2 {f g : Z3 → ℍ[ℝ]} (hf : Fin0 f) (hg : Fin0 g) :
    ∑' n, normSq (f n + g n) ≤ 2 * (∑' n, normSq (f n) + ∑' n, normSq (g n)) := by
  calc ∑' n, normSq (f n + g n) ≤ ∑' n, 2 * (normSq (f n) + normSq (g n)) :=
        Summable.tsum_le_tsum (fun n => two_sq _ _) (summ (fin_add hf hg))
          (((summ hf).add (summ hg)).mul_left 2)
    _ = _ := by rw [tsum_mul_left, Summable.tsum_add (summ hf) (summ hg)]

theorem FS_add {Ψ Φ : L} (h1 : FS Ψ) (h2 : FS Φ) : FS (Ψ + Φ) :=
  ⟨fin_add h1.1 h2.1, fin_add h1.2 h2.2⟩

theorem N_add2 {Ψ Φ : L} (h1 : FS Ψ) (h2 : FS Φ) : N (Ψ + Φ) ≤ 2 * (N Ψ + N Φ) := by
  have a := comp2 h1.1 h2.1
  have b := comp2 h1.2 h2.2
  show ∑' n, normSq (Ψ.1 n + Φ.1 n) + ∑' n, normSq (Ψ.2 n + Φ.2 n) ≤ _
  unfold N
  linarith

/-- An operator that keeps the states of finite support and makes their size at most `a` times
as large (in the sum of squares). -/
def Q (A : Module.End ℝ L) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ Ψ, FS Ψ → FS (A Ψ) ∧ N (A Ψ) ≤ a * N Ψ

theorem Q_mono {A : Module.End ℝ L} {a b : ℝ} (h : Q A a) (hab : a ≤ b) : Q A b :=
  ⟨h.1.trans hab, fun Ψ hΨ => ⟨(h.2 Ψ hΨ).1,
    (h.2 Ψ hΨ).2.trans (mul_le_mul_of_nonneg_right hab (N_nonneg Ψ))⟩⟩

theorem Q_mul {A B : Module.End ℝ L} {a b : ℝ} (hA : Q A a) (hB : Q B b) : Q (A * B) (a * b) :=
  ⟨mul_nonneg hA.1 hB.1, fun Ψ hΨ => by
    obtain ⟨f1, n1⟩ := hB.2 Ψ hΨ
    obtain ⟨f2, n2⟩ := hA.2 (B Ψ) f1
    refine ⟨f2, ?_⟩
    calc N (A (B Ψ)) ≤ a * N (B Ψ) := n2
      _ ≤ a * (b * N Ψ) := mul_le_mul_of_nonneg_left n1 hA.1
      _ = a * b * N Ψ := by ring⟩

theorem Q_add2 {A B : Module.End ℝ L} {a b : ℝ} (hA : Q A a) (hB : Q B b) :
    Q (A + B) (2 * a + 2 * b) :=
  ⟨by have := hA.1; have := hB.1; positivity, fun Ψ hΨ => by
    obtain ⟨f1, n1⟩ := hA.2 Ψ hΨ
    obtain ⟨f2, n2⟩ := hB.2 Ψ hΨ
    refine ⟨FS_add f1 f2, ?_⟩
    have := N_add2 f1 f2
    show N (A Ψ + B Ψ) ≤ _
    nlinarith [N_nonneg Ψ]⟩

theorem N_neg (Ψ : L) : N (-Ψ) = N Ψ := by
  show ∑' n, normSq (-Ψ.1 n) + ∑' n, normSq (-Ψ.2 n) = _
  simp only [normSq_neg]; rfl

theorem FS_neg {Ψ : L} (h : FS Ψ) : FS (-Ψ) := by
  constructor
  · exact h.1.subset fun n hn h0 => hn (by show -Ψ.1 n = 0; rw [show Ψ.1 n = 0 from h0, neg_zero])
  · exact h.2.subset fun n hn h0 => hn (by show -Ψ.2 n = 0; rw [show Ψ.2 n = 0 from h0, neg_zero])

theorem Q_neg {A : Module.End ℝ L} {a : ℝ} (hA : Q A a) : Q (-A) a :=
  ⟨hA.1, fun Ψ hΨ => by
    obtain ⟨f1, n1⟩ := hA.2 Ψ hΨ
    exact ⟨FS_neg f1, by show N (-(A Ψ)) ≤ _; rw [N_neg]; exact n1⟩⟩

theorem Q_sub {A B : Module.End ℝ L} {a b : ℝ} (hA : Q A a) (hB : Q B b) :
    Q (A - B) (2 * a + 2 * b) := by
  rw [sub_eq_add_neg]; exact Q_add2 hA (Q_neg hB)

theorem N_smul (r : ℝ) (Ψ : L) : N (r • Ψ) = r ^ 2 * N Ψ := by
  show ∑' n, normSq (r • Ψ.1 n) + ∑' n, normSq (r • Ψ.2 n) = _
  simp only [nsq_smul, tsum_mul_left]; unfold N; ring

theorem FS_smul (r : ℝ) {Ψ : L} (h : FS Ψ) : FS (r • Ψ) := by
  constructor
  · exact h.1.subset fun n hn h0 => hn (by
      show r • Ψ.1 n = 0; rw [show Ψ.1 n = 0 from h0, smul_zero])
  · exact h.2.subset fun n hn h0 => hn (by
      show r • Ψ.2 n = 0; rw [show Ψ.2 n = 0 from h0, smul_zero])

theorem Q_smul (r : ℝ) {A : Module.End ℝ L} {a : ℝ} (hA : Q A a) : Q (r • A) (r ^ 2 * a) :=
  ⟨mul_nonneg (sq_nonneg r) hA.1, fun Ψ hΨ => by
    obtain ⟨f1, n1⟩ := hA.2 Ψ hΨ
    refine ⟨FS_smul r f1, ?_⟩
    show N (r • A Ψ) ≤ _
    rw [N_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left n1 (sq_nonneg r)⟩

theorem Q_one : Q (1 : Module.End ℝ L) 1 :=
  ⟨zero_le_one, fun Ψ hΨ => ⟨hΨ, by simp⟩⟩

/-! ## The sizes of the pieces -/

theorem Q_S : Q Sop 1 :=
  ⟨zero_le_one, fun Ψ hΨ =>
    ⟨⟨move_fin _ _ (move_fin _ _ (move_fin _ _ hΨ.1)),
        moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ hΨ.2))⟩, by
      show ∑' n, normSq (weylMove Ψ.1 n) + ∑' n, normSq (weylInv Ψ.2 n) ≤ 1 * N Ψ
      rw [weylMove_norm hΨ.1, weylInv_norm hΨ.2, one_mul]
      exact le_refl _⟩⟩

theorem Q_S' : Q Sop' 1 :=
  ⟨zero_le_one, fun Ψ hΨ =>
    ⟨⟨moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ hΨ.1)),
        move_fin _ _ (move_fin _ _ (move_fin _ _ hΨ.2))⟩, by
      show ∑' n, normSq (weylInv Ψ.1 n) + ∑' n, normSq (weylMove Ψ.2 n) ≤ 1 * N Ψ
      rw [weylInv_norm hΨ.1, weylMove_norm hΨ.2, one_mul]
      exact le_refl _⟩⟩

theorem fin_neg {f : Z3 → ℍ[ℝ]} (hf : Fin0 f) : Fin0 (fun n => -f n) :=
  hf.subset fun n hn h0 => hn (by show -f n = 0; rw [show f n = 0 from h0, neg_zero])

theorem fin_Iq {f : Z3 → ℍ[ℝ]} (hf : Fin0 f) : Fin0 (fun n => f n * Iq) :=
  hf.subset fun n hn h0 => hn (by show f n * Iq = 0; rw [show f n = 0 from h0, zero_mul])

theorem nsq_Iq (x : ℍ[ℝ]) : normSq (x * Iq) = normSq x := by
  simp only [normSq_def']; simp [Iq]; ring

theorem Q_Y : Q Yop 1 :=
  ⟨zero_le_one, fun Ψ hΨ => ⟨⟨fin_neg hΨ.2, hΨ.1⟩, by
    show ∑' n, normSq (-Ψ.2 n) + ∑' n, normSq (Ψ.1 n) ≤ 1 * N Ψ
    simp only [normSq_neg, one_mul]
    unfold N; linarith⟩⟩

theorem Q_X : Q Xop 1 :=
  ⟨zero_le_one, fun Ψ hΨ => ⟨⟨fin_Iq hΨ.2, fin_Iq hΨ.1⟩, by
    show ∑' n, normSq (Ψ.2 n * Iq) + ∑' n, normSq (Ψ.1 n * Iq) ≤ 1 * N Ψ
    simp only [nsq_Iq, one_mul]
    unfold N; linarith⟩⟩

/-- The phase, "times `i` from the right" on both handednesses. -/
def Jop : Module.End ℝ L where
  toFun Ψ := (fun n => Ψ.1 n * Iq, fun n => Ψ.2 n * Iq)
  map_add' Ψ Φ := by
    refine Prod.ext ?_ ?_ <;> funext n <;> simp [add_mul]
  map_smul' r Ψ := by
    refine Prod.ext ?_ ?_ <;> funext n <;> simp

theorem Q_J : Q Jop 1 :=
  ⟨zero_le_one, fun Ψ hΨ => ⟨⟨fin_Iq hΨ.1, fin_Iq hΨ.2⟩, by
    show ∑' n, normSq (Ψ.1 n * Iq) + ∑' n, normSq (Ψ.2 n * Iq) ≤ 1 * N Ψ
    simp only [nsq_Iq, one_mul]
    exact le_refl _⟩⟩

theorem comp_site (c : Z3 → ℝ) (C : ℝ) (hC : ∀ n, |c n| ≤ C) {f : Z3 → ℍ[ℝ]} (hf : Fin0 f) :
    ∑' n, normSq (c n • f n) ≤ C ^ 2 * ∑' n, normSq (f n) := by
  calc ∑' n, normSq (c n • f n) ≤ ∑' n, C ^ 2 * normSq (f n) :=
        Summable.tsum_le_tsum (fun n => by
          rw [nsq_smul]
          have : c n ^ 2 ≤ C ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC n) 2
          exact mul_le_mul_of_nonneg_right this normSq_nonneg)
          (summ (fin_sm c hf)) ((summ hf).mul_left _)
    _ = _ := tsum_mul_left

theorem Q_site (c : Z3 → ℝ) (C : ℝ) (hC : ∀ n, |c n| ≤ C) : Q (site c) (C ^ 2) :=
  ⟨sq_nonneg C, fun Ψ hΨ => ⟨⟨fin_sm c hΨ.1, fin_sm c hΨ.2⟩, by
    have a := comp_site c C hC hΨ.1
    have b := comp_site c C hC hΨ.2
    show ∑' n, normSq (c n • Ψ.1 n) + ∑' n, normSq (c n • Ψ.2 n) ≤ C ^ 2 * N Ψ
    unfold N; linarith⟩⟩

theorem nsq_sub_comm (x y : ℍ[ℝ]) : normSq (x - y) = normSq (y - x) := by
  rw [← neg_sub, normSq_neg]

/-- **A number at the sites taken past the move, on the lattice's states.** -/
theorem Q_comm_S (c : Z3 → ℝ) (δ : ℝ) (h1 : ∀ a n, |c n - c (n - ax a)| ≤ δ)
    (h2 : ∀ a n, |c n - c (n + ax a)| ≤ δ) : Q (Sop * site c - site c * Sop) (9 * δ ^ 2) :=
  ⟨by positivity, fun Ψ hΨ => by
    refine ⟨⟨fin_sub (move_fin _ _ (move_fin _ _ (move_fin _ _ (fin_sm c hΨ.1))))
        (fin_sm c (move_fin _ _ (move_fin _ _ (move_fin _ _ hΨ.1)))),
      fin_sub (moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ (fin_sm c hΨ.2))))
        (fin_sm c (moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ hΨ.2))))⟩, ?_⟩
    have a := comm_move c δ h1 h2 hΨ.1
    have b := comm_moveInv c δ h1 h2 hΨ.2
    show ∑' n, normSq (weylMove (sm c Ψ.1) n - c n • weylMove Ψ.1 n)
        + ∑' n, normSq (weylInv (sm c Ψ.2) n - c n • weylInv Ψ.2 n) ≤ 9 * δ ^ 2 * N Ψ
    simp only [nsq_sub_comm (weylMove (sm c Ψ.1) _), nsq_sub_comm (weylInv (sm c Ψ.2) _)]
    unfold N; linarith⟩

theorem Q_comm_S' (c : Z3 → ℝ) (δ : ℝ) (h1 : ∀ a n, |c n - c (n - ax a)| ≤ δ)
    (h2 : ∀ a n, |c n - c (n + ax a)| ≤ δ) : Q (Sop' * site c - site c * Sop') (9 * δ ^ 2) :=
  ⟨by positivity, fun Ψ hΨ => by
    refine ⟨⟨fin_sub (moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ (fin_sm c hΨ.1))))
        (fin_sm c (moveInv_fin _ _ (moveInv_fin _ _ (moveInv_fin _ _ hΨ.1)))),
      fin_sub (move_fin _ _ (move_fin _ _ (move_fin _ _ (fin_sm c hΨ.2))))
        (fin_sm c (move_fin _ _ (move_fin _ _ (move_fin _ _ hΨ.2))))⟩, ?_⟩
    have a := comm_moveInv c δ h1 h2 hΨ.1
    have b := comm_move c δ h1 h2 hΨ.2
    show ∑' n, normSq (weylInv (sm c Ψ.1) n - c n • weylInv Ψ.1 n)
        + ∑' n, normSq (weylMove (sm c Ψ.2) n - c n • weylMove Ψ.2 n) ≤ 9 * δ ^ 2 * N Ψ
    simp only [nsq_sub_comm (weylInv (sm c Ψ.1) _), nsq_sub_comm (weylMove (sm c Ψ.2) _)]
    unfold N; linarith⟩

/-! ## The sign of the parity -/

/-- The sign of the parity of a site: every move turns it over. -/
def par (n : Z3) : ℝ := if Even (n 0) then 1 else -1

theorem par_abs (n : Z3) : |par n| ≤ 1 := by
  unfold par; split_ifs <;> simp

theorem par_flip_sub (n : Z3) : par (n - ax 0) = -par n := by
  have h : (n - ax 0) 0 = n 0 - 1 := by simp [ax]
  unfold par
  rw [h]
  by_cases he : Even (n 0)
  · have : ¬ Even (n 0 - 1) := by rw [Int.even_sub_one]; exact not_not.mpr he
    simp [he, this]
  · have : Even (n 0 - 1) := by rw [Int.even_sub_one]; exact he
    simp [he, this]

theorem par_flip_add (n : Z3) : par (n + ax 0) = -par n := by
  have h : (n + ax 0) 0 = n 0 + 1 := by simp [ax]
  unfold par
  rw [h]
  by_cases he : Even (n 0)
  · have : ¬ Even (n 0 + 1) := by rw [Int.even_add_one]; exact not_not.mpr he
    simp [he, this]
  · have : Even (n 0 + 1) := by rw [Int.even_add_one]; exact he
    simp [he, this]

theorem par_keep_sub {a : Fin 3} (ha : a ≠ 0) (n : Z3) : par (n - ax a) = par n := by
  have h : (n - ax a) 0 = n 0 := by simp [ax, Pi.single_eq_of_ne (Ne.symm ha)]
  unfold par; rw [h]

theorem par_keep_add {a : Fin 3} (ha : a ≠ 0) (n : Z3) : par (n + ax a) = par n := by
  have h : (n + ax a) 0 = n 0 := by simp [ax, Pi.single_eq_of_ne (Ne.symm ha)]
  unfold par; rw [h]

theorem move_par_flip (q : ℍ[ℝ]) (ψ : Z3 → ℍ[ℝ]) :
    move q 0 (sm par ψ) = fun n => -(par n • move q 0 ψ n) := by
  funext n
  simp only [move, sm, par_flip_sub, par_flip_add, mul_smul_comm, smul_mul_assoc]
  module

theorem move_par_keep (q : ℍ[ℝ]) {a : Fin 3} (ha : a ≠ 0) (ψ : Z3 → ℍ[ℝ]) :
    move q a (sm par ψ) = sm par (move q a ψ) := by
  funext n
  simp only [move, sm, par_keep_sub ha, par_keep_add ha, mul_smul_comm, smul_mul_assoc]
  module

theorem moveInv_par_flip (q : ℍ[ℝ]) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q 0 (sm par ψ) = fun n => -(par n • moveInv q 0 ψ n) := by
  funext n
  simp only [moveInv, sm, par_flip_sub, par_flip_add, mul_smul_comm, smul_mul_assoc]
  module

theorem moveInv_par_keep (q : ℍ[ℝ]) {a : Fin 3} (ha : a ≠ 0) (ψ : Z3 → ℍ[ℝ]) :
    moveInv q a (sm par ψ) = sm par (moveInv q a ψ) := by
  funext n
  simp only [moveInv, sm, par_keep_sub ha, par_keep_add ha, mul_smul_comm, smul_mul_assoc]
  module

theorem weylMove_par (ψ : Z3 → ℍ[ℝ]) :
    weylMove (sm par ψ) = fun n => -(par n • weylMove ψ n) := by
  unfold weylMove
  rw [move_par_keep Kq (by decide : (2 : Fin 3) ≠ 0), move_par_keep Jq (by decide : (1 : Fin 3) ≠ 0),
    move_par_flip]

theorem weylInv_par (ψ : Z3 → ℍ[ℝ]) :
    weylInv (sm par ψ) = fun n => -(par n • weylInv ψ n) := by
  unfold weylInv
  rw [moveInv_par_flip]
  have h : (fun n => -(par n • moveInv Iq 0 ψ n)) = (-1 : ℝ) • sm par (moveInv Iq 0 ψ) := by
    funext n; simp [sm]
  rw [h, moveInv_smul, moveInv_par_keep Jq (by decide : (1 : Fin 3) ≠ 0), moveInv_smul,
    moveInv_par_keep Kq (by decide : (2 : Fin 3) ≠ 0)]
  funext n; simp [sm]

/-- **The move turns the sign of the parity over**: `s·S⁻¹ = −S⁻¹·s`. -/
theorem par_S' : site par * Sop' = -(Sop' * site par) := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · show (fun n => par n • weylInv Ψ.1 n) = -(weylInv (sm par Ψ.1))
    rw [weylInv_par]; funext n; simp
  · show (fun n => par n • weylMove Ψ.2 n) = -(weylMove (sm par Ψ.2))
    rw [weylMove_par]; funext n; simp

/-! ## The phase passes everything -/

theorem J_sq : Jop * Jop = -1 := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [Jop, Iq_sq]

theorem J_S : Jop * Sop = Sop * Jop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · show (fun n => wM Ψ.1 n * Iq) = wM (fun n => Ψ.1 n * Iq)
    rw [wM_Iq]
  · show (fun n => wI Ψ.2 n * Iq) = wI (fun n => Ψ.2 n * Iq)
    rw [wI_Iq]

theorem J_S' : Jop * Sop' = Sop' * Jop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_
  · show (fun n => wI Ψ.1 n * Iq) = wI (fun n => Ψ.1 n * Iq)
    rw [wI_Iq]
  · show (fun n => wM Ψ.2 n * Iq) = wM (fun n => Ψ.2 n * Iq)
    rw [wM_Iq]

theorem J_site (c : Z3 → ℝ) : Jop * site c = site c * Jop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [Jop, site]

theorem J_Y : Jop * Yop = Yop * Jop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [Jop, Yop]

theorem J_X : Jop * Xop = Xop * Jop := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n <;> simp [Jop, Xop]

section General

variable {R : Type*} [Ring R] (G : DiracInField.Field R)

/-- What passes the move, the turns and the coefficients passes a step and a step back. -/
theorem passes_step (J : R) (h0 : J * G.c0 = G.c0 * J) (hm : J * G.cm = G.cm * J)
    (hd : J * G.cd = G.cd * J) (hY : J * G.Y = G.Y * J) (hX : J * G.X = G.X * J)
    (hS : J * G.S = G.S * J) (hS' : J * G.S' = G.S' * J) :
    J * G.W = G.W * J ∧ J * G.W' = G.W' * J := by
  have hF : J * G.F = G.F * J := by
    unfold DiracInField.Field.F
    rw [mul_add, mul_add, add_mul, add_mul, h0, ← mul_assoc, hm, mul_assoc, hY, ← mul_assoc,
      ← mul_assoc, hd, mul_assoc G.cd, hX, ← mul_assoc]
  have hFt : J * G.Ft = G.Ft * J := by
    unfold DiracInField.Field.Ft
    rw [mul_sub, mul_sub, sub_mul, sub_mul, h0, ← mul_assoc, hm, mul_assoc, hY, ← mul_assoc,
      ← mul_assoc, hd, mul_assoc G.cd, hX, ← mul_assoc]
  constructor
  · unfold DiracInField.Field.W
    rw [← mul_assoc, hF, mul_assoc, hS, ← mul_assoc]
  · unfold DiracInField.Field.W'
    rw [← mul_assoc, hS', mul_assoc, hFt, ← mul_assoc]

end General

theorem N_sub3 {x y z : L} (hx : FS x) (hy : FS y) (hz : FS z) :
    N (x - y - z) ≤ 4 * N x + 4 * N y + 2 * N z := by
  have h1 : FS (x - y) := by rw [sub_eq_add_neg]; exact FS_add hx (FS_neg hy)
  have a : N (x - y - z) ≤ 2 * (N (x - y) + N (-z)) := by
    rw [sub_eq_add_neg (x - y)]; exact N_add2 h1 (FS_neg hz)
  have b : N (x - y) ≤ 2 * (N x + N (-y)) := by
    rw [sub_eq_add_neg]; exact N_add2 hx (FS_neg hy)
  rw [N_neg] at a b
  linarith

/-! ## Schrödinger's equation on the lattice, with its error -/

set_option maxHeartbeats 4000000 in
/-- **The slow part of a lattice state obeys Schrödinger's equation with its potential, up to a
bounded error.** `μ n`, `θ n` are the angles of the mass and the ruler at the sites; the sine of
the ruler's angle is the sign of the parity times `d n`; `δm` bounds the change of the mass's
coefficient `cos θ·sin μ` between neighbouring sites along the axes, `δd` that of `d`. Then for
every state `Ψ` that vanishes outside finitely many sites, the size (sum of squares) of

  `(sin 2E·J·(V² − V'²) − (−K² + Pot)) Ψ`

is at most `4 cos² 2E` times the size of `(V − V')² Ψ`, the state's own second difference in time,
plus `(3168 δm² + 2304 δd² + 324 δd⁴)` times the size of `Ψ`. -/
theorem lattice_schrodinger (μ θ d : Z3 → ℝ) (c s c2 s2 δm δd : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc2 : c2 = c ^ 2 - s ^ 2) (hs2 : s2 = 2 * c * s)
    (hpar : ∀ n, Real.sin (θ n) = par n * d n)
    (hm1 : ∀ a n, |Real.cos (θ n) * Real.sin (μ n)
        - Real.cos (θ (n - ax a)) * Real.sin (μ (n - ax a))| ≤ δm)
    (hm2 : ∀ a n, |Real.cos (θ n) * Real.sin (μ n)
        - Real.cos (θ (n + ax a)) * Real.sin (μ (n + ax a))| ≤ δm)
    (hd1 : ∀ a n, |d n - d (n - ax a)| ≤ δd) (hd2 : ∀ a n, |d n - d (n + ax a)| ≤ δd)
    (Ψ : L) (hΨ : FS Ψ) :
    N ((s2 • (Jop * (((c • (1 : Module.End ℝ L) + s • Jop) * (lat μ θ).W)
            * ((c • (1 : Module.End ℝ L) + s • Jop) * (lat μ θ).W)
          - ((c • (1 : Module.End ℝ L) - s • Jop) * (lat μ θ).W')
            * ((c • (1 : Module.End ℝ L) - s • Jop) * (lat μ θ).W')))
        - (-(((lat μ θ).c0 * (lat μ θ).S - (lat μ θ).S' * (lat μ θ).c0)
              * ((lat μ θ).c0 * (lat μ θ).S - (lat μ θ).S' * (lat μ θ).c0))
            + (((lat μ θ).cm * (lat μ θ).S' + (lat μ θ).S' * (lat μ θ).cm)
                * ((lat μ θ).cm * (lat μ θ).S + (lat μ θ).S * (lat μ θ).cm)
              - (4 * s ^ 2) • (1 : Module.End ℝ L)))) Ψ)
      ≤ 4 * c2 ^ 2 * N ((((c • (1 : Module.End ℝ L) + s • Jop) * (lat μ θ).W
            - (c • (1 : Module.End ℝ L) - s • Jop) * (lat μ θ).W')
          * ((c • (1 : Module.End ℝ L) + s • Jop) * (lat μ θ).W
            - (c • (1 : Module.End ℝ L) - s • Jop) * (lat μ θ).W')) Ψ)
        + (3168 * δm ^ 2 + 2304 * δd ^ 2 + 324 * δd ^ 4) * N Ψ := by
  set G := lat μ θ with hG
  -- the phase passes a step
  obtain ⟨hJW, hJW'⟩ := passes_step G Jop (J_site _) (J_site _) (J_site _) J_Y J_X J_S J_S'
  have id := SchrodingerRemainder.remainder_identity G Jop c s c2 s2 J_sq hJW hJW' hcs hc2 hs2
  simp only at id
  rw [id]
  -- the sizes of the pieces
  have qS : Q G.S 1 := Q_S
  have qS' : Q G.S' 1 := Q_S'
  have qY : Q G.Y 1 := Q_Y
  have qX : Q G.X 1 := Q_X
  have cc : ∀ x y : ℝ, |Real.cos x * Real.cos y| ≤ 1 := fun x y => by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have cs' : ∀ x y : ℝ, |Real.cos x * Real.sin y| ≤ 1 := fun x y => by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have q0 : Q G.c0 1 := by
    have h := Q_site (fun n => Real.cos (θ n) * Real.cos (μ n)) 1 (fun n => cc _ _)
    rw [one_pow] at h
    exact h
  have qm : Q G.cm 1 := by
    have h := Q_site (fun n => Real.cos (θ n) * Real.sin (μ n)) 1 (fun n => cs' _ _)
    rw [one_pow] at h
    exact h
  have qd : Q G.cd 1 := by
    have h := Q_site (fun n => Real.sin (θ n)) 1 (fun n => Real.abs_sin_le_one _)
    rw [one_pow] at h
    exact h
  -- the mass's coefficient past the move
  set Γ : Module.End ℝ L := G.S * G.cm - G.cm * G.S with hΓd
  set Γ' : Module.End ℝ L := G.S' * G.cm - G.cm * G.S' with hΓ'd
  have hΓ : G.S * G.cm = G.cm * G.S + Γ := by rw [hΓd]; abel
  have hΓ' : G.S' * G.cm = G.cm * G.S' + Γ' := by rw [hΓ'd]; abel
  have qΓ : Q Γ (9 * δm ^ 2) := Q_comm_S _ δm hm1 hm2
  have qΓ' : Q Γ' (9 * δm ^ 2) := Q_comm_S' _ δm hm1 hm2
  set K : Module.End ℝ L := G.c0 * G.S - G.S' * G.c0 with hK
  set M : Module.End ℝ L := (G.cm * G.S' + G.S' * G.cm) * G.Y with hM
  set Ru : Module.End ℝ L := (G.cd * G.S' + G.S' * G.cd) * G.X with hRu
  have qK : Q K 4 := Q_mono (Q_sub (Q_mul q0 qS) (Q_mul qS' q0)) (by norm_num)
  have qK2 : Q (G.c0 * G.S' - G.S * G.c0) 4 :=
    Q_mono (Q_sub (Q_mul q0 qS') (Q_mul qS q0)) (by norm_num)
  have qM : Q M 4 :=
    Q_mono (Q_mul (Q_add2 (Q_mul qm qS') (Q_mul qS' qm)) qY) (by norm_num)
  have qT : Q (G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') (36 * δm ^ 2) :=
    Q_mono (Q_sub (Q_mul (Q_mul q0 qΓ) qS') (Q_mul (Q_mul qΓ' q0) qS')) (le_of_eq (by ring))
  have qX1 : Q (K * M + M * K) (792 * δm ^ 2) := by
    have hx : K * M + M * K = ((G.c0 * Γ * G.S' - Γ' * G.c0 * G.S')
        + (G.c0 * Γ * G.S' - Γ' * G.c0 * G.S') + K * Γ' + Γ' * (G.c0 * G.S' - G.S * G.c0)) * G.Y :=
      SchrodingerRemainder.cross_as_commutators G Γ Γ' hΓ hΓ'
    rw [hx]
    exact Q_mono (Q_mul (Q_add2 (Q_add2 (Q_add2 qT qT) (Q_mul qK qΓ')) (Q_mul qΓ' qK2)) qY)
      (le_of_eq (by ring))
  -- the ruler's term: the sign of the parity times d past the move
  have hcd : G.cd = site par * site d := by
    rw [site_mul]
    show site (fun n => Real.sin (θ n)) = _
    congr 1; funext n; exact hpar n
  have hru : G.cd * G.S' + G.S' * G.cd = site par * (site d * G.S' - G.S' * site d) :=
    G.ruler_term (site par) (site d) hcd par_S'
  have qpar : Q (site par) 1 := by
    have h := Q_site par 1 par_abs
    rw [one_pow] at h
    exact h
  have qRu : Q Ru (9 * δd ^ 2) := by
    rw [hRu, hru]
    have h1 : site d * G.S' - G.S' * site d = -(Sop' * site d - site d * Sop') := by
      rw [neg_sub]; rfl
    rw [h1]
    exact Q_mono (Q_mul (Q_mul qpar (Q_neg (Q_comm_S' d δd hd1 hd2))) qX) (le_of_eq (by ring))
  have qKM : Q (K + M) 16 := Q_mono (Q_add2 qK qM) (by norm_num)
  have qRest : Q ((K + M) * Ru + Ru * (K + M) + Ru * Ru) (1152 * δd ^ 2 + 162 * δd ^ 4) :=
    Q_mono (Q_add2 (Q_add2 (Q_mul qKM qRu) (Q_mul qRu qKM)) (Q_mul qRu qRu)) (le_of_eq (by ring))
  -- the slow part's step keeps the states
  have qΩ : Q (c • (1 : Module.End ℝ L) + s • Jop) (2 * (c ^ 2 * 1) + 2 * (s ^ 2 * 1)) :=
    Q_add2 (Q_smul c Q_one) (Q_smul s Q_J)
  have qΩb : Q (c • (1 : Module.End ℝ L) - s • Jop) (2 * (c ^ 2 * 1) + 2 * (s ^ 2 * 1)) :=
    Q_sub (Q_smul c Q_one) (Q_smul s Q_J)
  have qF : Q G.F _ := Q_add2 (Q_add2 q0 (Q_mul qm qY)) (Q_mul qd qX)
  have qFt : Q G.Ft _ := Q_sub (Q_sub q0 (Q_mul qm qY)) (Q_mul qd qX)
  have qW : Q G.W _ := Q_mul qF qS
  have qW' : Q G.W' _ := Q_mul qS' qFt
  have qD := Q_sub (Q_mul qΩ qW) (Q_mul qΩb qW')
  have qDD := Q_mul qD qD
  -- put together
  obtain ⟨f1, -⟩ := qDD.2 Ψ hΨ
  obtain ⟨f2, n2⟩ := qX1.2 Ψ hΨ
  obtain ⟨f3, n3⟩ := qRest.2 Ψ hΨ
  have h := N_sub3 (FS_smul c2 f1) f2 f3
  rw [N_smul] at h
  simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  refine le_trans h ?_
  linarith [N_nonneg Ψ]

/-! ## The potential on the lattice -/

/-- **The potential at the sites.** Four times the mass's coefficient squared, less its value far
away, multiplies a state at the site `n` by `4·((cos θ n · sin μ n)² − s²)`: four times
`sin² E_r(n) − sin² E_∞`. -/
theorem potential_at_sites (μ θ : Z3 → ℝ) (s : ℝ) :
    (lat μ θ).cm * (lat μ θ).cm + (lat μ θ).cm * (lat μ θ).cm + (lat μ θ).cm * (lat μ θ).cm
        + (lat μ θ).cm * (lat μ θ).cm - (4 * s ^ 2) • (1 : Module.End ℝ L)
      = site (fun n => 4 * ((Real.cos (θ n) * Real.sin (μ n)) ^ 2 - s ^ 2)) := by
  refine LinearMap.ext fun Ψ => ?_
  refine Prod.ext ?_ ?_ <;> funext n
  · show _ = (4 * ((Real.cos (θ n) * Real.sin (μ n)) ^ 2 - s ^ 2)) • Ψ.1 n
    simp only [lat, site, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub,
      Prod.fst_add, Prod.smul_fst, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    module
  · show _ = (4 * ((Real.cos (θ n) * Real.sin (μ n)) ^ 2 - s ^ 2)) • Ψ.2 n
    simp only [lat, site, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub,
      Prod.snd_add, Prod.smul_snd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    module

set_option maxHeartbeats 2000000 in
/-- **The potential term is the potential at the sites, up to the change of the mass's coefficient
between neighbours.** For every state of finite support, the size of the difference is at most
`(6876 δm² + 162 δm⁴)` times the size of the state. -/
theorem lattice_potential (μ θ : Z3 → ℝ) (δm : ℝ)
    (hm1 : ∀ a n, |Real.cos (θ n) * Real.sin (μ n)
        - Real.cos (θ (n - ax a)) * Real.sin (μ (n - ax a))| ≤ δm)
    (hm2 : ∀ a n, |Real.cos (θ n) * Real.sin (μ n)
        - Real.cos (θ (n + ax a)) * Real.sin (μ (n + ax a))| ≤ δm)
    (Ψ : L) (hΨ : FS Ψ) :
    N ((((lat μ θ).cm * (lat μ θ).S' + (lat μ θ).S' * (lat μ θ).cm)
          * ((lat μ θ).cm * (lat μ θ).S + (lat μ θ).S * (lat μ θ).cm)
        - ((lat μ θ).cm * (lat μ θ).cm + (lat μ θ).cm * (lat μ θ).cm + (lat μ θ).cm * (lat μ θ).cm
          + (lat μ θ).cm * (lat μ θ).cm)) Ψ)
      ≤ (6876 * δm ^ 2 + 162 * δm ^ 4) * N Ψ := by
  set G := lat μ θ with hG
  have qS : Q G.S 1 := Q_S
  have qS' : Q G.S' 1 := Q_S'
  have cs' : ∀ x y : ℝ, |Real.cos x * Real.sin y| ≤ 1 := fun x y => by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have qm : Q G.cm 1 := by
    have h := Q_site (fun n => Real.cos (θ n) * Real.sin (μ n)) 1 (fun n => cs' _ _)
    rw [one_pow] at h
    exact h
  set Γ : Module.End ℝ L := G.S * G.cm - G.cm * G.S with hΓd
  set Γ' : Module.End ℝ L := G.S' * G.cm - G.cm * G.S' with hΓ'd
  have hΓ : G.S * G.cm = G.cm * G.S + Γ := by rw [hΓd]; abel
  have hΓ' : G.S' * G.cm = G.cm * G.S' + Γ' := by rw [hΓ'd]; abel
  have qΓ : Q Γ (9 * δm ^ 2) := Q_comm_S _ δm hm1 hm2
  have qΓ' : Q Γ' (9 * δm ^ 2) := Q_comm_S' _ δm hm1 hm2
  have h := SchrodingerRemainder.pot_as_site G Γ Γ' hΓ hΓ'
  rw [h, add_sub_cancel_left]
  have a := Q_mul (Q_mul qm qΓ') qS
  have b := Q_mul (Q_mul qΓ' qm) qS
  have c := Q_mul (Q_mul qm qS') qΓ
  have d := Q_mul qΓ' qΓ
  have q := Q_mono (Q_add2 (Q_add2 (Q_add2 (Q_add2 (Q_add2 (Q_add2 (Q_add2 (Q_add2 a a) a) a) b) b)
    c) c) d) (le_of_eq (by ring : _ = 6876 * δm ^ 2 + 162 * δm ^ 4))
  exact (q.2 Ψ hΨ).2

end

end TopDown.Quantum.ExtraTermSizesOnSites
