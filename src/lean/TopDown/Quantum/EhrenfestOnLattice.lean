import TopDown.Quantum.EhrenfestMeans

/-!
# Ehrenfest for the means, on the lattice's own states (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** QUA-016
**Shows:**
- The parent's operators map finite support to itself: the move `Sop` and its inverse `Sop'`, the mass's turn `Yop`, the ruler's turn `Xop`, a number at every site `site c`, the position `posOp a`, the translations `Tsh a`, `Tsh' a`.
- `FinLat` is a real inner product space (`core`).
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Quantum.EhrenfestOnLattice

open Quaternion TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.DwellFlip TopDown.Quantum.DiracInField
  TopDown.Quantum.DiracInFieldOnSites TopDown.Quantum.Ehrenfest TopDown.Quantum.EhrenfestMeans

noncomputable section

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-! ## Two facts about quaternions -/

/-- For a quaternion `q` with no real part, `χ ↦ q·χ·i` is symmetric. -/
theorem inner_turn (q : ℍ[ℝ]) (hq : q.re = 0) (a b : ℍ[ℝ]) :
    ⟪q * a * Iq, b⟫ = ⟪a, q * b * Iq⟫ := by
  obtain ⟨q0, q1, q2, q3⟩ := q
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only at hq
  subst hq
  simp [Quaternion.inner_def, Iq]
  ring

/-- `χ ↦ χ·i` is antisymmetric. -/
theorem inner_Iq (a b : ℍ[ℝ]) : ⟪a * Iq, b⟫ = -⟪a, b * Iq⟫ := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp [Quaternion.inner_def, Iq]
  ring

/-! ## States of finite support -/

/-- One handedness is zero outside finitely many sites. -/
def Fin1 (ψ : Z3 → ℍ[ℝ]) : Prop := (Function.support ψ).Finite

theorem fin1_mono {ψ f : Z3 → ℍ[ℝ]} (h : ∀ n, ψ n = 0 → f n = 0) (hψ : Fin1 ψ) : Fin1 f :=
  hψ.subset fun n hn => fun h0 => hn (h n h0)

theorem fin1_shift {ψ f : Z3 → ℍ[ℝ]} (v : Z3) (h : ∀ n, ψ (n - v) = 0 → ψ (n + v) = 0 → f n = 0)
    (hψ : Fin1 ψ) : Fin1 f := by
  have h1 : ((fun n => n - v) ⁻¹' Function.support ψ).Finite :=
    hψ.preimage (sub_left_injective (b := v)).injOn
  have h2 : ((fun n => n + v) ⁻¹' Function.support ψ).Finite :=
    hψ.preimage (add_left_injective v).injOn
  refine (h1.union h2).subset fun n hn => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at hc
  exact hn (h n hc.1 hc.2)

theorem fin1_move (q : ℍ[ℝ]) (a : Fin 3) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin1 ψ) : Fin1 (move q a ψ) :=
  fin1_shift (ax a) (fun n h1 h2 => by simp [move, h1, h2]) hψ

theorem fin1_moveInv (q : ℍ[ℝ]) (a : Fin 3) {ψ : Z3 → ℍ[ℝ]} (hψ : Fin1 ψ) :
    Fin1 (moveInv q a ψ) :=
  fin1_shift (ax a) (fun n h1 h2 => by simp [moveInv, h1, h2]) hψ

theorem fin1_weylMove {ψ : Z3 → ℍ[ℝ]} (hψ : Fin1 ψ) : Fin1 (weylMove ψ) :=
  fin1_move _ _ (fin1_move _ _ (fin1_move _ _ hψ))

theorem fin1_weylInv {ψ : Z3 → ℍ[ℝ]} (hψ : Fin1 ψ) : Fin1 (weylInv ψ) :=
  fin1_moveInv _ _ (fin1_moveInv _ _ (fin1_moveInv _ _ hψ))

/-- **The states of finite support.** -/
def finLat : Submodule ℝ DiracInFieldOnSites.Lat where
  carrier := {Ψ | Fin1 Ψ.1 ∧ Fin1 Ψ.2}
  add_mem' {Ψ Φ} hΨ hΦ :=
    ⟨(hΨ.1.union hΦ.1).subset (Function.support_add Ψ.1 Φ.1),
      (hΨ.2.union hΦ.2).subset (Function.support_add Ψ.2 Φ.2)⟩
  zero_mem' := ⟨by simp [Fin1], by simp [Fin1]⟩
  smul_mem' r Ψ hΨ :=
    ⟨fin1_mono (fun n h => by simp [h]) hΨ.1, fin1_mono (fun n h => by simp [h]) hΨ.2⟩

theorem mem_iff {Ψ : DiracInFieldOnSites.Lat} : Ψ ∈ finLat ↔ Fin1 Ψ.1 ∧ Fin1 Ψ.2 := Iff.rfl

/-! ## The pairing -/

/-- The pairing of one handedness: the sum over sites of the inner product of quaternions. -/
def pr (ψ φ : Z3 → ℍ[ℝ]) : ℝ := ∑ᶠ n, ⟪ψ n, φ n⟫

/-- **The inner product of two states**: the sum over sites and both handednesses. -/
def ip (Ψ Φ : DiracInFieldOnSites.Lat) : ℝ := pr Ψ.1 Φ.1 + pr Ψ.2 Φ.2

theorem hfs_right (A : Z3 → ℍ[ℝ]) {φ : Z3 → ℍ[ℝ]} (hφ : Fin1 φ) :
    Function.HasFiniteSupport (fun n => ⟪A n, φ n⟫) :=
  hφ.subset fun n hn h0 => hn (by simp [h0])

theorem hfs_left (A : Z3 → ℍ[ℝ]) {φ : Z3 → ℍ[ℝ]} (hφ : Fin1 φ) :
    Function.HasFiniteSupport (fun n => ⟪φ n, A n⟫) :=
  hφ.subset fun n hn h0 => hn (by simp [h0])

theorem pr_comm (ψ φ : Z3 → ℍ[ℝ]) : pr ψ φ = pr φ ψ :=
  finsum_congr fun _ => real_inner_comm _ _

theorem pr_add_left (ψ ψ' : Z3 → ℍ[ℝ]) {φ : Z3 → ℍ[ℝ]} (hφ : Fin1 φ) :
    pr (ψ + ψ') φ = pr ψ φ + pr ψ' φ := by
  unfold pr
  rw [← finsum_add_distrib (hfs_right ψ hφ) (hfs_right ψ' hφ)]
  exact finsum_congr fun n => inner_add_left _ _ _

theorem pr_smul_left (r : ℝ) (ψ φ : Z3 → ℍ[ℝ]) : pr (r • ψ) φ = r * pr ψ φ := by
  unfold pr
  rw [mul_finsum]
  exact finsum_congr fun n => real_inner_smul_left _ _ _

theorem pr_self_nonneg (ψ : Z3 → ℍ[ℝ]) : 0 ≤ pr ψ ψ :=
  finsum_nonneg fun _ => real_inner_self_nonneg

theorem pr_self_eq_zero {ψ : Z3 → ℍ[ℝ]} (hψ : Fin1 ψ) (h : pr ψ ψ = 0) : ψ = 0 := by
  funext n
  have h1 : ⟪ψ n, ψ n⟫ ≤ pr ψ ψ :=
    single_le_finsum n (hfs_left ψ hψ) fun j => real_inner_self_nonneg
  have h2 : ⟪ψ n, ψ n⟫ = 0 := le_antisymm (h ▸ h1) real_inner_self_nonneg
  exact inner_self_eq_zero.mp h2

/-! ## The states of finite support as an inner product space -/

/-- The states of finite support, as a type of their own. -/
def FinLat : Type := finLat

instance : AddCommGroup FinLat := inferInstanceAs (AddCommGroup finLat)
instance : Module ℝ FinLat := inferInstanceAs (Module ℝ finLat)

/-- The state on the lattice. -/
def toLat (ψ : FinLat) : DiracInFieldOnSites.Lat := Subtype.val (show finLat from ψ)

theorem toLat_mem (ψ : FinLat) : toLat ψ ∈ finLat := (show finLat from ψ).2

/-- A state of finite support. -/
def mk (Ψ : DiracInFieldOnSites.Lat) (h : Ψ ∈ finLat) : FinLat := (⟨Ψ, h⟩ : finLat)

theorem toLat_mk (Ψ : DiracInFieldOnSites.Lat) (h : Ψ ∈ finLat) : toLat (mk Ψ h) = Ψ := rfl

theorem ext {ψ φ : FinLat} (h : toLat ψ = toLat φ) : ψ = φ :=
  Subtype.ext (p := fun Ψ => Ψ ∈ finLat) h

theorem toLat_add (ψ φ : FinLat) : toLat (ψ + φ) = toLat ψ + toLat φ := rfl
theorem toLat_smul (r : ℝ) (ψ : FinLat) : toLat (r • ψ) = r • toLat ψ := rfl
theorem toLat_zero : toLat 0 = 0 := rfl

/-- **The inner product on the states of finite support.** -/
instance core : InnerProductSpace.Core ℝ FinLat where
  inner ψ φ := ip (toLat ψ) (toLat φ)
  conj_inner_symm ψ φ := by
    simp only [conj_trivial, ip]
    rw [pr_comm, pr_comm (toLat φ).2]
  re_inner_nonneg ψ := by
    simp only [RCLike.re_to_real, ip]
    exact add_nonneg (pr_self_nonneg _) (pr_self_nonneg _)
  add_left ψ φ χ := by
    show ip (toLat ψ + toLat φ) (toLat χ) = ip (toLat ψ) (toLat χ) + ip (toLat φ) (toLat χ)
    unfold ip
    rw [Prod.fst_add, Prod.snd_add, pr_add_left _ _ (toLat_mem χ).1,
      pr_add_left _ _ (toLat_mem χ).2]
    ring
  smul_left ψ φ r := by
    show ip (r • toLat ψ) (toLat φ) = (starRingEnd ℝ) r * ip (toLat ψ) (toLat φ)
    unfold ip
    rw [Prod.smul_fst, Prod.smul_snd, pr_smul_left, pr_smul_left, conj_trivial]
    ring
  definite ψ h := by
    change ip (toLat ψ) (toLat ψ) = 0 at h
    unfold ip at h
    have a := pr_self_nonneg (toLat ψ).1
    have b := pr_self_nonneg (toLat ψ).2
    have h1 := pr_self_eq_zero (toLat_mem ψ).1 (by linarith)
    have h2 := pr_self_eq_zero (toLat_mem ψ).2 (by linarith)
    exact ext (Prod.ext h1 h2)

instance : NormedAddCommGroup FinLat := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ FinLat := InnerProductSpace.ofCore _

theorem inner_eq (ψ φ : FinLat) : ⟪ψ, φ⟫ = ip (toLat ψ) (toLat φ) := rfl

/-! ## The parent's operators keep finite support -/

/-- An operator on the lattice that keeps finite support, on the states of finite support. -/
def res (f : Module.End ℝ DiracInFieldOnSites.Lat) 
    (hf : ∀ Ψ ∈ finLat, f Ψ ∈ finLat) : FinLat →ₗ[ℝ] FinLat where
  toFun ψ := mk (f (toLat ψ)) (hf _ (toLat_mem ψ))
  map_add' ψ φ := ext (by rw [toLat_mk, toLat_add, toLat_add, toLat_mk, toLat_mk, map_add])
  map_smul' r ψ := ext (by rw [toLat_mk, toLat_smul, toLat_smul, toLat_mk, map_smul]; rfl)

theorem toLat_res (f : Module.End ℝ DiracInFieldOnSites.Lat) 
    (hf : ∀ Ψ ∈ finLat, f Ψ ∈ finLat) (ψ : FinLat) :
    toLat (res f hf ψ) = f (toLat ψ) := rfl

theorem mem_S : ∀ Ψ ∈ finLat, Sop Ψ ∈ finLat := fun _ h =>
  mem_iff.2 ⟨fin1_weylMove (mem_iff.1 h).1, fin1_weylInv (mem_iff.1 h).2⟩

theorem mem_S' : ∀ Ψ ∈ finLat, Sop' Ψ ∈ finLat := fun _ h =>
  mem_iff.2 ⟨fin1_weylInv (mem_iff.1 h).1, fin1_weylMove (mem_iff.1 h).2⟩

theorem mem_Y : ∀ Ψ ∈ finLat, Yop Ψ ∈ finLat := fun Ψ h =>
  mem_iff.2 ⟨fin1_mono (ψ := Ψ.2) (fun n h0 => by simp [Yop, h0]) (mem_iff.1 h).2,
    (mem_iff.1 h).1⟩

theorem mem_X : ∀ Ψ ∈ finLat, Xop Ψ ∈ finLat := fun Ψ h =>
  mem_iff.2 ⟨fin1_mono (ψ := Ψ.2) (fun n h0 => by simp [Xop, h0]) (mem_iff.1 h).2,
    fin1_mono (ψ := Ψ.1) (fun n h0 => by simp [Xop, h0]) (mem_iff.1 h).1⟩

theorem mem_site (c : Z3 → ℝ) : ∀ Ψ ∈ finLat, site c Ψ ∈ finLat := fun Ψ h =>
  mem_iff.2 ⟨fin1_mono (ψ := Ψ.1) (fun n h0 => by simp [site, h0]) (mem_iff.1 h).1,
    fin1_mono (ψ := Ψ.2) (fun n h0 => by simp [site, h0]) (mem_iff.1 h).2⟩

theorem mem_pos (a : Fin 3) : ∀ Ψ ∈ finLat, posOp a Ψ ∈ finLat := fun Ψ h =>
  mem_iff.2 ⟨fin1_mono (ψ := Ψ.1) (fun n h0 => by simp [posOp, posA, h0]) (mem_iff.1 h).1,
    fin1_mono (ψ := Ψ.2) (fun n h0 => by simp [posOp, posA, h0]) (mem_iff.1 h).2⟩

theorem mem_T (a : Fin 3) : ∀ Ψ ∈ finLat, Tsh a Ψ ∈ finLat := fun Ψ h =>
  mem_iff.2 ⟨fin1_shift (ψ := Ψ.1) (ax a) (fun n h0 _ => by simp [Tsh, h0]) (mem_iff.1 h).1,
    fin1_shift (ψ := Ψ.2) (ax a) (fun n h0 _ => by simp [Tsh, h0]) (mem_iff.1 h).2⟩

theorem mem_T' (a : Fin 3) : ∀ Ψ ∈ finLat, Tsh' a Ψ ∈ finLat := fun Ψ h =>
  mem_iff.2 ⟨fin1_shift (ψ := Ψ.1) (ax a) (fun n _ h0 => by simp [Tsh', h0]) (mem_iff.1 h).1,
    fin1_shift (ψ := Ψ.2) (ax a) (fun n _ h0 => by simp [Tsh', h0]) (mem_iff.1 h).2⟩

/-- **The lattice's field, on the states of finite support.** Every rule is the parent's rule,
read on finite support. -/
def latF (μ θ : Z3 → ℝ) : DiracInField.Field (FinLat →ₗ[ℝ] FinLat) where
  S := res Sop mem_S
  S' := res Sop' mem_S'
  Y := res Yop mem_Y
  X := res Xop mem_X
  c0 := res (lat μ θ).c0 (mem_site _)
  cm := res (lat μ θ).cm (mem_site _)
  cd := res (lat μ θ).cd (mem_site _)
  SS' := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).SS' (toLat ψ))
  S'S := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).S'S (toLat ψ))
  YS := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).YS (toLat ψ))
  XS := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).XS (toLat ψ))
  YY := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).YY (toLat ψ))
  XX := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).XX (toLat ψ))
  XY := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).XY (toLat ψ))
  Y0 := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).Y0 (toLat ψ))
  Ym := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).Ym (toLat ψ))
  Yd := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).Yd (toLat ψ))
  X0 := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).X0 (toLat ψ))
  Xm := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).Xm (toLat ψ))
  Xd := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).Xd (toLat ψ))
  m0 := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).m0 (toLat ψ))
  d0 := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).d0 (toLat ψ))
  dm := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).dm (toLat ψ))
  norm := LinearMap.ext fun ψ => ext (LinearMap.congr_fun (lat μ θ).norm (toLat ψ))

/-- The step on finite support is the lattice's step. -/
theorem toLat_W (μ θ : Z3 → ℝ) (ψ : FinLat) : toLat ((latF μ θ).W ψ) = (lat μ θ).W (toLat ψ) :=
  rfl

theorem toLat_W' (μ θ : Z3 → ℝ) (ψ : FinLat) :
    toLat ((latF μ θ).W' ψ) = (lat μ θ).W' (toLat ψ) := rfl

/-- The position along an axis, on finite support. -/
def posF (a : Fin 3) : FinLat →ₗ[ℝ] FinLat := res (posOp a) (mem_pos a)
/-- The translation along an axis, on finite support. -/
def TF (a : Fin 3) : FinLat →ₗ[ℝ] FinLat := res (Tsh a) (mem_T a)
/-- The translation back. -/
def TF' (a : Fin 3) : FinLat →ₗ[ℝ] FinLat := res (Tsh' a) (mem_T' a)

/-! ## The adjoints -/

/-- **Along one axis, the move's adjoint is the move undone.** -/
theorem pr_move (q : ℍ[ℝ]) (hq : q.re = 0) (a : Fin 3) {ψ φ : Z3 → ℍ[ℝ]} (hψ : Fin1 ψ)
    (hφ : Fin1 φ) : pr (move q a ψ) φ = pr ψ (moveInv q a φ) := by
  have hA : ∀ x y : ℍ[ℝ], ⟪(1 / 2 : ℝ) • (x - q * x * Iq), y⟫
      = ⟪x, (1 / 2 : ℝ) • (y - q * y * Iq)⟫ := by
    intro x y
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_turn q hq]
  have hB : ∀ x y : ℍ[ℝ], ⟪(1 / 2 : ℝ) • (x + q * x * Iq), y⟫
      = ⟪x, (1 / 2 : ℝ) • (y + q * y * Iq)⟫ := by
    intro x y
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_turn q hq]
  set v := ax a
  unfold pr
  calc ∑ᶠ n, ⟪move q a ψ n, φ n⟫
      = ∑ᶠ n, (⟪(1 / 2 : ℝ) • (ψ (n - v) - q * ψ (n - v) * Iq), φ n⟫
          + ⟪(1 / 2 : ℝ) • (ψ (n + v) + q * ψ (n + v) * Iq), φ n⟫) :=
        finsum_congr fun n => inner_add_left _ _ _
    _ = ∑ᶠ n, ⟪(1 / 2 : ℝ) • (ψ (n - v) - q * ψ (n - v) * Iq), φ n⟫
          + ∑ᶠ n, ⟪(1 / 2 : ℝ) • (ψ (n + v) + q * ψ (n + v) * Iq), φ n⟫ :=
        finsum_add_distrib (hfs_right _ hφ) (hfs_right _ hφ)
    _ = ∑ᶠ m, ⟪(1 / 2 : ℝ) • (ψ m - q * ψ m * Iq), φ (m + v)⟫
          + ∑ᶠ m, ⟪(1 / 2 : ℝ) • (ψ m + q * ψ m * Iq), φ (m - v)⟫ := by
        congr 1
        · rw [← finsum_comp_equiv (Equiv.addRight v)]
          exact finsum_congr fun m => by simp only [Equiv.coe_addRight, add_sub_cancel_right]
        · rw [← finsum_comp_equiv (Equiv.subRight v)]
          exact finsum_congr fun m => by simp only [Equiv.subRight_apply, sub_add_cancel]
    _ = ∑ᶠ m, ⟪ψ m, (1 / 2 : ℝ) • (φ (m + v) - q * φ (m + v) * Iq)⟫
          + ∑ᶠ m, ⟪ψ m, (1 / 2 : ℝ) • (φ (m - v) + q * φ (m - v) * Iq)⟫ := by
        rw [finsum_congr fun m => hA (ψ m) (φ (m + v)),
          finsum_congr fun m => hB (ψ m) (φ (m - v))]
    _ = ∑ᶠ m, ⟪ψ m, moveInv q a φ m⟫ := by
        rw [← finsum_add_distrib (hfs_left _ hψ) (hfs_left _ hψ)]
        exact finsum_congr fun m => (inner_add_right _ _ _).symm

theorem Iq_re : Iq.re = 0 := rfl
theorem Jq_re : Jq.re = 0 := rfl
theorem Kq_re : Kq.re = 0 := rfl

/-- The adjoint of the move of the first handedness is the move of the second. -/
theorem pr_weylMove {ψ φ : Z3 → ℍ[ℝ]} (hψ : Fin1 ψ) (hφ : Fin1 φ) :
    pr (weylMove ψ) φ = pr ψ (weylInv φ) := by
  unfold weylMove weylInv
  rw [pr_move Iq Iq_re 0 (fin1_move _ _ (fin1_move _ _ hψ)) hφ,
    pr_move Jq Jq_re 1 (fin1_move _ _ hψ) (fin1_moveInv _ _ hφ),
    pr_move Kq Kq_re 2 hψ (fin1_moveInv _ _ (fin1_moveInv _ _ hφ))]

theorem pr_weylInv {ψ φ : Z3 → ℍ[ℝ]} (hψ : Fin1 ψ) (hφ : Fin1 φ) :
    pr (weylInv ψ) φ = pr ψ (weylMove φ) := by
  rw [pr_comm, ← pr_weylMove hφ hψ, pr_comm]

/-- **The move's adjoint is the move undone.** -/
theorem ip_S {Ψ Φ : DiracInFieldOnSites.Lat} (hΨ : Ψ ∈ finLat) (hΦ : Φ ∈ finLat) :
    ip (Sop Ψ) Φ = ip Ψ (Sop' Φ) := by
  show pr (weylMove Ψ.1) Φ.1 + pr (weylInv Ψ.2) Φ.2
    = pr Ψ.1 (weylInv Φ.1) + pr Ψ.2 (weylMove Φ.2)
  rw [pr_weylMove (mem_iff.1 hΨ).1 (mem_iff.1 hΦ).1,
    pr_weylInv (mem_iff.1 hΨ).2 (mem_iff.1 hΦ).2]

theorem pr_neg_left (ψ φ : Z3 → ℍ[ℝ]) : pr (-ψ) φ = -pr ψ φ := by
  unfold pr
  rw [← finsum_neg_distrib]
  exact finsum_congr fun n => inner_neg_left _ _

theorem pr_neg_right (ψ φ : Z3 → ℍ[ℝ]) : pr ψ (-φ) = -pr ψ φ := by
  rw [pr_comm, pr_neg_left, pr_comm]

/-- **The mass's turn is antisymmetric.** -/
theorem ip_Y (Ψ Φ : DiracInFieldOnSites.Lat) : ip (Yop Ψ) Φ = -ip Ψ (Yop Φ) := by
  show pr (-Ψ.2) Φ.1 + pr Ψ.1 Φ.2 = -(pr Ψ.1 (-Φ.2) + pr Ψ.2 Φ.1)
  rw [pr_neg_left, pr_neg_right]
  ring

theorem pr_Iq (ψ φ : Z3 → ℍ[ℝ]) :
    pr (fun n => ψ n * Iq) φ = -pr ψ (fun n => φ n * Iq) := by
  unfold pr
  rw [← finsum_neg_distrib]
  exact finsum_congr fun n => inner_Iq _ _

/-- **The ruler's turn is antisymmetric.** -/
theorem ip_X (Ψ Φ : DiracInFieldOnSites.Lat) : ip (Xop Ψ) Φ = -ip Ψ (Xop Φ) := by
  show pr (fun n => Ψ.2 n * Iq) Φ.1 + pr (fun n => Ψ.1 n * Iq) Φ.2
    = -(pr Ψ.1 (fun n => Φ.2 n * Iq) + pr Ψ.2 (fun n => Φ.1 n * Iq))
  rw [pr_Iq, pr_Iq]
  ring

/-- **A number at every site is symmetric.** -/
theorem ip_site (c : Z3 → ℝ) (Ψ Φ : DiracInFieldOnSites.Lat) :
    ip (site c Ψ) Φ = ip Ψ (site c Φ) := by
  show pr (fun n => c n • Ψ.1 n) Φ.1 + pr (fun n => c n • Ψ.2 n) Φ.2
    = pr Ψ.1 (fun n => c n • Φ.1 n) + pr Ψ.2 (fun n => c n • Φ.2 n)
  unfold pr
  congr 1 <;> exact finsum_congr fun n => by rw [real_inner_smul_left, real_inner_smul_right]

/-- **In any real inner product space, the step's adjoint is the step back**, if the move's
adjoint is the move undone, the two turns are antisymmetric and the numbers at the sites are
symmetric. -/
theorem step_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DiracInField.Field (E →ₗ[ℝ] E))
    (hS : ∀ ψ φ, ⟪G.S ψ, φ⟫ = ⟪ψ, G.S' φ⟫) (hY : ∀ ψ φ, ⟪G.Y ψ, φ⟫ = -⟪ψ, G.Y φ⟫)
    (hX : ∀ ψ φ, ⟪G.X ψ, φ⟫ = -⟪ψ, G.X φ⟫) (h0 : ∀ ψ φ, ⟪G.c0 ψ, φ⟫ = ⟪ψ, G.c0 φ⟫)
    (hm : ∀ ψ φ, ⟪G.cm ψ, φ⟫ = ⟪ψ, G.cm φ⟫) (hd : ∀ ψ φ, ⟪G.cd ψ, φ⟫ = ⟪ψ, G.cd φ⟫) :
    ∀ ψ φ, ⟪G.W ψ, φ⟫ = ⟪ψ, G.W' φ⟫ := by
  intro ψ φ
  have eYm : G.Y (G.cm φ) = G.cm (G.Y φ) := LinearMap.congr_fun G.Ym φ
  have eXd : G.X (G.cd φ) = G.cd (G.X φ) := LinearMap.congr_fun G.Xd φ
  set z := G.S ψ with hz
  calc ⟪G.W ψ, φ⟫ = ⟪G.c0 z, φ⟫ + ⟪G.cm (G.Y z), φ⟫ + ⟪G.cd (G.X z), φ⟫ := by
        simp only [Field.W, Field.F, Module.End.mul_apply, LinearMap.add_apply, inner_add_left, hz]
    _ = ⟪z, G.c0 φ⟫ - ⟪z, G.Y (G.cm φ)⟫ - ⟪z, G.X (G.cd φ)⟫ := by
        rw [h0, hm, hY, hd, hX]; ring
    _ = ⟪z, G.Ft φ⟫ := by
        rw [eYm, eXd]
        simp only [Field.Ft, LinearMap.sub_apply, Module.End.mul_apply, inner_sub_right]
    _ = ⟪ψ, G.W' φ⟫ := by rw [hz, hS]; rfl

/-- **The step keeps the inner product**: on the states of finite support, in any field, the step
back is the adjoint of the step. -/
theorem latF_adjoint (μ θ : Z3 → ℝ) :
    ∀ ψ φ : FinLat, ⟪(latF μ θ).W ψ, φ⟫ = ⟪ψ, (latF μ θ).W' φ⟫ :=
  step_adjoint (latF μ θ)
    (fun ψ φ => ip_S (toLat_mem ψ) (toLat_mem φ))
    (fun ψ φ => ip_Y (toLat ψ) (toLat φ))
    (fun ψ φ => ip_X (toLat ψ) (toLat φ))
    (fun ψ φ => ip_site _ (toLat ψ) (toLat φ))
    (fun ψ φ => ip_site _ (toLat ψ) (toLat φ))
    (fun ψ φ => ip_site _ (toLat ψ) (toLat φ))

/-! ## Ehrenfest on the lattice -/

/-- The mean of any operator in the stepped state is the mean of `W⁻¹·A·W` before. -/
theorem lattice_mean_step (μ θ : Z3 → ℝ) (A : FinLat →ₗ[ℝ] FinLat) (ψ : FinLat) :
    mean A ((latF μ θ).W ψ) = mean ((latF μ θ).W' * A * (latF μ θ).W) ψ :=
  mean_step (latF μ θ) (latF_adjoint μ θ) A ψ

/-- **Ehrenfest, the position, on the lattice.** In any field the change of the mean position along
an axis over one step is the mean of the move. -/
theorem lattice_mean_position_step (μ θ : Z3 → ℝ) (a : Fin 3) (ψ : FinLat) :
    mean (posF a) ((latF μ θ).W ψ) - mean (posF a) ψ
      = mean ((latF μ θ).S' * (posF a * (latF μ θ).S - (latF μ θ).S * posF a)) ψ :=
  mean_position_step (latF μ θ) (latF_adjoint μ θ) (posF a)
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (pos_site a _) (toLat ψ)))
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (pos_site a _) (toLat ψ)))
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (pos_site a _) (toLat ψ)))
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (pos_Y a) (toLat ψ)))
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (pos_X a) (toLat ψ))) ψ

/-- **Ehrenfest, the translation, on the lattice.** -/
theorem lattice_mean_translation_step (μ θ : Z3 → ℝ) (a : Fin 3) (ψ : FinLat) :
    mean (TF a) ((latF μ θ).W ψ) - mean (TF a) ψ
      = mean ((latF μ θ).S' * ((latF μ θ).Ft * (TF a * (latF μ θ).F * TF' a - (latF μ θ).F))
          * TF a * (latF μ θ).S) ψ :=
  mean_translation_step (latF μ θ) (latF_adjoint μ θ) (TF a) (TF' a)
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (Tsh'_Tsh a) (toLat ψ)))
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (S_Tsh a) (toLat ψ))) ψ

/-- **Where the angles do not change along an axis, the mean translation along it is kept.** -/
theorem lattice_mean_translation_kept (μ θ : Z3 → ℝ) (a : Fin 3)
    (hμ : ∀ n, μ (n - ax a) = μ n) (hθ : ∀ n, θ (n - ax a) = θ n) (ψ : FinLat) :
    mean (TF a) ((latF μ θ).W ψ) = mean (TF a) ψ := by
  refine mean_translation_kept (latF μ θ) (latF_adjoint μ θ) (TF a) (TF' a)
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (Tsh'_Tsh a) (toLat ψ)))
    (LinearMap.ext fun ψ => ext (LinearMap.congr_fun (S_Tsh a) (toLat ψ)))
    (LinearMap.ext fun ψ => ext ?_) ψ
  have e1 : (fun n => μ (n - ax a)) = μ := funext hμ
  have e2 : (fun n => θ (n - ax a)) = θ := funext hθ
  have h := F_shifted μ θ a
  rw [e1, e2] at h
  exact LinearMap.congr_fun h (toLat ψ)

/-! ## The same in the plain words of `Lat` and the lattice's own step -/

/-- **Ehrenfest, the position, for the lattice's own step.** For every state `Ψ` of finite
support and every field, the change of the mean position along an axis over one step of
`dwellStep μ θ` is the mean of the move `S⁻¹·(x·S − S·x)`. -/
theorem mean_position_on_sites (μ θ : Z3 → ℝ) (a : Fin 3) (Ψ : DiracInFieldOnSites.Lat)
    (hΨ : Ψ ∈ finLat) :
    ip (dwellStep μ θ Ψ) (posOp a (dwellStep μ θ Ψ)) - ip Ψ (posOp a Ψ)
      = ip Ψ ((Sop' * (posOp a * Sop - Sop * posOp a)) Ψ) := by
  rw [dwellStep_eq]
  exact lattice_mean_position_step μ θ a (mk Ψ hΨ)

/-- **Ehrenfest, the translation, for the lattice's own step.** The change of the mean translation
is the mean of `S⁻¹·F⁻¹·(F_shifted − F)·T·S`, with `F_shifted` the flip with the angles of the
neighbouring site. -/
theorem mean_translation_on_sites (μ θ : Z3 → ℝ) (a : Fin 3) (Ψ : DiracInFieldOnSites.Lat)
    (hΨ : Ψ ∈ finLat) :
    ip (dwellStep μ θ Ψ) (Tsh a (dwellStep μ θ Ψ)) - ip Ψ (Tsh a Ψ)
      = ip Ψ ((Sop' * ((lat μ θ).Ft * ((lat (fun n => μ (n - ax a)) (fun n => θ (n - ax a))).F
          - (lat μ θ).F)) * Tsh a * Sop) Ψ) := by
  rw [dwellStep_eq, ← F_shifted]
  exact lattice_mean_translation_step μ θ a (mk Ψ hΨ)

/-- **Where the angles do not change along the axis, the mean translation is kept**, for the
lattice's own step. -/
theorem mean_translation_kept_on_sites (μ θ : Z3 → ℝ) (a : Fin 3)
    (hμ : ∀ n, μ (n - ax a) = μ n) (hθ : ∀ n, θ (n - ax a) = θ n) (Ψ : DiracInFieldOnSites.Lat)
    (hΨ : Ψ ∈ finLat) :
    ip (dwellStep μ θ Ψ) (Tsh a (dwellStep μ θ Ψ)) = ip Ψ (Tsh a Ψ) := by
  rw [dwellStep_eq]
  exact lattice_mean_translation_kept μ θ a hμ hθ (mk Ψ hΨ)

end

end TopDown.Quantum.EhrenfestOnLattice
