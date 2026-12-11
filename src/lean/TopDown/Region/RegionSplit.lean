import Mathlib
import TopDown.Region.RegionLoops

/-!
# A region's fillings split into what stays and what goes (WAL-021) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-129
**Shows:**
- Formalises top-down statements including pow_succ_apply', pow_succ_apply'', norm pow le, inner of norm eq, stays_iff, mem_stayPart.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Region.RegionSplit

open Finset Filter Topology

/-! ## Any linear map that never adds squares -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (T : E →ₗ[ℝ] E)

local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

omit [FiniteDimensional ℝ E] in
lemma pow_succ_apply' (n : ℕ) (v : E) : (T ^ (n + 1)) v = T ((T ^ n) v) := by
  rw [pow_succ', Module.End.mul_apply]

omit [FiniteDimensional ℝ E] in
lemma pow_succ_apply'' (n : ℕ) (v : E) : (T ^ (n + 1)) v = (T ^ n) (T v) := by
  rw [pow_succ, Module.End.mul_apply]

omit [FiniteDimensional ℝ E] in
lemma norm_pow_le (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (v : E) (n : ℕ) : ‖(T ^ n) v‖ ≤ ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ_apply']; exact (hT _).trans ih

omit [FiniteDimensional ℝ E] in
/-- A filling whose squares the map keeps keeps every angle: `⟪T v, T w⟫ = ⟪v, w⟫` for all `w`. -/
lemma inner_of_norm_eq (hT : ∀ v, ‖T v‖ ≤ ‖v‖) {v : E} (hv : ‖T v‖ = ‖v‖) (w : E) :
    ⟪T v, T w⟫ = ⟪v, w⟫ := by
  set c := ⟪v, w⟫ - ⟪T v, T w⟫ with hc
  set d := ‖w‖ ^ 2 - ‖T w‖ ^ 2 with hdd
  have hd : 0 ≤ d := by
    have := hT w; have := norm_nonneg (T w); nlinarith
  have key : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * d := by
    intro t
    have h := hT (v + t • w)
    have h2 : ‖T (v + t • w)‖ ^ 2 ≤ ‖v + t • w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [map_add, map_smul, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul,
      real_inner_smul_right, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
      sq_abs, hv] at h2
    simp only [hc, hdd]; nlinarith
  set t := -c / (d + 1) with ht
  have hd1 : 0 < d + 1 := by linarith
  have htc : c = -(t * (d + 1)) := by rw [ht]; field_simp
  have h0 := key t
  rw [htc] at h0
  have ht0 : t = 0 := by nlinarith [sq_nonneg t]
  have : c = 0 := by rw [htc, ht0]; ring
  simp only [hc] at this; linarith

/-- The fillings that stay for ever: their squares are the same after every number of ticks. -/
def Stays (x : E) : Prop := ∀ n : ℕ, ‖(T ^ n) x‖ = ‖x‖

omit [FiniteDimensional ℝ E] in
lemma stays_iff (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (x : E) :
    Stays T x ↔ ∀ n : ℕ, ∀ w, ⟪T ((T ^ n) x), T w⟫ = ⟪(T ^ n) x, w⟫ := by
  constructor
  · intro h n w
    apply inner_of_norm_eq T hT
    rw [← pow_succ_apply', h, h]
  · intro h n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ_apply', ← ih]
      have h1 := h n ((T ^ n) x)
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- **What stays is a subspace** (for a map that never adds squares). -/
def stayPart (hT : ∀ v, ‖T v‖ ≤ ‖v‖) : Submodule ℝ E where
  carrier := {x | Stays T x}
  zero_mem' := fun n => by simp
  add_mem' := by
    intro a b ha hb
    have ha' := (stays_iff T hT a).1 ha
    have hb' := (stays_iff T hT b).1 hb
    refine (stays_iff T hT _).2 fun n w => ?_
    simp only [map_add, inner_add_left, ha' n w, hb' n w]
  smul_mem' := by
    intro r a ha
    have ha' := (stays_iff T hT a).1 ha
    refine (stays_iff T hT _).2 fun n w => ?_
    simp only [map_smul, real_inner_smul_left, ha' n w]

variable (hT : ∀ v, ‖T v‖ ≤ ‖v‖)

omit [FiniteDimensional ℝ E] in
lemma mem_stayPart (x : E) : x ∈ stayPart T hT ↔ Stays T x := Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- The map takes what stays to what stays. -/
lemma stay_maps (x : E) (hx : x ∈ stayPart T hT) : T x ∈ stayPart T hT := by
  intro n
  rw [← pow_succ_apply'', hx (n + 1)]
  have := hx 1; rw [pow_one] at this; exact this.symm

/-- **The map takes what stays onto what stays**: every filling that stays is the image of one
that stays. -/
lemma stay_onto (k : E) (hk : k ∈ stayPart T hT) : ∃ y ∈ stayPart T hT, T y = k := by
  set f := T.restrict (p := stayPart T hT) (q := stayPart T hT) (stay_maps T hT) with hf
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : T (y : E) = 0 := by
      have := congrArg Subtype.val hy
      simpa [hf, LinearMap.restrict_apply] using this
    have h2 := y.2 1
    rw [pow_one, h1, norm_zero] at h2
    exact Subtype.ext (norm_eq_zero.1 h2.symm)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨k, hk⟩
  refine ⟨y, y.2, ?_⟩
  have := congrArg Subtype.val hy
  simpa [hf, LinearMap.restrict_apply] using this

lemma stay_map_eq : Submodule.map T (stayPart T hT) = stayPart T hT := by
  ext k
  constructor
  · rintro ⟨y, hy, rfl⟩; exact stay_maps T hT y hy
  · intro hk
    obtain ⟨y, hy, rfl⟩ := stay_onto T hT k hk
    exact ⟨y, hy, rfl⟩

/-- **The map takes the part at right angles to what stays into itself.** -/
lemma orth_maps (v : E) (hv : v ∈ (stayPart T hT)ᗮ) : T v ∈ (stayPart T hT)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨y, hy, rfl⟩ := stay_onto T hT u hu
  have := (stays_iff T hT y).1 hy 0 v
  simp only [pow_zero, Module.End.one_apply] at this
  rw [this]
  exact Submodule.inner_right_of_mem_orthogonal hy hv

lemma orth_pow (v : E) (hv : v ∈ (stayPart T hT)ᗮ) (n : ℕ) :
    (T ^ n) v ∈ (stayPart T hT)ᗮ := by
  induction n with
  | zero => simpa using hv
  | succ n ih => rw [pow_succ_apply']; exact orth_maps T hT _ ih

omit [FiniteDimensional ℝ E] in
lemma stay_pow (v : E) (hv : v ∈ stayPart T hT) (n : ℕ) : (T ^ n) v ∈ stayPart T hT := by
  induction n with
  | zero => simpa using hv
  | succ n ih => rw [pow_succ_apply']; exact stay_maps T hT _ ih

/-- Squares after `n` ticks: the staying part keeps its own, the rest adds its own. -/
lemma norm_sq_split {k g : E} (hk : k ∈ stayPart T hT) (hg : g ∈ (stayPart T hT)ᗮ) (n : ℕ) :
    ‖(T ^ n) (k + g)‖ ^ 2 = ‖k‖ ^ 2 + ‖(T ^ n) g‖ ^ 2 := by
  rw [map_add, norm_add_sq_real,
    Submodule.inner_right_of_mem_orthogonal (stay_pow T hT k hk n) (orth_pow T hT g hg n), hk n]
  ring

/-- **The part at right angles to what stays goes to nothing.** -/
theorem orth_goes (x : E) (hx : x ∈ (stayPart T hT)ᗮ) :
    Tendsto (fun n => ‖(T ^ n) x‖ ^ 2) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun n => ‖(T ^ n) x‖ with ha
  have hanti : Antitone a := by
    apply antitone_nat_of_succ_le; intro n
    simp only [ha]; rw [pow_succ_apply']; exact hT _
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  set r := ⨅ n, a n with hr
  have har : Tendsto a atTop (𝓝 r) := tendsto_atTop_ciInf hanti hbdd
  have hmem : ∀ n, (T ^ n) x ∈ Metric.closedBall (0 : E) ‖x‖ := fun n => by
    rw [mem_closedBall_zero_iff]; exact norm_pow_le T hT x n
  obtain ⟨y, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E) ‖x‖).tendsto_subseq hmem
  have hyr : ∀ m, ‖(T ^ m) y‖ = r := by
    intro m
    have h1 : Tendsto (fun j => ‖(T ^ m) ((T ^ (φ j)) x)‖) atTop (𝓝 ‖(T ^ m) y‖) :=
      ((((T ^ m).continuous_of_finiteDimensional).tendsto y).comp hlim).norm
    have h2 : Tendsto (fun j => ‖(T ^ m) ((T ^ (φ j)) x)‖) atTop (𝓝 r) := by
      have hgo : Tendsto (fun j => m + φ j) atTop atTop :=
        tendsto_atTop_mono (fun j => Nat.le_add_left _ _) hφ.tendsto_atTop
      refine (har.comp hgo).congr fun j => ?_
      simp only [Function.comp, ha]
      rw [pow_add, Module.End.mul_apply]
    exact tendsto_nhds_unique h1 h2
  have hyS : y ∈ stayPart T hT := fun n => by rw [hyr n, ← hyr 0]; simp
  have hyO : y ∈ (stayPart T hT)ᗮ :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto hlim
      (Eventually.of_forall fun j => orth_pow T hT x hx (φ j))
  have hy0 : y = 0 := by
    have : y ∈ stayPart T hT ⊓ (stayPart T hT)ᗮ := ⟨hyS, hyO⟩
    rw [Submodule.inf_orthogonal_eq_bot] at this; exact this
  have hr0 : r = 0 := by rw [← hyr 0, hy0]; simp
  have := har.pow 2
  rw [hr0, zero_pow two_ne_zero] at this
  exact this

/-- **What goes is exactly the part at right angles to what stays.** -/
theorem goes_iff (x : E) :
    Tendsto (fun n => ‖(T ^ n) x‖ ^ 2) atTop (𝓝 0) ↔ x ∈ (stayPart T hT)ᗮ := by
  refine ⟨fun h => ?_, orth_goes T hT x⟩
  obtain ⟨k, hk, g, hg, rfl⟩ := (stayPart T hT).exists_add_mem_mem_orthogonal x
  have hle : ∀ n, ‖k‖ ^ 2 ≤ ‖(T ^ n) (k + g)‖ ^ 2 := fun n => by
    rw [norm_sq_split T hT hk hg n]; nlinarith [sq_nonneg ‖(T ^ n) g‖]
  have : ‖k‖ ^ 2 ≤ 0 := ge_of_tendsto' h hle
  have hk0 : k = 0 := by
    have : ‖k‖ = 0 := by nlinarith [norm_nonneg k]
    exact norm_eq_zero.1 this
  rw [hk0, zero_add]; exact hg

/-- **The splitting**, for any linear map `T` on a finite real space with an inner product that
never adds squares. What stays (`stayPart`) and what is at right angles to it are complements
(every filling is one of each, in one way); what is at right angles to what stays is exactly what
goes to nothing; the map takes what stays onto itself and what goes into itself, so they never
mix. -/
theorem splitting :
    IsCompl (stayPart T hT) (stayPart T hT)ᗮ ∧
      (∀ x, x ∈ (stayPart T hT)ᗮ ↔ Tendsto (fun n => ‖(T ^ n) x‖ ^ 2) atTop (𝓝 0)) ∧
      Submodule.map T (stayPart T hT) = stayPart T hT ∧
      (∀ x ∈ (stayPart T hT)ᗮ, T x ∈ (stayPart T hT)ᗮ) :=
  ⟨Submodule.isCompl_orthogonal _,
    fun x => (goes_iff T hT x).symm, stay_map_eq T hT, orth_maps T hT⟩

/-- **The total loss.** For `x = k + g` with `k` staying and `g` at right angles to what stays,
the squares lost tick by tick add up, over all ticks, to exactly the squares of `g`. -/
theorem total_loss {x k g : E} (hk : k ∈ stayPart T hT) (hg : g ∈ (stayPart T hT)ᗮ)
    (hx : x = k + g) :
    HasSum (fun t => ‖(T ^ t) x‖ ^ 2 - ‖(T ^ (t + 1)) x‖ ^ 2) (‖g‖ ^ 2) := by
  have hnn : ∀ t, 0 ≤ ‖(T ^ t) x‖ ^ 2 - ‖(T ^ (t + 1)) x‖ ^ 2 := fun t => by
    rw [pow_succ_apply']
    have := hT ((T ^ t) x)
    nlinarith [norm_nonneg (T ((T ^ t) x))]
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ n, ∑ i ∈ range n, (‖(T ^ i) x‖ ^ 2 - ‖(T ^ (i + 1)) x‖ ^ 2)
      = ‖g‖ ^ 2 - ‖(T ^ n) g‖ ^ 2 := fun n => by
    rw [Finset.sum_range_sub' (fun i => ‖(T ^ i) x‖ ^ 2) n, hx, norm_sq_split T hT hk hg,
      norm_sq_split T hT hk hg]
    simp
  have := (orth_goes T hT g hg).const_sub (‖g‖ ^ 2)
  rw [sub_zero] at this
  exact this.congr fun n => (hpart n).symm

omit [FiniteDimensional ℝ E] in
/-- What stays loses nothing, at any tick. -/
lemma stay_loses_nothing {k : E} (hk : k ∈ stayPart T hT) (t : ℕ) :
    ‖(T ^ t) k‖ ^ 2 - ‖(T ^ (t + 1)) k‖ ^ 2 = 0 := by
  rw [hk t, hk (t + 1)]; ring

end Abstract

/-! ## The region's echo -/

section Region

open TopDown.Region.RegionBalance TopDown.Region.RegionSettles TopDown.Region.RegionLoops

variable {ι L : Type*} [Fintype L] [DecidableEq ι]

/-- **What leaves over the edge** in one tick from the amounts `y`: the squares on the links from
a place of the region to a place outside, as in `echo_balance`. -/
noncomputable def out (N : Net ι L) (q : ℝ) (R : Finset ι) (y : L → ℝ) : ℝ :=
  ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R), tick N q (inside N R y) l ^ 2

/-- A filling goes when its squares go to nothing. -/
def Goes (N : Net ι L) (q : ℝ) (R : Finset ι) (x : L → ℝ) : Prop :=
  Tendsto (fun n => squares ((echo N q R ^ n) x)) atTop (𝓝 0)

/-- The echo carried to the same fillings with the inner product of squares. -/
noncomputable def echoE (N : Net ι L) (q : ℝ) (R : Finset ι) :
    EuclideanSpace ℝ L →ₗ[ℝ] EuclideanSpace ℝ L :=
  (WithLp.linearEquiv 2 ℝ (L → ℝ)).symm.toLinearMap ∘ₗ echo N q R ∘ₗ
    (WithLp.linearEquiv 2 ℝ (L → ℝ)).toLinearMap

lemma echoE_pow (N : Net ι L) (q : ℝ) (R : Finset ι) (n : ℕ) (x : L → ℝ) :
    (echoE N q R ^ n) (WithLp.toLp 2 x) = WithLp.toLp 2 ((echo N q R ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ_apply', ih, pow_succ_apply]
    rfl

lemma squares_eq_norm (x : L → ℝ) : squares x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [squares]

variable (N : Net ι L) (q : ℝ) (hq : q ≠ 0) (R : Finset ι)
  (hcard : ∀ p, ((univ.filter (fun l => N.dst l = p)).card : ℝ) = q)
include hq hcard

lemma echoE_no_more (v : EuclideanSpace ℝ L) : ‖echoE N q R v‖ ≤ ‖v‖ := by
  obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = v := ⟨v.ofLp, rfl⟩
  have h := echo_no_more N q hq R hcard x
  have h1 := echoE_pow N q R 1 x
  rw [pow_one, pow_one] at h1
  rw [squares_eq_norm, squares_eq_norm, ← h1] at h
  nlinarith [norm_nonneg (echoE N q R (WithLp.toLp 2 x)), norm_nonneg (WithLp.toLp 2 x)]

lemma kept_iff_mem (x : L → ℝ) :
    Kept N q R x ↔ WithLp.toLp 2 x ∈ stayPart (echoE N q R) (echoE_no_more N q hq R hcard) := by
  rw [mem_stayPart]
  unfold Kept Stays
  refine forall_congr' fun n => ?_
  rw [echoE_pow, squares_eq_norm, squares_eq_norm]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)

lemma goes_iff_mem (x : L → ℝ) :
    Goes N q R x ↔ WithLp.toLp 2 x ∈ (stayPart (echoE N q R) (echoE_no_more N q hq R hcard))ᗮ := by
  rw [← goes_iff]
  unfold Goes
  simp only [echoE_pow, squares_eq_norm]

omit hq hcard in
lemma inner_eq_sum (k g : L → ℝ) :
    @inner ℝ _ _ (WithLp.toLp 2 k) (WithLp.toLp 2 g) = ∑ l, k l * g l := by
  rw [EuclideanSpace.inner_toLp_toLp]; simp [dotProduct, mul_comm]

/-- **Kept fillings form a subspace**: sums and multiples of kept fillings are kept. -/
theorem kept_add {a b : L → ℝ} (ha : Kept N q R a) (hb : Kept N q R b) : Kept N q R (a + b) := by
  rw [kept_iff_mem N q hq R hcard] at ha hb ⊢
  exact Submodule.add_mem _ ha hb

theorem kept_smul (c : ℝ) {a : L → ℝ} (ha : Kept N q R a) : Kept N q R (c • a) := by
  rw [kept_iff_mem N q hq R hcard] at ha ⊢
  exact Submodule.smul_mem _ c ha

/-- **The echo takes kept fillings onto kept fillings.** -/
theorem kept_echo {k : L → ℝ} (hk : Kept N q R k) : Kept N q R (echo N q R k) := by
  rw [kept_iff_mem N q hq R hcard] at hk ⊢
  have := stay_maps _ _ _ hk
  have h1 := echoE_pow N q R 1 k
  rw [pow_one, pow_one] at h1
  rwa [h1] at this

theorem kept_onto {k : L → ℝ} (hk : Kept N q R k) : ∃ y, Kept N q R y ∧ echo N q R y = k := by
  rw [kept_iff_mem N q hq R hcard] at hk
  obtain ⟨v, hv, hvk⟩ := stay_onto _ _ _ hk
  refine ⟨v.ofLp, (kept_iff_mem N q hq R hcard _).2 hv, ?_⟩
  have h1 := echoE_pow N q R 1 v.ofLp
  rw [pow_one, pow_one] at h1
  have : WithLp.toLp 2 (echo N q R v.ofLp) = WithLp.toLp 2 k := by
    rw [← h1]; exact hvk
  exact congrArg WithLp.ofLp this

/-- **The echo takes going fillings to going fillings.** -/
theorem goes_echo {g : L → ℝ} (hg : Goes N q R g) : Goes N q R (echo N q R g) := by
  rw [goes_iff_mem N q hq R hcard] at hg ⊢
  have := orth_maps _ _ _ hg
  have h1 := echoE_pow N q R 1 g
  rw [pow_one, pow_one] at h1
  rwa [h1] at this

/-- **Kept and going fillings are at right angles.** -/
theorem kept_perp_goes {k g : L → ℝ} (hk : Kept N q R k) (hg : Goes N q R g) :
    ∑ l, k l * g l = 0 := by
  rw [kept_iff_mem N q hq R hcard] at hk
  rw [goes_iff_mem N q hq R hcard] at hg
  rw [← inner_eq_sum]
  exact Submodule.inner_right_of_mem_orthogonal hk hg

/-- A kept filling sends nothing over the edge, link by link, at any tick. -/
theorem kept_sends_nothing {k : L → ℝ} (hk : Kept N q R k) (t : ℕ) (m : L)
    (hs : N.src m ∈ R) (hd : N.dst m ∉ R) :
    tick N q (inside N R ((echo N q R ^ t) k)) m = 0 := by
  set y := (echo N q R ^ t) k
  have hb := echo_balance N q hq R hcard y
  have h1 : squares (echo N q R y) = squares y := by
    show squares ((echo N q R) ((echo N q R ^ t) k)) = _
    rw [← pow_succ_apply, hk, hk]
  have h2 := squares_inside_le N R y
  have hsum : ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R),
      tick N q (inside N R y) l ^ 2 = 0 := by
    have : 0 ≤ ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R),
        tick N q (inside N R y) l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).1 hsum m (by simp [hs, hd])
  exact (pow_eq_zero_iff two_ne_zero).1 this

/-- A kept filling sits on the inner links. -/
theorem kept_inner {k : L → ℝ} (hk : Kept N q R k) : Inner N R k := by
  have hb := echo_balance N q hq R hcard k
  have h1 : squares (echo N q R k) = squares k := by
    have := hk 1; rwa [pow_one] at this
  have hout : 0 ≤ ∑ l ∈ univ.filter (fun l => N.src l ∈ R ∧ N.dst l ∉ R),
      tick N q (inside N R k) l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have heq : squares (inside N R k) = squares k := by
    have := squares_inside_le N R k; linarith
  have hle : ∀ l ∈ (univ : Finset L), inside N R k l ^ 2 ≤ k l ^ 2 := by
    intro l _; simp only [inside]; split_ifs <;> simp [sq_nonneg]
  have hall := (Finset.sum_eq_sum_iff_of_le hle).1 heq
  intro l hl
  have := hall l (mem_univ l)
  simp only [inside, hl, ite_false] at this
  exact (pow_eq_zero_iff two_ne_zero).1 (by rw [← this]; ring)

/-- **The splitting of a region's fillings, and what the outside reads.** For any filling `x` of
the inner links there are `k` and `g` with `x = k + g`, both on the inner links, `k` kept for
ever, `g` going to nothing, the two at right angles, and only one such pair. The squares that
leave over the edge, added over all ticks, are exactly the squares of `g`. Link by link and tick
by tick, what leaves over the edge from `x` is what leaves from `g` alone: `k` sends nothing out,
ever. -/
theorem region_split (x : L → ℝ) (hx : Inner N R x) :
    ∃ k g : L → ℝ, x = k + g ∧ Inner N R k ∧ Inner N R g ∧ Kept N q R k ∧ Goes N q R g ∧
      ∑ l, k l * g l = 0 ∧
      (∀ k' g' : L → ℝ, x = k' + g' → Kept N q R k' → Goes N q R g' → k' = k ∧ g' = g) ∧
      HasSum (fun t => out N q R ((echo N q R ^ t) x)) (squares g) ∧
      (∀ t m, N.src m ∈ R → N.dst m ∉ R →
        tick N q (inside N R ((echo N q R ^ t) x)) m
          = tick N q (inside N R ((echo N q R ^ t) g)) m) := by
  set T := echoE N q R
  have hT := echoE_no_more N q hq R hcard
  obtain ⟨kv, hkv, gv, hgv, hsplit⟩ := (stayPart T hT).exists_add_mem_mem_orthogonal
    (WithLp.toLp 2 x)
  set k := kv.ofLp
  set g := gv.ofLp
  have hk : Kept N q R k := (kept_iff_mem N q hq R hcard k).2 hkv
  have hg : Goes N q R g := (goes_iff_mem N q hq R hcard g).2 hgv
  have hxkg : x = k + g := by
    have := congrArg WithLp.ofLp hsplit; simpa using this
  have hkin := kept_inner N q hq R hcard hk
  have hgin : Inner N R g := by
    intro l hl
    have h1 := hx l hl; have h2 := hkin l hl
    have := congrFun hxkg l; simp only [Pi.add_apply] at this; linarith
  refine ⟨k, g, hxkg, hkin, hgin, hk, hg, kept_perp_goes N q hq R hcard hk hg, ?_, ?_, ?_⟩
  · -- only one pair
    intro k' g' hx' hk' hg'
    have hdiff : k' - k = g - g' := by
      have : k' + g' = k + g := by rw [← hx', ← hxkg]
      linear_combination this
    have hm1 : k' - k ∈ {v | Kept N q R v} := by
      have := kept_add N q hq R hcard hk' (kept_smul N q hq R hcard (-1) hk)
      simpa [sub_eq_add_neg] using this
    have hm2 : WithLp.toLp 2 (g - g') ∈ (stayPart T hT)ᗮ := by
      have h1 := (goes_iff_mem N q hq R hcard g).1 hg
      have h2 := (goes_iff_mem N q hq R hcard g').1 hg'
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    rw [← hdiff] at hm2
    have hm1' := (kept_iff_mem N q hq R hcard _).1 hm1
    have h0 : WithLp.toLp 2 (k' - k) ∈ stayPart T hT ⊓ (stayPart T hT)ᗮ := ⟨hm1', hm2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h0
    have h0' : k' - k = 0 := by
      have := congrArg WithLp.ofLp h0; simpa using this
    have hkk : k' = k := sub_eq_zero.1 h0'
    refine ⟨hkk, ?_⟩
    rw [hkk] at hx'
    have := hxkg.symm.trans hx'
    exact (add_left_cancel this).symm
  · -- the total that leaves over the edge
    have hloss := total_loss T hT hkv hgv hsplit
    have hg2 : ‖gv‖ ^ 2 = squares g := by rw [squares_eq_norm]
    rw [hg2] at hloss
    convert hloss using 1
    funext t
    have hT1 : (T ^ t) (WithLp.toLp 2 x) = WithLp.toLp 2 ((echo N q R ^ t) x) := echoE_pow N q R t x
    have hT2 : (T ^ (t + 1)) (WithLp.toLp 2 x) = WithLp.toLp 2 ((echo N q R ^ (t + 1)) x) :=
      echoE_pow N q R (t + 1) x
    rw [hT1, hT2, ← squares_eq_norm, ← squares_eq_norm]
    have hb := echo_balance N q hq R hcard ((echo N q R ^ t) x)
    have hi := inside_of_inner (pow_inner N q R x hx t)
    rw [hi, ← pow_succ_apply] at hb
    unfold out; rw [hi]; linarith
  · -- link by link
    intro t m hs hd
    rw [hxkg, map_add, inside_add, tick_add, Pi.add_apply,
      kept_sends_nothing N q hq R hcard hk t m hs hd, zero_add]

end Region

end TopDown.Region.RegionSplit
