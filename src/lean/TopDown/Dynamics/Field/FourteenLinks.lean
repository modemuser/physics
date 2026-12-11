import TopDown.Dynamics.Field.LinkWeightsStress

/-!
# The field on fourteen links: a proper mean that reads six fields and writes squares of differences (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-040
**Shows:**
- Formalises top-down statements including sh_opp', d_one, d_const, sh_const, fullW_sum, fullW_same.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Dynamics.Field.FourteenLinks

open Finset TopDown.Dynamics.Field.LinkWeightsStress

variable {A : Type*} [CommRing A] [Algebra ℝ A] {ι : Type*}

/-- The derivative and the shifts respect multiples by real numbers. -/
structure Linear (S : LinkSetting A ι) : Prop where
  d_smul : ∀ (r : ℝ) (a : A), S.d (r • a) = r • S.d a
  sh_smul : ∀ (e : ι) (r : ℝ) (a : A), S.sh e (r • a) = r • S.sh e a

/-- A shift along a link and then back along it is no shift. -/
lemma sh_opp' (S : LinkSetting A ι) (e : ι) (a : A) : S.sh (S.opp e) (S.sh e a) = a := by
  have h := S.sh_opp (S.opp e) a
  rwa [S.opp_opp] at h

/-- The derivative of one is zero. -/
lemma d_one (S : LinkSetting A ι) : S.d 1 = 0 := by
  have h := S.d_mul 1 1
  simpa using h

/-- The derivative of a number is zero. -/
lemma d_const (S : LinkSetting A ι) (L : Linear S) (r : ℝ) : S.d (algebraMap ℝ A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, L.d_smul, d_one, smul_zero]

/-- A shift keeps a number. -/
lemma sh_const (S : LinkSetting A ι) (L : Linear S) (e : ι) (r : ℝ) :
    S.sh e (algebraMap ℝ A r) = algebraMap ℝ A r := by
  rw [Algebra.algebraMap_eq_smul_one, L.sh_smul, map_one]

/-! ## The zero link -/

/-- The same setting with one more link: the zero link, whose shift is no shift. -/
def withZero (S : LinkSetting A ι) : LinkSetting A (Option ι) where
  I := S.I
  d := S.d
  d_mul := S.d_mul
  I_d := S.I_d
  sh := fun o => o.elim (RingHom.id A) S.sh
  I_sh := by
    rintro (_ | e) a
    · rfl
    · exact S.I_sh e a
  sh_d := by
    rintro (_ | e) a
    · rfl
    · exact S.sh_d e a
  opp := Option.map S.opp
  opp_opp := by
    rintro (_ | e)
    · rfl
    · simp [S.opp_opp]
  sh_opp := by
    rintro (_ | e) a
    · rfl
    · exact S.sh_opp e a

variable [Fintype ι]

/-- The weights with the zero link's weight added: one less the sum of the others. -/
def fullW (w : ι → A) : Option ι → A := fun o => o.elim (1 - ∑ e, w e) w

omit [Algebra ℝ A] in
/-- **The weights add to one at every cell.** -/
theorem fullW_sum (w : ι → A) : ∑ o, fullW w o = 1 := by
  rw [Fintype.sum_option]
  simp [fullW]

/-- **With the zero link the weights are still the same seen from either end.** The zero link needs nothing:
its two ends are one cell. -/
theorem fullW_same (S : LinkSetting A ι) (w : ι → A) (hw : ∀ e, w (S.opp e) = S.sh (S.opp e) (w e))
    (o : Option ι) :
    fullW w ((withZero S).opp o) = (withZero S).sh ((withZero S).opp o) (fullW w o) := by
  rcases o with _ | e
  · rfl
  · exact hw e

/-- **The proper mean is the weighted mean of `LinkWeightsStress.lean` over the links and the zero link.** -/
theorem M_fullW (S : LinkSetting A ι) (w : ι → A) (U : A) :
    M (withZero S) (fullW w) U = U + ∑ e, w e * (S.sh e U - U) := by
  unfold M
  rw [Fintype.sum_option]
  show (1 - ∑ e, w e) * U + ∑ e, w e * S.sh e U = _
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

/-! ## Weights that are means over the two ends of a link -/

variable {κ : Type*} [Fintype κ]

/-- The weight of link `e`: a number `a e` plus, for every count `k`, the number `c e k` times the mean of
the count at the two ends of the link. -/
noncomputable def meanW (S : LinkSetting A ι) (a : ι → ℝ) (c : ι → κ → ℝ) (h : κ → A) (e : ι) : A :=
  algebraMap ℝ A (a e) + ∑ k, c e k • ((1 / 2 : ℝ) • (h k + S.sh e (h k)))

omit [Fintype ι] in
/-- **A weight that is a mean over the two ends is the same seen from either end**, if its numbers are the
same for a link and for the same link from the other end. -/
theorem meanW_same (S : LinkSetting A ι) (L : Linear S) (a : ι → ℝ) (c : ι → κ → ℝ)
    (ha : ∀ e, a (S.opp e) = a e) (hc : ∀ e k, c (S.opp e) k = c e k) (h : κ → A) (e : ι) :
    meanW S a c h (S.opp e) = S.sh (S.opp e) (meanW S a c h e) := by
  unfold meanW
  rw [map_add, map_sum, sh_const S L, ha]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [L.sh_smul, L.sh_smul, map_add, sh_opp', hc, add_comm]

omit [Fintype ι] in
/-- The slope of such a weight: the slopes of the counts at both ends of the link. -/
lemma d_meanW (S : LinkSetting A ι) (L : Linear S) (a : ι → ℝ) (c : ι → κ → ℝ) (h : κ → A) (e : ι) :
    S.d (meanW S a c h e) = ∑ k, c e k • ((1 / 2 : ℝ) • (S.d (h k) + S.sh e (S.d (h k)))) := by
  unfold meanW
  rw [map_add, map_sum, d_const S L, zero_add]
  refine sum_congr rfl fun k _ => ?_
  rw [L.d_smul, L.d_smul, map_add, S.sh_d]

omit [Fintype ι] in
/-- The slope of a weight against anything, count by count. -/
lemma I_d_meanW (S : LinkSetting A ι) (L : Linear S) (a : ι → ℝ) (c : ι → κ → ℝ) (h : κ → A) (e : ι)
    (X : A) :
    S.I (S.d (meanW S a c h e) * X)
      = ∑ k, c e k * ((1 / 2) * (S.I (S.d (h k) * X) + S.I (S.sh e (S.d (h k)) * X))) := by
  rw [d_meanW S L, sum_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_mul, map_add]

/-- The far end of every link moved back to the near end, under the sum over space and over the links. -/
lemma far_end (S : LinkSetting A ι) (c : ι → ℝ) (hc : ∀ e, c (S.opp e) = c e) (D U : A) :
    ∑ e, c e * S.I (S.sh e D * (U * S.sh e U - U * U))
      = ∑ e, c e * S.I (D * (U * S.sh e U - S.sh e U * S.sh e U)) := by
  have hinv : Function.Involutive S.opp := S.opp_opp
  rw [← Equiv.sum_comp (Function.Involutive.toPerm S.opp hinv)
    (fun e => c e * S.I (D * (U * S.sh e U - S.sh e U * S.sh e U)))]
  refine sum_congr rfl fun e _ => ?_
  show _ = c (S.opp e) * S.I (D * (U * S.sh (S.opp e) U - S.sh (S.opp e) U * S.sh (S.opp e) U))
  rw [hc e, ← S.I_sh (S.opp e) (S.sh e D * (U * S.sh e U - U * U))]
  congr 2
  rw [map_mul, map_sub, map_mul, map_mul, sh_opp', sh_opp']
  ring

/-- The term of `link_field_mom` with the zero link taken out: every link carries `U(x)·U(x+e) − U(x)²`. -/
lemma zero_link_out (S : LinkSetting A ι) (w : ι → A) (U : A) :
    ∑ o, (withZero S).I ((withZero S).d (fullW w o) * (U * (withZero S).sh o U))
      = ∑ e, S.I (S.d (w e) * (U * S.sh e U - U * U)) := by
  rw [Fintype.sum_option]
  show S.I (S.d (1 - ∑ e, w e) * (U * U)) + ∑ e, S.I (S.d (w e) * (U * S.sh e U)) = _
  rw [map_sub, d_one, zero_sub, map_sum, neg_mul, map_neg, sum_mul, map_sum, ← sub_eq_neg_add,
    ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← map_sub, ← mul_sub]

/-- **The stress of a proper mean is a square of differences.** For weights that are means over the two ends
of a link, with the zero link making them add to one, the term of `link_field_mom` is, for every count and
every link, the slope of the count times the square of the field's difference along the link. -/
theorem stress_square (S : LinkSetting A ι) (L : Linear S) (a : ι → ℝ) (c : ι → κ → ℝ)
    (hc : ∀ e k, c (S.opp e) k = c e k) (h : κ → A) (U : A) :
    ∑ o, (withZero S).I
        ((withZero S).d (fullW (meanW S a c h) o) * (U * (withZero S).sh o U))
      = -(1 / 2) * ∑ k, ∑ e, c e k * S.I (S.d (h k) * (S.sh e U - U) ^ 2) := by
  rw [zero_link_out]
  simp only [I_d_meanW S L]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hfar := far_end S (fun e => c e k) (fun e => hc e k) (S.d (h k)) U
  have hsq : ∀ e, S.I (S.d (h k) * (S.sh e U - U) ^ 2)
      = -(S.I (S.d (h k) * (U * S.sh e U - U * U))
          + S.I (S.d (h k) * (U * S.sh e U - S.sh e U * S.sh e U))) := by
    intro e
    rw [← map_add, ← map_neg]
    congr 1
    ring
  have e1 : ∑ e, c e k * ((1 / 2) * (S.I (S.d (h k) * (U * S.sh e U - U * U))
        + S.I (S.sh e (S.d (h k)) * (U * S.sh e U - U * U))))
      = (1 / 2) * (∑ e, c e k * S.I (S.d (h k) * (U * S.sh e U - U * U))
        + ∑ e, c e k * S.I (S.sh e (S.d (h k)) * (U * S.sh e U - U * U))) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    ring
  have e2 : ∑ e, c e k * S.I (S.d (h k) * (S.sh e U - U) ^ 2)
      = -(∑ e, c e k * S.I (S.d (h k) * (U * S.sh e U - U * U))
        + ∑ e, c e k * S.I (S.d (h k) * (U * S.sh e U - S.sh e U * S.sh e U))) := by
    rw [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [hsq e]
    ring
  rw [e1, e2, hfar]
  ring

omit [Fintype ι] in
/-- On one link the product and the square differ by half the difference of `U²` along the link. So the
product form of `field_must_write`, read with the numbers `c e k` as slopes, is not the amount: the two differ
at a cell by `(1/4g) ∑ e, c e k · (U(x+e)² − U(x)²)`. -/
lemma product_vs_square (S : LinkSetting A ι) (e : ι) (U : A) :
    (2 : A) * (U * S.sh e U - U * U) = -(S.sh e U - U) ^ 2 + (S.sh e (U * U) - U * U) := by
  rw [map_mul]
  ring

/-- **One step of the proper mean.** The field's momentum changes by the plain term and, for every count and
every link, the slope of the count times the square of the field's difference along the link. -/
theorem mean_field_mom (S : LinkSetting A ι) (L : Linear S) (g : ℝ) (hg : g ≠ 0) (a : ι → ℝ)
    (c : ι → κ → ℝ) (ha : ∀ e, a (S.opp e) = a e) (hc : ∀ e k, c (S.opp e) k = c e k) (h : κ → A)
    {U₀ U₁ U₂ src : A}
    (hstep : U₂ + U₀ = (2 : ℝ) • (U₁ + ∑ e, meanW S a c h e * (S.sh e U₁ - U₁)) + (2 * g) • src) :
    Pf S g U₁ U₂ - Pf S g U₀ U₁
      = -S.I (src * S.d U₁)
        - (1 / (4 * g)) * ∑ k, ∑ e, c e k * S.I (S.d (h k) * (S.sh e U₁ - U₁) ^ 2) := by
  have hstep' : U₂ + U₀ = M (withZero S) (fullW (meanW S a c h)) U₁
      + M (withZero S) (fullW (meanW S a c h)) U₁ + (2 * g) • src := by
    rw [hstep, M_fullW, two_smul]
  have hmain := link_field_mom (withZero S) g hg (fullW (meanW S a c h))
    (fullW_same S _ (meanW_same S L a c ha hc h)) hstep'
  rw [stress_square S L a c hc h U₁] at hmain
  have e : Pf S g U₁ U₂ - Pf S g U₀ U₁
      = Pf (withZero S) g U₁ U₂ - Pf (withZero S) g U₀ U₁ := rfl
  rw [e, hmain]
  show -S.I (src * S.d U₁) + _ = _
  field_simp
  ring

/-- What the field writes into count `k`: minus `1/4g` times the squares of its differences along the links,
each with the number of that link for that count. -/
noncomputable def wr (S : LinkSetting A ι) (g : ℝ) (c : ι → κ → ℝ) (U : A) (k : κ) : A :=
  (-(1 / (4 * g))) • ∑ e, c e k • (S.sh e U - U) ^ 2

/-- **The proper mean keeps momentum with its counts if it writes squares of differences.** If the momentum
of count `k` changes by `−I(wr k · d(h k))`, the field and the counts together change by the plain term
only. -/
theorem mean_field_kept (S : LinkSetting A ι) (L : Linear S) (g : ℝ) (hg : g ≠ 0) (a : ι → ℝ)
    (c : ι → κ → ℝ) (ha : ∀ e, a (S.opp e) = a e) (hc : ∀ e k, c (S.opp e) k = c e k) (h : κ → A)
    {U₀ U₁ U₂ src : A}
    (hstep : U₂ + U₀ = (2 : ℝ) • (U₁ + ∑ e, meanW S a c h e * (S.sh e U₁ - U₁)) + (2 * g) • src)
    (ΔP : κ → ℝ) (hcount : ∀ k, ΔP k = -S.I (wr S g c U₁ k * S.d (h k))) :
    (Pf S g U₁ U₂ - Pf S g U₀ U₁) + ∑ k, ΔP k = -S.I (src * S.d U₁) := by
  rw [mean_field_mom S L g hg a c ha hc h hstep]
  have hB : ∑ k, ΔP k
      = (1 / (4 * g)) * ∑ k, ∑ e, c e k * S.I (S.d (h k) * (S.sh e U₁ - U₁) ^ 2) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hcount k, wr, smul_mul_assoc, map_smul, smul_eq_mul, sum_mul, map_sum, neg_mul, neg_neg]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (S.d (h k))]
  rw [hB]
  ring

/-! ## The fourteen links and the six fields -/

/-- A corner link `(±1,±1,±1)`: `true` is `+1`. -/
abbrev Corner := Fin 3 → Bool

/-- The fourteen links: eight corners, and two cells along axis `a` forwards (`true`) or backwards. -/
abbrev Link := Corner ⊕ (Fin 3 × Bool)

/-- The six fields: three tilts and three lengths. -/
abbrev Six := Fin 3 ⊕ Fin 3

/-- The sign `±1`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

/-- The first axis of tilt `k`: the pairs are `(0,1)`, `(0,2)`, `(1,2)`. -/
def pa : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The second axis of tilt `k`. -/
def pb : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The same link from its other end: every sign turned. -/
def flip : Link → Link
  | Sum.inl s => Sum.inl fun i => !s i
  | Sum.inr (a, s) => Sum.inr (a, !s)

/-- The number part of a weight: `1/8` on a corner, nothing on an axis link. -/
noncomputable def a14 : Link → ℝ
  | Sum.inl _ => 1 / 8
  | Sum.inr _ => 0

/-- How a weight reads a field: a corner reads tilt `(a,b)` with `e_a·e_b/8`; an axis link along `a` reads
length `a` with `1/8`. -/
noncomputable def c14 : Link → Six → ℝ
  | Sum.inl s, Sum.inl k => 1 / 8 * (sg (s (pa k)) * sg (s (pb k)))
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr (a, _), Sum.inr a' => if a = a' then 1 / 8 else 0

lemma a14_flip (e : Link) : a14 (flip e) = a14 e := by
  rcases e with s | ⟨a, s⟩ <;> rfl

lemma c14_flip (e : Link) (k : Six) : c14 (flip e) k = c14 e k := by
  rcases e with s | ⟨a, s⟩ <;> rcases k with k | k
  · simp only [flip, c14, sg_not]
    ring
  · rfl
  · rfl
  · rfl

/-- The six fields as one family: tilts `φ`, lengths `l`. -/
def six (φ l : Fin 3 → A) : Six → A := Sum.elim φ l

/-- **The weight of a corner link**: `1/8·(1 + ∑ over the three tilts of e_a·e_b·(mean of the tilt))`. -/
theorem meanW_corner (S : LinkSetting A Link) (φ l : Fin 3 → A) (s : Corner) :
    meanW S a14 c14 (six φ l) (Sum.inl s)
      = (1 / 8 : ℝ) • (1 + ∑ k, (sg (s (pa k)) * sg (s (pb k))) •
          ((1 / 2 : ℝ) • (φ k + S.sh (Sum.inl s) (φ k)))) := by
  unfold meanW
  rw [Fintype.sum_sum_type]
  simp only [c14, a14, six, Sum.elim_inl, Sum.elim_inr, zero_smul, sum_const_zero, add_zero]
  rw [smul_add, smul_sum, Algebra.algebraMap_eq_smul_one]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul]

/-- **The weight of an axis link**: `1/8` of the mean of the length of its axis. -/
theorem meanW_axis (S : LinkSetting A Link) (φ l : Fin 3 → A) (a : Fin 3) (s : Bool) :
    meanW S a14 c14 (six φ l) (Sum.inr (a, s))
      = (1 / 8 : ℝ) • ((1 / 2 : ℝ) • (l a + S.sh (Sum.inr (a, s)) (l a))) := by
  unfold meanW
  rw [Fintype.sum_sum_type]
  simp only [c14, a14, six, Sum.elim_inl, Sum.elim_inr, zero_smul, sum_const_zero, zero_add, map_zero,
    ite_smul]
  rw [Fintype.sum_eq_single a (fun a' ha' => by simp [Ne.symm ha'])]
  simp

/-- **What is written into tilt `(a,b)`**: `−1/(32g)` times the sum over the corner links of
`e_a·e_b·(U(x+e) − U(x))²`. This is the amount in the run's code. -/
theorem wr_tilt (S : LinkSetting A Link) (g : ℝ) (U : A) (k : Fin 3) :
    wr S g c14 U (Sum.inl k)
      = (-(1 / (32 * g))) • ∑ s : Corner,
          (sg (s (pa k)) * sg (s (pb k))) • (S.sh (Sum.inl s) U - U) ^ 2 := by
  unfold wr
  rw [Fintype.sum_sum_type]
  simp only [c14, zero_smul, sum_const_zero, add_zero]
  simp only [mul_smul]
  rw [← smul_sum, smul_smul]
  congr 1
  ring

/-- **What is written into length `a`**: `−1/(32g)` times the squares of the field's differences along the
two axis links. This is the amount in the run's code. -/
theorem wr_length (S : LinkSetting A Link) (g : ℝ) (U : A) (a : Fin 3) :
    wr S g c14 U (Sum.inr a)
      = (-(1 / (32 * g))) • ((S.sh (Sum.inr (a, true)) U - U) ^ 2
          + (S.sh (Sum.inr (a, false)) U - U) ^ 2) := by
  unfold wr
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [c14, zero_smul, sum_const_zero, zero_add, ite_smul, Fintype.sum_bool]
  rw [Fintype.sum_eq_single a (fun a' ha' => by simp [ha'])]
  simp only [ite_true]
  rw [← smul_add, smul_smul]
  congr 1
  ring

/-- **The field on fourteen links keeps momentum with its six fields.** The field steps by the proper mean
over the fourteen links. If the momentum of each tilt and each length changes by `−I(amount · slope)` with
the amounts of the run's code, the momentum of the field and the six fields together changes by the plain
term only. -/
theorem fourteen_kept (S : LinkSetting A Link) (L : Linear S) (hopp : ∀ e, S.opp e = flip e) (g : ℝ)
    (hg : g ≠ 0) (φ l : Fin 3 → A) {U₀ U₁ U₂ src : A}
    (hstep : U₂ + U₀
      = (2 : ℝ) • (U₁ + ∑ e, meanW S a14 c14 (six φ l) e * (S.sh e U₁ - U₁)) + (2 * g) • src)
    (ΔPφ ΔPl : Fin 3 → ℝ)
    (hφ : ∀ k, ΔPφ k = -S.I (((-(1 / (32 * g))) • ∑ s : Corner,
        (sg (s (pa k)) * sg (s (pb k))) • (S.sh (Sum.inl s) U₁ - U₁) ^ 2) * S.d (φ k)))
    (hl : ∀ a, ΔPl a = -S.I (((-(1 / (32 * g))) • ((S.sh (Sum.inr (a, true)) U₁ - U₁) ^ 2
        + (S.sh (Sum.inr (a, false)) U₁ - U₁) ^ 2)) * S.d (l a))) :
    (Pf S g U₁ U₂ - Pf S g U₀ U₁) + (∑ k, ΔPφ k + ∑ a, ΔPl a) = -S.I (src * S.d U₁) := by
  have ha : ∀ e, a14 (S.opp e) = a14 e := fun e => by rw [hopp, a14_flip]
  have hc : ∀ e k, c14 (S.opp e) k = c14 e k := fun e k => by rw [hopp, c14_flip]
  have key := mean_field_kept S L g hg a14 c14 ha hc (six φ l) hstep (Sum.elim ΔPφ ΔPl) (by
    rintro (k | a)
    · rw [wr_tilt]
      exact hφ k
    · rw [wr_length]
      exact hl a)
  rw [Fintype.sum_sum_type] at key
  exact key

/-- **With no source the momentum of the field plus its six fields does not change.** -/
theorem fourteen_closed (S : LinkSetting A Link) (L : Linear S) (hopp : ∀ e, S.opp e = flip e) (g : ℝ)
    (hg : g ≠ 0) (φ l : Fin 3 → A) {U₀ U₁ U₂ : A}
    (hstep : U₂ + U₀
      = (2 : ℝ) • (U₁ + ∑ e, meanW S a14 c14 (six φ l) e * (S.sh e U₁ - U₁)))
    (ΔPφ ΔPl : Fin 3 → ℝ)
    (hφ : ∀ k, ΔPφ k = -S.I (((-(1 / (32 * g))) • ∑ s : Corner,
        (sg (s (pa k)) * sg (s (pb k))) • (S.sh (Sum.inl s) U₁ - U₁) ^ 2) * S.d (φ k)))
    (hl : ∀ a, ΔPl a = -S.I (((-(1 / (32 * g))) • ((S.sh (Sum.inr (a, true)) U₁ - U₁) ^ 2
        + (S.sh (Sum.inr (a, false)) U₁ - U₁) ^ 2)) * S.d (l a))) :
    (Pf S g U₁ U₂ - Pf S g U₀ U₁) + (∑ k, ΔPφ k + ∑ a, ΔPl a) = 0 := by
  have hstep' : U₂ + U₀
      = (2 : ℝ) • (U₁ + ∑ e, meanW S a14 c14 (six φ l) e * (S.sh e U₁ - U₁)) + (2 * g) • (0 : A) := by
    rw [hstep, smul_zero, add_zero]
  rw [fourteen_kept S L hopp g hg φ l hstep' ΔPφ ΔPl hφ hl, zero_mul, map_zero, neg_zero]

end TopDown.Dynamics.Field.FourteenLinks
