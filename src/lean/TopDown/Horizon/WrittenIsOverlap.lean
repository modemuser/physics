import TopDown.Dynamics.Coupling.WalkMomentum
import TopDown.Horizon.WrittenOnWires

/-!
# What keeping momentum makes a body write is the time wire's square less the space wires' (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** WAL-138
**Shows:**
- Formalises top-down statements including κ_mul_self, mixv_add, moveFun_add, dot_mix, dot_P, I_dot_hop.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Horizon.WrittenIsOverlap

open TopDown.Dynamics.Coupling.WalkMomentum TopDown.Rule.FourLinks Finset Matrix

/-- The base: fields `A` over all places, the sum over space, a derivative along one direction
with the product rule, the mean over neighbours, and the hop of each of the `q` links. -/
structure Net (A : Type*) [CommRing A] [Algebra ℝ A] (q : ℕ) where
  I : A →ₗ[ℝ] ℝ
  dA : A →ₗ[ℝ] A
  dA_mul : ∀ a b, dA (a * b) = dA a * b + a * dA b
  I_dA : ∀ a, I (dA a) = 0
  avg : A →+ A
  avg_symm : ∀ a b, I (avg a * b) = I (a * avg b)
  avg_dA : ∀ a, dA (avg a) = avg (dA a)
  hop : Fin q → (A →ₐ[ℝ] A)
  I_hop : ∀ w a, I (hop w a) = I a
  dA_hop : ∀ w a, dA (hop w a) = hop w (dA a)

variable {A : Type*} [CommRing A] [Algebra ℝ A] {q : ℕ} [NeZero q]

/-- Amplitudes on `q` wires: the plain part and the turned part. -/
abbrev Amp (A : Type*) (q : ℕ) := (Fin q → A) × (Fin q → A)

/-- `−1` on the time wire, `+1` on each space wire: `K = κ·i`. -/
def κ (w : Fin q) : ℝ := if w = 0 then -1 else 1

lemma κ_mul_self (w : Fin q) : κ w * κ w = 1 := by
  unfold κ; split_ifs <;> norm_num

/-- The sum over wires. -/
def dot (r s : Fin q → A) : A := ∑ w, r w * s w

/-- The pairing at each place. -/
def Bw (ψ φ : Amp A q) : A := dot ψ.1 φ.1 + dot ψ.2 φ.2

/-- The imaginary unit. -/
def Jl : Amp A q →ₗ[A] Amp A q where
  toFun ψ := (-ψ.2, ψ.1)
  map_add' ψ φ := by ext w <;> simp [add_comm]
  map_smul' a ψ := by ext w <;> simp

/-- The generator of the turn: `−i` on the time wire, `+i` on the space wires. -/
def Kl : Amp A q →ₗ[A] Amp A q where
  toFun ψ := (fun w => -(κ w • ψ.2 w), fun w => κ w • ψ.1 w)
  map_add' ψ φ := by ext w <;> simp [smul_add, add_comm]
  map_smul' a ψ := by ext w <;> simp

/-- The derivative on each wire. -/
def dVl (N : Net A q) : Amp A q →+ Amp A q where
  toFun ψ := (fun w => N.dA (ψ.1 w), fun w => N.dA (ψ.2 w))
  map_zero' := by ext w <;> simp
  map_add' ψ φ := by ext w <;> simp

/-- Mixing the wires by a real matrix. -/
def mixv (M : Matrix (Fin q) (Fin q) ℝ) (r : Fin q → A) : Fin q → A := fun i => ∑ j, M i j • r j

/-- The sign flip of the space wires. -/
def Pm (ψ : Amp A q) : Amp A q := (fun w => (-κ w) • ψ.1 w, fun w => (-κ w) • ψ.2 w)

/-- The mixing on both parts. -/
def mixm (M : Matrix (Fin q) (Fin q) ℝ) (ψ : Amp A q) : Amp A q := (mixv M ψ.1, mixv M ψ.2)

/-- Each link hops. -/
def hopm (N : Net A q) (ψ : Amp A q) : Amp A q :=
  (fun w => N.hop w (ψ.1 w), fun w => N.hop w (ψ.2 w))

/-- The move: wires to links, hop, links to wires, sign flip of the space wires. -/
def moveFun (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) (ψ : Amp A q) : Amp A q :=
  Pm (mixm M (hopm N (mixm Mᵀ ψ)))

omit [NeZero q] in
lemma mixv_add (M : Matrix (Fin q) (Fin q) ℝ) (r s : Fin q → A) :
    mixv M (r + s) = mixv M r + mixv M s := by
  funext i; simp [mixv, smul_add, sum_add_distrib]

lemma moveFun_add (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) (ψ φ : Amp A q) :
    moveFun N M (ψ + φ) = moveFun N M ψ + moveFun N M φ := by
  unfold moveFun Pm mixm hopm
  ext w
  · simp only [Prod.fst_add, mixv_add, Pi.add_apply, map_add]
    simp [mixv, smul_add, sum_add_distrib]
  · simp only [Prod.snd_add, mixv_add, Pi.add_apply, map_add]
    simp [mixv, smul_add, sum_add_distrib]

def move (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) : Amp A q →+ Amp A q where
  toFun := moveFun N M
  map_zero' := by
    ext w <;> simp [moveFun, Pm, mixm, hopm, mixv]
  map_add' := moveFun_add N M

omit [NeZero q] in
/-- **An orthogonal mixing keeps the sum over wires.** -/
lemma dot_mix (M : Matrix (Fin q) (Fin q) ℝ) (hM : Mᵀ * M = 1) (r s : Fin q → A) :
    dot (mixv M r) (mixv M s) = dot r s := by
  have h : ∀ j k, ∑ i, M i j * M i k = if j = k then 1 else 0 := by
    intro j k
    have := congrFun (congrFun hM j) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  unfold dot mixv
  simp_rw [Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h]
  simp

lemma dot_P (r s : Fin q → A) :
    dot (fun w => (-κ w) • r w) (fun w => (-κ w) • s w) = dot r s := by
  unfold dot
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_mul_smul_comm, neg_mul_neg, κ_mul_self, one_smul]

omit [NeZero q] in
lemma I_dot_hop (N : Net A q) (r s : Fin q → A) :
    N.I (dot (fun w => N.hop w (r w)) (fun w => N.hop w (s w))) = N.I (dot r s) := by
  unfold dot
  simp only [← map_mul, map_sum, N.I_hop]

omit [NeZero q] in
lemma mixv_dA (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) (r : Fin q → A) :
    (fun w => N.dA (mixv M r w)) = mixv M (fun w => N.dA (r w)) := by
  funext i; simp [mixv, map_sum, map_smul]

omit [NeZero q] in
lemma mixv_neg (M : Matrix (Fin q) (Fin q) ℝ) (r : Fin q → A) :
    mixv M (-r) = -mixv M r := by
  funext i; simp [mixv, smul_neg, sum_neg_distrib]

/-- **The Setting of `WalkMomentum` on the wires of a place.** -/
def wireSetting (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : Mᵀ * M = 1) :
    Setting A (Amp A q) where
  I := N.I
  dA := N.dA.toAddMonoidHom
  dA_mul := N.dA_mul
  I_dA := N.I_dA
  avg := N.avg
  avg_symm := N.avg_symm
  avg_dA := N.avg_dA
  B := Bw
  B_add ψ φ χ := by
    simp only [Bw, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
  B_smul a ψ φ := by
    simp only [Bw, dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
      mul_sum]
    congr 1 <;> refine sum_congr rfl fun w _ => by ring
  B_symm ψ φ := by
    simp only [Bw, dot]; congr 1 <;> refine sum_congr rfl fun w _ => by ring
  J := Jl
  K := Kl
  J_anti ψ φ := by
    simp only [Bw, dot, Jl, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
    simp only [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => by ring
  K_anti ψ φ := by
    simp only [Bw, dot, Kl, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def]
    simp only [← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => by ring
  K_K ψ := by
    ext w <;> simp [Kl, smul_smul, κ_mul_self]
  J_K ψ := by
    ext w <;> simp [Kl, Jl]
  dV := dVl N
  dV_smul a ψ := by
    ext w <;> simp [dVl, N.dA_mul]
  dV_J ψ := by
    ext w <;> simp [dVl, Jl]
  dV_K ψ := by
    ext w <;> simp [dVl, Kl, map_smul]
  move := move N M
  move_dV ψ := by
    show dVl N (moveFun N M ψ) = moveFun N M (dVl N ψ)
    ext w <;> simp [dVl, moveFun, Pm, mixm, hopm, mixv, map_sum, map_smul, N.dA_hop]
  move_J ψ := by
    show Jl (moveFun N M ψ) = moveFun N M (Jl ψ)
    simp only [Jl, moveFun, Pm, mixm, hopm, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (fun w => N.hop w ((mixv Mᵀ (-ψ.2)) w)) = -(fun w => N.hop w (mixv Mᵀ ψ.2 w)) := by
      funext w; rw [mixv_neg]; simp
    rw [h1, mixv_neg]
    ext w <;> simp [smul_neg]
  move_B ψ φ := by
    show N.I (Bw (moveFun N M ψ) (moveFun N M φ)) = N.I (Bw ψ φ)
    have hM' : Mᵀᵀ * Mᵀ = 1 := by
      rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hM
    simp only [Bw, moveFun, Pm, mixm, hopm, dot_P, dot_mix M hM, map_add, I_dot_hop,
      dot_mix _ hM']

/-- The squared size of a wire. -/
def sq (ψ : Amp A q) (w : Fin q) : A := ψ.1 w ^ 2 + ψ.2 w ^ 2

/-- **The flip overlap on the wires is the time wire's square less the space wires' squares**,
with the sign plus, for any number `q` of wires. -/
theorem ov_is_time_less_space (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : Mᵀ * M = 1)
    (ψ : Amp A q) :
    ov (wireSetting N M hM) ψ = sq ψ 0 - ∑ w ∈ univ.erase 0, sq ψ w := by
  have h1 : ov (wireSetting N M hM) ψ = ∑ w, (-κ w) • sq ψ w := by
    show Bw ψ (Jl (Kl ψ)) = _
    simp only [Bw, dot, Jl, Kl, sq, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply,
      Algebra.smul_def, map_neg, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => by ring
  rw [h1, ← Finset.add_sum_erase _ _ (mem_univ (0 : Fin q))]
  have h0 : (-κ (0 : Fin q)) • sq ψ 0 = sq ψ 0 := by simp [κ]
  have hw : ∑ w ∈ univ.erase (0 : Fin q), (-κ w) • sq ψ w = -∑ w ∈ univ.erase 0, sq ψ w := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun w hw => ?_
    have : w ≠ 0 := ne_of_mem_erase hw
    simp [κ, this]
  rw [h0, hw, sub_eq_add_neg]

/-- **`K` is the generator of the turn**: two flips are the flip by the sum of the angles. -/
theorem flip_flip (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : Mᵀ * M = 1)
    (c s c' s' : A) (ψ : Amp A q) :
    flip (wireSetting N M hM) c s (flip (wireSetting N M hM) c' s' ψ) =
      flip (wireSetting N M hM) (c * c' - s * s') (c * s' + s * c') ψ := by
  have hKK := (wireSetting N M hM).K_K ψ
  simp only [TopDown.Dynamics.Coupling.WalkMomentum.flip, map_add, map_smul, hKK, smul_add, smul_smul, smul_neg]
  simp only [sub_smul, add_smul]
  abel

/-! ## Four wires: the rounds of `FourLinks` -/

/-- The four entries of a place as a function on the wires. -/
def toFin (x : Four A) : Fin 4 → A := ![x.1, x.2.1, x.2.2.1, x.2.2.2]

/-- The amplitudes on the wires after the two rounds, from the arrivals' plain and turned parts. -/
def rounds (x y : Four A) : Amp A 4 := (toFin (round2 (round1 x)), toFin (round2 (round1 y)))

/-- **On four wires after the two rounds**: `ov = 2·(sum)² − 4·(sum of squares)` of the
arrivals, for the plain part and the turned part alike. -/
theorem ov_of_rounds (N : Net A 4) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1)
    (x y : Four A) :
    ov (wireSetting N M hM) (rounds x y) =
      (2 * total x ^ 2 - 4 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2)) +
        (2 * total y ^ 2 - 4 * (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2.1 ^ 2 + y.2.2.2 ^ 2)) := by
  rw [ov_is_time_less_space]
  have e : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  rw [e]
  simp [sq, rounds, toFin, round1, round2, meet, total]
  ring

/-- The same for plain arrivals at one place, through `WrittenOnWires.written_in_the_amounts`. -/
theorem ov_of_rounds_real (N : Net ℝ 4) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1)
    (x : Four ℝ) :
    ov (wireSetting N M hM) (rounds x 0) =
      2 * total x ^ 2 - 4 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2) := by
  rw [← WrittenOnWires.written_in_the_amounts, ov_is_time_less_space]
  have e : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  rw [e]
  simp [sq, rounds, toFin, round1, round2, meet]
  ring

/-- The normalized events: one half the two rounds, an orthogonal mixing. -/
noncomputable def M4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 1/2, 1/2; 1/2, -1/2, 1/2, -1/2; 1/2, 1/2, -1/2, -1/2; 1/2, -1/2, -1/2, 1/2]

theorem M4_orth : M4ᵀ * M4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- The normalized mixing is one half the two rounds. -/
theorem mix_M4_is_half_rounds (r : Fin 4 → A) :
    mixv M4 r = (1 / 2 : ℝ) • toFin (round2 (round1 (r 0, r 1, r 2, r 3))) := by
  funext i
  fin_cases i <;> simp [mixv, M4, Fin.sum_univ_four, toFin, round1, round2, meet] <;> module

lemma ov_smul (N : Net A q) (M : Matrix (Fin q) (Fin q) ℝ) (hM : Mᵀ * M = 1) (c : A)
    (ψ : Amp A q) : ov (wireSetting N M hM) (c • ψ) = c * c * ov (wireSetting N M hM) ψ := by
  unfold ov
  rw [map_smul, map_smul, (wireSetting N M hM).B_smul, B_smul_left]
  ring

/-- **With normalized events**: four times the overlap of the mixed arrivals is
`2·(sum)² − 4·(sum of squares)`, plain and turned parts alike. -/
theorem ov_of_mix (N : Net A 4) (ψ : Amp A 4) :
    4 * ov (wireSetting N M4 M4_orth) (mixm M4 ψ) =
      (2 * total (ψ.1 0, ψ.1 1, ψ.1 2, ψ.1 3) ^ 2 -
          4 * (ψ.1 0 ^ 2 + ψ.1 1 ^ 2 + ψ.1 2 ^ 2 + ψ.1 3 ^ 2)) +
        (2 * total (ψ.2 0, ψ.2 1, ψ.2 2, ψ.2 3) ^ 2 -
          4 * (ψ.2 0 ^ 2 + ψ.2 1 ^ 2 + ψ.2 2 ^ 2 + ψ.2 3 ^ 2)) := by
  have hm : mixm M4 ψ = algebraMap ℝ A (1 / 2) •
      rounds (ψ.1 0, ψ.1 1, ψ.1 2, ψ.1 3) (ψ.2 0, ψ.2 1, ψ.2 2, ψ.2 3) := by
    simp only [mixm, rounds, mix_M4_is_half_rounds, algebraMap_smul]
    rfl
  rw [hm, ov_smul, ov_of_rounds]
  have h4 : (4 : A) * (algebraMap ℝ A (1 / 2) * algebraMap ℝ A (1 / 2)) = 1 := by
    rw [← map_mul, (map_ofNat (algebraMap ℝ A) 4).symm, ← map_mul]; norm_num
  simp only [total]
  linear_combination
    ((2 * (ψ.1 0 + ψ.1 1 + ψ.1 2 + ψ.1 3) ^ 2 - 4 * (ψ.1 0 ^ 2 + ψ.1 1 ^ 2 + ψ.1 2 ^ 2 + ψ.1 3 ^ 2)) +
      (2 * (ψ.2 0 + ψ.2 1 + ψ.2 2 + ψ.2 3) ^ 2 -
        4 * (ψ.2 0 ^ 2 + ψ.2 1 ^ 2 + ψ.2 2 ^ 2 + ψ.2 3 ^ 2))) * h4

/-- **At rest**: four equal arrivals give `16·x²`. -/
theorem ov_at_rest (N : Net ℝ 4) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1) (x : ℝ) :
    ov (wireSetting N M hM) (rounds (x, x, x, x) 0) = 16 * x ^ 2 := by
  rw [ov_of_rounds_real]; simp only [total]; ring

/-- **Below nothing**: arrivals `1, −1, 0, 0` give `−8`. So `ov` has no fixed sign. -/
theorem ov_below_nothing (N : Net ℝ 4) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1) :
    ov (wireSetting N M hM) (rounds (1, -1, 0, 0) 0) = -8 ∧
      ov (wireSetting N M hM) (rounds (1, -1, 0, 0) 0) < 0 := by
  rw [ov_of_rounds_real]; simp only [total]; norm_num

/-! ## The body's turn of `FourLinks` is the flip of `WalkMomentum` -/

/-- Plain and turned parts of four complex amounts, on the wires. -/
def enc (z : Four ℂ) : Amp ℝ 4 :=
  (toFin (z.1.re, z.2.1.re, z.2.2.1.re, z.2.2.2.re), toFin (z.1.im, z.2.1.im, z.2.2.1.im, z.2.2.2.im))

/-- **At a place the body's turn is the flip after the sign flip of the space wires.**
`FourLinks.turn (e^{−iθ}) (−e^{iθ})` on the wires is `flip (cos θ) (sin θ) ∘ Pm`. -/
theorem flip_is_turn_with_signs (N : Net ℝ 4) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1)
    (θ : ℝ) (z : Four ℂ) :
    enc (turn (Complex.exp (-(θ : ℂ) * Complex.I)) (-Complex.exp ((θ : ℂ) * Complex.I)) z) =
      flip (wireSetting N M hM) (Real.cos θ) (Real.sin θ) (Pm (enc z)) := by
  have e1 : Complex.exp (-(θ : ℂ) * Complex.I) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have e2 : Complex.exp ((θ : ℂ) * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [e1, e2]
  show _ = Real.cos θ • Pm (enc z) + Real.sin θ • Kl (Pm (enc z))
  ext w <;> fin_cases w <;>
    simp [enc, toFin, turn, Pm, Kl, κ, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Plain parts of four complex amounts. -/
def reF (z : Four ℂ) : Four ℝ := (z.1.re, z.2.1.re, z.2.2.1.re, z.2.2.2.re)
/-- Turned parts of four complex amounts. -/
def imF (z : Four ℂ) : Four ℝ := (z.1.im, z.2.1.im, z.2.2.1.im, z.2.2.2.im)

/-- From the wires back to four amounts. -/
def ofFin (r : Fin 4 → ℝ) : Four ℝ := (r 0, r 1, r 2, r 3)

/-- The rounds back, on both parts. -/
def roundsBack (ψ : Amp ℝ 4) : Amp ℝ 4 :=
  (toFin (round1 (round2 (ofFin ψ.1))), toFin (round1 (round2 (ofFin ψ.2))))

/-- **The tick at a place**: the body's tick of `FourLinks` is the two rounds, the sign flip of
the space wires, the flip of `WalkMomentum` by `θ`, and the rounds back. -/
theorem body_tick_is_flip (N : Net ℝ 4) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ * M = 1)
    (θ : ℝ) (z : Four ℂ) :
    enc (tick (Complex.exp (-(θ : ℂ) * Complex.I)) (-Complex.exp ((θ : ℂ) * Complex.I)) z) =
      roundsBack (flip (wireSetting N M hM) (Real.cos θ) (Real.sin θ)
        (Pm (rounds (reF z) (imF z)))) := by
  have hr : rounds (reF z) (imF z) = enc (round2 (round1 z)) := by
    simp [rounds, enc, reF, imF, round1, round2, meet]
  rw [hr, ← flip_is_turn_with_signs N M hM θ]
  unfold tick
  generalize turn (Complex.exp (-(θ : ℂ) * Complex.I)) (-Complex.exp ((θ : ℂ) * Complex.I))
    (round2 (round1 z)) = u
  simp [roundsBack, enc, toFin, ofFin, round1, round2, meet]

end TopDown.Horizon.WrittenIsOverlap
