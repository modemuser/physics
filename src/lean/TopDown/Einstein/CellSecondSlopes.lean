import TopDown.Einstein.CellReading

/-!
# The table of second slopes of the cubic cell, exactly (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-028
**Shows:**
- `gap_flat`: at the flat cube every gap is exactly zero.
- `table_eq`: `H d e = -(1/2) · m_d · m_e` exactly, with `m = (1, 1, -1, 1, -1, -1, 1)`, the run's seventh direction (body diagonal against the six). So `H` has rank one.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.CellSecondSlopes

open Real Matrix Filter Topology

/-! ## The net, as the run lists it -/

/-- The six orders of the three directions, in the order `itertools.permutations` gives. -/
def perm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- Corner `i` of solid `p`: from `0`, one step along each of `perm p 0, …, perm p (i-1)`. -/
def corner (p : Fin 6) (i : Fin 4) (q : Fin 3) : ℕ :=
  if ∃ m : Fin 3, m.val < i.val ∧ perm p m = q then 1 else 0

/-- The number of the step `(x, y, z)` among the seven kinds: `4x + 2y + z - 1`. -/
def kind (v : Fin 3 → ℕ) : Fin 7 := ⟨(4 * v 0 + 2 * v 1 + v 2 - 1) % 7, Nat.mod_lt _ (by norm_num)⟩

/-- The step of kind `d` (the run's `TYPES[d]`). -/
def kindVec (d : Fin 7) (q : Fin 3) : ℕ := ((d.val + 1) / 2 ^ (2 - q.val)) % 2

theorem kind_kindVec : ∀ d : Fin 7, kind (kindVec d) = d := by decide +kernel

/-- The kind of the link from corner `i` to corner `j` of solid `p`. -/
def linkKind (p : Fin 6) (i j : Fin 4) : Fin 7 :=
  kind (fun q => corner p (max i j) q - corner p (min i j) q)

/-- The six links `(i, j)` of a solid with the other two corners `(k, l)`, in the run's order. -/
def edge : Fin 6 → Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  ![(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1)]

/-- The kinds of the six squared lengths the run feeds to the angle at link `k` of solid `p`:
`(ij, ik, jk, il, jl, kl)`. Slot `0` is the link itself. -/
def slot (p : Fin 6) (k : Fin 6) : Fin 6 → Fin 7 :=
  ![linkKind p (edge k).1 (edge k).2.1, linkKind p (edge k).1 (edge k).2.2.1,
    linkKind p (edge k).2.1 (edge k).2.2.1, linkKind p (edge k).1 (edge k).2.2.2,
    linkKind p (edge k).2.1 (edge k).2.2.2, linkKind p (edge k).2.2.1 (edge k).2.2.2]

/-! ## The angle and the gaps, as the run computes them -/

/-- The run's cosine of the angle between the two faces at the link `ij` of a solid, from the
squared lengths `(ij, ik, jk, il, jl, kl)`. -/
noncomputable def cos6 (x y z u v w : ℝ) : ℝ :=
  ((y + u - w) / (2 * √y * √u) - (x + y - z) / (2 * √x * √y) * ((x + u - v) / (2 * √x * √u))) /
    √((1 - ((x + y - z) / (2 * √x * √y)) ^ 2) * (1 - ((x + u - v) / (2 * √x * √u)) ^ 2))

noncomputable def cosAt (a : Fin 6 → ℝ) : ℝ := cos6 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)

/-- The angle between the two faces at a link. -/
noncomputable def angle (a : Fin 6 → ℝ) : ℝ := arccos (cosAt a)

/-- The gap of kind `d` when the seven squared lengths are `σ` in every cell. -/
noncomputable def gap (σ : Fin 7 → ℝ) (d : Fin 7) : ℝ :=
  2 * π - ∑ p : Fin 6, ∑ k : Fin 6, if slot p k 0 = d then angle (fun r => σ (slot p k r)) else 0

/-- The run's gradient: `gap_d / (2 l_d)`. -/
noncomputable def slope (σ : Fin 7 → ℝ) (d : Fin 7) : ℝ := gap σ d / (2 * √(σ d))

/-- The flat cube: `σ_d = |d|²`. -/
def sigN : Fin 7 → ℕ := ![1, 1, 2, 1, 2, 2, 3]

theorem sigN_eq : ∀ d : Fin 7, sigN d = ∑ q : Fin 3, kindVec d q ^ 2 := by decide +kernel

noncomputable def sig0 (d : Fin 7) : ℝ := sigN d

/-- The seven squared lengths `σ` moved by `t` along `σ_e`. -/
noncomputable def bump (σ : Fin 7 → ℝ) (e : Fin 7) (t : ℝ) : Fin 7 → ℝ :=
  σ + t • (Pi.single e (1 : ℝ) : Fin 7 → ℝ)

/-- **The table of second slopes**, column `e` the slope along `σ_e`. -/
noncomputable def table (d e : Fin 7) : ℝ :=
  deriv (fun t : ℝ => slope (bump sig0 e t) d) 0

/-- The seventh direction. -/
def mZ : Fin 7 → ℤ := ![1, 1, -1, 1, -1, -1, 1]

/-- A ruler direction, as in the run. -/
def rulerZ (a b : Fin 3) (d : Fin 7) : ℤ :=
  kindVec d a * kindVec d b * (if a = b then 1 else 2)

/-! ## The flat solid -/

/-- The six squared lengths at each link of a flat solid (the same in all six solids). -/
def flatN : Fin 6 → Fin 6 → ℕ := ![![1, 2, 1, 3, 2, 1], ![2, 1, 1, 3, 1, 2], ![3, 1, 2, 2, 1, 1],
  ![1, 1, 2, 2, 1, 3], ![2, 1, 3, 1, 1, 2], ![1, 2, 3, 1, 2, 1]]

theorem flat_slot : ∀ p k r, sigN (slot p k r) = flatN k r := by decide +kernel

/-- Four times the partial slopes of the angle at link `k`, times the link's length. -/
def W : Fin 6 → Fin 6 → ℤ := ![![0, 0, 0, 0, -1, 2], ![2, 0, -4, -2, -2, 4], ![2, 0, -3, -3, 0, 6],
  ![2, 0, -2, -2, 0, 2], ![2, -2, -2, -4, 0, 4], ![0, -1, 0, 0, 0, 2]]

/-- The angles of the flat solid, in twelfths of `π`. -/
def angN : Fin 6 → ℕ := ![3, 6, 4, 6, 6, 3]

theorem angles_sum : ∀ d : Fin 7,
    (∑ p : Fin 6, ∑ k : Fin 6, if slot p k 0 = d then angN k else 0) = 24 := by decide +kernel

theorem table_sum : ∀ d e : Fin 7, (∑ p : Fin 6, ∑ k : Fin 6, if slot p k 0 = d then
    ∑ r : Fin 6, (if slot p k r = e then W k r else 0) else 0) = 4 * (sigN d : ℤ) * mZ d * mZ e := by
  decide +kernel

theorem m_ruler : ∀ a b : Fin 3, ∑ d : Fin 7, mZ d * rulerZ a b d = 0 := by decide +kernel

/-! ## The angle as a quotient of polynomials -/

def Nf (a : Fin 6 → ℝ) : ℝ := 2 * a 0 * (a 1 + a 3 - a 5) - (a 0 + a 1 - a 2) * (a 0 + a 3 - a 4)
def D1 (a : Fin 6 → ℝ) : ℝ := 4 * a 0 * a 1 - (a 0 + a 1 - a 2) ^ 2
def D2 (a : Fin 6 → ℝ) : ℝ := 4 * a 0 * a 3 - (a 0 + a 3 - a 4) ^ 2

theorem cos6_eq (x y z u v w : ℝ) (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (h1 : 0 < 4 * x * y - (x + y - z) ^ 2) (h2 : 0 < 4 * x * u - (x + u - v) ^ 2) :
    cos6 x y z u v w = (2 * x * (y + u - w) - (x + y - z) * (x + u - v)) /
      √((4 * x * y - (x + y - z) ^ 2) * (4 * x * u - (x + u - v) ^ 2)) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ x = a ^ 2 := ⟨√x, sqrt_pos.2 hx, (sq_sqrt hx.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ y = b ^ 2 := ⟨√y, sqrt_pos.2 hy, (sq_sqrt hy.le).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c, 0 < c ∧ u = c ^ 2 := ⟨√u, sqrt_pos.2 hu, (sq_sqrt hu.le).symm⟩
  unfold cos6
  rw [sqrt_sq ha.le, sqrt_sq hb.le, sqrt_sq hc.le]
  set A := (4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - z) ^ 2) * (4 * a ^ 2 * c ^ 2 - (a ^ 2 + c ^ 2 - v) ^ 2)
  have hA : 0 < A := mul_pos h1 h2
  have hB : 0 < 4 * a ^ 2 * b * c := by positivity
  have hin : (1 - ((a ^ 2 + b ^ 2 - z) / (2 * a * b)) ^ 2) * (1 - ((a ^ 2 + c ^ 2 - v) / (2 * a * c)) ^ 2)
      = A / (4 * a ^ 2 * b * c) ^ 2 := by
    simp only [A]; field_simp; ring
  rw [hin, sqrt_div hA.le, sqrt_sq hB.le]
  have hsA : 0 < √A := sqrt_pos.2 hA
  field_simp
  ring

/-! ## The slope of a face angle along a line -/

/-- The line `x + t u` in the six squared lengths. -/
def line (x u : Fin 6 → ℝ) (t : ℝ) : Fin 6 → ℝ := fun i => x i + t * u i

def Nd (x u : Fin 6 → ℝ) : ℝ :=
  2 * u 0 * (x 1 + x 3 - x 5) + 2 * x 0 * (u 1 + u 3 - u 5)
    - ((u 0 + u 1 - u 2) * (x 0 + x 3 - x 4) + (x 0 + x 1 - x 2) * (u 0 + u 3 - u 4))
def D1d (x u : Fin 6 → ℝ) : ℝ :=
  4 * u 0 * x 1 + 4 * x 0 * u 1 - 2 * (x 0 + x 1 - x 2) * (u 0 + u 1 - u 2)
def D2d (x u : Fin 6 → ℝ) : ℝ :=
  4 * u 0 * x 3 + 4 * x 0 * u 3 - 2 * (x 0 + x 3 - x 4) * (u 0 + u 3 - u 4)

theorem hasDerivAt_lin (x u : Fin 6 → ℝ) (i : Fin 6) :
    HasDerivAt (fun t => x i + t * u i) (u i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (x i)

theorem hasDerivAt_Nf (x u : Fin 6 → ℝ) :
    HasDerivAt (fun t => Nf (line x u t)) (Nd x u) 0 := by
  have h := fun i => hasDerivAt_lin x u i
  unfold Nf line
  refine HasDerivAt.congr_deriv ((((h 0).const_mul 2).fun_mul
    (((h 1).fun_add (h 3)).fun_sub (h 5))).fun_sub
    ((((h 0).fun_add (h 1)).fun_sub (h 2)).fun_mul (((h 0).fun_add (h 3)).fun_sub (h 4)))) ?_
  simp only [Nd]; ring

theorem hasDerivAt_D1 (x u : Fin 6 → ℝ) :
    HasDerivAt (fun t => D1 (line x u t)) (D1d x u) 0 := by
  have h := fun i => hasDerivAt_lin x u i
  unfold D1 line
  refine HasDerivAt.congr_deriv ((((h 0).const_mul 4).fun_mul (h 1)).fun_sub
    ((((h 0).fun_add (h 1)).fun_sub (h 2)).fun_pow 2)) ?_
  simp only [D1d]; push_cast; ring

theorem hasDerivAt_D2 (x u : Fin 6 → ℝ) :
    HasDerivAt (fun t => D2 (line x u t)) (D2d x u) 0 := by
  have h := fun i => hasDerivAt_lin x u i
  unfold D2 line
  refine HasDerivAt.congr_deriv ((((h 0).const_mul 4).fun_mul (h 3)).fun_sub
    ((((h 0).fun_add (h 3)).fun_sub (h 4)).fun_pow 2)) ?_
  simp only [D2d]; push_cast; ring

theorem line_zero (x u : Fin 6 → ℝ) : line x u 0 = x := by
  funext i; simp [line]

/-- **The slope of a face angle along a line**, from the chain rule. -/
theorem hasDerivAt_angle (x u : Fin 6 → ℝ) (h0 : 0 < x 0) (h1 : 0 < x 1) (h3 : 0 < x 3)
    (hD1 : 0 < D1 x) (hD2 : 0 < D2 x) (hQ : Nf x ^ 2 < D1 x * D2 x) :
    HasDerivAt (fun t => angle (line x u t))
      (-(Nd x u * (D1 x * D2 x) - Nf x * (D1d x u * D2 x + D1 x * D2d x u) / 2) /
        (D1 x * D2 x * √(D1 x * D2 x - Nf x ^ 2))) 0 := by
  have hN := hasDerivAt_Nf x u
  have hP := (hasDerivAt_D1 x u).fun_mul (hasDerivAt_D2 x u)
  have hlz := line_zero x u
  simp only [hlz] at hP
  set P := D1 x * D2 x with hPdef
  have hPpos : 0 < P := mul_pos hD1 hD2
  -- the eventual form
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), cosAt (line x u t) =
      Nf (line x u t) / √(D1 (line x u t) * D2 (line x u t)) := by
    have c : ∀ (f : ℝ → ℝ) (f' : ℝ), HasDerivAt f f' 0 → 0 < f 0 → ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f t :=
      fun f f' hf hpos => hf.continuousAt.tendsto.eventually_const_lt hpos
    have e0 := c _ _ (hasDerivAt_lin x u 0) (by simpa using h0)
    have e1 := c _ _ (hasDerivAt_lin x u 1) (by simpa using h1)
    have e3 := c _ _ (hasDerivAt_lin x u 3) (by simpa using h3)
    have eD1 := c _ _ (hasDerivAt_D1 x u) (by simpa [line_zero] using hD1)
    have eD2 := c _ _ (hasDerivAt_D2 x u) (by simpa [line_zero] using hD2)
    filter_upwards [e0, e1, e3, eD1, eD2] with t a0 a1 a3 b1 b2
    exact cos6_eq _ _ _ _ _ _ a0 a1 a3 b1 b2
  have hsP : 0 < √P := sqrt_pos.2 hPpos
  have hc := hN.fun_div (hP.sqrt (by show D1 (line x u 0) * D2 (line x u 0) ≠ 0; rw [hlz]; exact hPpos.ne'))
    (by show √(D1 (line x u 0) * D2 (line x u 0)) ≠ 0; rw [hlz]; exact hsP.ne')
  have hc0 : (Nf x / √P) ^ 2 < 1 := by
    rw [div_pow, sq_sqrt hPpos.le, div_lt_one hPpos]; exact hQ
  have hne1 : Nf x / √P ≠ 1 := by intro h; rw [h] at hc0; norm_num at hc0
  have hne2 : Nf x / √P ≠ -1 := by intro h; rw [h] at hc0; norm_num at hc0
  have hA : HasDerivAt arccos (-(1 / √(1 - (Nf x / √P) ^ 2)))
      (Nf (line x u 0) / √(D1 (line x u 0) * D2 (line x u 0))) := by
    rw [hlz]; exact hasDerivAt_arccos hne2 hne1
  have ha := hA.comp (0 : ℝ) hc
  have ha' := ha.congr_of_eventuallyEq (ev.mono fun t ht => by
    show arccos (cosAt (line x u t)) = arccos (Nf (line x u t) / √(D1 (line x u t) * D2 (line x u t)))
    rw [ht])
  convert ha' using 1
  · rfl
  simp only [hlz, ← hPdef]
  have hQ' : 0 < P - Nf x ^ 2 := by linarith
  have hsq : 1 - (Nf x / √P) ^ 2 = (P - Nf x ^ 2) / √P ^ 2 := by
    rw [div_pow, sq_sqrt hPpos.le]; field_simp
  rw [hsq, sqrt_div hQ'.le, sqrt_sq hsP.le]
  have hsQ : 0 < √(P - Nf x ^ 2) := sqrt_pos.2 hQ'
  have hPP : P = √P ^ 2 := (sq_sqrt hPpos.le).symm
  generalize √(P - Nf x ^ 2) = Q at hsQ ⊢
  generalize hS : √P = S at hsP hPP ⊢
  rw [hPP]
  field_simp

/-! ## The six flat links -/

noncomputable def flat (k : Fin 6) (r : Fin 6) : ℝ := flatN k r

/-- At each flat link: the conditions of the chain rule, and its result in closed form. -/
theorem flat_link (k : Fin 6) (u : Fin 6 → ℝ) :
    0 < flat k 0 ∧ 0 < flat k 1 ∧ 0 < flat k 3 ∧ 0 < D1 (flat k) ∧ 0 < D2 (flat k) ∧
      Nf (flat k) ^ 2 < D1 (flat k) * D2 (flat k) ∧
      D1 (flat k) * D2 (flat k) - Nf (flat k) ^ 2 = 16 * flat k 0 ∧
      -(Nd (flat k) u * (D1 (flat k) * D2 (flat k)) -
          Nf (flat k) * (D1d (flat k) u * D2 (flat k) + D1 (flat k) * D2d (flat k) u) / 2) =
        D1 (flat k) * D2 (flat k) * ∑ r : Fin 6, (W k r : ℝ) * u r := by
  fin_cases k <;>
    simp [flat, flatN, Nf, D1, D2, Nd, D1d, D2d, W, Fin.sum_univ_succ] <;> norm_num <;> ring

theorem hasDerivAt_angle_flat (k : Fin 6) (u : Fin 6 → ℝ) :
    HasDerivAt (fun t => angle (line (flat k) u t))
      ((∑ r : Fin 6, (W k r : ℝ) * u r) / (4 * √(flat k 0))) 0 := by
  obtain ⟨h0, h1, h3, hD1, hD2, hQ, h16, hlin⟩ := flat_link k u
  convert hasDerivAt_angle (flat k) u h0 h1 h3 hD1 hD2 hQ using 1
  rw [h16, sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show √(16 : ℝ) = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)], neg_div, ← neg_div, hlin]
  have hP : 0 < D1 (flat k) * D2 (flat k) := mul_pos hD1 hD2
  have hs : 0 < √(flat k 0) := sqrt_pos.2 h0
  field_simp

theorem pi_div_four_eq : arccos (4 / √32) = π / 4 := by
  have h : (4 : ℝ) / √32 = √2 / 2 := by
    rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
    have : 0 < √(2 : ℝ) := by positivity
    field_simp
    rw [sq_sqrt (by norm_num)]
  rw [h, ← cos_pi_div_four, arccos_cos (by positivity) (by linarith [pi_pos])]

theorem angle_flat (k : Fin 6) : angle (flat k) = π * angN k / 12 := by
  obtain ⟨h0, h1, h3, hD1, hD2, -, -, -⟩ := flat_link k 0
  unfold angle cosAt
  rw [cos6_eq _ _ _ _ _ _ h0 h1 h3 hD1 hD2]
  fin_cases k <;> simp [flat, flatN, angN] <;> norm_num <;>
    first
    | ring1
    | (rw [pi_div_four_eq]; ring1)
    | (rw [show (1 : ℝ) / 2 = cos (π / 3) by rw [cos_pi_div_three],
        arccos_cos (by positivity) (by linarith [pi_pos])]; ring)

/-! ## The gaps and the table -/

theorem slot_line (σ : Fin 7 → ℝ) (e : Fin 7) (t : ℝ) (p k : Fin 6) :
    (fun r => bump σ e t (slot p k r)) =
      line (fun r => σ (slot p k r)) (fun r => if slot p k r = e then 1 else 0) t := by
  funext r; simp [line, bump, Pi.single_apply]

theorem sig0_slot (p k : Fin 6) : (fun r => sig0 (slot p k r)) = flat k := by
  funext r; simp [sig0, flat, flat_slot]

/-- **At the flat cube every gap is zero.** -/
theorem gap_flat (d : Fin 7) : gap sig0 d = 0 := by
  unfold gap
  have : (∑ p : Fin 6, ∑ k : Fin 6,
      if slot p k 0 = d then angle (fun r => sig0 (slot p k r)) else 0) =
      π / 12 * ((∑ p : Fin 6, ∑ k : Fin 6, if slot p k 0 = d then angN k else 0 : ℕ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [sig0_slot, angle_flat]; ring
    · simp
  rw [this, angles_sum]; push_cast; ring

/-- The gaps along `σ_e`, near the flat cube. -/
theorem hasDerivAt_gap (d e : Fin 7) :
    HasDerivAt (fun t : ℝ => gap (bump sig0 e t) d)
      (-(∑ p : Fin 6, ∑ k : Fin 6, if slot p k 0 = d then
        (∑ r : Fin 6, (W k r : ℝ) * (if slot p k r = e then 1 else 0)) / (4 * √(flat k 0))
        else 0)) 0 := by
  unfold gap
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (x := (0 : ℝ)) fun p _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (x := (0 : ℝ)) fun k _ => by
      show HasDerivAt (fun t : ℝ => if slot p k 0 = d then angle (fun r => bump sig0 e t (slot p k r))
        else 0) (if slot p k 0 = d then
          (∑ r : Fin 6, (W k r : ℝ) * (if slot p k r = e then 1 else 0)) / (4 * √(flat k 0)) else 0) 0
      split_ifs
      · simp only [slot_line, sig0_slot]
        exact hasDerivAt_angle_flat k _
      · exact hasDerivAt_const _ _
  convert (hasDerivAt_const (0 : ℝ) (2 * π)).fun_sub hs using 1
  ring

theorem table_closed (d e : Fin 7) :
    table d e = -((∑ p : Fin 6, ∑ k : Fin 6, if slot p k 0 = d then
        (∑ r : Fin 6, if slot p k r = e then W k r else 0) else 0 : ℤ) : ℝ) / (8 * sig0 d) := by
  have hs : 0 < sig0 d := by fin_cases d <;> simp [sig0, sigN]
  have hsq : 0 < √(sig0 d) := sqrt_pos.2 hs
  have hb : bump sig0 e 0 = sig0 := by simp [bump]
  have hden : HasDerivAt (fun t : ℝ => 2 * √(bump sig0 e t d))
      (2 * (((Pi.single e (1 : ℝ) : Fin 7 → ℝ) d) / (2 * √(sig0 d)))) 0 := by
    have hl : HasDerivAt (fun t : ℝ => bump sig0 e t d) ((Pi.single e (1 : ℝ) : Fin 7 → ℝ) d) 0 := by
      simpa [bump] using ((hasDerivAt_id (0 : ℝ)).mul_const
        ((Pi.single e (1 : ℝ) : Fin 7 → ℝ) d)).const_add (sig0 d)
    have := (hl.sqrt (by show bump sig0 e 0 d ≠ 0; rw [hb]; exact hs.ne')).const_mul 2
    simpa [hb] using this
  have hg := (hasDerivAt_gap d e).fun_div hden
    (by show 2 * √(bump sig0 e 0 d) ≠ 0; rw [hb]; positivity)
  unfold table slope
  rw [hg.deriv]
  simp only [hb, gap_flat, zero_mul, sub_zero]
  -- move √(flat k 0) to √(sig0 d) inside the sum
  have hsum : (∑ p : Fin 6, ∑ k : Fin 6, if slot p k 0 = d then
      (∑ r : Fin 6, (W k r : ℝ) * (if slot p k r = e then 1 else 0)) / (4 * √(flat k 0)) else 0) =
      ((∑ p : Fin 6, ∑ k : Fin 6, if slot p k 0 = d then
        (∑ r : Fin 6, if slot p k r = e then W k r else 0) else 0 : ℤ) : ℝ) / (4 * √(sig0 d)) := by
    rw [Int.cast_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Int.cast_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · have : flat k 0 = sig0 d := by
        rw [← h]; exact (congrFun (sig0_slot p k) 0).symm
      rw [this]; push_cast
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    · simp
  rw [hsum]
  have hss : √(sig0 d) ^ 2 = sig0 d := sq_sqrt hs.le
  field_simp
  rw [hss]
  ring

/-- **The table exactly**: `H d e = -(1/2) m_d m_e`. -/
theorem table_eq (d e : Fin 7) : table d e = -(1 / 2) * (mZ d : ℝ) * (mZ e : ℝ) := by
  rw [table_closed, table_sum]
  push_cast
  have hs : 0 < sig0 d := by fin_cases d <;> simp [sig0, sigN]
  simp only [sig0] at hs ⊢
  field_simp
  ring

/-- The table as a matrix. -/
noncomputable def H : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of table

/-- A ruler direction, in the reals. -/
def ruler (a b : Fin 3) : Fin 7 → ℝ := fun d => (rulerZ a b d : ℝ)

/-- **Rank one**: `H = -(1/2) m mᵀ`. -/
theorem table_rank_one : H = -(1 / 2 : ℝ) • vecMulVec (fun d => (mZ d : ℝ)) (fun d => (mZ d : ℝ)) := by
  ext d e; simp [H, table_eq, vecMulVec_apply]; ring

/-- **The table is symmetric.** -/
theorem table_symm : Hᵀ = H := by
  ext d e; simp [H, table_eq]; ring

/-- **The table sends each ruler direction to zero.** -/
theorem table_kills_ruler (a b : Fin 3) : H *ᵥ ruler a b = 0 := by
  ext d
  have h := congrArg (fun z : ℤ => (z : ℝ)) (m_ruler a b)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at h
  simp only [mulVec, dotProduct, H, of_apply, table_eq, ruler, Pi.zero_apply]
  calc ∑ x : Fin 7, -(1 / 2) * (mZ d : ℝ) * (mZ x : ℝ) * (rulerZ a b x : ℝ)
      = -(1 / 2) * (mZ d : ℝ) * ∑ x : Fin 7, (mZ x : ℝ) * (rulerZ a b x : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
    _ = 0 := by rw [h, mul_zero]

/-- **The premise of `CellReading.symmetric_kills_kernel` holds on the cut cubic net**: any change
of the seven squared lengths, alike from cell to cell, moves the gradients with no part along a
ruler direction. -/
theorem premise_holds (a b : Fin 3) (w : Fin 7 → ℝ) : ruler a b ⬝ᵥ (H *ᵥ w) = 0 :=
  CellReading.symmetric_kills_kernel H table_symm (ruler a b) w (table_kills_ruler a b)

end TopDown.Einstein.CellSecondSlopes
