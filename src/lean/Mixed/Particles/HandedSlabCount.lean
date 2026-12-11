import Mixed.Particles.HandedSlab

/-!
# Handed matter on the slab: the by-hand steps of MAT-119 and MAT-120, in Lean

**Records:** MAT-119, MAT-120, MAT-121
**Shows:**
- `weyl_re_quarter`: at the real momentum `n·π/2 + m·2π` (each coordinate) the walk's half trace is `uq n`, the number the count uses. (b)
- `massless_one_quarter`, `massless_neg_one_quarter`: for every real momentum `p`, the half trace is `1` (or `−1`) exactly when each coordinate is `n_i·π/2 + m_i·2π` for some `n : Fin 4 × Fin 4 × Fin 4` with `uq n = 1` (or `−1`), so by `massless_zero`, `massless_pi` the number `n` is in the class of `0` or `(1,1,1)` (or.
- The true zone, exactly: two real momenta are the same place when they differ by `π·ℓ` with `ℓ` an integer vector with even sum (`SameZone`). That is the reciprocal net of the body-centred net: it contains the whole turns `2π e_i` and the half turns in two coordinates. The half trace is unchanged by it (`re_sameZone`).
- `zone_distinct`: the four representatives are pairwise different places of the zone. So there are exactly two places at each quasi-energy, for all real momenta. (a)
- `weyl_doubler_backward` (MAT-120): the walk at the reflected momentum is the mirror body run backward: `weyl (a, −b, c) = j · (weylMirror (a, b, c))† · j⁻¹`, with the map's own `weyl` and `weylMirror`. So the doubler (`weyl` at `π/2 + (a,b,c)`) is that, by `doubler_is_reflected`.
**Does not show:**
- That `weyl` is the model's walk (it is the map's body move, borrowed: QUA-005, BOD-040). That the hand of a point is the sign of the determinant of the linear part (textbook). That `weylMirror` at its rest point has the particle's hand. That the doubler is set apart by BOD-048's hand angle.
- As now; second read 28 Nov (.json). Hostile second read 28 Nov (.json).
**Rests on:** none (mathematics only)
-/

namespace Mixed.Particles.HandedSlabCount
open Mixed.Particles.HandedSlab

open Quaternion TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.MassLaw

noncomputable section

/-! ## (b) The count's number is the walk's half trace -/

lemma cos_quarter (n : Fin 4) (m : ℤ) :
    Real.cos (n.val * (Real.pi / 2) + m * (2 * Real.pi)) = (cq n : ℝ) := by
  rw [Real.cos_add_int_mul_two_pi]
  have e3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have e2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  fin_cases n <;> simp [cq, e3, e2, Real.cos_add_pi]

lemma sin_quarter (n : Fin 4) (m : ℤ) :
    Real.sin (n.val * (Real.pi / 2) + m * (2 * Real.pi)) = (sq n : ℝ) := by
  rw [Real.sin_add_int_mul_two_pi]
  have e3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have e2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  fin_cases n <;> simp [Mixed.Particles.HandedSlab.sq, e3, e2, Real.sin_add_pi]

/-- **The count's `uq` is the walk's half trace at those points.** -/
theorem weyl_re_quarter (n : Fin 4 × Fin 4 × Fin 4) (m : Fin 3 → ℤ) :
    (weyl ![n.1.val * (Real.pi / 2) + m 0 * (2 * Real.pi),
            n.2.1.val * (Real.pi / 2) + m 1 * (2 * Real.pi),
            n.2.2.val * (Real.pi / 2) + m 2 * (2 * Real.pi)]).re = (uq n : ℝ) := by
  rw [weyl_re]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, cos_quarter, sin_quarter, uq]
  push_cast; ring

/-! ## (a) Every massless real momentum is on a quarter turn -/

/-- A coordinate with sine nought or cosine nought is a quarter turn plus whole turns. -/
lemma coord_quarter (a : ℝ) (h : Real.sin a = 0 ∨ Real.cos a = 0) :
    ∃ (n : Fin 4) (m : ℤ), a = n.val * (Real.pi / 2) + m * (2 * Real.pi) := by
  have h1 := Real.cos_sq_add_sin_sq a
  have key : ∀ x : ℝ, Real.cos (a - x) = 1 → ∃ m : ℤ, a = x + m * (2 * Real.pi) := by
    intro x hx
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hx
    exact ⟨m, by linarith⟩
  rcases h with hs | hc
  · rw [hs] at h1
    have : Real.cos a = 1 ∨ Real.cos a = -1 := by
      have : (Real.cos a - 1) * (Real.cos a + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases this with h | h
    · obtain ⟨m, hm⟩ := key 0 (by rw [Real.cos_sub, Real.cos_zero, Real.sin_zero, h, hs]; norm_num)
      exact ⟨0, m, by simpa using hm⟩
    · obtain ⟨m, hm⟩ := key Real.pi (by rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, h, hs]; norm_num)
      exact ⟨2, m, by simp at hm ⊢; linarith⟩
  · rw [hc] at h1
    have : Real.sin a = 1 ∨ Real.sin a = -1 := by
      have : (Real.sin a - 1) * (Real.sin a + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases this with h | h
    · obtain ⟨m, hm⟩ := key (Real.pi / 2) (by
        rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two, h, hc]; norm_num)
      exact ⟨1, m, by simpa using hm⟩
    · obtain ⟨m, hm⟩ := key (3 * (Real.pi / 2)) (by
        have e : Real.cos (3 * (Real.pi / 2)) = 0 := by
          have : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
          rw [this, Real.cos_add_pi, Real.cos_pi_div_two]; norm_num
        have e2 : Real.sin (3 * (Real.pi / 2)) = -1 := by
          have : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
          rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
        rw [Real.cos_sub, e, e2, h, hc]; norm_num)
      exact ⟨3, m, by simpa using hm⟩

/-- **Quasi-energy 0, real momenta.** The half trace is `1` exactly when each coordinate is
`n_i·π/2` plus whole turns, for a number `n` the count has with `uq n = 1`. -/
theorem massless_one_quarter (p : Fin 3 → ℝ) :
    (weyl p).re = 1 ↔ ∃ (n : Fin 4 × Fin 4 × Fin 4) (m : Fin 3 → ℤ), uq n = 1 ∧
      p 0 = n.1.val * (Real.pi / 2) + m 0 * (2 * Real.pi) ∧
      p 1 = n.2.1.val * (Real.pi / 2) + m 1 * (2 * Real.pi) ∧
      p 2 = n.2.2.val * (Real.pi / 2) + m 2 * (2 * Real.pi) := by
  constructor
  · intro h
    have h' : (weyl ![p 0, p 1, p 2]).re = 1 := by
      have : (![p 0, p 1, p 2] : Fin 3 → ℝ) = p := by ext i; fin_cases i <;> rfl
      rw [this]; exact h
    rw [re_eq_one_iff] at h'
    have hh : ∀ i : Fin 3, Real.sin (p i) = 0 ∨ Real.cos (p i) = 0 := by
      rcases h' with ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩
      · intro i; left; fin_cases i <;> assumption
      · intro i; right; fin_cases i <;> assumption
    obtain ⟨n0, m0, e0⟩ := coord_quarter _ (hh 0)
    obtain ⟨n1, m1, e1⟩ := coord_quarter _ (hh 1)
    obtain ⟨n2, m2, e2⟩ := coord_quarter _ (hh 2)
    refine ⟨(n0, n1, n2), ![m0, m1, m2], ?_, e0, e1, e2⟩
    have := weyl_re_quarter (n0, n1, n2) ![m0, m1, m2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [← e0, ← e1, ← e2] at this
    have hp : (![p 0, p 1, p 2] : Fin 3 → ℝ) = p := by ext i; fin_cases i <;> rfl
    rw [hp, h] at this
    exact_mod_cast this.symm
  · rintro ⟨n, m, hn, e0, e1, e2⟩
    have := weyl_re_quarter n m
    have hp : p = ![n.1.val * (Real.pi / 2) + m 0 * (2 * Real.pi),
            n.2.1.val * (Real.pi / 2) + m 1 * (2 * Real.pi),
            n.2.2.val * (Real.pi / 2) + m 2 * (2 * Real.pi)] := by
      ext i; fin_cases i <;> simp [e0, e1, e2]
    rw [hp, this, hn]; norm_num

/-- **Quasi-energy π, real momenta.** -/
theorem massless_neg_one_quarter (p : Fin 3 → ℝ) :
    (weyl p).re = -1 ↔ ∃ (n : Fin 4 × Fin 4 × Fin 4) (m : Fin 3 → ℤ), uq n = -1 ∧
      p 0 = n.1.val * (Real.pi / 2) + m 0 * (2 * Real.pi) ∧
      p 1 = n.2.1.val * (Real.pi / 2) + m 1 * (2 * Real.pi) ∧
      p 2 = n.2.2.val * (Real.pi / 2) + m 2 * (2 * Real.pi) := by
  constructor
  · intro h
    have h' : (weyl ![p 0, p 1, p 2]).re = -1 := by
      have : (![p 0, p 1, p 2] : Fin 3 → ℝ) = p := by ext i; fin_cases i <;> rfl
      rw [this]; exact h
    rw [re_eq_neg_one_iff] at h'
    have hh : ∀ i : Fin 3, Real.sin (p i) = 0 ∨ Real.cos (p i) = 0 := by
      rcases h' with ⟨a, b, c, _⟩ | ⟨a, b, c, _⟩
      · intro i; left; fin_cases i <;> assumption
      · intro i; right; fin_cases i <;> assumption
    obtain ⟨n0, m0, e0⟩ := coord_quarter _ (hh 0)
    obtain ⟨n1, m1, e1⟩ := coord_quarter _ (hh 1)
    obtain ⟨n2, m2, e2⟩ := coord_quarter _ (hh 2)
    refine ⟨(n0, n1, n2), ![m0, m1, m2], ?_, e0, e1, e2⟩
    have := weyl_re_quarter (n0, n1, n2) ![m0, m1, m2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [← e0, ← e1, ← e2] at this
    have hp : (![p 0, p 1, p 2] : Fin 3 → ℝ) = p := by ext i; fin_cases i <;> rfl
    rw [hp, h] at this
    exact_mod_cast this.symm
  · rintro ⟨n, m, hn, e0, e1, e2⟩
    have := weyl_re_quarter n m
    have hp : p = ![n.1.val * (Real.pi / 2) + m 0 * (2 * Real.pi),
            n.2.1.val * (Real.pi / 2) + m 1 * (2 * Real.pi),
            n.2.2.val * (Real.pi / 2) + m 2 * (2 * Real.pi)] := by
      ext i; fin_cases i <;> simp [e0, e1, e2]
    rw [hp, this, hn]; norm_num

/-! ## (a) The true zone, exactly -/

/-- An integer vector with even sum. -/
def EvenSum (l : Fin 3 → ℤ) : Prop := Even (l 0 + l 1 + l 2)

/-- **The same place of the true zone.** Two real momenta differ by `π·ℓ`, `ℓ` an integer vector
with even sum. These are exactly the vectors of the reciprocal net of the body-centred net: the
half turns in two coordinates `(π,π,0)` and the like, and all their sums, whole turns `2π e_i`
among them. -/
def SameZone (p q : Fin 3 → ℝ) : Prop := ∃ l : Fin 3 → ℤ, EvenSum l ∧ ∀ i, p i = q i + l i * Real.pi

/-- The walk's half trace is the same at the same place of the zone. -/
theorem re_sameZone {p q : Fin 3 → ℝ} (h : SameZone p q) : (weyl p).re = (weyl q).re := by
  obtain ⟨l, he, hl⟩ := h
  rw [weyl_re, weyl_re, hl 0, hl 1, hl 2, Real.cos_add_int_mul_pi, Real.cos_add_int_mul_pi,
    Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi,
    Real.sin_add_int_mul_pi]
  have h1 : ((-1 : ℝ) ^ (l 0) * (-1) ^ (l 1) * (-1) ^ (l 2)) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    exact Even.neg_one_zpow he
  have : ((-1 : ℝ) ^ (l 0) * Real.cos (q 0)) * ((-1) ^ (l 1) * Real.cos (q 1)) *
        ((-1) ^ (l 2) * Real.cos (q 2)) =
      ((-1 : ℝ) ^ (l 0) * (-1) ^ (l 1) * (-1) ^ (l 2)) *
        (Real.cos (q 0) * Real.cos (q 1) * Real.cos (q 2)) := by ring
  have h2 : ((-1 : ℝ) ^ (l 0) * Real.sin (q 0)) * ((-1) ^ (l 1) * Real.sin (q 1)) *
        ((-1) ^ (l 2) * Real.sin (q 2)) =
      ((-1 : ℝ) ^ (l 0) * (-1) ^ (l 1) * (-1) ^ (l 2)) *
        (Real.sin (q 0) * Real.sin (q 1) * Real.sin (q 2)) := by ring
  rw [this, h2, h1]; ring

/-- The four representatives. -/
def r0 : Fin 3 → ℝ := ![0, 0, 0]
def r1 : Fin 3 → ℝ := ![Real.pi / 2, Real.pi / 2, Real.pi / 2]
def r2 : Fin 3 → ℝ := ![Real.pi, 0, 0]
def r3 : Fin 3 → ℝ := ![-(Real.pi / 2), -(Real.pi / 2), -(Real.pi / 2)]

lemma re_r0 : (weyl r0).re = 1 := by rw [weyl_re]; simp [r0]
lemma re_r1 : (weyl r1).re = 1 := by rw [weyl_re]; simp [r1]
lemma re_r2 : (weyl r2).re = -1 := by rw [weyl_re]; simp [r2]
lemma re_r3 : (weyl r3).re = -1 := by rw [weyl_re]; simp [r3]

/-- The classes of `uq`, in terms of the halves of the numbers: all even with even-sum halves,
or all odd with even-sum halves (half trace `1`); with odd-sum halves (half trace `−1`). -/
lemma classes_one : ∀ n : Fin 4 × Fin 4 × Fin 4, uq n = 1 →
    ((n.1.val % 2 = 0 ∧ n.2.1.val % 2 = 0 ∧ n.2.2.val % 2 = 0) ∨
      (n.1.val % 2 = 1 ∧ n.2.1.val % 2 = 1 ∧ n.2.2.val % 2 = 1)) ∧
    (n.1.val / 2 + n.2.1.val / 2 + n.2.2.val / 2) % 2 = 0 := by decide

lemma classes_neg_one : ∀ n : Fin 4 × Fin 4 × Fin 4, uq n = -1 →
    ((n.1.val % 2 = 0 ∧ n.2.1.val % 2 = 0 ∧ n.2.2.val % 2 = 0) ∨
      (n.1.val % 2 = 1 ∧ n.2.1.val % 2 = 1 ∧ n.2.2.val % 2 = 1)) ∧
    (n.1.val / 2 + n.2.1.val / 2 + n.2.2.val / 2) % 2 = 1 := by decide

/-- The coordinates of a point given by numbers and whole turns, as `π` times an integer, plus
`π/2` if odd. -/
lemma coord_split (k : ℕ) (m : ℤ) :
    (k : ℝ) * (Real.pi / 2) + m * (2 * Real.pi) =
      (k % 2 : ℕ) * (Real.pi / 2) + (((k / 2 : ℕ) : ℤ) + 2 * m : ℤ) * Real.pi := by
  have hk : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod' k 2).symm.trans (by omega)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  rw [hk]; ring

/-- **Quasi-energy 0, the true zone.** For every real momentum the half trace is `1` exactly when
the momentum is at the place of `0` or of `(π/2, π/2, π/2)`. Every massless point of the walk at
quasi-energy 0 is one of those two counted places. -/
theorem massless_one_zone (p : Fin 3 → ℝ) :
    (weyl p).re = 1 ↔ SameZone p r0 ∨ SameZone p r1 := by
  constructor
  · intro h
    obtain ⟨n, m, hn, e0, e1, e2⟩ := (massless_one_quarter p).1 h
    obtain ⟨hpar, hsum⟩ := classes_one n hn
    have c0 := coord_split n.1.val (m 0)
    have c1 := coord_split n.2.1.val (m 1)
    have c2 := coord_split n.2.2.val (m 2)
    rw [← e0] at c0; rw [← e1] at c1; rw [← e2] at c2
    rcases hpar with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
    · left
      refine ⟨![((n.1.val / 2 : ℕ) : ℤ) + 2 * m 0, ((n.2.1.val / 2 : ℕ) : ℤ) + 2 * m 1,
        ((n.2.2.val / 2 : ℕ) : ℤ) + 2 * m 2], ?_, ?_⟩
      · unfold EvenSum
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [Int.even_iff]; omega
      · intro i
        fin_cases i
        · simp [r0, c0, a0]
        · simp [r0, c1, a1]
        · simp [r0, c2, a2]
    · right
      refine ⟨![((n.1.val / 2 : ℕ) : ℤ) + 2 * m 0, ((n.2.1.val / 2 : ℕ) : ℤ) + 2 * m 1,
        ((n.2.2.val / 2 : ℕ) : ℤ) + 2 * m 2], ?_, ?_⟩
      · unfold EvenSum
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [Int.even_iff]; omega
      · intro i
        fin_cases i
        · simp [r1, c0, a0]
        · simp [r1, c1, a1]
        · simp [r1, c2, a2]
  · rintro (h | h)
    · rw [re_sameZone h]; exact re_r0
    · rw [re_sameZone h]; exact re_r1

/-- **Quasi-energy π, the true zone.** The half trace is `−1` exactly at the place of `(π, 0, 0)`
or of `(−π/2, −π/2, −π/2)`. -/
theorem massless_neg_one_zone (p : Fin 3 → ℝ) :
    (weyl p).re = -1 ↔ SameZone p r2 ∨ SameZone p r3 := by
  constructor
  · intro h
    obtain ⟨n, m, hn, e0, e1, e2⟩ := (massless_neg_one_quarter p).1 h
    obtain ⟨hpar, hsum⟩ := classes_neg_one n hn
    have c0 := coord_split n.1.val (m 0)
    have c1 := coord_split n.2.1.val (m 1)
    have c2 := coord_split n.2.2.val (m 2)
    rw [← e0] at c0; rw [← e1] at c1; rw [← e2] at c2
    rcases hpar with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
    · left
      refine ⟨![((n.1.val / 2 : ℕ) : ℤ) + 2 * m 0 - 1, ((n.2.1.val / 2 : ℕ) : ℤ) + 2 * m 1,
        ((n.2.2.val / 2 : ℕ) : ℤ) + 2 * m 2], ?_, ?_⟩
      · unfold EvenSum
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [Int.even_iff]; omega
      · intro i
        fin_cases i
        · simp [r2, c0, a0]; ring
        · simp [r2, c1, a1]
        · simp [r2, c2, a2]
    · right
      refine ⟨![((n.1.val / 2 : ℕ) : ℤ) + 2 * m 0 + 1, ((n.2.1.val / 2 : ℕ) : ℤ) + 2 * m 1 + 1,
        ((n.2.2.val / 2 : ℕ) : ℤ) + 2 * m 2 + 1], ?_, ?_⟩
      · unfold EvenSum
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        rw [Int.even_iff]; omega
      · intro i
        fin_cases i
        · simp [r3, c0, a0]; ring
        · simp [r3, c1, a1]; ring
        · simp [r3, c2, a2]; ring
  · rintro (h | h)
    · rw [re_sameZone h]; exact re_r2
    · rw [re_sameZone h]; exact re_r3

/-! ### The four places are different places -/

lemma ints_of (l : ℤ) (c : ℝ) (h : (l : ℝ) * Real.pi = c * Real.pi) : (l : ℝ) = c :=
  mul_right_cancel₀ Real.pi_ne_zero h

/-- **Distinct in the zone.** The four representatives are pairwise different places. -/
theorem zone_distinct :
    ¬ SameZone r1 r0 ∧ ¬ SameZone r2 r0 ∧ ¬ SameZone r3 r0 ∧
    ¬ SameZone r1 r2 ∧ ¬ SameZone r1 r3 ∧ ¬ SameZone r2 r3 := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨l, he, h⟩
    have h0 := h 0
    simp only [r0, r1, Matrix.cons_val_zero] at h0
    have : (2 * l 0 : ℝ) = 1 := by nlinarith
    have : 2 * l 0 = 1 := by exact_mod_cast this
    omega
  · rintro ⟨l, he, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [r0, r2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
    have a0 := ints_of (l 0) 1 (by linarith)
    have a1 := ints_of (l 1) 0 (by linarith)
    have a2 := ints_of (l 2) 0 (by linarith)
    have a0' : l 0 = 1 := by exact_mod_cast a0
    have a1' : l 1 = 0 := by exact_mod_cast a1
    have a2' : l 2 = 0 := by exact_mod_cast a2
    unfold EvenSum at he
    rw [Int.even_iff] at he; omega
  · rintro ⟨l, he, h⟩
    have h0 := h 0
    simp only [r0, r3, Matrix.cons_val_zero] at h0
    have : (2 * l 0 : ℝ) = -1 := by nlinarith
    have : 2 * l 0 = -1 := by exact_mod_cast this
    omega
  · rintro ⟨l, he, h⟩
    have h0 := h 0
    simp only [r1, r2, Matrix.cons_val_zero] at h0
    have : (2 * l 0 : ℝ) = -1 := by nlinarith
    have : 2 * l 0 = -1 := by exact_mod_cast this
    omega
  · rintro ⟨l, he, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [r1, r3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
    have a0 := ints_of (l 0) 1 (by linarith)
    have a1 := ints_of (l 1) 1 (by linarith)
    have a2 := ints_of (l 2) 1 (by linarith)
    have a0' : l 0 = 1 := by exact_mod_cast a0
    have a1' : l 1 = 1 := by exact_mod_cast a1
    have a2' : l 2 = 1 := by exact_mod_cast a2
    unfold EvenSum at he
    rw [Int.even_iff] at he; omega
  · rintro ⟨l, he, h⟩
    have h0 := h 0
    simp only [r2, r3, Matrix.cons_val_zero] at h0
    have : (2 * l 0 : ℝ) = 3 := by nlinarith
    have : 2 * l 0 = 3 := by exact_mod_cast this
    omega

/-! ## (c) MAT-120: the doubler is the mirror body run backward -/

/-- The quaternion `j`, and its inverse. -/
def jq : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def jqInv : ℍ[ℝ] := ⟨0, 0, -1, 0⟩

lemma jq_mul_inv : jq * jqInv = 1 := by
  ext <;> simp [jq, jqInv]

lemma jqInv_eq : jqInv = jq⁻¹ := by
  exact eq_inv_of_mul_eq_one_right jq_mul_inv

/-- **The reflected walk is the mirror body run backward.** With the map's own `weyl` and
`weylMirror` (`MassLaw`), and `j` the quaternion `j`: `weyl (a, −b, c) = j · (weylMirror (a, b, c))† · j⁻¹`. -/
theorem weyl_reflected_backward (a b c : ℝ) :
    weyl ![a, -b, c] = jq * star (weylMirror ![a, b, c]) * jq⁻¹ := by
  rw [← jqInv_eq]
  ext <;> simp [weyl, weylMirror, qx, qy, qz, jq, jqInv, Real.cos_neg, Real.sin_neg] <;> ring

/-- **The doubler is the mirror body run backward** (the exact form of MAT-120's open note): the
walk at `(π/2, π/2, π/2) + (a, b, c)` is `j · (weylMirror (a, b, c))† · j⁻¹`. Not the mirror body
itself: the order of the three turns is reversed and each turn is undone. -/
theorem doubler_is_mirror_backward (a b c : ℝ) :
    weyl ![Real.pi / 2 + a, Real.pi / 2 + b, Real.pi / 2 + c] =
      jq * star (weylMirror ![a, b, c]) * jq⁻¹ := by
  rw [doubler_is_reflected, weyl_reflected_backward]

/-! ## The pair at quasi-energy π in two steps -/

/-- **At every massless point the two-step law is the law at rest.** In `dirac3_dispersion` the
half trace enters only squared, so at half trace `1` or `−1` the law is that at rest, `V + V⁻¹ = 2 cos 2μ`:
the pair at quasi-energy `π` has it in two steps, as the doubler pair does. -/
theorem twoStep_massless (μ θ : ℝ) (p : Fin 3 → ℝ) (h : (weyl p).re = 1 ∨ (weyl p).re = -1) :
    twoStep μ θ (weyl p) + twoStepInv μ θ (weyl p) =
      (2 * Real.cos (2 * μ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  have hsq : (weyl p).re ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
  rw [dirac3_dispersion, hsq]
  have h := Real.sin_sq_add_cos_sq μ
  congr 1
  simp [Real.cos_two_mul]
  nlinarith

/-- At all four massless places the two-step law is the law at rest. -/
theorem twoStep_four_places (μ θ : ℝ) :
    ∀ q ∈ ({r0, r1, r2, r3} : Set (Fin 3 → ℝ)),
      twoStep μ θ (weyl q) + twoStepInv μ θ (weyl q) =
        (2 * Real.cos (2 * μ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  intro q hq
  apply twoStep_massless
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · left; exact re_r0
  · left; exact re_r1
  · right; exact re_r2
  · right; exact re_r3

end

end Mixed.Particles.HandedSlabCount
