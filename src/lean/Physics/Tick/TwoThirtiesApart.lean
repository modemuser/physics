import Physics.Stack.Turn
import Physics.Tick.TurnIsArms

/-!
# E8's own turn and the nine-turn's E8 part are two different turns

**Records:** CRY-063
**Shows:**
- `A_inv`: `A = Mt - 1` has an explicit whole-number inverse `Ainv` (`Ainv * A = 1` and `A * Ainv = 1`, 8 by 8 products). So `det (Mt - 1)` is a unit of the whole numbers, that is plus or minus one (`det_unit`).
- `Mt_no_fixed_Z`, `Mt_no_fixed_Q`: `Mt v = v` implies `v = 0`, for whole-number vectors and for rational vectors. E8's own turn fixes no nonzero vector. (The same follows for every root: no root is fixed, which `Turn.no_root_fixed` has for the powers 1 to 29 on roots.)
- `Eh_fixes`, `Eh_fixes_Q`: `Eh` fixes `beta` (re-exported from `TurnIsArms.Eh_beta`, and read over the rational numbers), `beta = (-7, -9, -12, -15, -10, -6, -3, -1)` is nonzero, and the whole multiples of `beta` are all the whole vectors `Eh` fixes (re-exported `TurnIsArms.Eh_fixed`).
- `not conjugate Q`, `not conjugate Z`: there is no matrix `W` with `det W ≠ 0` (over the rational numbers) and `W * Mt = Eh * W`; so no invertible `W` over the whole numbers either (a whole `W` with `W * Mt = Eh * W` has `det W ≠ 0` only if it is invertible over the rationals; stated with `det W ≠ 0`, which covers.
- `two_thirties_apart`: all of it in one statement: both have order exactly 30, `Mt` fixes no nonzero vector, `Eh` fixes `beta`, and no `W` of nonzero determinant intertwines them.
**Does not show:**
- Nothing new: `Mt`, `Eh`, `beta` are the objects of `Turn` and `TurnIsArms`. The inverse `Ainv` is a literal found with exact integers (sympy) and CHECKED here; the choice of the literal is not a claim. That `det (Mt - 1)` is exactly `1` in Lean (only that it is a unit).
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.TwoThirtiesApart

open Physics.E8.Storeys Matrix Physics.Stack.Turn Physics.Tick.TurnIsArms

/-- `Mt - 1`. -/
def A : Matrix (Fin 8) (Fin 8) ℤ := Physics.Stack.Turn.Mt - 1

/-- The inverse of `Mt - 1` over the whole numbers (found with exact integers, checked in `A_inv`). -/
def Ainv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![3, 5, 3, -2, -2, -2, -2, -2;
     5, 7, 5, -3, -3, -3, -3, -3;
     7, 10, 6, -4, -4, -4, -4, -4;
     10, 15, 10, -6, -6, -6, -6, -6;
     8, 12, 8, -4, -5, -5, -5, -5;
     6, 9, 6, -3, -3, -4, -4, -4;
     4, 6, 4, -2, -2, -2, -3, -3;
     2, 3, 2, -1, -1, -1, -1, -2]

theorem A_inv : Ainv * A = 1 ∧ A * Ainv = 1 := by
  unfold A Ainv Physics.Stack.Turn.Mt
  constructor <;> decide +kernel

/-- `det (Mt - 1)` is a unit of the whole numbers, so plus or minus one. -/
theorem det_unit : IsUnit A.det := by
  have h := congrArg Matrix.det A_inv.2
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- **E8's own turn fixes no nonzero whole vector.** -/
theorem Mt_no_fixed_Z (v : Fin 8 → ℤ) (h : Physics.Stack.Turn.Mt *ᵥ v = v) : v = 0 := by
  have h1 : A *ᵥ v = 0 := by
    unfold A
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self]
  calc v = (Ainv * A) *ᵥ v := by rw [A_inv.1, Matrix.one_mulVec]
    _ = Ainv *ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, Matrix.mulVec_zero]

/-- The same over the rational numbers: the whole-number inverse works there too. -/
theorem Mt_no_fixed_Q (v : Fin 8 → ℚ)
    (h : (Int.castRingHom ℚ).mapMatrix Physics.Stack.Turn.Mt *ᵥ v = v) : v = 0 := by
  set f : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℚ := (Int.castRingHom ℚ).mapMatrix
    with hf
  have hA : f A = f Physics.Stack.Turn.Mt - 1 := by unfold A; rw [map_sub, map_one]
  have h1 : f A *ᵥ v = 0 := by
    rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec, h, sub_self]
  have hi : f Ainv * f A = 1 := by rw [← map_mul, A_inv.1, map_one]
  calc v = (f Ainv * f A) *ᵥ v := by rw [hi, Matrix.one_mulVec]
    _ = f Ainv *ᵥ (f A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, Matrix.mulVec_zero]

/-- `beta` is not the zero vector. -/
theorem beta_ne_zero : Physics.Stack.Turn.beta ≠ 0 := by
  intro h
  have := congrFun h 0
  revert this
  decide

/-- **`Eh` fixes `beta`, a nonzero vector** (re-export), and its whole fixed vectors are the
whole multiples of `beta` (re-export). -/
theorem Eh_fixes :
    Eh *ᵥ Physics.Stack.Turn.beta = Physics.Stack.Turn.beta ∧ Physics.Stack.Turn.beta ≠ 0 ∧
      ∀ v : Fin 8 → ℤ, Eh *ᵥ v = v ↔ ∃ t : ℤ, v = t • Physics.Stack.Turn.beta :=
  ⟨Eh_beta, beta_ne_zero, Eh_fixed⟩

/-- `Eh` fixes `beta` over the rational numbers too. -/
theorem Eh_fixes_Q :
    (Int.castRingHom ℚ).mapMatrix Eh *ᵥ (fun i => ((Physics.Stack.Turn.beta i : ℤ) : ℚ)) =
      (fun i => ((Physics.Stack.Turn.beta i : ℤ) : ℚ)) := by
  funext i
  have h2 := RingHom.map_mulVec (Int.castRingHom ℚ) Eh Physics.Stack.Turn.beta i
  rw [Eh_beta] at h2
  exact h2.symm

theorem beta_Q_ne_zero : (fun i => ((Physics.Stack.Turn.beta i : ℤ) : ℚ)) ≠ 0 := by
  intro h
  have := congrFun h 0
  revert this
  simp [Physics.Stack.Turn.beta]

/-- The core of the argument, on any matrices over the rational numbers: if `Mq` fixes no nonzero
vector and `Eq'` fixes a nonzero `β`, no `W` of nonzero determinant has `W * Mq = Eq' * W`. -/
theorem core (W Mq Eq' : Matrix (Fin 8) (Fin 8) ℚ) (β : Fin 8 → ℚ) (hW : W.det ≠ 0)
    (hβ : β ≠ 0) (hE : Eq' *ᵥ β = β) (hM : ∀ v, Mq *ᵥ v = v → v = 0)
    (hc : W * Mq = Eq' * W) : False := by
  have hu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  obtain ⟨u, hWu⟩ : ∃ u, W *ᵥ u = β :=
    ⟨W⁻¹ *ᵥ β, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]⟩
  have inj : ∀ x y, W *ᵥ x = W *ᵥ y → x = y := by
    intro x y h
    have := congrArg (fun z => W⁻¹ *ᵥ z) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this
  have h2 : W *ᵥ (Mq *ᵥ u) = W *ᵥ u := by
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hWu, hE]
  have h4 : u = 0 := hM u (inj _ _ h2)
  apply hβ
  rw [← hWu, h4, Matrix.mulVec_zero]

/-- **No invertible matrix over the rational numbers carries `Mt` to `Eh`.** A conjugate of a map
with a fixed nonzero vector has one; `Mt` has none. -/
theorem not_conjugate_Q (W : Matrix (Fin 8) (Fin 8) ℚ) (hW : W.det ≠ 0) :
    W * (Int.castRingHom ℚ).mapMatrix Physics.Stack.Turn.Mt ≠ (Int.castRingHom ℚ).mapMatrix Eh * W :=
  fun hc => core W _ _ _ hW beta_Q_ne_zero Eh_fixes_Q Mt_no_fixed_Q hc

/-- **No matrix of nonzero determinant over the whole numbers carries `Mt` to `Eh`** (so none
invertible over the whole numbers, and no isometry of E8's root lattice). -/
theorem not_conjugate_Z (W : Matrix (Fin 8) (Fin 8) ℤ) (hW : W.det ≠ 0) :
    W * Physics.Stack.Turn.Mt ≠ Eh * W := by
  intro hc
  apply not_conjugate_Q ((Int.castRingHom ℚ).mapMatrix W)
  · rw [← RingHom.map_det]
    intro h0
    apply hW
    simpa using h0
  · rw [← map_mul, ← map_mul, hc]

/-- Both turns have order exactly 30 (re-export of `Turn.order_thirty`, `TurnIsArms.Eh_order`). -/
theorem orders_thirty : orderOf Physics.Stack.Turn.Mt = 30 ∧ orderOf Eh = 30 := ⟨Physics.Stack.Turn.order_thirty, Eh_order⟩

/-- **The two thirties are two turns.** Both have order 30; `Mt` fixes no nonzero vector (whole or
rational); `Eh` fixes `beta`; and no `W` of nonzero determinant carries one to the other. -/
theorem two_thirties_apart :
    (orderOf Physics.Stack.Turn.Mt = 30 ∧ orderOf Eh = 30) ∧
      (∀ v : Fin 8 → ℤ, Physics.Stack.Turn.Mt *ᵥ v = v → v = 0) ∧
      (Eh *ᵥ Physics.Stack.Turn.beta = Physics.Stack.Turn.beta ∧ Physics.Stack.Turn.beta ≠ 0) ∧
      (∀ W : Matrix (Fin 8) (Fin 8) ℚ, W.det ≠ 0 →
        W * (Int.castRingHom ℚ).mapMatrix Physics.Stack.Turn.Mt ≠ (Int.castRingHom ℚ).mapMatrix Eh * W) :=
  ⟨orders_thirty, Mt_no_fixed_Z, ⟨Eh_beta, beta_ne_zero⟩, not_conjugate_Q⟩

end Physics.Tick.TwoThirtiesApart
