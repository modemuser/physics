import Physics.Stack.Turn
import Physics.Tick.HubArms
import Physics.Tick.DayIsHub
import Physics.Stack.Nine

/-!
# The nine-turn's E8 part is the hub's three arms, turned

**Records:** CRY-063
**Shows:**
- THE E8 PART OF THE NINE-TURN (`Eh_part`). For EVERY nine-vector `v`: `wOf (M9 v) = Eh (wOf v)`, so the nine-turn acts on the E8 part by the whole matrix `Eh`, whatever the frame count is. `Eh` is not E8's own turn `Mt` (it has the same order, 30, but is not that matrix).
- IT FIXES `beta` (`Eh_beta`): `Eh beta = beta`.
- IT IS THE ARMS' TURN, TURNED (`Eh_conj`, `Eh_is_arms`, `Wm_beta`, `armsTurn_h`). Let `Wm` be the matrix of the 70 mirrors (`word d70`: the mirror of the first node of the list is applied last).
- ONE FIXED LINE (`armsTurn_fixed`, `Eh_fixed`). The integer vectors fixed by `armsTurn` are exactly the whole multiples of `hVec` (`hVec` has no common factor, so this is the whole line); the integer vectors fixed by `Eh` are exactly the whole multiples of `beta`.
- ORDER 30 = lcm(2, 3, 5) (`arm_orders_here`, `arms_commute_here`, `Eh_order`, `lcm_235`).
**Does not show:**
- E8 and the model's order of nodes; the nine-turn (the product of the nine mirrors in that order, `Turn.M9`); `Eh` below is not a new object, it is the E8 part of that nine-turn written out as an 8 by 8 matrix and CHECKED against it (`Eh_part`).
**Rests on:** none (mathematics only)
-/

set_option maxHeartbeats 4000000

namespace Physics.Tick.TurnIsArms

open Physics.E8.Storeys Matrix Physics.E8.Ground Physics.E8.Roof Physics.Stack.Nine
  Physics.Tick.HubArms Physics.Tick.DayIsHub

/-! ## 1. The E8 part of the nine-turn -/

/-- The E8 part of the nine-turn as a whole matrix (`Eh_part`): found, then checked. -/
def Eh : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 2, 1, -2, 0, 0, 0, 0;
     3, 2, 0, -2, 0, 0, 0, 0;
     3, 4, 0, -3, 0, 0, 0, 0;
     5, 5, 0, -5, 1, 0, 0, 0;
     4, 4, 0, -4, 0, 1, 0, 0;
     3, 3, 0, -3, 0, 0, 1, 0;
     2, 2, 0, -2, 0, 0, 0, 1;
     1, 1, 0, -1, 0, 0, 0, 0]

/-- **The nine-turn acts on the E8 part by `Eh`, for every nine-vector.** -/
theorem Eh_part (v : Fin 9 → ℤ) : wOf (Physics.Stack.Turn.step9 v) = Eh *ᵥ wOf v := by
  funext i
  fin_cases i <;>
    simp [wOf, Physics.Stack.Turn.step9, Physics.Stack.Turn.M9, Eh, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- **It fixes `beta`.** -/
theorem Eh_beta : Eh *ᵥ Physics.Stack.Turn.beta = Physics.Stack.Turn.beta := by decide +kernel

/-! ## 2. The 70 mirrors as a matrix -/

/-- The matrix of a word of mirrors (`word l v = (wm l) v`). -/
def wm (l : List (Fin 8)) : Matrix (Fin 8) (Fin 8) ℤ := (l.map Physics.Stack.Turn.smat).prod

theorem word_mulVec (l : List (Fin 8)) (v : Fin 8 → ℤ) : word l v = wm l *ᵥ v := by
  induction l with
  | nil => simp [word, wm]
  | cons a l ih =>
    have e : word (a :: l) v = refl E8 a (word l v) := rfl
    rw [e, ih, Physics.Stack.Turn.refl_mulVec, Matrix.mulVec_mulVec]
    simp [wm]

/-- The matrix of the 70 mirrors of `DayIsHub.d70`, and of the same mirrors reversed. -/
def Wm : Matrix (Fin 8) (Fin 8) ℤ := wm d70
def Wmi : Matrix (Fin 8) (Fin 8) ℤ := wm d70.reverse

theorem Wm_beta : Wm *ᵥ hVec = Physics.Stack.Turn.beta := by
  rw [Wm, ← word_mulVec]
  exact word_d70

theorem Wm_Wmi : Wm * Wmi = 1 := by
  unfold Wm Wmi wm
  decide +kernel

theorem Wmi_Wm : Wmi * Wm = 1 := by
  unfold Wm Wmi wm
  decide +kernel

/-! ## 3. After the mirrors, the arms' turn -/

/-- **The E8 part of the nine-turn, carried by the 70 mirrors, is the arms' turn**:
`Eh * Wm = Wm * (turn2 * turn3 * turn5)`. Here `turn2` is the mirror of node 2, `turn3` is the
mirror of node 3 then node 1 (matrix product `s3 * s1`: node 1 acts first), `turn5` is `s5 * s6 * s7
* s8` (node 8 acts first). -/
theorem Eh_conj : Eh * Wm = Wm * armsTurn := by
  unfold Wm wm armsTurn turn2 turn3 turn5
  simp only [Physics.E8.RootsAsPieces.reflMat]
  decide +kernel

/-- The same as `Wmi * Eh * Wm = armsTurn`. -/
theorem Eh_is_arms : Wmi * Eh * Wm = armsTurn := by
  rw [mul_assoc, Eh_conj, ← mul_assoc, Wmi_Wm, one_mul]

theorem Eh_eq : Eh = Wm * armsTurn * Wmi := by
  calc Eh = Eh * (Wm * Wmi) := by rw [Wm_Wmi, mul_one]
    _ = (Eh * Wm) * Wmi := by rw [mul_assoc]
    _ = Wm * armsTurn * Wmi := by rw [Eh_conj]

/-- The arms' turn as an explicit matrix (checked against the product of the three arm turns). -/
def Qlit : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 0, 0, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     -1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0, 0, -1;
     0, 0, 0, 0, 0, 1, 0, -1;
     0, 0, 0, 0, 0, 0, 1, -1]

theorem armsTurn_lit : armsTurn = Qlit := by
  unfold armsTurn turn2 turn3 turn5 Qlit
  simp only [Physics.E8.RootsAsPieces.reflMat]
  decide +kernel

/-- **The arms' turn fixes the hub's direction.** -/
theorem armsTurn_h : armsTurn *ᵥ hVec = hVec := by
  rw [armsTurn_lit]; decide +kernel

/-! ## 4. One fixed line -/

/-- **The integer vectors fixed by the arms' turn are exactly the whole multiples of `hVec`.** -/
theorem armsTurn_fixed (v : Fin 8 → ℤ) :
    armsTurn *ᵥ v = v ↔ ∃ t : ℤ, v = t • hVec := by
  constructor
  · intro h
    rw [armsTurn_lit] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    have h6 := congrFun h 6
    have h7 := congrFun h 7
    simp [Qlit, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨v 7 / 6, ?_⟩
    funext i
    fin_cases i <;> simp [hVec] <;> omega
  · rintro ⟨t, rfl⟩
    rw [Matrix.mulVec_smul, armsTurn_h]

/-- **The integer vectors fixed by the E8 part of the nine-turn are exactly the whole multiples of
`beta`.** -/
theorem Eh_fixed (v : Fin 8 → ℤ) : Eh *ᵥ v = v ↔ ∃ t : ℤ, v = t • Physics.Stack.Turn.beta := by
  constructor
  · intro h
    have hu : armsTurn *ᵥ (Wmi *ᵥ v) = Wmi *ᵥ v := by
      calc armsTurn *ᵥ (Wmi *ᵥ v) = (Wmi * Eh * Wm) *ᵥ (Wmi *ᵥ v) := by rw [Eh_is_arms]
        _ = Wmi *ᵥ (Eh *ᵥ ((Wm * Wmi) *ᵥ v)) := by
          simp only [Matrix.mulVec_mulVec, mul_assoc]
        _ = Wmi *ᵥ v := by rw [Wm_Wmi, Matrix.one_mulVec, h]
    obtain ⟨t, ht⟩ := (armsTurn_fixed _).1 hu
    refine ⟨t, ?_⟩
    calc v = (Wm * Wmi) *ᵥ v := by rw [Wm_Wmi, Matrix.one_mulVec]
      _ = Wm *ᵥ (Wmi *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = t • Physics.Stack.Turn.beta := by rw [ht, Matrix.mulVec_smul, Wm_beta]
  · rintro ⟨t, rfl⟩
    rw [Matrix.mulVec_smul, Eh_beta]

/-! ## 5. Order 30 = lcm(2, 3, 5) -/

/-- **The three arm turns commute with each other** (`HubArms.turns_commute`, a kernel check on 8
by 8 matrices there). -/
theorem arms_commute_here :
    turn2 * turn3 = turn3 * turn2 ∧ turn2 * turn5 = turn5 * turn2 ∧
      turn3 * turn5 = turn5 * turn3 := turns_commute

/-- **Their orders are 2, 3, 5** (A1, A2, A4: their Coxeter numbers; `HubArms.arm_orders`). -/
theorem arm_orders_here : orderOf turn2 = 2 ∧ orderOf turn3 = 3 ∧ orderOf turn5 = 5 :=
  arm_orders

theorem lcm_235 : Nat.lcm 2 (Nat.lcm 3 5) = 30 := by decide

/-- The product `turn2 * turn3 * turn5` is `armsTurn` (the definition). -/
theorem armsTurn_def : armsTurn = turn2 * turn3 * turn5 := rfl

theorem Eh_pow (n : ℕ) : Eh ^ n = Wm * armsTurn ^ n * Wmi := by
  induction n with
  | zero => simp [Wm_Wmi]
  | succ n ih =>
    calc Eh ^ n * Eh = (Wm * armsTurn ^ n * Wmi) * (Wm * armsTurn * Wmi) := by rw [ih, ← Eh_eq]
      _ = Wm * armsTurn ^ n * (Wmi * Wm) * armsTurn * Wmi := by simp only [mul_assoc]
      _ = Wm * armsTurn ^ (n + 1) * Wmi := by rw [Wmi_Wm, mul_one, pow_succ, mul_assoc Wm]
  
theorem Eh_pow_one (n : ℕ) : Eh ^ n = 1 ↔ armsTurn ^ n = 1 := by
  rw [Eh_pow]
  constructor
  · intro h
    calc armsTurn ^ n = (Wmi * Wm) * armsTurn ^ n * (Wmi * Wm) := by rw [Wmi_Wm]; simp
      _ = Wmi * (Wm * armsTurn ^ n * Wmi) * Wm := by simp only [mul_assoc]
      _ = 1 := by rw [h]; simp [Wmi_Wm]
  · intro h
    rw [h]; simp [Wm_Wmi]

/-- **The E8 part of the nine-turn has order exactly 30**, the order of the arms' turn it is
conjugate to. -/
theorem Eh_order : orderOf Eh = 30 := by
  rw [← arms_order]
  exact orderOf_eq_orderOf_iff.2 Eh_pow_one

/-- **The day's thirty has one cause.** Thirty nine-turns are the shift by `beta` on every
nine-vector; `beta` is fixed by the E8 part of the nine-turn, whose fixed integer vectors are the
multiples of `beta`; that E8 part is the arms' turn carried by 70 mirrors (it fixes `hVec` there);
the arms' turn is the product of three commuting turns of orders 2, 3, 5 and has order
`lcm 2 (lcm 3 5) = 30`. -/
theorem two_thirties :
    (∀ v : Fin 9 → ℤ, Physics.Stack.Turn.step9^[30] v = shiftBy Physics.Stack.Turn.beta v) ∧
      Eh *ᵥ Physics.Stack.Turn.beta = Physics.Stack.Turn.beta ∧
      Wmi * Eh * Wm = turn2 * turn3 * turn5 ∧ armsTurn *ᵥ hVec = hVec ∧
      orderOf turn2 = 2 ∧ orderOf turn3 = 3 ∧ orderOf turn5 = 5 ∧
      orderOf (turn2 * turn3 * turn5) = Nat.lcm 2 (Nat.lcm 3 5) ∧ orderOf Eh = 30 :=
  ⟨Physics.Stack.Turn.thirty_is_shift, Eh_beta, Eh_is_arms, armsTurn_h, arm_orders.1, arm_orders.2.1,
    arm_orders.2.2, by rw [lcm_235]; exact arms_order, Eh_order⟩

end Physics.Tick.TurnIsArms
