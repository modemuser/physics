import Mathlib

/-!
# A meeting of two sign patterns gives a count, not an amount (BOT-259) (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-278
**Shows:**
- `sum_eq`: the sum of `sign (a i) * sign (b i)` is `n - 2 d`, `d` the Hamming distance.
- `sum_parity`, `sum_bounds`: it has the parity of `n` and lies between `-n` and `n`.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Floor.MeetingCount

/-- A bit as a sign: nought `+1`, one `-1`. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- The Hamming distance of two patterns. -/
def ham {n : ℕ} (a b : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i => a i ≠ b i)).card

/-- The meeting of two sign patterns: the sum over places of the products. -/
def count {n : ℕ} (a b : Fin n → Bool) : ℤ := ∑ i, sgn (a i) * sgn (b i)

lemma term (x y : Bool) : sgn x * sgn y = 1 - 2 * (if x ≠ y then 1 else 0) := by
  cases x <;> cases y <;> simp [sgn]

/-- **The count is `n` minus twice the distance.** -/
theorem sum_eq {n : ℕ} (a b : Fin n → Bool) : count a b = n - 2 * (ham a b : ℤ) := by
  unfold count ham
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

lemma ham_le {n : ℕ} (a b : Fin n → Bool) : ham a b ≤ n := by
  unfold ham
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem sum_parity {n : ℕ} (a b : Fin n → Bool) : ∃ k : ℤ, count a b = n - 2 * k :=
  ⟨ham a b, sum_eq a b⟩

theorem sum_bounds {n : ℕ} (a b : Fin n → Bool) : -(n : ℤ) ≤ count a b ∧ count a b ≤ n := by
  have := ham_le a b
  rw [sum_eq]; constructor <;> omega

theorem sum_eq_n_iff {n : ℕ} (a b : Fin n → Bool) : count a b = n ↔ a = b := by
  rw [sum_eq]
  have : ham a b = 0 ↔ a = b := by
    unfold ham
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h; funext i; by_contra hne; exact h (Finset.mem_univ i) hne
    · intro h i _; simp [h]
  constructor
  · intro h; exact this.mp (by omega)
  · intro h; have := this.mpr h; omega

theorem sum_eq_neg_n_iff {n : ℕ} (a b : Fin n → Bool) :
    count a b = -(n : ℤ) ↔ b = fun i => !(a i) := by
  rw [sum_eq]
  have : ham a b = n ↔ b = fun i => !(a i) := by
    unfold ham
    constructor
    · intro h
      have hu : (Finset.univ.filter (fun i => a i ≠ b i)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using h)
      funext i
      have : i ∈ Finset.univ.filter (fun i => a i ≠ b i) := by rw [hu]; exact Finset.mem_univ i
      have := (Finset.mem_filter.mp this).2
      cases ha : a i <;> cases hb : b i <;> simp_all
    · intro h
      have hu : (Finset.univ.filter (fun i => a i ≠ b i)) = Finset.univ := by
        apply Finset.eq_univ_of_forall; intro i
        simp [h]
      rw [hu]; simp
  constructor
  · intro h; exact this.mp (by omega)
  · intro h; have := this.mpr h; omega

/-! ### In gates: XNOR from NORs only -/

/-- The NOR gate. -/
def nor (x y : Bool) : Bool := !(x || y)

/-- XNOR built from four NORs. -/
def xnorN (x y : Bool) : Bool :=
  nor (nor x (nor x y)) (nor y (nor x y))

theorem xnor_eq_nor : ∀ x y : Bool, xnorN x y = (x == y) := by decide

/-- The agreement at one place is the NOR-built XNOR. -/
theorem agree_xnor {n : ℕ} (a b : Fin n → Bool) :
    (Finset.univ.filter (fun i => xnorN (a i) (b i) = true)).card + ham a b = n := by
  unfold ham
  have h : (Finset.univ.filter (fun i => xnorN (a i) (b i) = true)) =
      Finset.univ.filter (fun i => ¬ (a i ≠ b i)) := by
    apply Finset.filter_congr; intro i _
    rw [xnor_eq_nor]; simp
  rw [h, add_comm, Finset.card_filter_add_card_filter_not]
  simp

/-- The count is twice the number of ones on the XNOR wires, minus `n`. -/
theorem sum_eq_agree {n : ℕ} (a b : Fin n → Bool) :
    count a b = 2 * ((Finset.univ.filter (fun i => xnorN (a i) (b i) = true)).card : ℤ) - n := by
  have := agree_xnor a b
  rw [sum_eq]; omega

/-! ### Means are fractions -/

theorem mean_eq {n : ℕ} (hn : 0 < n) (a b : Fin n → Bool) :
    (count a b : ℚ) / n = 1 - 2 * (ham a b : ℚ) / n := by
  rw [sum_eq]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp

theorem mean_fraction {n : ℕ} (_hn : 0 < n) (a b : Fin n → Bool) :
    ∃ k : ℤ, (count a b : ℚ) / n = k / n := ⟨count a b, rfl⟩

/-! ### What it is not: no phase -/

theorem count_symm {n : ℕ} (a b : Fin n → Bool) : count a b = count b a := by
  unfold count; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem count_is_real {n : ℕ} (a b : Fin n → Bool) : ∃ m : ℤ, count a b = m := ⟨_, rfl⟩

/-! ### Two patterns a side: where a phase can appear -/

/-- Real part of the meeting of `(K, P)` with `(K', P')`: `K.K' + P.P'`. -/
def re {n : ℕ} (K P K' P' : Fin n → Bool) : ℤ := count K K' + count P P'

/-- Imaginary part: `K.P' - P.K'`. -/
def im {n : ℕ} (K P K' P' : Fin n → Bool) : ℤ := count K P' - count P K'

theorem re_swap {n : ℕ} (K P K' P' : Fin n → Bool) : re K' P' K P = re K P K' P' := by
  unfold re; rw [count_symm K' K, count_symm P' P]

theorem im_swap {n : ℕ} (K P K' P' : Fin n → Bool) : im K' P' K P = -im K P K' P' := by
  unfold im; rw [count_symm K' P, count_symm P' K]; ring

/-- A phase: with `n = 1`, `K = 0, P = 0` against `K' = 0, P' = 1` the imaginary count is `-2`. -/
theorem im_example :
    im (n := 1) (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => true) = -2 := by
  decide

/-- **Brahmagupta's identity** (any integers). -/
theorem brahmagupta (k p k' p' : ℤ) :
    (k * k' + p * p') ^ 2 + (k * p' - p * k') ^ 2 = (k ^ 2 + p ^ 2) * (k' ^ 2 + p' ^ 2) := by ring

/-- Place by place, with signs, the squares of the two counts add to `2 * 2 = 4`. -/
theorem placewise_norm (x y x' y' : Bool) :
    (sgn x * sgn x' + sgn y * sgn y') ^ 2 + (sgn x * sgn y' - sgn y * sgn x') ^ 2 = 4 := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> decide

/-- **For sums, only an inequality**: `re^2 + im^2 <= 4 n^2` (Cauchy-Schwarz over the places). -/
theorem norm_sum_le {n : ℕ} (K P K' P' : Fin n → Bool) :
    re K P K' P' ^ 2 + im K P K' P' ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by
  have hr : re K P K' P' = ∑ i, (sgn (K i) * sgn (K' i) + sgn (P i) * sgn (P' i)) := by
    unfold re count; rw [← Finset.sum_add_distrib]
  have hi : im K P K' P' = ∑ i, (sgn (K i) * sgn (P' i) - sgn (P i) * sgn (K' i)) := by
    unfold im count; rw [← Finset.sum_sub_distrib]
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => sgn (K i) * sgn (K' i) + sgn (P i) * sgn (P' i))
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => sgn (K i) * sgn (P' i) - sgn (P i) * sgn (K' i))
  have h3 : ∑ i, ((sgn (K i) * sgn (K' i) + sgn (P i) * sgn (P' i)) ^ 2
      + (sgn (K i) * sgn (P' i) - sgn (P i) * sgn (K' i)) ^ 2) = 4 * n := by
    rw [Finset.sum_congr rfl (fun i _ => placewise_norm (K i) (P i) (K' i) (P' i))]
    simp; ring
  rw [Finset.sum_add_distrib] at h3
  rw [hr, hi]
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  nlinarith

/-- The inequality is strict in general: `n = 2`, `z = (1+i, 1+i)`, `w = (1+i, 1-i)`. -/
theorem norm_sum_strict :
    ∃ K P K' P' : Fin 2 → Bool,
      re K P K' P' ^ 2 + im K P K' P' ^ 2 < 4 * ((2 : ℕ) : ℤ) ^ 2 :=
  ⟨fun _ => false, fun _ => false, fun _ => false, fun i => decide (i = 1), by decide⟩

end TopDown.Floor.MeetingCount
