import Mathlib
import TopDown.Floor.MeetingCount

/-!
# Signed counts on bundles of wires: the event of two by wiring, the square by a pair grid, the two-slit count (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOT-310, BOT-311, BOT-312, BOT-313
**Shows:**
- `sc_append`, `sc_flip`: joining adds the counts; a NOT on every wire is the minus sign.
- `event_sum`, `event_diff`, `event_squares`, `event_length`: from bundles `A`, `B` the bundles `A ++ B` and `A ++ flip B` have counts `T + B` and `T − B`; the squares' sum doubles and (for bundles of `n` wires) each new bundle has `2 n` wires.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Bridge.SignedCounts

open TopDown.Floor.MeetingCount (sgn)

/-- The signed count of a bundle: noughts minus ones. -/
def sc (l : List Bool) : ℤ := (l.map sgn).sum

/-- A NOT on every wire. -/
def flip (l : List Bool) : List Bool := l.map not

@[simp] lemma sc_nil : sc [] = 0 := rfl

@[simp] lemma sc_cons (a : Bool) (l : List Bool) : sc (a :: l) = sgn a + sc l := by
  simp [sc]

/-- **Joining adds.** -/
theorem sc_append (A B : List Bool) : sc (A ++ B) = sc A + sc B := by
  simp [sc]

lemma sgn_not (a : Bool) : sgn (!a) = - sgn a := by
  cases a <;> simp [sgn]

/-- **A NOT on every wire is the minus sign.** -/
theorem sc_flip (A : List Bool) : sc (flip A) = - sc A := by
  induction A with
  | nil => simp [flip]
  | cons a A ih =>
    have : flip (a :: A) = (!a) :: flip A := rfl
    rw [this, sc_cons, sc_cons, ih, sgn_not]; ring

lemma flip_length (A : List Bool) : (flip A).length = A.length := by simp [flip]

lemma abs_sgn (a : Bool) : |sgn a| = 1 := by cases a <;> simp [sgn]

/-- A bundle of `n` wires holds counts between `−n` and `n`. -/
theorem sc_abs_le (A : List Bool) : |sc A| ≤ A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [sc_cons]
    calc |sgn a + sc A| ≤ |sgn a| + |sc A| := abs_add_le _ _
      _ ≤ 1 + A.length := by rw [abs_sgn]; linarith
      _ = ((a :: A).length : ℤ) := by simp; ring

/-! ## The event of two by wiring -/

theorem event_sum (A B : List Bool) : sc (A ++ B) = sc A + sc B := sc_append A B

theorem event_diff (A B : List Bool) : sc (A ++ flip B) = sc A - sc B := by
  rw [sc_append, sc_flip]; ring

/-- **The squares' sum doubles.** -/
theorem event_squares (A B : List Bool) :
    sc (A ++ B) ^ 2 + sc (A ++ flip B) ^ 2 = 2 * (sc A ^ 2 + sc B ^ 2) := by
  rw [event_sum, event_diff]; ring

/-- **The wires of a link double.** -/
theorem event_length {n : ℕ} (A B : List Bool) (hA : A.length = n) (hB : B.length = n) :
    (A ++ B).length = 2 * n ∧ (A ++ flip B).length = 2 * n := by
  simp [flip_length, hA, hB]; omega

theorem event_twice_first (A B : List Bool) :
    sc ((A ++ B) ++ (A ++ flip B)) = 2 * sc A := by
  rw [sc_append, event_sum, event_diff]; ring

theorem event_twice_second (A B : List Bool) :
    sc ((A ++ B) ++ flip (A ++ flip B)) = 2 * sc B := by
  rw [sc_append, sc_flip, event_sum, event_diff]; ring

lemma sc_replicate_false (n : ℕ) : sc (List.replicate n false) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, sc_cons, ih]; simp [sgn]; ring

/-- **The event of two on signed counts needs the wires to double**: no bundle of fewer than
`2 n` wires holds the sum of two bundles of `n` noughts. -/
theorem needs_doubling (n : ℕ) (C : List Bool) (hC : C.length < 2 * n) :
    sc C ≠ sc (List.replicate n false) + sc (List.replicate n false) := by
  intro h
  rw [sc_replicate_false] at h
  have h1 := sc_abs_le C
  have h2 : sc C ≤ |sc C| := le_abs_self _
  have h3 : (C.length : ℤ) < 2 * n := by exact_mod_cast hC
  linarith

/-! ## The pair grid: products and squares of counts -/

/-- The grid of two bundles: one gate `g` for every pair of wires. -/
def grid (g : Bool → Bool → Bool) (A B : List Bool) : List Bool :=
  A.flatMap (fun a => B.map (g a))

lemma grid_cons (g : Bool → Bool → Bool) (a : Bool) (A B : List Bool) :
    grid g (a :: A) B = B.map (g a) ++ grid g A B := by
  simp [grid]

theorem grid_length (g : Bool → Bool → Bool) (A B : List Bool) :
    (grid g A B).length = A.length * B.length := by
  induction A with
  | nil => simp [grid]
  | cons a A ih => rw [grid_cons, List.length_append, ih]; simp; ring

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

lemma sc_row_xor (a : Bool) (B : List Bool) : sc (B.map (xor a)) = sgn a * sc B := by
  induction B with
  | nil => simp
  | cons b B ih => rw [List.map_cons, sc_cons, sc_cons, ih, sgn_xor]; ring

/-- **Over the grid of all pairs the signed count is the product of the counts.** -/
theorem grid_xor (A B : List Bool) : sc (grid xor A B) = sc A * sc B := by
  induction A with
  | nil => simp [grid]
  | cons a A ih => rw [grid_cons, sc_append, sc_row_xor, ih, sc_cons]; ring

/-- **A bundle met with itself gives the square of its count.** -/
theorem grid_square (A : List Bool) : sc (grid xor A A) = sc A ^ 2 := by
  rw [grid_xor]; ring

/-- **The interference term is the cross grid.** -/
theorem grid_join (P Q : List Bool) :
    sc (grid xor (P ++ Q) (P ++ Q)) =
      sc (grid xor P P) + sc (grid xor Q Q) + 2 * sc (grid xor P Q) := by
  simp only [grid_xor, sc_append]; ring

/-- The signed count is the length less twice the ones. -/
theorem sc_eq_length_sub (A : List Bool) : sc A = A.length - 2 * (A.count true : ℤ) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [sc_cons, ih]
    cases a <;> simp [sgn] <;> ring

/-- **The pairs of wires that differ number twice noughts times ones.** With shares `α`, `ω` of
noughts and ones this is the share `2 α ω`, and the grid's count over its size is `1 − 4 α ω`. -/
theorem pairs_differ (A : List Bool) :
    ((grid xor A A).count true : ℤ) =
      2 * (A.count true : ℤ) * ((A.length : ℤ) - (A.count true : ℤ)) := by
  have h := grid_square A
  rw [sc_eq_length_sub, sc_eq_length_sub A, grid_length] at h
  push_cast at h
  linarith [h]

def norB (a b : Bool) : Bool := !(a || b)

lemma sc_row_nor (a : Bool) (B : List Bool) :
    2 * sc (B.map (norB a)) = B.length - sgn a * B.length - sc B - sgn a * sc B := by
  induction B with
  | nil => simp
  | cons b B ih =>
    rw [List.map_cons, sc_cons, sc_cons, mul_add, ih]
    cases a <;> cases b <;> simp [sgn, norB] <;> ring

/-- **The plain NOR over the grid, in signs**: a constant, minus the sum, minus the product. -/
theorem grid_nor (A B : List Bool) :
    2 * sc (grid norB A B) =
      A.length * B.length - B.length * sc A - A.length * sc B - sc A * sc B := by
  induction A with
  | nil => simp [grid]
  | cons a A ih =>
    rw [grid_cons, sc_append, mul_add, sc_row_nor, ih, sc_cons]
    simp only [List.length_cons]; push_cast; ring

/-! ## The two-slit count -/

/-- The bright port: the two paths joined. -/
def bright (P Q : List Bool) : List Bool := P ++ Q

/-- The dark port: the first path joined with the second through NOTs. -/
def dark (P Q : List Bool) : List Bool := P ++ flip Q

theorem bright_port (P Q : List Bool) :
    sc (grid xor (bright P Q) (bright P Q)) = (sc P + sc Q) ^ 2 := by
  rw [grid_square, bright, sc_append]

theorem dark_port (P Q : List Bool) :
    sc (grid xor (dark P Q) (dark P Q)) = (sc P - sc Q) ^ 2 := by
  rw [grid_square, dark, event_diff]

/-- **Both paths open**: the dark port's grid counts nothing, the bright port's four squares. -/
theorem two_slit_both (S V : List Bool) (hV : sc V = 0) :
    sc (grid xor (dark (S ++ V) (S ++ flip V)) (dark (S ++ V) (S ++ flip V))) = 0 ∧
    sc (grid xor (bright (S ++ V) (S ++ flip V)) (bright (S ++ V) (S ++ flip V))) =
      4 * sc S ^ 2 := by
  rw [dark_port, bright_port, event_sum, event_diff, hV]; constructor <;> ring

/-- **The second path closed** (any balanced bundle `Z` in its place): one square at each port. -/
theorem two_slit_one (S V Z : List Bool) (hV : sc V = 0) (hZ : sc Z = 0) :
    sc (grid xor (dark (S ++ V) Z) (dark (S ++ V) Z)) = sc S ^ 2 ∧
    sc (grid xor (bright (S ++ V) Z) (bright (S ++ V) Z)) = sc S ^ 2 := by
  rw [dark_port, bright_port, event_sum, hV, hZ]; constructor <;> ring

/-- **The first path closed**: the same. -/
theorem two_slit_other (S V Z : List Bool) (hV : sc V = 0) (hZ : sc Z = 0) :
    sc (grid xor (dark Z (S ++ flip V)) (dark Z (S ++ flip V))) = sc S ^ 2 ∧
    sc (grid xor (bright Z (S ++ flip V)) (bright Z (S ++ flip V))) = sc S ^ 2 := by
  rw [dark_port, bright_port, event_diff, hV, hZ]; constructor <;> ring

/-- **Both closed**: nothing at both ports. -/
theorem two_slit_none (Z Z' : List Bool) (hZ : sc Z = 0) (hZ' : sc Z' = 0) :
    sc (grid xor (dark Z Z') (dark Z Z')) = 0 ∧
    sc (grid xor (bright Z Z') (bright Z Z')) = 0 := by
  rw [dark_port, bright_port, hZ, hZ']; constructor <;> ring

/-- A bundle joined with its own NOT is nothing: a shutter, and a source of nothing. -/
theorem balanced_of_flip (W : List Bool) : sc (W ++ flip W) = 0 := by
  rw [event_diff]; ring

/-! ## Whole-number turns and padding -/

/-- A whole-number turn keeps the squares' sum up to `a² + b²`. -/
theorem turn_squares (a b T B : ℤ) :
    (a * T - b * B) ^ 2 + (b * T + a * B) ^ 2 = (a ^ 2 + b ^ 2) * (T ^ 2 + B ^ 2) := by ring

lemma nat_sq_eq_self_iff (x : ℤ) (hx : 0 ≤ x) : x ≤ x ^ 2 ∧ (x ^ 2 = x ↔ x ≤ 1) := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h; simp
  · have h1 : 1 ≤ x := h
    refine ⟨by nlinarith, ⟨fun e => ?_, fun e => ?_⟩⟩
    · nlinarith
    · have : x = 1 := le_antisymm e h1
      subst this; norm_num

/-- **No balanced wires need to be added exactly for the event of two and the trivial cases.** -/
theorem no_padding_iff (a b : ℤ) : |a| + |b| = a ^ 2 + b ^ 2 ↔ |a| ≤ 1 ∧ |b| ≤ 1 := by
  have ha := nat_sq_eq_self_iff |a| (abs_nonneg a)
  have hb := nat_sq_eq_self_iff |b| (abs_nonneg b)
  rw [sq_abs] at ha hb
  constructor
  · intro h
    have e1 : a ^ 2 = |a| := by linarith [ha.1, hb.1]
    have e2 : b ^ 2 = |b| := by linarith [ha.1, hb.1]
    exact ⟨ha.2.mp e1, hb.2.mp e2⟩
  · rintro ⟨h1, h2⟩
    rw [ha.2.mpr h1, hb.2.mpr h2]

end TopDown.Bridge.SignedCounts
