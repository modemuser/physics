import Physics.E8.Storeys

/-!
# Space tests part one: frames of wires (S1) and the second four (S7)

**Records:** CRY-017, CRY-018
**Shows:**
- `S1` (S1 of the plan): for `2 ≤ n ≤ 8`, a frame of `n` wires in storey `n` exists exactly at `n = 2, 5, 8`. `frame_one`: `n = 1` holds with no pair to check.
- `S7`: with `First4` the roots of nodes 2 to 5 and `Blind S` the roots pairing to nought with all of `S`: `First4` has 24 roots, lies in storey 5 (`first4_card`, `first4_in_storey_five`); `Blind First4` has 24 roots (`blind_card`); none lies in storey 6 or below, 6 in storey 7, 24 in storey 8, so by slab 0, 0, 0, 0, 0,.
**Does not show:**
- E8 and the order of its nodes (Bourbaki, as `E8Storeys`): the form of the diagram `pair v w = v ⬝ E8 w` on root coefficients; storey `n` = the roots using the first `n` nodes (`chain Set n`); "the first four" = the roots made by nodes 2, 3, 4, 5 (indices 1 to 4), the model's D4 that completes at storey 5.
**Rests on:** none (mathematics only)
-/

namespace Physics.E8.FirstFiveStoreys

open Physics.E8.Storeys Matrix

/-- Storey `n` (Ground's `Storey`): the roots of E8 that use only the first `n` nodes. -/
abbrev Storey (n : ℕ) : Set (Fin 8 → ℤ) := towerSet n

/-- The diagram's form on root coefficients: `pair v w = v ⬝ (E8 w)`. -/
def pair (v w : Fin 8 → ℤ) : ℤ := v ⬝ᵥ (E8 *ᵥ w)

theorem E8_symm : E8ᵀ = E8 := by decide +kernel

theorem pair_comm (v w : Fin 8 → ℤ) : pair v w = pair w v := by
  unfold pair
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, E8_symm, dotProduct_comm]

theorem pair_add_left (a b c : Fin 8 → ℤ) : pair (a + b) c = pair a c + pair b c := by
  simp [pair, add_dotProduct]

theorem pair_add_right (a b c : Fin 8 → ℤ) : pair c (a + b) = pair c a + pair c b := by
  simp [pair, Matrix.mulVec_add, dotProduct_add]

theorem pair_smul_left (k : ℤ) (a c : Fin 8 → ℤ) : pair (k • a) c = k * pair a c := by
  rw [pair, smul_dotProduct, smul_eq_mul]; rfl

theorem pair_smul_right (k : ℤ) (a c : Fin 8 → ℤ) : pair c (k • a) = k * pair c a := by
  rw [pair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl

/-- Every root has square 2 (finite check over the 240). -/
theorem pair_self_root {v : Fin 8 → ℤ} (hv : IsRoot E8 v) : pair v v = 2 := by
  have key : ∀ w ∈ rootList (k := 8) P8, pair w w = 2 := by decide +kernel
  exact key v (cert8.mem_rootList.1 hv)

/-! ## A frame of wires -/

/-- A frame of `n` wires in storey `n`, the wires stored doubled (`u i = 2 w_i`). -/
def IsFrame (n : ℕ) (u : Fin n → Fin 8 → ℤ) : Prop :=
  (∀ i, u i ≠ 0) ∧ (∀ i j, i ≠ j → pair (u i) (u j) = 0) ∧
    ∀ i j, i ≠ j → ∀ s : ℤ, (s = 1 ∨ s = -1) → ∃ r ∈ Storey n, (2 : ℤ) • r = u i + s • u j

/-- Some frame of `n` wires exists in storey `n`. -/
def HasFrame (n : ℕ) : Prop := ∃ u : Fin n → Fin 8 → ℤ, IsFrame n u

/-- A certificate for a frame: all conditions as decidable statements about lists. -/
theorem frame_of_cert (n : ℕ) (u : Fin n → Fin 8 → ℤ) (h0 : ∀ i, u i ≠ 0)
    (ho : ∀ i j, i ≠ j → pair (u i) (u j) = 0)
    (hr : ∀ i j, i ≠ j → ∀ s ∈ [(1 : ℤ), -1],
      (∀ k, (u i k + s * u j k) % 2 = 0) ∧
      (fun k => (u i k + s * u j k) / 2) ∈ rootList (k := 8) P8 ∧
      ∀ k : Fin 8, n ≤ (k : ℕ) → (u i k + s * u j k) / 2 = 0) : IsFrame n u := by
  refine ⟨h0, ho, fun i j hij s hs => ?_⟩
  have hs' : s ∈ [(1 : ℤ), -1] := by rcases hs with rfl | rfl <;> simp
  obtain ⟨hev, hmem, hsupp⟩ := hr i j hij s hs'
  refine ⟨fun k => (u i k + s * u j k) / 2, ⟨cert8.mem_rootList.2 hmem, hsupp⟩, ?_⟩
  ext k
  have := hev k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  omega

/-- One wire: no pair to check. -/
theorem frame_one : HasFrame 1 := by
  refine ⟨![![2, 0, 0, 0, 0, 0, 0, 0]], ?_⟩
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

/-- A frame of two wires in storey 2: `w = (α₁ ± α₂)/2`. -/
theorem frame_two : HasFrame 2 := by
  refine ⟨![![-1, -1, 0, 0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0, 0, 0, 0]], ?_⟩
  exact frame_of_cert 2 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A frame of five wires in storey 5 (the five wires of D5). -/
theorem frame_five : HasFrame 5 := by
  refine ⟨![![-2, -1, -2, -2, -1, 0, 0, 0], ![0, -1, -2, -2, -1, 0, 0, 0],
    ![0, -1, 0, -2, -1, 0, 0, 0], ![0, -1, 0, 0, -1, 0, 0, 0], ![0, -1, 0, 0, 1, 0, 0, 0]], ?_⟩
  exact frame_of_cert 5 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A frame of eight wires in storey 8 (the roof): the eight wires of D8 inside E8. -/
theorem frame_eight : HasFrame 8 := by
  refine ⟨![![-4, -5, -7, -10, -8, -6, -4, -2], ![0, -1, -1, -2, -2, -2, -2, -2],
    ![0, -1, -1, -2, -2, -2, -2, 0], ![0, -1, -1, -2, -2, -2, 0, 0],
    ![0, -1, -1, -2, -2, 0, 0, 0], ![0, -1, -1, -2, 0, 0, 0, 0], ![0, -1, -1, 0, 0, 0, 0, 0],
    ![0, -1, 1, 0, 0, 0, 0, 0]], ?_⟩
  exact frame_of_cert 8 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The wires of a frame lie in the storey: no coefficient beyond node `n`. -/
theorem frame_supp {n : ℕ} (hn : 2 ≤ n) {u : Fin n → Fin 8 → ℤ} (hf : IsFrame n u) (i : Fin n)
    (k : Fin 8) (hk : n ≤ (k : ℕ)) : u i k = 0 := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨r, hr, hr2⟩ := hf.2.2 i j hj.symm 1 (Or.inl rfl)
  obtain ⟨r', hr', hr2'⟩ := hf.2.2 i j hj.symm (-1) (Or.inr rfl)
  have h1 := congrFun hr2 k
  have h2 := congrFun hr2' k
  have h3 := hr.2 k hk
  have h4 := hr'.2 k hk
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1 h2
  omega

/-- For three or more wires each wire has square 4 (doubled), i.e. `w_i` has square 1. -/
theorem frame_norm {n : ℕ} (hn : 3 ≤ n) {u : Fin n → Fin 8 → ℤ} (hf : IsFrame n u) (i : Fin n) :
    pair (u i) (u i) = 4 := by
  have key : ∀ a b : Fin n, a ≠ b → pair (u a) (u a) + pair (u b) (u b) = 8 := by
    intro a b hab
    obtain ⟨r, hr, h2⟩ := hf.2.2 a b hab 1 (Or.inl rfl)
    have hrr := pair_self_root hr.1
    have h3 : pair (u a + u b) (u a + u b) = 8 := by
      have : u a + u b = (2 : ℤ) • r := by rw [h2]; simp
      rw [this, pair_smul_left, pair_smul_right, hrr]; norm_num
    rw [pair_add_left, pair_add_right, pair_add_right, hf.2.1 a b hab, hf.2.1 b a hab.symm] at h3
    omega
  have h3 : ∃ j l : Fin n, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
    by_cases h0 : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by intro h; simp [Fin.ext_iff] at h; omega,
        by intro h; simp [Fin.ext_iff] at h; omega, by intro h; simp [Fin.ext_iff] at h⟩
    · by_cases h1 : (i : ℕ) = 1
      · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by intro h; simp [Fin.ext_iff] at h; omega,
          by intro h; simp [Fin.ext_iff] at h; omega, by intro h; simp [Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h; omega,
          by intro h; simp [Fin.ext_iff] at h; omega, by intro h; simp [Fin.ext_iff] at h⟩
  obtain ⟨j, l, hij, hil, hjl⟩ := h3
  have a1 := key i j hij
  have a2 := key i l hil
  have a3 := key j l hjl
  omega

/-! ## From a frame to a determinant -/

/-- Sums over `Fin 8` of something that vanishes from node `n` on are sums over `Fin n`. -/
theorem sum_cast (n : ℕ) (h : n ≤ 8) (g : Fin 8 → ℤ) (hg : ∀ a : Fin 8, n ≤ (a : ℕ) → g a = 0) :
    ∑ a, g a = ∑ i : Fin n, g (Fin.castLE h i) := by
  have e1 : ∑ i : Fin n, g (Fin.castLE h i) = ∑ x ∈ Finset.univ.map (Fin.castLEEmb h), g x := by
    rw [Finset.sum_map]; rfl
  rw [e1]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  apply hg
  by_contra hlt
  push_neg at hlt
  apply hx
  rw [Finset.mem_map]
  exact ⟨⟨x, hlt⟩, Finset.mem_univ _, by ext; simp⟩

/-- The form on two vectors of storey `n` is the storey's Cartan matrix on their coordinates. -/
theorem pair_eq (n : ℕ) (h : n ≤ 8) (u v : Fin 8 → ℤ) (hu : ∀ a : Fin 8, n ≤ (a : ℕ) → u a = 0)
    (hv : ∀ a : Fin 8, n ≤ (a : ℕ) → v a = 0) :
    pair u v = ∑ i : Fin n, ∑ j : Fin n,
      u (Fin.castLE h i) * storey n h i j * v (Fin.castLE h j) := by
  have e1 : pair u v = ∑ a, u a * ∑ b, E8 a b * v b := by
    simp [pair, dotProduct, Matrix.mulVec]
  rw [e1, sum_cast n h _ (fun a ha => by rw [hu a ha]; simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_cast n h _ (fun a ha => by rw [hv a ha]; simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [storey, Matrix.submatrix_apply]
  ring

/-- The wires of a frame as a matrix in the storey's own coordinates. -/
def Umat (n : ℕ) (h : n ≤ 8) (u : Fin n → Fin 8 → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => u i (Fin.castLE h j)

/-- **A frame gives `det(U)² · det G = 4ⁿ`** (three or more wires). -/
theorem frame_det {n : ℕ} (h : n ≤ 8) (h3 : 3 ≤ n) {u : Fin n → Fin 8 → ℤ} (hf : IsFrame n u) :
    ∃ k : ℤ, k ^ 2 * (storey n h).det = 4 ^ n := by
  have hm : Umat n h u * storey n h * (Umat n h u)ᵀ = (4 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i l
    have hp := pair_eq n h (u i) (u l) (fun a ha => frame_supp (by omega) hf i a ha)
      (fun a ha => frame_supp (by omega) hf l a ha)
    have e : (Umat n h u * storey n h * (Umat n h u)ᵀ) i l = pair (u i) (u l) := by
      rw [hp]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Umat, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [e]
    by_cases hil : i = l
    · subst hil
      simp [frame_norm h3 hf i]
    · simp [Matrix.one_apply_ne hil, hf.2.1 i l hil]
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one] at hd
  simp only [Fintype.card_fin, mul_one] at hd
  exact ⟨(Umat n h u).det, by linarith⟩

/-- A certificate for a determinant: `P` and `Pi` are inverse integer matrices and `P G` is upper
triangular, so `det G` is plus or minus the product of the diagonal. -/
theorem det_cert {n : ℕ} (G P Pi T : Matrix (Fin n) (Fin n) ℤ) (hP : P * Pi = 1)
    (hT : P * G = T) (htri : ∀ i j : Fin n, j < i → T i j = 0) :
    G.det = ∏ i, T i i ∨ G.det = -∏ i, T i i := by
  have h1 : P.det * Pi.det = 1 := by rw [← Matrix.det_mul, hP, Matrix.det_one]
  have h2 : P.det * G.det = ∏ i, T i i := by
    rw [← Matrix.det_mul, hT]
    exact Matrix.det_of_upperTriangular (fun i j h => htri i j h)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
  · left; rw [h] at h2; linarith
  · right; rw [h] at h2; linarith

def Gthree : Matrix (Fin 3) (Fin 3) ℤ := !![2, 0, -1; 0, 2, 0; -1, 0, 2]
def Pthree : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 1, 0; -1, 0, -2]
def Pithree : Matrix (Fin 3) (Fin 3) ℤ := !![-2, 0, -1; 0, 1, 0; 1, 0, 0]
def Tthree : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if j < i then 0 else (!![-1, 0, 2; 0, 2, 0; 0, 0, -3] : Matrix (Fin 3) (Fin 3) ℤ) i j

/-- The determinant of storey 3 is plus or minus 6. -/
theorem det_three : (storey 3 (by norm_num)).det = 6 ∨ (storey 3 (by norm_num)).det = -6 := by
  have hG : storey 3 (by norm_num) = Gthree := by decide +kernel
  have h := det_cert Gthree Pthree Pithree Tthree (by decide +kernel) (by decide +kernel)
    (fun i j hij => by simp [Tthree, hij])
  have hc : ∏ i, Tthree i i = 6 := by decide +kernel
  rw [hc] at h
  rw [hG]
  exact h

def Gfour : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, -1, 0; 0, 2, 0, -1; -1, 0, 2, -1; 0, -1, -1, 2]
def Pfour : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 1; -1, -2, -2, -4; 2, 3, 4, 6]
def Pifour : Matrix (Fin 4) (Fin 4) ℤ := !![-2, 0, 3, 2; 0, -2, -2, -1; 1, 0, 0, 0; 0, 1, 0, 0]
def Tfour : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if j < i then 0 else (!![-1, 0, 2, -1; 0, -1, -1, 2; 0, 0, 1, -4; 0, 0, 0, 5] : Matrix (Fin 4) (Fin 4) ℤ) i j

/-- The determinant of storey 4 is plus or minus 5. -/
theorem det_four : (storey 4 (by norm_num)).det = 5 ∨ (storey 4 (by norm_num)).det = -5 := by
  have hG : storey 4 (by norm_num) = Gfour := by decide +kernel
  have h := det_cert Gfour Pfour Pifour Tfour (by decide +kernel) (by decide +kernel)
    (fun i j hij => by simp [Tfour, hij])
  have hc : ∏ i, Tfour i i = 5 := by decide +kernel
  rw [hc] at h
  rw [hG]
  exact h

def Gsix : Matrix (Fin 6) (Fin 6) ℤ := !![2, 0, -1, 0, 0, 0; 0, 2, 0, -1, 0, 0; -1, 0, 2, -1, 0, 0; 0, -1, -1, 2, -1, 0; 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, -1, 2]
def Psix : Matrix (Fin 6) (Fin 6) ℤ := !![0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0; -1, -2, -2, -4, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1; 2, 3, 4, 6, 5, 4]
def Pisix : Matrix (Fin 6) (Fin 6) ℤ := !![-2, 0, 3, -10, -8, 2; 0, -2, -2, 5, 4, -1; 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0]
def Tsix : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if j < i then 0 else (!![-1, 0, 2, -1, 0, 0; 0, -1, -1, 2, -1, 0; 0, 0, 1, -4, 4, 0; 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, -1, 2; 0, 0, 0, 0, 0, 3] : Matrix (Fin 6) (Fin 6) ℤ) i j

/-- The determinant of storey 6 is plus or minus 3. -/
theorem det_six : (storey 6 (by norm_num)).det = 3 ∨ (storey 6 (by norm_num)).det = -3 := by
  have hG : storey 6 (by norm_num) = Gsix := by decide +kernel
  have h := det_cert Gsix Psix Pisix Tsix (by decide +kernel) (by decide +kernel)
    (fun i j hij => by simp [Tsix, hij])
  have hc : ∏ i, Tsix i i = 3 := by decide +kernel
  rw [hc] at h
  rw [hG]
  exact h

def Gseven : Matrix (Fin 7) (Fin 7) ℤ := !![2, 0, -1, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0; 0, -1, -1, 2, -1, 0, 0; 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, -1, 2]
def Pseven : Matrix (Fin 7) (Fin 7) ℤ := !![0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; -1, -2, -2, -4, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1; -2, -3, -4, -6, -5, -4, -3]
def Piseven : Matrix (Fin 7) (Fin 7) ℤ := !![-2, 0, 3, -10, -8, -6, -2; 0, -2, -2, 5, 4, 3, 1; 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1, 0]
def Tseven : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => if j < i then 0 else (!![-1, 0, 2, -1, 0, 0, 0; 0, -1, -1, 2, -1, 0, 0; 0, 0, 1, -4, 4, 0, 0; 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, -1, 2; 0, 0, 0, 0, 0, 0, -2] : Matrix (Fin 7) (Fin 7) ℤ) i j

/-- The determinant of storey 7 is plus or minus 2. -/
theorem det_seven : (storey 7 (by norm_num)).det = 2 ∨ (storey 7 (by norm_num)).det = -2 := by
  have hG : storey 7 (by norm_num) = Gseven := by decide +kernel
  have h := det_cert Gseven Pseven Piseven Tseven (by decide +kernel) (by decide +kernel)
    (fun i j hij => by simp [Tseven, hij])
  have hc : ∏ i, Tseven i i = 2 := by decide +kernel
  rw [hc] at h
  rw [hG]
  exact h


theorem no_frame_three : ¬ HasFrame 3 := by
  rintro ⟨u, hu⟩
  obtain ⟨k, hk⟩ := frame_det (by norm_num) le_rfl hu
  rcases det_three with h | h <;> rw [h] at hk <;> norm_num at hk <;>
    generalize k ^ 2 = m at hk <;> omega

theorem no_frame_four : ¬ HasFrame 4 := by
  rintro ⟨u, hu⟩
  obtain ⟨k, hk⟩ := frame_det (by norm_num) (by norm_num) hu
  rcases det_four with h | h <;> rw [h] at hk <;> norm_num at hk <;>
    generalize k ^ 2 = m at hk <;> omega

theorem no_frame_six : ¬ HasFrame 6 := by
  rintro ⟨u, hu⟩
  obtain ⟨k, hk⟩ := frame_det (by norm_num) (by norm_num) hu
  rcases det_six with h | h <;> rw [h] at hk <;> norm_num at hk <;>
    generalize k ^ 2 = m at hk <;> omega

/-- **No frame of seven wires in storey 7** (E7 contains no D7): `2 k² = 16384` has no solution. -/
theorem no_frame_seven : ¬ HasFrame 7 := by
  rintro ⟨u, hu⟩
  obtain ⟨k, hk⟩ := frame_det (by norm_num) (by norm_num) hu
  rcases det_seven with h | h
  · rw [h] at hk
    norm_num at hk
    have h1 : |k| ^ 2 = 8192 := by rw [sq_abs]; omega
    have h2 : |k| ≤ 90 ∨ 91 ≤ |k| := by omega
    rcases h2 with h2 | h2 <;> nlinarith [abs_nonneg k]
  · rw [h] at hk
    nlinarith [sq_nonneg k]

/-- **S1.** For `2 ≤ n ≤ 8`, a frame of `n` wires fits storey `n` exactly at `n = 2, 5, 8`. -/
theorem S1 (n : ℕ) (h2 : 2 ≤ n) (h8 : n ≤ 8) : HasFrame n ↔ (n = 2 ∨ n = 5 ∨ n = 8) := by
  interval_cases n
  · simp [frame_two]
  · simp [no_frame_three]
  · simp [no_frame_four]
  · simp [frame_five]
  · simp [no_frame_six]
  · simp [no_frame_seven]
  · simp [frame_eight]

/-! ## S7: the first four and its blind four -/

/-- The first four: the roots made by nodes 2 to 5 (indices 1 to 4); it completes at storey 5. -/
def First4 : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0}

/-- The roots that pair to nought with every root of `S`. -/
def Blind (S : Set (Fin 8 → ℤ)) : Set (Fin 8 → ℤ) := {v | IsRoot E8 v ∧ ∀ r ∈ S, pair v r = 0}

/-- The first four as a list. -/
def first4L : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun v => decide (v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0)

/-- The blind four as a list. -/
def blindL : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun v => decide (∀ r ∈ first4L, pair v r = 0)

theorem mem_first4L (v : Fin 8 → ℤ) : v ∈ first4L ↔ v ∈ First4 := by
  simp only [first4L, List.mem_filter, decide_eq_true_eq, First4, Set.mem_setOf_eq,
    ← cert8.mem_rootList]

theorem mem_blindL (v : Fin 8 → ℤ) : v ∈ blindL ↔ v ∈ Blind First4 := by
  simp only [blindL, List.mem_filter, decide_eq_true_eq, Blind, Set.mem_setOf_eq,
    ← cert8.mem_rootList, mem_first4L]

/-- The first four lies in storey 5. -/
theorem first4_in_storey_five : First4 ⊆ Storey 5 := by
  rintro v ⟨hv, h0, h5, h6, h7⟩
  refine ⟨hv, fun j hj => ?_⟩
  fin_cases j <;> simp_all

/-- The first four has 24 roots. -/
theorem first4_card : First4.ncard = 24 := by
  have := cert8.ncard_filter (fun v => v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0)
  rw [show First4 = {v | IsRoot E8 v ∧ (v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0)} from rfl, this]
  decide +kernel

theorem blind_eq : Blind First4 = {v | IsRoot E8 v ∧ ∀ r ∈ first4L, pair v r = 0} := by
  ext v
  simp only [Blind, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun r hr => h r ((mem_first4L r).1 hr)⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun r hr => h r ((mem_first4L r).2 hr)⟩

/-- **The blind set of the first four has 24 roots.** -/
theorem blind_card : (Blind First4).ncard = 24 := by
  rw [blind_eq, cert8.ncard_filter (fun v => ∀ r ∈ first4L, pair v r = 0)]
  decide +kernel

theorem blind_inter (m : ℕ) : Blind First4 ∩ towerSet m =
    {v | IsRoot E8 v ∧ ((∀ r ∈ first4L, pair v r = 0) ∧
      ∀ j : Fin 8, m ≤ (j : ℕ) → v j = 0)} := by
  ext v
  rw [blind_eq]
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, towerSet, supp]
  tauto

/-- **None of the blind roots lies below storey 7, 6 lie in storey 7, all 24 at the roof.** -/
theorem blind_in_storey (m : ℕ) (hm : m ≤ 8) :
    (Blind First4 ∩ towerSet m).ncard = [0, 0, 0, 0, 0, 0, 0, 6, 24].getD m 0 := by
  rw [blind_inter, cert8.ncard_filter (fun v => (∀ r ∈ first4L, pair v r = 0) ∧
      ∀ j : Fin 8, m ≤ (j : ℕ) → v j = 0)]
  interval_cases m <;> decide +kernel

theorem blind_slab (m n : ℕ) (h : n = m + 1) :
    Blind First4 ∩ slab n = (Blind First4 ∩ towerSet n) \ (Blind First4 ∩ towerSet m) := by
  subst h
  ext v
  simp only [slab, Nat.add_sub_cancel, Set.mem_inter_iff, Set.mem_diff]
  tauto

theorem blind_in_slab_seven : (Blind First4 ∩ slab 7).ncard = 6 := by
  have h := Set.ncard_sdiff (Set.inter_subset_inter_right (Blind First4)
    (towerSet_mono (show 6 ≤ 7 by norm_num)))
    ((towerSet_finite 6).subset Set.inter_subset_right)
  rw [blind_slab 6 7 rfl, h]
  have a := blind_in_storey 7 (by norm_num)
  have b := blind_in_storey 6 (by norm_num)
  simp at a b
  omega

theorem blind_in_slab_eight : (Blind First4 ∩ slab 8).ncard = 18 := by
  have h := Set.ncard_sdiff (Set.inter_subset_inter_right (Blind First4)
    (towerSet_mono (show 7 ≤ 8 by norm_num)))
    ((towerSet_finite 7).subset Set.inter_subset_right)
  rw [blind_slab 7 8 rfl, h]
  have a := blind_in_storey 8 (by norm_num)
  have b := blind_in_storey 7 (by norm_num)
  simp at a b
  omega

/-- Four blind roots: `-θ` (the closing node's root), nodes 8 and 7, and one more. -/
def b0 : Fin 8 → ℤ := ![-2, -3, -4, -6, -5, -4, -3, -2]
def b1 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]
def b2 : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 0]
def b3 : Fin 8 → ℤ := ![0, 1, 1, 2, 2, 2, 1, 0]

/-- **The blind four is a D4.** Four of its roots have the Cartan matrix of D4 (centre `b1`) and
every root of it is an integer combination of those four with coefficients in -2 to 2. -/
theorem second_four_is_D4 :
    (b0 ∈ Blind First4 ∧ b1 ∈ Blind First4 ∧ b2 ∈ Blind First4 ∧ b3 ∈ Blind First4) ∧
    (![![pair b0 b0, pair b0 b1, pair b0 b2, pair b0 b3],
       ![pair b1 b0, pair b1 b1, pair b1 b2, pair b1 b3],
       ![pair b2 b0, pair b2 b1, pair b2 b2, pair b2 b3],
       ![pair b3 b0, pair b3 b1, pair b3 b2, pair b3 b3]] : Matrix (Fin 4) (Fin 4) ℤ) =
      ![![2, -1, 0, 0], ![-1, 2, -1, -1], ![0, -1, 2, 0], ![0, -1, 0, 2]] ∧
    (∀ v ∈ Blind First4, ∃ c0 ∈ [(-2 : ℤ), -1, 0, 1, 2], ∃ c1 ∈ [(-2 : ℤ), -1, 0, 1, 2],
      ∃ c2 ∈ [(-2 : ℤ), -1, 0, 1, 2], ∃ c3 ∈ [(-2 : ℤ), -1, 0, 1, 2],
      v = c0 • b0 + c1 • b1 + c2 • b2 + c3 • b3) := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · have key : b0 ∈ blindL ∧ b1 ∈ blindL ∧ b2 ∈ blindL ∧ b3 ∈ blindL := by decide +kernel
    exact ⟨(mem_blindL _).1 key.1, (mem_blindL _).1 key.2.1, (mem_blindL _).1 key.2.2.1,
      (mem_blindL _).1 key.2.2.2⟩
  · have key : ∀ v ∈ blindL, ∃ c0 ∈ [(-2 : ℤ), -1, 0, 1, 2], ∃ c1 ∈ [(-2 : ℤ), -1, 0, 1, 2],
        ∃ c2 ∈ [(-2 : ℤ), -1, 0, 1, 2], ∃ c3 ∈ [(-2 : ℤ), -1, 0, 1, 2],
        v = c0 • b0 + c1 • b1 + c2 • b2 + c3 • b3 := by decide +kernel
    intro v hv
    exact key v ((mem_blindL v).2 hv)

/-- **The two fours are each other's blind set**: the roots blind to the whole blind four are the
first four again. -/
theorem blind_blind : Blind (Blind First4) = First4 := by
  have key : ∀ v ∈ rootList (k := 8) P8, (∀ r ∈ blindL, pair v r = 0) ↔
      (v 0 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0) := by decide +kernel
  ext v
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, (key v (cert8.mem_rootList.1 hv)).1 fun r hr => h r ((mem_blindL r).1 hr)⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun r hr => ?_⟩
    exact ((key v (cert8.mem_rootList.1 hv)).2 h) r ((mem_blindL r).2 hr)

end Physics.E8.FirstFiveStoreys
