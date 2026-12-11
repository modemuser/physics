# generates Physics/Masses/DayVolume.lean from exact python data (same coordinates as the Lean files)
from lib import *
n_ = sp.symbols('n')
out = []
def w(s=""): out.append(s)
def lm(M): return lean_mat(M)

def cert_block(name, Mlean, Msp, v, indent="  "):
    P, U = cert(Msp)
    dP = 1
    dU = 1
    for i in range(8): dP *= int(P[i,i]); dU *= int(U[i,i])
    assert dP*v == dU, (name, dP, v, dU)
    s = f"{indent}det_cert ({Mlean}) {lm(P)}\n{indent}  {lm(U)}\n{indent}  {v} {dP} {dU} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)"
    return s

HEADER = open("header.txt").read()
w(HEADER)

# ---- section 1: rho
w("""
/-! ### 1. The day closes on its opposite: `ρ_{k+15} = -ρ_k` -/

theorem rho_pow (k : ℕ) : rho k = (c ^ k) *ᵥ theta := by
  induction k with
  | zero => simp [rho]
  | succ k ih => rw [rho, ih, Matrix.mulVec_mulVec, pow_succ']

/-- `ρ_15 = -ρ_0`, from `c¹⁵ = -1`. -/
theorem rho_fifteen : rho 15 = -rho 0 := by
  rw [rho_pow, c_pow15, Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

/-- `ρ_{k+15} = -ρ_k` for every `k`. -/
theorem rho_add_fifteen (k : ℕ) : rho (k + 15) = -rho k := by
  induction k with
  | zero => simpa using rho_fifteen
  | succ k ih =>
    rw [show k + 1 + 15 = (k + 15) + 1 by ring, rho, ih, Matrix.mulVec_neg]
    rfl

/-- The first fifteen links, explicitly (root coordinates, node `j+1` is index `j`). -/
theorem rho_table : (List.range 15).map rho = [""")
rows = [ "![" + ", ".join(str(int(x)) for x in rho[i]) + "]" for i in range(15)]
w("    " + ",\n    ".join(rows) + "] := by\n  decide +kernel")

# ---- section 2: first eight links a basis
R8 = sp.Matrix([list(rho[i]) for i in range(8)])
Rinv = R8.inv()
assert all(x == int(x) for x in Rinv)
w("""
/-! ### 2. The first eight links are a basis (`Vp_8 = 1`) -/

/-- The `8 × 8` matrix whose rows are `ρ_0, …, ρ_7`. -/
def R8 : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => rho i j

/-- Its inverse over `ℤ`, from the exact computation in `sims/run1732/check.py`. -/
def R8inv : Matrix (Fin 8) (Fin 8) ℤ := %s

theorem R8_mul_inv : R8 * R8inv = 1 := by
  unfold R8 R8inv; decide +kernel

/-- The determinant of the first eight links is `±1` (the script gives `+1`; the proof via the integer inverse gives the sign up to `±`). -/
theorem det_R8 : R8.det = 1 ∨ R8.det = -1 := by
  have h : R8.det * R8inv.det = 1 := by
    rw [← Matrix.det_mul, R8_mul_inv, Matrix.det_one]
  exact Int.eq_one_or_neg_one_of_mul_eq_one h
""" % lm(Rinv))

# ---- det_cert and Gk
w("""
/-! ### Determinants by certificate

`det_cert`: if `P` is lower triangular, `U` upper triangular, and `P * M = U`, then
`(∏ P_ii) * det M = ∏ U_ii`. Every `8 × 8` determinant below is a finite check of this form:
`P`, `U` are integer matrices from fraction-free elimination (`sims/run1732/lib.py`, `cert`); the checks
`P * M = U`, triangularity and the two diagonal products are `decide +kernel`. -/

theorem det_cert (M P U : Matrix (Fin 8) (Fin 8) ℤ) (v dP dU : ℤ)
    (h1 : P * M = U) (h2 : ∀ p : Fin 8 × Fin 8, p.1 < p.2 → P p.1 p.2 = 0) (h3 : ∀ p : Fin 8 × Fin 8, p.2 < p.1 → U p.1 p.2 = 0)
    (h4 : ∏ i, P i i = dP) (h5 : ∏ i, U i i = dU) (h6 : dP * v = dU) (h7 : dP ≠ 0) :
    M.det = v := by
  have hP : P.det = ∏ i, P i i := Matrix.det_of_isLowerTriangular P (by intro i j h; exact h2 (i, j) h)
  have hU : U.det = ∏ i, U i i := Matrix.det_of_isUpperTriangular (by intro i j h; exact h3 (i, j) h)
  have h : P.det * M.det = U.det := by rw [← Matrix.det_mul, h1]
  rw [hP, hU, h4, h5] at h
  exact mul_left_cancel₀ h7 (h.trans h6.symm)

/-- `det C = 1`. -/
theorem det_C : C.det = 1 := by
  exact
""" + cert_block("C", "C", Cm, 1) + "\n")

w("""
/-- `G_k = Σ_{j<k} ρ_j ρ_jᵀ`: the Gram operator of the first `k` links (`M = G_30 C`). -/
def Gk (k : ℕ) : Matrix (Fin 8) (Fin 8) ℤ :=
  ∑ j ∈ Finset.range k, Matrix.vecMulVec (rho j) (rho j)

/-- The day's volume `Vp_k = det (C G_k)`: the number of bases among the first `k` links (Cauchy–Binet and
the unimodularity of the links: computed in `sims/run1730`, NOT proved here). -/
def Vp (k : ℕ) : ℤ := (C * Gk k).det

theorem M_eq_Gk : M = Gk 30 * C := by
  unfold M Gk; rw [Finset.sum_mul]

theorem Vp_eq_det (k : ℕ) : Vp k = (Gk k).det := by
  rw [Vp, Matrix.det_mul, det_C, one_mul]

theorem Gk_eight : Gk 8 = R8ᵀ * R8 := by
  unfold Gk R8; decide +kernel

/-- `Vp_8 = 1`: the first eight links are a basis of the root lattice. -/
theorem Vp_eight : Vp 8 = 1 := by
  rw [Vp_eq_det, Gk_eight, Matrix.det_mul, Matrix.det_transpose]
  rcases det_R8 with h | h <;> rw [h] <;> norm_num

/-- The Gram operator is periodic up to the opposite: `G_{15+m} = G_15 + G_m`. -/
theorem Gk_fifteen_add (m : ℕ) : Gk (15 + m) = Gk 15 + Gk m := by
  unfold Gk
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show 15 + x = x + 15 by ring, rho_add_fifteen]
  ext i j; simp [Matrix.vecMulVec_apply]

/-- `G_{15 n + r} = n G_15 + G_r`. -/
theorem Gk_class (n r : ℕ) : Gk (15 * n + r) = (n : ℤ) • Gk 15 + Gk r := by
  induction n with
  | zero => simp [Gk]
  | succ n ih =>
    rw [show 15 * (n + 1) + r = 15 + (15 * n + r) by ring, Gk_fifteen_add, ih]
    push_cast
    rw [add_smul, one_smul]; abel
""")

# explicit Gk
for k in (5, 11, 13, 15, 20, 28, 30):
    w(f"theorem Gk_{k}_eq : Gk {k} = {lm(Gk(k))} := by\n  unfold Gk; decide +kernel\n")

# ---- section 3: A
A = Gk(15)
w("""
/-! ### 3. The fifteen lines: `A = G_15`, `det A = 2025 = Vp_15` -/

theorem det_A : (Gk 15).det = 2025 := by
  rw [Gk_15_eq]
  exact
""" + cert_block("A", "!!"+lm(A)[2:] if False else lm(A), A, 2025) + "\n")
w("theorem Vp_fifteen : Vp 15 = 2025 := by rw [Vp_eq_det]; exact det_A\n")

# ---- section 4: values
def vp_thm(k, v, extra=""):
    w(f"""/-- `Vp_{k} = {v}`. -/
theorem Vp_{k}_val : Vp {k} = {v} := by
  rw [Vp_eq_det, Gk_{k}_eq]
  exact
{cert_block(k, lm(Gk(k)), Gk(k), v)}
""")
w("/-! ### 4. The values `Vp_11, Vp_20, Vp_28, Vp_30` -/\n")
for k, v in ((11, 80), (20, 16625), (28, 278208), (30, 518400)):
    assert (Cm*Gk(k)).det() == v
    vp_thm(k, v)
w("theorem Vp_thirty_sq : Vp 30 = 720 ^ 2 := by rw [Vp_30_val]; norm_num\n")

# ---- section 5: polynomial laws
w("""
/-! ### 5. The class laws as polynomial identities in `n`

For `r = 5, 11, 13`: `det (n G_15 + G_r)` is a polynomial in `n` of degree at most 8
(`Polynomial.natDegree_det_X_add_C_le`); it agrees with the stated product at the nine points `n = 1, …, 9`
(each a certificate determinant); two polynomials over `ℤ` of degree `< 9` agreeing at nine points are equal
(`Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq`). So the law holds for EVERY integer `n`. -/

theorem eval_pdet (A B : Matrix (Fin 8) (Fin 8) ℤ) (n : ℤ) :
    (Matrix.det ((Polynomial.X : Polynomial ℤ) • A.map Polynomial.C + B.map Polynomial.C)).eval n
      = Matrix.det (n • A + B) := by
  have h := RingHom.map_det (Polynomial.evalRingHom n)
    ((Polynomial.X : Polynomial ℤ) • A.map Polynomial.C + B.map Polynomial.C)
  simp only [Polynomial.coe_evalRingHom] at h
  rw [h]; congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul,
    Polynomial.coe_evalRingHom]

/-- Nine values and a degree bound give the identity for all `n`. -/
theorem poly_law (A B : Matrix (Fin 8) (Fin 8) ℤ) (q : Polynomial ℤ) (hq : q.natDegree ≤ 8)
    (h : ∀ n ∈ Finset.Icc (1 : ℤ) 9, Matrix.det (n • A + B) = q.eval n) (n : ℤ) :
    Matrix.det (n • A + B) = q.eval n := by
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℤ, p = Matrix.det ((Polynomial.X : Polynomial ℤ) • A.map Polynomial.C + B.map Polynomial.C) := ⟨_, rfl⟩
  have hpdeg : p.natDegree ≤ 8 := by
    have := Polynomial.natDegree_det_X_add_C_le A B
    rw [hp]; simpa using this
  have hcard : (Finset.Icc (1 : ℤ) 9).card = 9 := by rw [Int.card_Icc]; rfl
  have hlt : (p - q).degree < ((Finset.Icc (1 : ℤ) 9).card : WithBot ℕ) := by
    rw [hcard]
    have h8 : (p - q).natDegree ≤ 8 := (Polynomial.natDegree_sub_le _ _).trans (max_le hpdeg hq)
    refine (Polynomial.degree_le_of_natDegree_le h8).trans_lt ?_
    exact_mod_cast (by norm_num : (8 : ℕ) < 9)
  have hpq : p = q := Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq _ hlt (by
    intro x hx
    rw [hp, eval_pdet]; exact h x hx)
  have := congrArg (Polynomial.eval n) hpq
  rw [hp, eval_pdet] at this
  exact this
""")

classes = {
  5: ("n ^ 3 * (3 * n + 2) ^ 3 * (5 * n + 2) * (15 * n + 4)", lambda m: m**3*(3*m+2)**3*(5*m+2)*(15*m+4)),
  11: ("5 * (n + 1) ^ 4 * (3 * n + 1) ^ 2 * (3 * n + 2) * (15 * n + 8)", lambda m: 5*(m+1)**4*(3*m+1)**2*(3*m+2)*(15*m+8)),
  13: ("27 * (n + 1) ^ 6 * (5 * n + 2) * (15 * n + 8)", lambda m: 27*(m+1)**6*(5*m+2)*(15*m+8)),
}
qpoly = {
  5: "X ^ 3 * (3 * X + 2) ^ 3 * (5 * X + 2) * (15 * X + 4)",
  11: "5 * (X + 1) ^ 4 * (3 * X + 1) ^ 2 * (3 * X + 2) * (15 * X + 8)",
  13: "27 * (X + 1) ^ 6 * (5 * X + 2) * (15 * X + 8)",
}
for r, (form, f) in classes.items():
    Br = Gk(r)
    w(f"/-! #### class `r = {r}` -/\n")
    for m in range(1, 10):
        v = f(m)
        Msp = m*A + Br
        assert Msp.det() == v
        rhs = form.replace("n", f"({m}:ℤ)")
        w(f"theorem class{r}_at_{m} : Matrix.det ((({m}:ℤ)) • Gk 15 + Gk {r}) = {rhs} := by\n  rw [Gk_15_eq, Gk_{r}_eq]\n  exact\n{cert_block(r, '(('+str(m)+':ℤ)) • ' + lm(A) + ' + ' + lm(Br), Msp, v)}\n")
    w(f"""theorem class{r}_nine : ∀ n ∈ Finset.Icc (1 : ℤ) 9,
    Matrix.det (n • Gk 15 + Gk {r}) = (open Polynomial in ({qpoly[r].replace('X','(X:Polynomial ℤ)')} : Polynomial ℤ)).eval n := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  interval_cases n
""" + "\n".join(f"  · exact class{r}_at_{m}" for m in range(1, 10)) + f"""

/-- **Class law, `r = {r}`:** `det (n G_15 + G_{r}) = {form}` for every integer `n`. -/
theorem class{r}_law (n : ℤ) : Matrix.det (n • Gk 15 + Gk {r}) = {form} := by
  have h := poly_law (Gk 15) (Gk {r}) (open Polynomial in ({qpoly[r].replace('X','(X:Polynomial ℤ)')} : Polynomial ℤ))
    (by compute_degree) class{r}_nine n
  simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] using h

/-- For `k = 15 n + {r}`: `Vp_k = {form}` (`n : ℕ`). -/
theorem Vp_class{r} (n : ℕ) : Vp (15 * n + {r}) = {form.replace('n','(n:ℤ)')} := by
  rw [Vp_eq_det, Gk_class]
  exact class{r}_law n
""")

w("""/-- The class `r = 0`: `Vp_{15 n} = 2025 n⁸`. -/
theorem Vp_class0 (n : ℕ) : Vp (15 * n) = 2025 * (n : ℤ) ^ 8 := by
  have h := Gk_class n 0
  simp only [Nat.add_zero] at h
  have h0 : Gk 0 = 0 := by simp [Gk]
  rw [Vp_eq_det, h, h0, add_zero, Matrix.det_smul, det_A]
  simp
  ring

/-- Cross-checks: the class laws give the four values again. -/
theorem class_values : Vp 11 = 80 ∧ Vp 20 = 16625 ∧ Vp 28 = 278208 ∧ Vp 30 = 518400 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using Vp_class11 0
  · simpa using Vp_class5 1
  · simpa using Vp_class13 1
  · simpa using Vp_class0 2

end Physics.Storeys.DayVolume
""")
open("body.lean","w").write("\n".join(out))
