import Mathlib

/-!
# Moving sources at first order: the one rule is linearised general relativity (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** EIN-054, EIN-059, EIN-062
**Shows:**
- Formalises top-down statements including swapS, ricci_harmonic, D_eta, D_eta_mul, trace_h, gauge_h.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.LinearisedEinstein

section Field

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- The Minkowski sum over an index: minus the time term plus the three space terms. -/
def S4 (f : Fin 4 → A) : A := -f 0 + f 1 + f 2 + f 3

/-- The d'Alembertian. -/
def box (x : A) : A := S4 (fun l => D l (D l x))

/-- The flat metric `diag(−1, 1, 1, 1)`. -/
def eta (m n : Fin 4) : A := if m = n then (if m = 0 then -1 else 1) else 0

/-- The trace with the flat metric. -/
def tr (h : Fin 4 → Fin 4 → A) : A := S4 (fun l => h l l)

/-- Twice the linearised Ricci tensor of `h` on flat space:
`∂^λ∂_μ h_λν + ∂^λ∂_ν h_λμ − □h_μν − ∂_μ∂_ν h`. -/
def ricci2 (h : Fin 4 → Fin 4 → A) (m n : Fin 4) : A :=
  S4 (fun l => D l (D m (h l n))) + S4 (fun l => D l (D n (h l m))) - box D (h m n)
    - D m (D n (tr h))

theorem swapS (hD : ∀ a b x, D a (D b x) = D b (D a x)) (m : Fin 4) (f : Fin 4 → A) :
    S4 (fun l => D l (D m (f l))) = D m (S4 (fun l => D l (f l))) := by
  unfold S4
  simp only [map_add, map_neg]
  rw [hD 0 m (f 0), hD 1 m (f 1), hD 2 m (f 2), hD 3 m (f 3)]

/-- **In the harmonic gauge the linearised Ricci tensor is `−½ □h`.** (Doubled twice.) -/
theorem ricci_harmonic (hD : ∀ a b x, D a (D b x) = D b (D a x)) (h : Fin 4 → Fin 4 → A)
    (hg : ∀ n, S4 (fun l => D l (h l n)) + S4 (fun l => D l (h l n)) = D n (tr h))
    (m n : Fin 4) :
    ricci2 D h m n + ricci2 D h m n = -(box D (h m n) + box D (h m n)) := by
  have a := congrArg (D m) (hg n)
  have b := congrArg (D n) (hg m)
  rw [map_add] at a b
  have s1 : S4 (fun l => D l (D m (h l n))) = D m (S4 (fun l => D l (h l n))) :=
    swapS D hD m (fun l => h l n)
  have s2 : S4 (fun l => D l (D n (h l m))) = D n (S4 (fun l => D l (h l m))) :=
    swapS D hD n (fun l => h l m)
  unfold ricci2
  rw [s1, s2]
  rw [hD n m (tr h)] at b
  linear_combination a + b

/-- The metric part of first order from the potentials: `h = 4Ψ − 2η·Ψ^λ_λ`. -/
def hOf (Ψ : Fin 4 → Fin 4 → A) (m n : Fin 4) : A :=
  (Ψ m n + Ψ m n + Ψ m n + Ψ m n) - (eta m n * tr Ψ + eta m n * tr Ψ)

theorem D_eta (a m n : Fin 4) : D a (eta m n : A) = 0 := by
  unfold eta
  split_ifs <;> simp

theorem D_eta_mul (a m n : Fin 4) (x : A) : D a (eta m n * x) = eta m n * D a x := by
  rw [Derivation.leibniz, D_eta, smul_zero, add_zero, smul_eq_mul]

theorem trace_h (Ψ : Fin 4 → Fin 4 → A) :
    tr (hOf Ψ) = -(tr Ψ + tr Ψ + tr Ψ + tr Ψ) := by
  unfold tr S4 hOf
  unfold tr S4
  simp [eta]
  ring

/-- **`h` is in the harmonic gauge when the potentials have no divergence.** -/
theorem gauge_h (Ψ : Fin 4 → Fin 4 → A) (hgΨ : ∀ n, S4 (fun l => D l (Ψ l n)) = 0) (n : Fin 4) :
    S4 (fun l => D l (hOf Ψ l n)) + S4 (fun l => D l (hOf Ψ l n)) = D n (tr (hOf Ψ)) := by
  have g := hgΨ n
  rw [trace_h]
  unfold S4 at g ⊢
  unfold hOf
  simp only [map_add, map_sub, map_neg, D_eta_mul]
  fin_cases n <;> simp [eta] at g ⊢ <;> linear_combination 8 * g

theorem box_add (x y : A) : box D (x + y) = box D x + box D y := by
  unfold box S4; simp only [map_add]; ring

theorem box_sub (x y : A) : box D (x - y) = box D x - box D y := by
  unfold box S4; simp only [map_sub]; ring

theorem box_neg (x : A) : box D (-x) = -box D x := by
  unfold box S4; simp only [map_neg]; ring

theorem box_eta_mul (m n : Fin 4) (x : A) : box D (eta m n * x) = eta m n * box D x := by
  unfold box S4; simp only [D_eta_mul]; ring

/-- **Einstein's equations at first order.** With `□Ψ_μν = −κ·T_μν` and potentials without
divergence, twice the linearised Ricci tensor of `h = 4Ψ − 2ηΨ`, doubled, is
`2·(4κ·T_μν − 2κ·η_μν·T)`: that is `R_μν = 2κ·(T_μν − ½ η_μν T)`. -/
theorem einstein_first_order (hD : ∀ a b x, D a (D b x) = D b (D a x))
    (Ψ T : Fin 4 → Fin 4 → A) (κ : A) (hbox : ∀ m n, box D (Ψ m n) = -(κ * T m n))
    (hgΨ : ∀ n, S4 (fun l => D l (Ψ l n)) = 0) (m n : Fin 4) :
    ricci2 D (hOf Ψ) m n + ricci2 D (hOf Ψ) m n
      = 2 * (4 * (κ * T m n) - 2 * (κ * (eta m n * tr T))) := by
  have e1 : box D (hOf Ψ m n) = (box D (Ψ m n) + box D (Ψ m n) + box D (Ψ m n) + box D (Ψ m n))
      - (eta m n * box D (tr Ψ) + eta m n * box D (tr Ψ)) := by
    unfold hOf
    simp only [box_add, box_sub, box_eta_mul]
  have e2 : box D (tr Ψ) = -(κ * tr T) := by
    unfold tr S4
    simp only [box_add, box_neg, hbox]
    ring
  rw [ricci_harmonic D hD (hOf Ψ) (gauge_h D Ψ hgΨ) m n, e1, e2, hbox]
  ring

/-- **A conserved source keeps the gauge.** The d'Alembertian of the divergence of the
potentials is minus `κ` times the divergence of the source. -/
theorem gauge_from_conservation (hD : ∀ a b x, D a (D b x) = D b (D a x))
    (Ψ T : Fin 4 → Fin 4 → A) (κ : A) (hκ : ∀ a, D a κ = 0)
    (hbox : ∀ m n, box D (Ψ m n) = -(κ * T m n)) (n : Fin 4) :
    box D (S4 (fun l => D l (Ψ l n))) = -(κ * S4 (fun l => D l (T l n))) := by
  have c : ∀ l x, box D (D l x) = D l (box D x) := fun l x => by
    have h : S4 (fun k => D k (D l (D k x))) = D l (S4 (fun k => D k (D k x))) :=
      swapS D hD l (fun k => D k x)
    unfold box
    rw [← h]
    simp only [S4]
    rw [hD 0 l x, hD 1 l x, hD 2 l x, hD 3 l x]
  have dk : ∀ l x, D l (κ * x) = κ * D l x := fun l x => by
    rw [Derivation.leibniz, hκ, smul_zero, add_zero, smul_eq_mul]
  unfold S4
  simp only [box_add, box_neg, c, hbox, map_neg, dk]
  ring

end Field

section FromDefinition

open Finset

variable {A : Type*} [CommRing A] (D : Fin 4 → Derivation ℤ A A)

/-- Twice the Christoffel symbols: `2Γ^a_bc = g^{ad}(∂_c g_db + ∂_b g_dc − ∂_d g_bc)`. -/
def christ2 (g gi : Fin 4 → Fin 4 → A) (a b c : Fin 4) : A :=
  ∑ d, gi a d * (D c (g d b) + D b (g d c) - D d (g b c))

/-- Four times the Ricci tensor, from its definition
`R_bc = ∂_a Γ^a_bc − ∂_c Γ^a_ba + Γ^a_ad Γ^d_bc − Γ^a_cd Γ^d_ba`. -/
def ricci4 (g gi : Fin 4 → Fin 4 → A) (b c : Fin 4) : A :=
  2 * ∑ a, (D a (christ2 D g gi a b c) - D c (christ2 D g gi a b a))
    + ∑ a, ∑ d, (christ2 D g gi a a d * christ2 D g gi d b c
        - christ2 D g gi a c d * christ2 D g gi d b a)

/-- The sign of an index in the flat metric. -/
def sg (a : Fin 4) : A := if a = 0 then -1 else 1

theorem D_sg (a b : Fin 4) : D a (sg b : A) = 0 := by
  unfold sg; split_ifs <;> simp

/-- The first-order Christoffel symbols of `h`, summed as in the Ricci tensor, give the bracket. -/
theorem G_sum (hD : ∀ a b x, D a (D b x) = D b (D a x)) (h : Fin 4 → Fin 4 → A)
    (hsym : ∀ a b, h a b = h b a) (b c : Fin 4) :
    ∑ a, (D a (sg a * (D c (h a b) + D b (h a c) - D a (h b c)))
        - D c (sg a * (D a (h a b) + D b (h a a) - D a (h b a)))) = ricci2 D h b c := by
  have dsg : ∀ a b x, D a (sg b * x) = sg b * D a x := fun a b x => by
    rw [Derivation.leibniz, D_sg, smul_zero, add_zero, smul_eq_mul]
  simp only [dsg, Fin.sum_univ_four]
  unfold ricci2 box tr S4
  simp only [sg, map_add, map_sub, map_neg]
  rw [hsym b 0, hsym b 1, hsym b 2, hsym b 3]
  simp only [hD c b]
  norm_num
  ring

/-- **The Ricci tensor at first order, from its definition.** Let `ε` be a quantity of first
order: `ε·ε = 0`, and it is constant. For the metric `η + ε·h` with `h` symmetric, and any inverse
of the form `η − ε·h'`, four times the Ricci tensor of the definition is `2·ε` times the bracket
`ricci2`: `R_bc = ε·½·(∂^λ∂_b h_λc + ∂^λ∂_c h_λb − □h_bc − ∂_b∂_c h)`, exactly. -/
theorem ricci_first_order (hD : ∀ a b x, D a (D b x) = D b (D a x)) (ε : A) (hε : ε * ε = 0)
    (hDε : ∀ a, D a ε = 0) (h hup : Fin 4 → Fin 4 → A) (hsym : ∀ a b, h a b = h b a)
    (b c : Fin 4) :
    ricci4 D (fun a b => eta a b + ε * h a b) (fun a b => eta a b - ε * hup a b) b c
      = 2 * (ε * ricci2 D h b c) := by
  have dε : ∀ a x, D a (ε * x) = ε * D a x := fun a x => by
    rw [Derivation.leibniz, hDε, smul_zero, add_zero, smul_eq_mul]
  have dsg : ∀ a b x, D a (sg b * x) = sg b * D a x := fun a b x => by
    rw [Derivation.leibniz, D_sg, smul_zero, add_zero, smul_eq_mul]
  -- the Christoffel symbols are of first order
  have key : ∀ a b c, christ2 D (fun a b => eta a b + ε * h a b)
      (fun a b => eta a b - ε * hup a b) a b c
        = ε * (sg a * (D c (h a b) + D b (h a c) - D a (h b c))) := by
    intro a b c
    unfold christ2
    have step : ∀ d, (eta a d - ε * hup a d) * (D c (eta d b + ε * h d b)
        + D b (eta d c + ε * h d c) - D d (eta b c + ε * h b c))
        = eta a d * (ε * (D c (h d b) + D b (h d c) - D d (h b c))) := by
      intro d
      simp only [map_add, D_eta, zero_add, dε]
      linear_combination (-(hup a d * (D c (h d b) + D b (h d c) - D d (h b c)))) * hε
    rw [Finset.sum_congr rfl (fun d _ => step d)]
    simp only [eta, sg, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> ring
  have z : ∀ x y : A, ε * x * (ε * y) = 0 := fun x y => by linear_combination (x * y) * hε
  unfold ricci4
  simp only [key, z, sub_zero, Finset.sum_const_zero, add_zero, dε, dsg]
  simp only [Fin.sum_univ_four]
  unfold ricci2 box tr S4
  simp only [sg, map_add, map_sub, map_neg]
  rw [hsym b 0, hsym b 1, hsym b 2, hsym b 3]
  simp only [hD c b]
  norm_num
  ring

/-- **A part of second order changes the Ricci tensor by its linear expression.** Let `ε` be of
first order with `ε³ = 0`, constant. Take any metric `η + ε·a` with any inverse `η + ε·b` (they
may hold terms of every order), and add `ε²·h` with `h` symmetric to the metric and `−ε²·h'` to
the inverse. Then four times the Ricci tensor of the definition changes by exactly `2·ε²` times
the bracket `ricci2` of `h`. -/
theorem ricci_second_order_part (hD : ∀ a b x, D a (D b x) = D b (D a x)) (ε : A)
    (hε : ε * ε * ε = 0) (hDε : ∀ a, D a ε = 0) (a1 b1 h hup : Fin 4 → Fin 4 → A)
    (hsym : ∀ a b, h a b = h b a) (b c : Fin 4) :
    ricci4 D (fun a b => eta a b + ε * a1 a b + ε * ε * h a b)
        (fun a b => eta a b + ε * b1 a b - ε * ε * hup a b) b c
      = ricci4 D (fun a b => eta a b + ε * a1 a b) (fun a b => eta a b + ε * b1 a b) b c
        + 2 * (ε * ε * ricci2 D h b c) := by
  have dε : ∀ a x, D a (ε * x) = ε * D a x := fun a x => by
    rw [Derivation.leibniz, hDε, smul_zero, add_zero, smul_eq_mul]
  have dsg : ∀ a b x, D a (sg b * x) = sg b * D a x := fun a b x => by
    rw [Derivation.leibniz, D_sg, smul_zero, add_zero, smul_eq_mul]
  have dεε : ∀ a x, D a (ε * ε * x) = ε * ε * D a x := fun a x => by
    rw [mul_assoc, dε, dε, mul_assoc]
  -- the old Christoffel symbols are of first order
  have old : ∀ a b c, christ2 D (fun a b => eta a b + ε * a1 a b) (fun a b => eta a b + ε * b1 a b)
      a b c = ε * ∑ d, (eta a d + ε * b1 a d) * (D c (a1 d b) + D b (a1 d c) - D d (a1 b c)) := by
    intro a b c
    unfold christ2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [map_add, D_eta, zero_add, dε]
    ring
  -- the new ones are the old ones plus a part of second order
  have key : ∀ a b c, christ2 D (fun a b => eta a b + ε * a1 a b + ε * ε * h a b)
      (fun a b => eta a b + ε * b1 a b - ε * ε * hup a b) a b c
        = christ2 D (fun a b => eta a b + ε * a1 a b) (fun a b => eta a b + ε * b1 a b) a b c
          + ε * ε * (sg a * (D c (h a b) + D b (h a c) - D a (h b c))) := by
    intro a b c
    unfold christ2
    have step : ∀ d, (eta a d + ε * b1 a d - ε * ε * hup a d)
        * (D c (eta d b + ε * a1 d b + ε * ε * h d b) + D b (eta d c + ε * a1 d c + ε * ε * h d c)
          - D d (eta b c + ε * a1 b c + ε * ε * h b c))
        = (eta a d + ε * b1 a d) * (D c (eta d b + ε * a1 d b) + D b (eta d c + ε * a1 d c)
            - D d (eta b c + ε * a1 b c))
          + eta a d * (ε * ε * (D c (h d b) + D b (h d c) - D d (h b c))) := by
      intro d
      simp only [map_add, D_eta, zero_add, dε, dεε]
      linear_combination (b1 a d * (D c (h d b) + D b (h d c) - D d (h b c))
        - hup a d * (D c (a1 d b) + D b (a1 d c) - D d (a1 b c))
        - ε * hup a d * (D c (h d b) + D b (h d c) - D d (h b c))) * hε
    rw [Finset.sum_congr rfl (fun d _ => step d), Finset.sum_add_distrib]
    congr 1
    simp only [eta, sg, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> ring
  have prod : ∀ (x y u v : A), (ε * x + ε * ε * u) * (ε * y + ε * ε * v) = ε * x * (ε * y) :=
    fun x y u v => by linear_combination (x * v + u * y + ε * u * v) * hε
  unfold ricci4
  simp only [key, old, prod]
  have lin : ∀ a, D a (ε * ∑ d, (eta a d + ε * b1 a d) * (D c (a1 d b) + D b (a1 d c) - D d (a1 b c))
        + ε * ε * (sg a * (D c (h a b) + D b (h a c) - D a (h b c))))
      - D c (ε * ∑ d, (eta a d + ε * b1 a d) * (D a (a1 d b) + D b (a1 d a) - D d (a1 b a))
        + ε * ε * (sg a * (D a (h a b) + D b (h a a) - D a (h b a))))
      = (D a (ε * ∑ d, (eta a d + ε * b1 a d) * (D c (a1 d b) + D b (a1 d c) - D d (a1 b c)))
        - D c (ε * ∑ d, (eta a d + ε * b1 a d) * (D a (a1 d b) + D b (a1 d a) - D d (a1 b a))))
        + ε * ε * (D a (sg a * (D c (h a b) + D b (h a c) - D a (h b c)))
          - D c (sg a * (D a (h a b) + D b (h a a) - D a (h b a)))) := fun a => by
    rw [map_add, map_add, dεε, dεε]; ring
  rw [Finset.sum_congr rfl (fun a _ => lin a), Finset.sum_add_distrib, ← Finset.mul_sum,
    G_sum D hD h hsym b c]
  ring

/-- **A static part of second order in space only does not touch the clock's components.** If `h`
has no time components and does not change in time, the bracket has no time components. -/
theorem bracket_static (hD : ∀ a b x, D a (D b x) = D b (D a x)) (h : Fin 4 → Fin 4 → A)
    (h0 : ∀ a, h a 0 = 0) (h0' : ∀ a, h 0 a = 0) (hst : ∀ a b, D 0 (h a b) = 0) (n : Fin 4) :
    ricci2 D h 0 n = 0 := by
  have t : D 0 (tr h) = 0 := by
    unfold tr S4; simp only [map_add, map_neg, hst]; simp
  unfold ricci2 box S4
  simp only [hst, h0, h0', map_zero]
  rw [hD 0 n (tr h), t, map_zero]
  simp

end FromDefinition

section LightWaves

/-- **Light reads the potentials of the source contracted twice with its own direction.** With
`h = 4Ψ − 2ηΨ` and `k = (1, n)`, `|n| = 1`: `½ h_μν k^μ k^ν = 2 Ψ_μν k^μ k^ν`. -/
theorem light_slowing (P00 P01 P02 P03 P11 P12 P13 P22 P23 P33 n1 n2 n3 : ℝ)
    (hn : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) :
    let trP := -P00 + P11 + P22 + P33
    ((4 * P00 + 2 * trP) + 2 * (4 * P01 * n1 + 4 * P02 * n2 + 4 * P03 * n3)
        + ((4 * P11 - 2 * trP) * n1 ^ 2 + (4 * P22 - 2 * trP) * n2 ^ 2 + (4 * P33 - 2 * trP) * n3 ^ 2
          + 2 * (4 * P12 * n1 * n2 + 4 * P13 * n1 * n3 + 4 * P23 * n2 * n3))) / 2
      = 2 * (P00 + 2 * (P01 * n1 + P02 * n2 + P03 * n3)
          + (P11 * n1 ^ 2 + P22 * n2 ^ 2 + P33 * n3 ^ 2
            + 2 * (P12 * n1 * n2 + P13 * n1 * n3 + P23 * n2 * n3))) := by
  intro trP
  linear_combination (-trP) * hn

/-- **For one source that is the rule.** With energy `t` and momentum `x`, the source's
`T_μν k^μ k^ν` (`T₀₀ = t`, `T₀ᵢ = −xᵢ`, `T_ij = xᵢxⱼ/t`) is `(t − x·n)²/t`. -/
theorem rule_is_stress (t x1 x2 x3 n1 n2 n3 : ℝ) (ht : t ≠ 0) :
    t + 2 * (-x1 * n1 + -x2 * n2 + -x3 * n3)
        + (x1 * x1 / t * n1 ^ 2 + x2 * x2 / t * n2 ^ 2 + x3 * x3 / t * n3 ^ 2
          + 2 * (x1 * x2 / t * n1 * n2 + x1 * x3 / t * n1 * n3 + x2 * x3 / t * n2 * n3))
      = (t - (x1 * n1 + x2 * n2 + x3 * n3)) ^ 2 / t := by
  field_simp
  ring

/-- **The clock reads the first count and the trace of the third.** `h₀₀/2` is the potential of
`T₀₀ + T_kk`; for one source that is `t + |x|²/t`. -/
theorem clock_source (P00 P11 P22 P33 : ℝ) :
    (4 * P00 + 2 * (-P00 + P11 + P22 + P33)) / 2 = P00 + (P11 + P22 + P33) := by
  ring

end LightWaves

end TopDown.Einstein.LinearisedEinstein
