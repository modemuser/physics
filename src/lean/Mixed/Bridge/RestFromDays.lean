import Mixed.Bridge.RestOnShifts

/-!
# The rest of the rule at rest, from days: the far store moved into the form of the two counts

**Records:** CRY-184
**Shows:**
- `Pn_eq_share`: `Pn n x` equals `(number of histories of n steps from the eight, adding up to x) / 8^n` (a history is a function `Fin n → steps`). This is the sense of "share of histories at `x` on day `n`"; it is proved from the old recurrence `Pn_succ` and the count of histories.
- `q_eq_share`: the one-dimensional `q n k` is `(number of sign histories adding up to k) / 2^n`.
- `share_product`: the share of eight-step histories at `x` is the product over the three axes of the share of sign histories at `x i`: eight steps are every sign choice on three axes, three splits in two.
- `Pn_ne_zero_iff`: `Pn n x ≠ 0` exactly when every coordinate has `|x i| ≤ n` and the parity of the day (all three coordinates have the day's parity).
- `visits_poisson` (finite-day identity, exact): with `visits N x = sum of Pn n x over n < N`, `avg (visits N) x - visits N x = Pn N x - (1 if x = 0 else 0)`: the mean over the eight neighbours of the partial sum, less the partial sum, is minus the point source plus the day-`N` remainder.
**Does not show:**
- Relies on imported bottom-up and top-down interfaces; does not derive the top-down target premises internally.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Bridge.RestFromDays

open TopDown.Statics.Rule.Defs TopDown.Statics.Rule.PairBridgeFromWalkers TopDown.Statics.Rule.PairEvents TopDown.Statics.Rule.Schwarzschild TopDown.Statics.Green.GreenFunction TopDown.Statics.Bodies.NewtonPotential Mixed.Bridge.RestOnShifts
  Finset Filter Topology

noncomputable section

/-! ## Histories -/

/-- The number of histories of `n` steps (a function `Fin n → S`, each step carrying a value `v s` in
the group `A`) whose values add up to `x`. -/
def cnt {S A : Type} [Fintype S] [AddCommGroup A] [DecidableEq A] (v : S → A) (n : ℕ) (x : A) : ℕ :=
  (univ.filter (fun h : Fin n → S => ∑ i, v (h i) = x)).card

theorem cnt_zero {S A : Type} [Fintype S] [AddCommGroup A] [DecidableEq A] (v : S → A) (x : A) :
    cnt v 0 x = if x = 0 then 1 else 0 := by
  unfold cnt
  rw [Finset.card_filter]
  simp [eq_comm]

theorem cnt_succ {S A : Type} [Fintype S] [AddCommGroup A] [DecidableEq A] (v : S → A) (n : ℕ)
    (x : A) : cnt v (n + 1) x = ∑ s, cnt v n (x - v s) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => S))
    (fun p : S × (Fin n → S) => if ∑ i, v ((Fin.cons p.1 p.2 : Fin (n + 1) → S) i) = x then 1 else 0)
    (fun h : Fin (n + 1) → S => if ∑ i, v (h i) = x then 1 else 0) (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun h _ => ?_))
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have : (v s + ∑ i, v (h i) = x) ↔ (∑ i, v (h i) = x - v s) := by
    rw [add_comm]; exact (eq_sub_iff_add_eq).symm
  simp only [this]

/-- The sign of a one-dimensional step. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

theorem q_eq_share (n : ℕ) (k : ℤ) : q n k = (cnt sgn n k : ℝ) / 2 ^ n := by
  induction n generalizing k with
  | zero => rw [q_zero, cnt_zero]; split_ifs <;> simp
  | succ n ih =>
    rw [q_succ, ih, ih, cnt_succ, Fintype.sum_bool]
    simp only [sgn, ite_true, ite_false, Bool.false_eq_true]
    push_cast
    rw [pow_succ]
    have e1 : k - 1 = k - 1 := rfl
    have e2 : k - -1 = k + 1 := by ring
    rw [e2]
    field_simp
    ring

/-- The eight steps as a type. -/
abbrev Step := ↥steps

theorem neg_mem_steps {e : Z3} (h : e ∈ steps) : -e ∈ steps := by
  simp only [steps, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  intro i
  rcases h i with h1 | h1 <;> simp [h1]

theorem Pn_eq_share (n : ℕ) (x : Z3) :
    Pn n x = (cnt (fun s : Step => (s : Z3)) n x : ℝ) / 8 ^ n := by
  induction n generalizing x with
  | zero => rw [Pn_zero, cnt_zero]; split_ifs <;> simp
  | succ n ih =>
    rw [Pn_succ, cnt_succ]
    unfold avg
    simp only [ih]
    have hsum : ∑ s : Step, (cnt (fun s : Step => (s : Z3)) n (x - (s : Z3)) : ℝ)
        = ∑ e ∈ steps, (cnt (fun s : Step => (s : Z3)) n (x + e) : ℝ) := by
      rw [← Finset.sum_coe_sort steps (fun e => (cnt (fun s : Step => (s : Z3)) n (x + e) : ℝ))]
      exact Fintype.sum_equiv
        ⟨fun s => ⟨-(s : Z3), neg_mem_steps s.2⟩, fun s => ⟨-(s : Z3), neg_mem_steps s.2⟩,
          fun s => by ext1; simp, fun s => by ext1; simp⟩ _ _
        (fun s => by simp [sub_eq_add_neg])
    push_cast
    rw [← Finset.sum_div, ← hsum, pow_succ]
    field_simp

/-- **The product of three binomials.** The share of eight-step histories at `x` is the product, over
the three axes, of the share of sign histories at `x i`. -/
theorem share_product (n : ℕ) (x : Z3) :
    (cnt (fun s : Step => (s : Z3)) n x : ℝ) / 8 ^ n = ∏ i, ((cnt sgn n (x i) : ℝ) / 2 ^ n) := by
  rw [← Pn_eq_share]
  unfold Pn
  exact Finset.prod_congr rfl (fun i _ => q_eq_share n (x i))

theorem q_ne_zero {n : ℕ} {k : ℤ} (h : q n k ≠ 0) : |k| ≤ n ∧ (n : ℤ) % 2 = k % 2 := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    exact h (q_eq_zero (not_le.mp hc))
  · unfold q at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hc : (2 * j : ℤ) - n = k
    · omega
    · rw [if_neg hc] at hj; exact absurd rfl hj

/-- **Parity.** `Pn n x` is not nought exactly when every coordinate is within `n` and has the day's
parity. -/
theorem Pn_ne_zero_iff (n : ℕ) (x : Z3) :
    Pn n x ≠ 0 ↔ ∀ i, |x i| ≤ n ∧ (n : ℤ) % 2 = x i % 2 := by
  constructor
  · intro h i
    have : q n (x i) ≠ 0 := fun h0 => h (Finset.prod_eq_zero (mem_univ i) h0)
    exact q_ne_zero this
  · intro h
    unfold Pn
    exact (Finset.prod_pos (fun i _ => q_pos (h i).1 (h i).2)).ne'

/-! ## The finite-day identity -/

/-- The expected number of days among the first `N` on which the address is `x`: the sum of the
day-by-day shares. -/
def visits (N : ℕ) (x : Z3) : ℝ := ∑ n ∈ range N, Pn n x

theorem visits_eq_hist (N : ℕ) (x : Z3) :
    visits N x = ∑ n ∈ range N, (cnt (fun s : Step => (s : Z3)) n x : ℝ) / 8 ^ n :=
  Finset.sum_congr rfl (fun n _ => Pn_eq_share n x)

/-- **The finite form of the old Poisson statement, exact.** -/
theorem visits_poisson (N : ℕ) (x : Z3) :
    avg (visits N) x - visits N x = Pn N x - (if x = 0 then 1 else 0) := by
  have h1 : avg (visits N) x = ∑ n ∈ range N, Pn (n + 1) x := by
    unfold avg visits
    rw [Finset.sum_comm, Finset.sum_div]
    simp only [Pn_succ, avg]
  have h2 : ∑ n ∈ range N, Pn (n + 1) x = visits N x + Pn N x - Pn 0 x := by
    have a := Finset.sum_range_succ' (fun n => Pn n x) N
    have b := Finset.sum_range_succ (fun n => Pn n x) N
    unfold visits
    linarith
  rw [h1, h2, Pn_zero]
  ring

theorem visits_nonneg (N : ℕ) (x : Z3) : 0 ≤ visits N x :=
  Finset.sum_nonneg (fun n _ => Pn_nonneg n x)

theorem visits_mono (x : Z3) : Monotone (fun N => visits N x) :=
  monotone_nat_of_le_succ (fun N => by
    unfold visits; rw [Finset.sum_range_succ]; linarith [Pn_nonneg N x])

theorem visits_tendsto_G (x : Z3) : Tendsto (fun N => visits N x) atTop (𝓝 (G x)) :=
  (Pn_summable x).hasSum.tendsto_sum_nat

theorem Pn_tendsto_zero (x : Z3) : Tendsto (fun N => Pn N x) atTop (𝓝 0) :=
  (Pn_summable x).tendsto_atTop_zero

/-- **The old `G_poisson` again, as the limit of the finite identity.** -/
theorem poisson_from_finite (x : Z3) : G x - avg G x = if x = 0 then 1 else 0 := by
  have hav : Tendsto (fun N => avg (visits N) x) atTop (𝓝 (avg G x)) := by
    unfold avg
    refine Tendsto.div_const (tendsto_finsetSum _ (fun e _ => visits_tendsto_G (x + e))) 8
  have hl : Tendsto (fun N => avg (visits N) x - visits N x) atTop (𝓝 (avg G x - G x)) :=
    hav.sub (visits_tendsto_G x)
  have hr : Tendsto (fun N => avg (visits N) x - visits N x) atTop
      (𝓝 (0 - (if x = 0 then 1 else 0))) := by
    have := (Pn_tendsto_zero x).sub_const (if x = 0 then (1 : ℝ) else 0)
    refine this.congr (fun N => ?_)
    rw [visits_poisson]
  have := tendsto_nhds_unique hl hr
  linarith

/-! ## `CleanSteady` with the far store replaced -/

variable {k : Z3 → ℝ} {lam : ℝ} {τ η : (Fin 8 → ℤ) → ℝ}

/-- **The far store replaced.** If the counts obey the clean `ticks` and `heat` laws, ticks plus bits
is `2 lam` at every place (P1 at a place, CRY-045), and the excess of bits `η - τ` thins to nought,
then both counts tend to `lam`: `CleanSteady`. -/
theorem clean_of_budget
    (hticks : ∀ x, τ (emb x) = (1 - k x) * hopMean τ (emb x))
    (hheat : ∀ x, η (emb x) = hopMean η (emb x) + k x * hopMean τ (emb x))
    (hb : ∀ x, τ (emb x) + η (emb x) = 2 * lam)
    (hthin : Tendsto (fun x => η (emb x) - τ (emb x)) cofinite (𝓝 0)) :
    CleanSteady k lam τ η where
  ticks := hticks
  heat := hheat
  far_ticks := by
    have h := (tendsto_const_nhds (x := lam)).sub (hthin.div_const 2)
    rw [zero_div, sub_zero] at h
    refine h.congr (fun x => ?_)
    have := hb x
    linarith
  far_heat := by
    have h := (tendsto_const_nhds (x := lam)).add (hthin.div_const 2)
    rw [zero_div, add_zero] at h
    refine h.congr (fun x => ?_)
    have := hb x
    linarith

/-- **The excess of bits is the source times the expected days.** Under `CleanSteady`, with matter
at the one place `0` only: `η - τ = lam * Q * G` at every place, `Q` the old `source`. -/
theorem excess_eq_days (hs : CleanSteady k lam τ η) (hlam : lam ≠ 0)
    (hk : ∀ x, x ≠ 0 → k x = 0) (x : Z3) :
    η (emb x) - τ (emb x) = lam * source k lam (fun x => τ (emb x)) * G x := by
  have h := clean_U_eq_QG hs hlam hk x
  unfold U at h
  field_simp at h
  linarith

/-! ### From days to counts -/

/-- The expected days `G` read on a shift label (`G` of the place the label belongs to). -/
def Gs (β : Fin 8 → ℤ) : ℝ := G (Function.invFun emb β)

theorem Gs_emb (x : Z3) : Gs (emb x) = G x := by
  unfold Gs; rw [Function.leftInverse_invFun emb_injective x]

/-- The ticks that remain: the level less half the excess. Put in (the form). -/
def tauR (lam Q : ℝ) (β : Fin 8 → ℤ) : ℝ := lam + (-(lam * Q / 2)) * Gs β

/-- The bits: the level plus half the excess, the excess being `lam * Q * G`. Put in (the form). -/
def etaR (lam Q : ℝ) (β : Fin 8 → ℤ) : ℝ := lam + (lam * Q / 2) * Gs β

theorem hopMean_affine (a b : ℝ) (f : (Fin 8 → ℤ) → ℝ) (β : Fin 8 → ℤ) :
    hopMean (fun γ => a + b * f γ) β = a + b * hopMean f β := by
  unfold hopMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_steps]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem hop_Gs (x : Z3) : hopMean Gs (emb x) = avg G x := by
  have h := avg_pullback Gs x
  have : (fun y => Gs (emb y)) = G := funext Gs_emb
  rw [this] at h
  exact h.symm

theorem avg_G (x : Z3) : avg G x = G x - (if x = 0 then 1 else 0) := by
  have := G_poisson x; linarith

theorem hop_tauR (lam Q : ℝ) (x : Z3) :
    hopMean (tauR lam Q) (emb x) = lam + (-(lam * Q / 2)) * avg G x := by
  unfold tauR; rw [hopMean_affine, hop_Gs]

theorem hop_etaR (lam Q : ℝ) (x : Z3) :
    hopMean (etaR lam Q) (emb x) = lam + (lam * Q / 2) * avg G x := by
  unfold etaR; rw [hopMean_affine, hop_Gs]

/-- The old `source` of the rendered counts is `Q`, given matter's equation `hm`. -/
theorem source_eq_Q (hlam : lam ≠ 0) (Q : ℝ)
    (hm : k 0 * (lam + (-(lam * Q / 2)) * avg G 0) = lam * Q / 2) :
    source k lam (fun x => tauR lam Q (emb x)) = Q := by
  have h := avg_pullback (tauR lam Q) 0
  unfold source
  rw [h, hop_tauR, mul_assoc, hm]
  field_simp

/-- **`CleanSteady` from days.** Counts `τ = lam - (lam Q / 2) G`, `η = lam + (lam Q / 2) G` on the
shifts are `CleanSteady`, for matter at the one place `0` whose share `k 0` obeys the one equation
`hm` (`k 0` times the mean `τ` at the source is `lam Q / 2`). The far store is `G → 0`. -/
theorem clean_from_days (Q : ℝ) (hk : ∀ x, x ≠ 0 → k x = 0)
    (hm : k 0 * (lam + (-(lam * Q / 2)) * avg G 0) = lam * Q / 2) :
    CleanSteady k lam (tauR lam Q) (etaR lam Q) := by
  have hG : Tendsto G cofinite (𝓝 0) := G_tendsto_zero
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rw [hop_tauR]; unfold tauR; rw [Gs_emb, avg_G]
    by_cases hx : x = 0
    · subst hx
      rw [avg_G] at hm
      simp only [ite_true] at hm ⊢
      linear_combination hm
    · rw [hk x hx]; simp [hx]
  · rw [hop_etaR, hop_tauR]; unfold etaR; rw [Gs_emb, avg_G]
    by_cases hx : x = 0
    · subst hx
      rw [avg_G] at hm
      simp only [ite_true] at hm ⊢
      linear_combination (-1 : ℝ) * hm
    · rw [hk x hx]; simp [hx]
  · have h := (tendsto_const_nhds (x := lam)).add (hG.const_mul (-(lam * Q / 2)))
    rw [mul_zero, add_zero] at h
    exact h.congr (fun x => by simp only [tauR, Gs_emb])
  · have h := (tendsto_const_nhds (x := lam)).add (hG.const_mul (lam * Q / 2))
    rw [mul_zero, add_zero] at h
    exact h.congr (fun x => by simp only [etaR, Gs_emb])

theorem budget_rendered (lam Q : ℝ) (x : Z3) :
    tauR lam Q (emb x) + etaR lam Q (emb x) = 2 * lam := by
  simp only [tauR, etaR]; ring

theorem excess_rendered (lam Q : ℝ) (x : Z3) :
    etaR lam Q (emb x) - tauR lam Q (emb x) = lam * Q * G x := by
  simp only [tauR, etaR, Gs_emb]; ring

theorem tauR_nonneg {lam Q : ℝ} (hlam : 0 < lam) (hQ : 0 ≤ Q) (hQG : Q * G 0 ≤ 2) (x : Z3) :
    0 ≤ tauR lam Q (emb x) := by
  simp only [tauR, Gs_emb]
  have h1 := G_le_G0 x
  have h2 := G_nonneg x
  have h3 : Q * G x ≤ 2 := le_trans (mul_le_mul_of_nonneg_left h1 hQ) hQG
  nlinarith

/-- **The Schwarzschild far field, from days, with no far store put in.** Matter at the one place `0`
with share `k 0 ≥ 0` tied to `Q` by `hm`; `lam > 0`, `Q ≥ 0`, `Q * G 0 ≤ 2` (so the ticks are not
negative). Then the counts are `CleanSteady`, the potential is `Q * G`, Schwarzschild's two
conditions hold at `M = cBCC * Q` wherever `0 < U < 2`, and far away `U * reach` is within `ε` of
`M`. Put in: the fair shares and eight steps, `lam`, the form of `τ` and `η`, `hm`, `hF`. -/
theorem rest_from_days (hlam : 0 < lam) (Q : ℝ) (hQ : 0 ≤ Q) (hQG : Q * G 0 ≤ 2)
    (hk : ∀ x, x ≠ 0 → k x = 0) (hk0 : 0 ≤ k 0)
    (hm : k 0 * (lam + (-(lam * Q / 2)) * avg G 0) = lam * Q / 2)
    (hF : BCCGreenAsymptotics cBCC) :
    CleanSteady k lam (tauR lam Q) (etaR lam Q) ∧
    (∀ x, U lam (tauR lam Q) (etaR lam Q) (emb x) = Q * G x) ∧
    (∀ x, 0 < cBCC * Q → 0 < U lam (tauR lam Q) (etaR lam Q) (emb x) →
      U lam (tauR lam Q) (etaR lam Q) (emb x) < 2 →
      S1 (cBCC * Q) Nr Lr (U lam (tauR lam Q) (etaR lam Q) (emb x)) ∧
      S2 (cBCC * Q) Lr (U lam (tauR lam Q) (etaR lam Q) (emb x))) ∧
    (∀ ε > 0, ∃ R, ∀ x, BCC x → R ≤ reach x →
      |U lam (tauR lam Q) (etaR lam Q) (emb x) * reach x - cBCC * Q| ≤ ε) := by
  have hs := clean_from_days Q hk hm
  have hsrc := source_eq_Q hlam.ne' Q hm
  obtain ⟨h1, h2, h3⟩ := clean_far_field hs hlam hk hk0 (tauR_nonneg hlam hQ hQG)
    (n₀ := 1) one_pos hF
  rw [hsrc] at h1 h2 h3
  refine ⟨hs, h1, h2, fun ε hε => ?_⟩
  obtain ⟨R, hR⟩ := h3 ε hε
  exact ⟨R, fun x hx hRx => (hR x hx hRx).1⟩

end

end Mixed.Bridge.RestFromDays
