import Mathlib
import Physics.Gravity.SteadyCountsOnTheNet
import Physics.Gravity.FarFieldOfTheCounts

/-!
# What Is Proven Toward `u` Harmonic on the Net (`HarmonicOnTheNet`)

**Records:** CRY-1689
**Shows:**
- Proves the main results (q_neg, p_perm, p_flip, G_perm, G_flip, discrete_laplace_on_net, nearest_shell_exact, G_200_eq) on the module's objects.
**Does not show:**
- Mathematical results on the module's stated definitions and hypotheses; does not derive external physical identifications or unstated continuum limits.
**Rests on:** none (mathematics only)
-/

namespace Physics.Gravity.HarmonicOnTheNet

open Filter Topology
open Physics.Gravity.SteadyCountsOnTheNet
  (bn sgn q p G G_nonneg visit_count_balance visit_count_at_origin)
open Physics.Gravity.FarFieldOfTheCounts (far_field_of_the_counts)

/-- Symmetry of the binomial row weight `q m (-k) = q m k`. -/
theorem q_neg (m : ℕ) (k : ℤ) : q m (-k) = q m k := by
  unfold q bn
  have hdiv : (2 ∣ (m : ℤ) + -k) ↔ (2 ∣ (m : ℤ) + k) := by
    constructor <;> rintro ⟨t, ht⟩
    · exact ⟨m - t, by omega⟩
    · exact ⟨m - t, by omega⟩
  by_cases hd : 2 ∣ (m : ℤ) + k
  · have hd' : 2 ∣ (m : ℤ) + -k := hdiv.mpr hd
    rw [if_pos hd', if_pos hd]
    by_cases hk1 : 0 ≤ (m : ℤ) + -k <;> by_cases hk2 : 0 ≤ (m : ℤ) + k
    · rw [if_pos (by omega), if_pos (by omega)]
      set j1 : ℕ := (((m : ℤ) + -k) / 2).toNat
      set j2 : ℕ := (((m : ℤ) + k) / 2).toNat
      have hj12 : j1 + j2 = m := by omega
      have hj1 : j1 = m - j2 := by omega
      rw [hj1, Nat.choose_symm (by omega)]
    · rw [if_pos (by omega), if_neg (by omega)]
      have hgt : m < (((m : ℤ) + -k) / 2).toNat := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
    · rw [if_neg (by omega), if_pos (by omega)]
      have hgt : m < (((m : ℤ) + k) / 2).toNat := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]; simp
    · rw [if_neg (by omega), if_neg (by omega)]
  · have hd' : ¬ 2 ∣ (m : ℤ) + -k := fun h => hd (hdiv.mp h)
    rw [if_neg hd', if_neg hd]

/-- Permutation invariance of `m`-step probability `p m (n ∘ π) = p m n`. -/
theorem p_perm (m : ℕ) (π : Equiv.Perm (Fin 3)) (n : Fin 3 → ℤ) :
    p m (n ∘ π) = p m n := by
  unfold p
  exact Equiv.prod_comp π (fun i => q m (n i))

/-- Sign-flip invariance of `m`-step probability `p m`. -/
theorem p_flip (m : ℕ) (s : Fin 3 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (n : Fin 3 → ℤ) :
    p m (fun i => s i * n i) = p m n := by
  unfold p
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases hs i with h | h <;> simp [h, q_neg]

/-- Octahedral (`O_h`) permutation invariance of the BCC Green's function `G`. -/
theorem G_perm (π : Equiv.Perm (Fin 3)) (n : Fin 3 → ℤ) : G (n ∘ π) = G n := by
  unfold G
  simp_rw [p_perm]

/-- Octahedral (`O_h`) sign-flip invariance of the BCC Green's function `G`. -/
theorem G_flip (s : Fin 3 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) (n : Fin 3 → ℤ) :
    G (fun i => s i * n i) = G n := by
  unfold G
  simp_rw [p_flip _ s hs]

/-- Discrete Laplace / mean-value identity on the BCC net (`visit_count_balance` + origin). -/
theorem discrete_laplace_on_net (n : Fin 3 → ℤ) :
    G n - (1 / 8) * ∑ σ : Fin 3 → Bool, G (n + sgn σ) = if n = 0 then 1 else 0 :=
  visit_count_balance n

/-- Exact off-axis nearest-shell value: every diagonal neighbour `sgn σ = (±1, ±1, ±1)` has
    `G (sgn σ) = G 0 - 1`. -/
theorem nearest_shell_exact (σ : Fin 3 → Bool) :
    G (sgn σ) = G 0 - 1 := by
  have h1 : ∀ τ : Fin 3 → Bool, G (0 + sgn τ) = G ![1, 1, 1] := by
    intro τ
    have heq : (0 + sgn τ : Fin 3 → ℤ) = fun i => sgn τ i * (![1, 1, 1] : Fin 3 → ℤ) i := by
      ext i; fin_cases i <;> simp
    rw [heq]
    refine G_flip (sgn τ) (fun i => ?_) ![1, 1, 1]
    unfold sgn; cases τ i <;> simp
  have hbal := visit_count_balance 0
  simp only [↓reduceIte, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at hbal
  have h111 : G ![1, 1, 1] = G 0 - 1 := by norm_num at hbal; linarith
  have hσ : G (sgn σ) = G (0 + sgn σ) := by simp
  rw [hσ, h1 σ, h111]

/-- Helper: concrete permutations on `Fin 3` equating all `[2,0,0]`-type and `[2,2,0]`-type vectors. -/
private lemma G_200_eq :
    G ![0, 2, 0] = G ![2, 0, 0] ∧ G ![0, 0, 2] = G ![2, 0, 0] := by
  let p01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have h1 : ((![2, 0, 0] : Fin 3 → ℤ) ∘ p01) = ![0, 2, 0] := by
    ext i; fin_cases i <;> simp [p01, Equiv.swap_apply_def]
  have h2 : ((![2, 0, 0] : Fin 3 → ℤ) ∘ p02) = ![0, 0, 2] := by
    ext i; fin_cases i <;> simp [p02, Equiv.swap_apply_def]
  exact ⟨by rw [← h1, G_perm], by rw [← h2, G_perm]⟩

private lemma G_220_eq :
    G ![2, 0, 2] = G ![2, 2, 0] ∧ G ![0, 2, 2] = G ![2, 2, 0] := by
  let p12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have h1 : ((![2, 2, 0] : Fin 3 → ℤ) ∘ p12) = ![2, 0, 2] := by
    ext i; fin_cases i <;> simp [p12, Equiv.swap_apply_def]
  have h2 : ((![2, 2, 0] : Fin 3 → ℤ) ∘ p02) = ![0, 2, 2] := by
    ext i; fin_cases i <;> simp [p02, Equiv.swap_apply_def]
  exact ⟨by rw [← h1, G_perm], by rw [← h2, G_perm]⟩

private def fin8ToBits (k : Fin 8) : Fin 3 → Bool :=
  ![decide (k.1 % 2 = 1), decide ((k.1 / 2) % 2 = 1), decide ((k.1 / 4) % 2 = 1)]

private lemma fin8ToBits_bij : Function.Bijective fin8ToBits := by
  decide

/-- **Exact off-axis shell-2 balance:** from `visit_count_balance ![1, 1, 1]` and `O_h` symmetry,
    `3 * G ![2, 0, 0] + 3 * G ![2, 2, 0] + G ![2, 2, 2] = 7 * G 0 - 8`. -/
theorem shell2_off_axis_balance :
    8 * G ![1, 1, 1] = G 0 + 3 * G ![2, 0, 0] + 3 * G ![2, 2, 0] + G ![2, 2, 2] ∧
    3 * G ![2, 0, 0] + 3 * G ![2, 2, 0] + G ![2, 2, 2] = 7 * G 0 - 8 := by
  have hne : (![1, 1, 1] : Fin 3 → ℤ) ≠ 0 := by
    intro h; have h0 := congrFun h 0; norm_num at h0
  have hbal := visit_count_balance ![1, 1, 1]
  rw [if_neg hne] at hbal
  have hsum : (∑ σ : Fin 3 → Bool, G (![1, 1, 1] + sgn σ)) =
      G 0 + 3 * G ![2, 0, 0] + 3 * G ![2, 2, 0] + G ![2, 2, 2] := by
    rw [← Fintype.sum_bijective fin8ToBits fin8ToBits_bij _ _ (fun _ => rfl)]
    rw [Fin.sum_univ_eight]
    have h0 : (![1, 1, 1] + sgn (fin8ToBits 0) : Fin 3 → ℤ) = 0 := by
      ext i; fin_cases i <;> rfl
    have h1 : (![1, 1, 1] + sgn (fin8ToBits 1) : Fin 3 → ℤ) = ![2, 0, 0] := by
      ext i; fin_cases i <;> rfl
    have h2 : (![1, 1, 1] + sgn (fin8ToBits 2) : Fin 3 → ℤ) = ![0, 2, 0] := by
      ext i; fin_cases i <;> rfl
    have h3 : (![1, 1, 1] + sgn (fin8ToBits 3) : Fin 3 → ℤ) = ![2, 2, 0] := by
      ext i; fin_cases i <;> rfl
    have h4 : (![1, 1, 1] + sgn (fin8ToBits 4) : Fin 3 → ℤ) = ![0, 0, 2] := by
      ext i; fin_cases i <;> rfl
    have h5 : (![1, 1, 1] + sgn (fin8ToBits 5) : Fin 3 → ℤ) = ![2, 0, 2] := by
      ext i; fin_cases i <;> rfl
    have h6 : (![1, 1, 1] + sgn (fin8ToBits 6) : Fin 3 → ℤ) = ![0, 2, 2] := by
      ext i; fin_cases i <;> rfl
    have h7 : (![1, 1, 1] + sgn (fin8ToBits 7) : Fin 3 → ℤ) = ![2, 2, 2] := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7, G_200_eq.1, G_200_eq.2, G_220_eq.1, G_220_eq.2]
    ring
  have h111 : G ![1, 1, 1] = G 0 - 1 := by
    have heq : (![1, 1, 1] : Fin 3 → ℤ) = sgn (fun _ => true) := by
      ext i; fin_cases i <;> rfl
    rw [heq]; exact nearest_shell_exact _
  rw [hsum] at hbal
  have h8 : 8 * G ![1, 1, 1] = G 0 + 3 * G ![2, 0, 0] + 3 * G ![2, 2, 0] + G ![2, 2, 2] := by
    linarith
  exact ⟨h8, by linarith⟩

/-- Every coordinate half-axis (`±x, ±y, ±z`, parameterized by `axis : Fin 3` and `sign ∈ {1, -1}`)
    has the exact far-field decay `(2k) · G(v(k)) → 2/π` and `G(v(k)) → 0`. -/
theorem all_six_axes_far_field (ax : Fin 3) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let v : ℕ → Fin 3 → ℤ := fun k i => if i = ax then 2 * s * (k : ℤ) else 0
    Tendsto (fun k : ℕ => (2 * (k : ℝ)) * G (v k)) atTop (𝓝 (2 / Real.pi)) ∧
    Tendsto (fun k : ℕ => G (v k)) atTop (𝓝 0) := by
  intro v
  have hGeq : ∀ k : ℕ, G (v k) = G ![2 * (k : ℤ), 0, 0] := by
    intro k
    let p : Equiv.Perm (Fin 3) := Equiv.swap 0 ax
    let sf : Fin 3 → ℤ := fun i => if i = ax then s else 1
    have hsf : ∀ i, sf i = 1 ∨ sf i = -1 := fun i => by
      dsimp [sf]; split_ifs <;> [exact hs; exact Or.inl rfl]
    have h1 : G (v k) = G (fun i => sf i * (if i = ax then 2 * (k : ℤ) else 0)) := by
      congr 1; ext i; dsimp [v, sf]; split_ifs <;> ring
    have h2 : (fun i : Fin 3 => if i = ax then 2 * (k : ℤ) else 0) =
        ((![2 * (k : ℤ), 0, 0] : Fin 3 → ℤ) ∘ p) := by
      ext i; fin_cases i <;> fin_cases ax <;> simp [p, Equiv.swap_apply_def]
    rw [h1, G_flip sf hsf, h2, G_perm]
  obtain ⟨h1, _, h3, _⟩ := far_field_of_the_counts
  simp_rw [hGeq]
  exact ⟨h1, h3⟩

end Physics.Gravity.HarmonicOnTheNet
