import Mathlib

/-! Run 933 timing probe (not part of the run's results). -/
namespace Physics.Probe933

/-- The 8 BCC hop vectors (±1,±1,±1) in cubic coordinates. -/
def steps : Finset (Fin 3 → ℤ) :=
  (Finset.univ : Finset (Fin 3 → Bool)).image (fun s i => if s i then 1 else -1)

lemma card_steps : steps.card = 8 := by decide

/-- (2n-1)!!/(2n)!! squared is at most 1/(2n+1): the elementary central-binomial bound. -/
lemma cb_sq_le (n : ℕ) : ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 / (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have hk : ((k + 1 : ℕ) : ℝ) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast h
    have hpos : (0 : ℝ) < k + 1 := by positivity
    have e : ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) =
        (k.centralBinom : ℝ) / 4 ^ k * ((2 * k + 1) / (2 * (k + 1))) := by
      rw [pow_succ]; field_simp; push_cast at hk; nlinarith [hk]
    rw [e, mul_pow]
    calc ((k.centralBinom : ℝ) / 4 ^ k) ^ 2 * ((2 * k + 1) / (2 * (k + 1))) ^ 2
        ≤ 1 / (2 * k + 1) * ((2 * k + 1) / (2 * (k + 1))) ^ 2 := by gcongr
      _ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        have h1 : (0 : ℝ) < 2 * k + 1 := by positivity
        rw [show 1 / (2 * (k : ℝ) + 1) * ((2 * k + 1) / (2 * (k + 1))) ^ 2 =
            (2 * k + 1) / (4 * (k + 1) ^ 2) by field_simp; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (k : ℝ)]

end Physics.Probe933
