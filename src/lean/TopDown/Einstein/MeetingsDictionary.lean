import Mathlib

/-!
# The dictionary as counts of meetings between the two tables (archived top-down formalisation)

Parked archive of top-down targets: assumes the target law and checks it on the model.

**Records:** BOD-072, EIN-023, MAT-005, MAT-006
**Shows:**
- Formalises top-down statements including ruler_bits_meet, clock_ruler_tick_bit, clock_ruler_fields, potential_ruler_odd, potential_ruler_fields, meetings_sum.
**Does not show:**
- Parked archive of top-down targets: assumes the target structure rather than deriving it bottom-up from E8.
**Rests on:** none (mathematics only)
-/

namespace TopDown.Einstein.MeetingsDictionary

/-- A count of meetings between the two tables that treats both alike. -/
def meet (a b c αp ωp αm ωm : ℝ) : ℝ := a * (αp * αm) + b * (αp * ωm + αm * ωp) + c * (ωp * ωm)

/-- **The ruler: a bit of one table meets a bit of the other.** -/
theorem ruler_bits_meet (ωp ωm : ℝ) : (2 * ωp) * (2 * ωm) = meet 0 0 4 0 ωp 0 ωm := by
  unfold meet; ring

/-- **Clock times ruler: a tick of one table meets a bit of the other.** -/
theorem clock_ruler_tick_bit (αp ωp αm ωm : ℝ) (hp : ωp ≠ 0) (hm : ωm ≠ 0) :
    (αp / ωp + αm / ωm) / 2 * ((2 * ωp) * (2 * ωm)) = meet 0 2 0 αp ωp αm ωm := by
  unfold meet; field_simp; ring

/-- In the fields `u± = ω± − α±` it is `1 − u₊u₋`. -/
theorem clock_ruler_fields (αp ωp αm ωm : ℝ) (bp : αp + ωp = 1) (bm : αm + ωm = 1) :
    meet 0 2 0 αp ωp αm ωm = 1 - (ωp - αp) * (ωm - αm) := by
  unfold meet
  have e : (1 : ℝ) = (αp + ωp) * (αm + ωm) := by rw [bp, bm]; ring
  rw [e]; ring

/-- **Potential times ruler: the same meetings with opposite signs.** -/
theorem potential_ruler_odd (αp ωp αm ωm : ℝ) (hp : ωp ≠ 0) (hm : ωm ≠ 0) :
    (αm / ωm - αp / ωp) / 2 * ((2 * ωp) * (2 * ωm)) = 2 * (αm * ωp - αp * ωm) := by
  field_simp

/-- In the fields it is `u₊ − u₋`. -/
theorem potential_ruler_fields (αp ωp αm ωm : ℝ) (bp : αp + ωp = 1) (bm : αm + ωm = 1) :
    2 * (αm * ωp - αp * ωm) = (ωp - αp) - (ωm - αm) := by
  have h1 : αp = 1 - ωp := by linarith
  have h2 : αm = 1 - ωm := by linarith
  rw [h1, h2]; ring

/-- **The four meetings add to one.** -/
theorem meetings_sum (αp ωp αm ωm : ℝ) (bp : αp + ωp = 1) (bm : αm + ωm = 1) :
    αp * αm + αp * ωm + ωp * αm + ωp * ωm = 1 := by
  have e : αp * αm + αp * ωm + ωp * αm + ωp * ωm = (αp + ωp) * (αm + ωm) := by ring
  rw [e, bp, bm]; ring

/-- **One relation among clock, ruler and potential**: `L·((N + 1)² − Φ²) = 4`. -/
theorem one_relation (αp ωp αm ωm : ℝ) (hp : ωp ≠ 0) (hm : ωm ≠ 0) (bp : αp + ωp = 1)
    (bm : αm + ωm = 1) :
    (2 * ωp) * (2 * ωm) *
        (((αp / ωp + αm / ωm) / 2 + 1) ^ 2 - ((αm / ωm - αp / ωp) / 2) ^ 2) = 4 := by
  have h1 : αp = 1 - ωp := by linarith
  have h2 : αm = 1 - ωm := by linarith
  rw [h1, h2]; field_simp; ring

/-- **The ruler is the only such count.** -/
theorem ruler_unique (a b c : ℝ)
    (h : ∀ α ω : ℝ, α + ω = 1 → meet a b c α ω α ω = (2 * ω) ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 4 := by
  have h1 := h 1 0 (by norm_num)
  have h2 := h 0 1 (by norm_num)
  have h3 := h (1 / 2) (1 / 2) (by norm_num)
  unfold meet at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Clock times ruler is the only such count.** -/
theorem clock_ruler_unique (a b c : ℝ)
    (h : ∀ α ω : ℝ, α + ω = 1 → meet a b c α ω α ω = 4 * α * ω) :
    a = 0 ∧ b = 2 ∧ c = 0 := by
  have h1 := h 1 0 (by norm_num)
  have h2 := h 0 1 (by norm_num)
  have h3 := h (1 / 2) (1 / 2) (by norm_num)
  unfold meet at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **One count changes sign when the tables are swapped.** Any count of meetings
`a·α₊α₋ + b·α₊ω₋ + b'·α₋ω₊ + c·ω₊ω₋` that changes sign under the swap, for all shares, has
`a = 0`, `c = 0`, `b' = −b`: it is `−b·(α₋ω₊ − α₊ω₋)`. -/
theorem odd_unique (a b b' c : ℝ)
    (h : ∀ αp ωp αm ωm : ℝ, a * (αp * αm) + b * (αp * ωm) + b' * (αm * ωp) + c * (ωp * ωm) =
      -(a * (αm * αp) + b * (αm * ωp) + b' * (αp * ωm) + c * (ωm * ωp))) :
    a = 0 ∧ c = 0 ∧ b' = -b := by
  have h1 := h 1 0 1 0
  have h2 := h 0 1 0 1
  have h3 := h 1 0 0 1
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Like things must not meet**: every pair of bits counted, within a table as well, is the
ruler plus `(ω₊ − ω₋)²`. -/
theorem all_pairs_wrong (ωp ωm : ℝ) :
    (ωp + ωm) ^ 2 = (2 * ωp) * (2 * ωm) + (ωp - ωm) ^ 2 := by ring

/-- With no charge the two counts agree. -/
theorem all_pairs_no_charge (ω : ℝ) : (ω + ω) ^ 2 = (2 * ω) * (2 * ω) := by ring

end TopDown.Einstein.MeetingsDictionary
