import Mathlib
import Mixed.Quantum.FixedOrderHand
import TopDown.Rule.ThirdsQuaternion

/-!
# The walk's cubic is the rotor's sign (BOT-339, QUA-127)

**Records:** QUA-144
**Shows:**
- `qx_is_hop`, `qy_is_hop`, `qz_is_hop`: the walk's hops are `hop qi`, `hop qj`, `hop qk`, where `hop u t = cos t − sin t · u`.
- `re_hop3`: **(1) for any three pure units that are pairwise orthogonal (real parts of the pairwise products zero), the real part (half trace) of the product of three hops is `c₁c₂c₃ − re(abc)·s₁s₂s₃`.** The sign is exactly the real part of the product of the three units in that order; the reversed order gives.
- `walk_re_sign`, `mirror_re_sign`: the walk's half trace is `ccc − re(ijk)·sss = ccc + sss`; the reversed order's is `ccc − re(kji)·sss = ccc − sss`. Their difference is `2 sss`, which is the cubic of QUA-127 to lowest order (`sss ≈ xyz`; the bounds are `LorentzOnNet.handed_cubic`, `body_D`).
- `six_orders_re`: **(2)** the three cyclic orders of units (ijk, jki, kij) give `ccc + sss`, the three anticyclic (kji, ikj, jik) give `ccc − sss`.
- `walk_is_rotor_sign`, `mirror_is_rotor_sign`: **the bridge.** The very quaternion that is the walk's sign, `qi*(qj*qk)`, is the turn product that `ThirdsQuaternion.seq3` composes when the thirds are taken in the order 3, 2, 1 with the turns `k, j, i` (and `qk*(qj*qi)` for the order 1, 2, 3): the sign in the walk's.
**Does not show:**
- That the place's thirds carry the turns `i, j, k`. The walk's hops are borrowed (QUA-005); the place rule's rounds carry no turn (`TickAsRounds`). The turns `i, j, k` are a candidate.
- Anything about the full step, only the half trace (the law); the sizes of the higher terms are in `LorentzOnNet`.
- That the rotor's order and the walk's `x, y, z` order are the same order of thirds: they are tied here as the same unit product, not derived from one another.
**Rests on:** none (mathematics only)
-/

namespace Mixed.Quantum.CubicIsRotorSign

open Quaternion Real TopDown.Dynamics.Body.DiracWalk TopDown.Dynamics.Body.MassLaw TopDown.Rule.ThirdsQuaternion TopDown.Rule.TickAsRounds

/-- A hop along a unit `u`: `cos t − sin t · u`. -/
noncomputable def hop (u : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] := (Real.cos t : ℍ[ℝ]) - (Real.sin t) • u

theorem qx_is_hop (t : ℝ) : qx t = hop qi t := by ext <;> simp [qx, hop, qi]
theorem qy_is_hop (t : ℝ) : qy t = hop qj t := by ext <;> simp [qy, hop, qj]
theorem qz_is_hop (t : ℝ) : qz t = hop qk t := by ext <;> simp [qz, hop, qk]

/-- **(1) The half trace of three hops.** -/
theorem re_hop3 (a b c : ℍ[ℝ]) (ha : a.re = 0) (hb : b.re = 0) (hc : c.re = 0)
    (hab : (a * b).re = 0) (hbc : (b * c).re = 0) (hac : (a * c).re = 0) (x y z : ℝ) :
    (hop a x * hop b y * hop c z).re
      = cos x * cos y * cos z - (a * (b * c)).re * (sin x * sin y * sin z) := by
  rw [Quaternion.re_mul] at hab hbc hac
  simp only [hop, sub_mul, mul_sub, Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_smul,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, smul_eq_mul, ha, hb, hc]
  simp only [ha, hb, hc] at hab hbc hac
  linear_combination (sin x * sin y * cos z) * hab + (sin x * cos y * sin z) * hac
    + (cos x * sin y * sin z) * hbc

/-! ## The three units -/

theorem re_i : qi.re = 0 := rfl
theorem re_j : qj.re = 0 := rfl
theorem re_k : qk.re = 0 := rfl
theorem re_ij : (qi * qj).re = 0 := by rw [ij_k]; rfl
theorem re_ji : (qj * qi).re = 0 := by rw [ji_k]; simp [qk]
theorem re_jk : (qj * qk).re = 0 := by rw [jk_i]; rfl
theorem re_kj : (qk * qj).re = 0 := by rw [kj_i]; simp [qi]
theorem re_ki : (qk * qi).re = 0 := by rw [ki_j]; rfl
theorem re_ik : (qi * qk).re = 0 := by rw [ik_j]; simp [qj]

theorem re_ijk : (qi * (qj * qk)).re = -1 := by rw [ijk]; simp
theorem re_kji : (qk * (qj * qi)).re = 1 := by rw [kji]; simp
theorem re_jki : (qj * (qk * qi)).re = -1 := by rw [ki_j]; simp [qj]
theorem re_kij : (qk * (qi * qj)).re = -1 := by rw [ij_k]; simp [qk]
theorem re_ikj : (qi * (qk * qj)).re = 1 := by rw [kj_i]; simp [qi]
theorem re_jik : (qj * (qi * qk)).re = 1 := by rw [ik_j]; simp [qj]

/-! ## (1) The walk and its reversed order -/

/-- **The walk's half trace is `ccc − re(ijk) sss = ccc + sss`.** -/
theorem walk_re_sign (x y z : ℝ) :
    (qx x * qy y * qz z).re
      = cos x * cos y * cos z - (qi * (qj * qk)).re * (sin x * sin y * sin z) := by
  rw [qx_is_hop, qy_is_hop, qz_is_hop]
  exact re_hop3 qi qj qk re_i re_j re_k re_ij re_jk re_ik x y z

/-- **The reversed order's half trace is `ccc − re(kji) sss = ccc − sss`.** -/
theorem mirror_re_sign (x y z : ℝ) :
    (qz z * qy y * qx x).re
      = cos x * cos y * cos z - (qk * (qj * qi)).re * (sin x * sin y * sin z) := by
  rw [qx_is_hop, qy_is_hop, qz_is_hop]
  have := re_hop3 qk qj qi re_k re_j re_i re_kj re_ji re_ki z y x
  rw [this]; ring

theorem walk_re_plus (x y z : ℝ) :
    (qx x * qy y * qz z).re = cos x * cos y * cos z + sin x * sin y * sin z := by
  rw [walk_re_sign, re_ijk]; ring

theorem mirror_re_minus (x y z : ℝ) :
    (qz z * qy y * qx x).re = cos x * cos y * cos z - sin x * sin y * sin z := by
  rw [mirror_re_sign, re_kji]; ring

/-- The two orders differ by `2 sss`: the cubic of the walk against its reverse, to lowest order
`2xyz` (the sizes: `LorentzOnNet.handed_cubic`, `body_D`). -/
theorem order_difference (x y z : ℝ) :
    (qx x * qy y * qz z).re - (qz z * qy y * qx x).re = 2 * (sin x * sin y * sin z) := by
  rw [walk_re_plus, mirror_re_minus]; ring

/-- The two walks' half traces are the map's own `r` and `rMirror`. -/
theorem is_the_maps_r (x y z : ℝ) :
    (qx x * qy y * qz z).re = Mixed.Quantum.FixedOrderHand.r x y z ∧
    (qz z * qy y * qx x).re = Mixed.Quantum.FixedOrderHand.rMirror x y z := by
  refine ⟨?_, ?_⟩
  · rw [walk_re_plus]; rfl
  · rw [mirror_re_minus]; rfl

/-! ## (2) Six orders: cyclic against anticyclic -/

/-- The half trace of the product of the hops taken in the order of the units given, each hop at the
angle of its own axis (x for `i`, y for `j`, z for `k`). -/
theorem six_orders_re (x y z : ℝ) :
    -- cyclic: ijk, jki, kij
    (hop qi x * hop qj y * hop qk z).re = cos x * cos y * cos z + sin x * sin y * sin z ∧
    (hop qj y * hop qk z * hop qi x).re = cos x * cos y * cos z + sin x * sin y * sin z ∧
    (hop qk z * hop qi x * hop qj y).re = cos x * cos y * cos z + sin x * sin y * sin z ∧
    -- anticyclic: kji, ikj, jik
    (hop qk z * hop qj y * hop qi x).re = cos x * cos y * cos z - sin x * sin y * sin z ∧
    (hop qi x * hop qk z * hop qj y).re = cos x * cos y * cos z - sin x * sin y * sin z ∧
    (hop qj y * hop qi x * hop qk z).re = cos x * cos y * cos z - sin x * sin y * sin z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [re_hop3 _ _ _ re_i re_j re_k re_ij re_jk re_ik, re_ijk]; ring
  · rw [re_hop3 _ _ _ re_j re_k re_i re_jk re_ki re_ji, re_jki]; ring
  · rw [re_hop3 _ _ _ re_k re_i re_j re_ki re_ij re_kj, re_kij]; ring
  · rw [re_hop3 _ _ _ re_k re_j re_i re_kj re_ji re_ki, re_kji]; ring
  · rw [re_hop3 _ _ _ re_i re_k re_j re_ik re_kj re_ij, re_ikj]; ring
  · rw [re_hop3 _ _ _ re_j re_i re_k re_ji re_ik re_jk, re_jik]; ring

/-! ## The bridge to `ThirdsQuaternion` -/

/-- **The walk's sign is the rotor's turn product.** The quaternion `qi*(qj*qk)` whose real part is
the sign in the walk's half trace is exactly the product `p₃*(p₂*p₁)` of the turns that `seq3`
composes when the thirds are taken in the order 3, 2, 1 with the turns `k, j, i`; the tick is
`tickForm T (qi*(qj*qk)) 1`, and that product is `−1` (`left_turns_six_orders`, anticyclic). -/
theorem walk_is_rotor_sign (v : Link → Quaternion ℝ) :
    seq3 round3 round2 round1 qk qj qi 1 1 1 v = tickForm T (qi * (qj * qk)) 1 v ∧
    (qx 0 * qy 0 * qz 0).re = 1 ∧
    (∀ x y z : ℝ, (qx x * qy y * qz z).re
      = cos x * cos y * cos z - (qi * (qj * qk)).re * (sin x * sin y * sin z)) ∧
    (qi * (qj * qk)).re = -1 := by
  refine ⟨?_, ?_, walk_re_sign, re_ijk⟩
  · obtain ⟨a, _, _, _, _, _⟩ := rounds_any_order
    exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ a rfl (by simp) v
  · rw [walk_re_plus]; simp

/-- The reversed order: thirds in the order 1, 2, 3 with turns `i, j, k`, product `kji = 1`. -/
theorem mirror_is_rotor_sign (v : Link → Quaternion ℝ) :
    seq3 round1 round2 round3 qi qj qk 1 1 1 v = tickForm T (qk * (qj * qi)) 1 v ∧
    (∀ x y z : ℝ, (qz z * qy y * qx x).re
      = cos x * cos y * cos z - (qk * (qj * qi)).re * (sin x * sin y * sin z)) ∧
    (qk * (qj * qi)).re = 1 := by
  refine ⟨?_, mirror_re_sign, re_kji⟩
  obtain ⟨_, _, _, _, _, f⟩ := rounds_any_order
  exact seq3_eq' _ _ _ _ _ _ _ _ _ _ _ _ f rfl (by simp) v

end Mixed.Quantum.CubicIsRotorSign
