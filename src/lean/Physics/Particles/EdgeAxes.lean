import Physics.SpaceTime.TitsShift

/-!
# Orthogonal 256-cut edge axes, electroweak `3/8`, `halfF` invariance, and copy anomalies

**Records:** CRY-308, CRY-391
**Shows:**
- §1 Orthogonal 8-edge basis and 256-cut day vectors (`CRY-298`): `twoU_gram`, `two_smul_dayVec`, `dayVec_sq`, `dayVec_bip`, `dayVec_hub`, `reflect9_conj_trans`, `linRefl9_source_flip`, `iter30_conj`, `stepOrd_bip_iter30`, `all_256_orientations_reachable`.
- §2 Electroweak `3/8` and universal 256-cut charge anatomy (`CRY-285, CRY-298`): `ew_geometry_and_sin2`, `no_single_SM_charge_invariant`, `Z_GUT_invariant_iff`, `colour_invariant_iff`, `HML_invariant_iff`, `room_split_5_5_all_cuts`.
- §3 Universal `halfF` invariance of `HML` on all of `Z^8` (`CRY-298`): `halfF8_preserves_HML`.
- §4 Exact linear and cubic anomaly traces across the 4 matter copies (`CRY-298`): `copy_sizes_16`, `copy_anomaly_traces`.
**Does not show:**
- `E8lit` and `θ = (2, 3, 4, 6, 5, 4, 3, 2)` from `Physics.Ten` / `WebMotion`, with Bourbaki node order `1..8` and closing node `0` hung on node `8`, forming the 9-node affine tree `EDGES9 = [(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8), (0,8)]`.
- Standard Model linear charge readings (`model/charges.py`, `model/standard_model.py`, shape not a result): colour `(c1, c2)`, weak isospin `T3`, hypercharge `Y`, electric charge `Q = T3 + Y`, orthogonal neutral combination `Z_GUT = (5*T3 - 3*Y)/8`, `bl3 = 3*v[4] - 2*v[3]`, `HML = v[5] - (2/3)*v[3]`, and the four.
- Textbook: `SU(5)`/`SO(10)` electroweak normalization `w_T3^2 / w_Q^2 = 3/8`, orthogonality of `Z_GUT = T3 - (3/8)*Q` to `Q`, Steinberg source-to-sink flip conjugation of Coxeter elements on a tree, and vanishing linear/cubic anomaly traces on a `16` of `SO(10)`.
- model's own: the exact 8 pairwise mutually orthogonal edge vectors `u_0..u_7` (half-truncations of `θ` with `Gram = diag(2, 6, 9/2, 15/2, 5, 3, 3/2, 1/2)`, i.e.
**Rests on:** none (mathematics only)
-/

namespace Physics.Particles.EdgeAxes

open Physics.E8.Storeys Matrix Physics.Billiard.Ten Physics.Billiard.WebMotion Physics.SpaceTime.TitsShift

/-! ## §1 Orthogonal 8-edge basis `twoU` and the 256-cut theorem (CRY-298) -/

/-- Twice the `k`-th orthogonal edge vector `2 * u_k` along `EDGES9`
`[(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8), (0,8)]`. Each is an exact signed
truncation of `θ = (2, 3, 4, 6, 5, 4, 3, 2)` to one side of the cut edge. -/
def twoU : Fin 8 → (Fin 8 → ℤ)
  | ⟨0, _⟩ => ![2, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![2, 0, 4, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ => ![0, -3, 0, 0, 0, 0, 0, 0]
  | ⟨3, _⟩ => ![2, 3, 4, 6, 0, 0, 0, 0]
  | ⟨4, _⟩ => ![2, 3, 4, 6, 5, 0, 0, 0]
  | ⟨5, _⟩ => ![2, 3, 4, 6, 5, 4, 0, 0]
  | ⟨6, _⟩ => ![2, 3, 4, 6, 5, 4, 3, 0]
  | ⟨7, _⟩ => ![-2, -3, -4, -6, -5, -4, -3, -2]

/-- Squared norms `q8 (twoU k) = 4 * u_k^2 = delta_a * delta_b` (`sum = 120 = 4 * 30`). -/
def twoUdiag : Fin 8 → ℤ := ![8, 24, 18, 30, 20, 12, 6, 2]

/-- **Exact diagonal Gram matrix of the 8 edge vectors (`CRY-298`):**
`pair8 (u_a, u_b) = diag(2, 6, 9/2, 15/2, 5, 3, 3/2, 1/2)` (cleared by factor `4`). -/
theorem twoU_gram (a b : Fin 8) :
    pair8 (twoU a) (twoU b) = if a = b then twoUdiag a else 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- Sign `s_k in {+1, -1}` of an oriented edge bit (`true -> +1`, `false -> -1`). -/
def signOf (b : Bool) : ℤ := if b then 1 else -1

/-- `0/1` integer bit for parity proofs (`signOf b = 2 * bitInt b - 1`). -/
def bitInt (b : Bool) : ℤ := if b then 1 else 0

theorem signOf_eq_two_bit (b : Bool) : signOf b = 2 * bitInt b - 1 := by
  cases b <;> rfl

theorem signOf_sq (b : Bool) : signOf b * signOf b = 1 := by
  cases b <;> rfl

/-- Exact twice-day-vector `2 * T(o) = sum_{k=0}^7 s_k * (2 * u_k)`. -/
def twoEdgeSum (o : Fin 8 → Bool) : Fin 8 → ℤ :=
  ∑ k : Fin 8, signOf (o k) • twoU k

/-- Explicit coordinate expansion of `twoEdgeSum o`. -/
theorem twoEdgeSum_apply (o : Fin 8 → Bool) :
    twoEdgeSum o 0 = 2 * (signOf (o 0) + signOf (o 1) + signOf (o 3) + signOf (o 4) +
      signOf (o 5) + signOf (o 6) - signOf (o 7)) ∧
    twoEdgeSum o 1 = 3 * (-signOf (o 2) + signOf (o 3) + signOf (o 4) + signOf (o 5) +
      signOf (o 6) - signOf (o 7)) ∧
    twoEdgeSum o 2 = 4 * (signOf (o 1) + signOf (o 3) + signOf (o 4) + signOf (o 5) +
      signOf (o 6) - signOf (o 7)) ∧
    twoEdgeSum o 3 = 6 * (signOf (o 3) + signOf (o 4) + signOf (o 5) + signOf (o 6) -
      signOf (o 7)) ∧
    twoEdgeSum o 4 = 5 * (signOf (o 4) + signOf (o 5) + signOf (o 6) - signOf (o 7)) ∧
    twoEdgeSum o 5 = 4 * (signOf (o 5) + signOf (o 6) - signOf (o 7)) ∧
    twoEdgeSum o 6 = 3 * (signOf (o 6) - signOf (o 7)) ∧
    twoEdgeSum o 7 = -2 * signOf (o 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [twoEdgeSum, twoU, Fin.sum_univ_succ]; ring)

theorem twoEdgeSum_even (o : Fin 8 → Bool) (i : Fin 8) : 2 ∣ twoEdgeSum o i := by
  rcases twoEdgeSum_apply o with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  match i with
  | 0 => exact ⟨signOf (o 0) + signOf (o 1) + signOf (o 3) + signOf (o 4) +
      signOf (o 5) + signOf (o 6) - signOf (o 7), by linarith⟩
  | 1 =>
    refine ⟨3 * (-bitInt (o 2) + bitInt (o 3) + bitInt (o 4) + bitInt (o 5) +
      bitInt (o 6) - bitInt (o 7) - 1), ?_⟩
    rw [h1]; simp only [signOf_eq_two_bit]; ring
  | 2 => exact ⟨2 * (signOf (o 1) + signOf (o 3) + signOf (o 4) + signOf (o 5) +
      signOf (o 6) - signOf (o 7)), by linarith⟩
  | 3 => exact ⟨3 * (signOf (o 3) + signOf (o 4) + signOf (o 5) + signOf (o 6) -
      signOf (o 7)), by linarith⟩
  | 4 =>
    refine ⟨5 * (bitInt (o 4) + bitInt (o 5) + bitInt (o 6) - bitInt (o 7) - 1), ?_⟩
    rw [h4]; simp only [signOf_eq_two_bit]; ring
  | 5 => exact ⟨2 * (signOf (o 5) + signOf (o 6) - signOf (o 7)), by linarith⟩
  | 6 =>
    refine ⟨3 * (bitInt (o 6) - bitInt (o 7)), ?_⟩
    rw [h6]; simp only [signOf_eq_two_bit]; ring
  | 7 => exact ⟨-signOf (o 7), by linarith⟩

/-- Exact integer day vector `T(o) = (1/2) * sum_{k=0}^7 s_k * twoU k` for any orientation `o`. -/
def dayVec (o : Fin 8 → Bool) : Fin 8 → ℤ := fun i => twoEdgeSum o i / 2

theorem two_smul_dayVec (o : Fin 8 → Bool) : (2 : ℤ) • dayVec o = twoEdgeSum o := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, dayVec]
  exact Int.mul_ediv_cancel' (twoEdgeSum_even o i)

theorem pair8_add_left (x y z : Fin 8 → ℤ) : pair8 (x + y) z = pair8 x z + pair8 y z := by
  simp [pair8, dotProduct, Finset.sum_add_distrib, add_mul]

theorem pair8_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Fin 8 → ℤ)) (z : Fin 8 → ℤ) :
    pair8 (∑ k ∈ s, f k) z = ∑ k ∈ s, pair8 (f k) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair8, dotProduct]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pair8_add_left, ih, Finset.sum_insert ha]

theorem pair8_sum_right {ι : Type*} (s : Finset ι) (x : Fin 8 → ℤ) (g : ι → (Fin 8 → ℤ)) :
    pair8 x (∑ k ∈ s, g k) = ∑ k ∈ s, pair8 x (g k) := by
  rw [pair8_symm, pair8_sum_left]
  refine Finset.sum_congr rfl fun k _ => pair8_symm _ _

theorem pair8_smul_right (c : ℤ) (x y : Fin 8 → ℤ) : pair8 x (c • y) = c * pair8 x y := by
  rw [pair8_symm, pair8_smul_left, pair8_symm]

/-- **Universal `T(o)^2 = 30` across all 256 orientations of `EDGES9` (`CRY-285, CRY-298`).** -/
theorem dayVec_sq (o : Fin 8 → Bool) : q8 (dayVec o) = 30 := by
  have h4 : 4 * q8 (dayVec o) = q8 (twoEdgeSum o) := by
    calc 4 * q8 (dayVec o) = pair8 ((2 : ℤ) • dayVec o) ((2 : ℤ) • dayVec o) := by
          rw [pair8_smul_left, pair8_smul_right, pair8_self]; ring
      _ = q8 (twoEdgeSum o) := by rw [two_smul_dayVec]; rfl
  have hsum : q8 (twoEdgeSum o) = 120 := by
    change pair8 (∑ a : Fin 8, signOf (o a) • twoU a) (∑ b : Fin 8, signOf (o b) • twoU b) = 120
    rw [pair8_sum_left]
    have hinner : ∀ a : Fin 8,
        pair8 (signOf (o a) • twoU a) (∑ b : Fin 8, signOf (o b) • twoU b) = twoUdiag a := by
      intro a
      rw [pair8_sum_right]
      have hterm : ∀ b : Fin 8,
          pair8 (signOf (o a) • twoU a) (signOf (o b) • twoU b) =
            if a = b then twoUdiag a else 0 := by
        intro b
        rw [pair8_smul_left, pair8_smul_right, twoU_gram]
        by_cases hab : a = b
        · subst hab; simp only [ite_true]
          calc signOf (o a) * (signOf (o a) * twoUdiag a)
              = (signOf (o a) * signOf (o a)) * twoUdiag a := by ring
            _ = twoUdiag a := by rw [signOf_sq, one_mul]
        · simp only [hab, ite_false, mul_zero]
      simp_rw [hterm]
      simp [Finset.sum_ite_eq]
    simp_rw [hinner]
    decide +kernel
  omega

/-- Bipartite (`G9 -> F9`) and hub-outward orientations of `EDGES9`. -/
def bipOrient : Fin 8 → Bool := ![true, false, true, true, false, true, false, false]
def hubOrient : Fin 8 → Bool := ![false, false, true, true, true, true, true, false]

theorem dayVec_bip : dayVec bipOrient = Tday := by
  ext i; fin_cases i <;> decide +kernel

theorem dayVec_hub : dayVec hubOrient = ![3, 6, 8, 15, 10, 6, 3, 1] := by
  ext i; fin_cases i <;> decide +kernel

/-- Affine reflection `reflect9 v` for node `v : Fin 9` (`0` = affine closing mirror `sTheta + θ`;
`1..8` = E8 simple mirrors `s8 0..7`). -/
def reflect9 : Fin 9 → (Fin 8 → ℤ) → (Fin 8 → ℤ)
  | ⟨0, _⟩, x => sTheta x + θ
  | ⟨j + 1, hj⟩, x => s8 ⟨j, by omega⟩ x

/-- Linear part `linRefl9 v` of `reflect9 v` (`sTheta` at `0`, `s8 j` at `j + 1`). -/
def linRefl9 : Fin 9 → (Fin 8 → ℤ) → (Fin 8 → ℤ)
  | ⟨0, _⟩, x => sTheta x
  | ⟨j + 1, hj⟩, x => s8 ⟨j, by omega⟩ x

theorem pair8_theta_theta : pair8 θ θ = 2 := by decide +kernel

theorem sTheta_invol (x : Fin 8 → ℤ) : sTheta (sTheta x) = x := by
  unfold sTheta
  rw [pair8_sub_left, pair8_smul_left, pair8_theta_theta]
  ext k; simp; ring

theorem sTheta_add (x y : Fin 8 → ℤ) : sTheta (x + y) = sTheta x + sTheta y := by
  unfold sTheta
  rw [pair8_add_left]
  ext k; simp; ring

theorem sTheta_smul (c : ℤ) (x : Fin 8 → ℤ) : sTheta (c • x) = c • sTheta x := by
  unfold sTheta
  rw [pair8_smul_left]
  ext k; simp; ring

theorem sTheta_theta : sTheta θ = -θ := by
  unfold sTheta; rw [pair8_theta_theta]; ext k; simp; ring

theorem reflect9_invol (v : Fin 9) (x : Fin 8 → ℤ) : reflect9 v (reflect9 v x) = x := by
  match v with
  | ⟨0, _⟩ =>
    simp only [reflect9]
    rw [sTheta_add, sTheta_invol, sTheta_theta]
    ext k; simp
  | ⟨j + 1, hj⟩ =>
    exact s8_invol ⟨j, by omega⟩ x

/-- **Universal affine conjugation of translations:** for EVERY mirror `v : Fin 9` (including
the affine closing mirror `0`), `reflect9 v (reflect9 v x + T) = x + linRefl9 v T`. -/
theorem reflect9_conj_trans (v : Fin 9) (x T : Fin 8 → ℤ) :
    reflect9 v (reflect9 v x + T) = x + linRefl9 v T := by
  match v with
  | ⟨0, _⟩ =>
    simp only [reflect9, linRefl9]
    rw [sTheta_add, sTheta_add, sTheta_invol, sTheta_theta]
    ext k; simp; ring
  | ⟨j + 1, hj⟩ =>
    simp only [reflect9, linRefl9]
    rw [s8_add, s8_invol]

/-- The 8 edges of `EDGES9` (`0` = closing node on `8`). -/
def edge9 : Fin 8 → Fin 9 × Fin 9
  | ⟨0, _⟩ => (1, 3)
  | ⟨1, _⟩ => (3, 4)
  | ⟨2, _⟩ => (4, 2)
  | ⟨3, _⟩ => (4, 5)
  | ⟨4, _⟩ => (5, 6)
  | ⟨5, _⟩ => (6, 7)
  | ⟨6, _⟩ => (7, 8)
  | ⟨7, _⟩ => (0, 8)

/-- Does node `v : Fin 9` have indegree `0` (all incident edges directed OUT of `v`) in `o`? -/
def isSource (v : Fin 9) (o : Fin 8 → Bool) : Bool :=
  (List.finRange 8).all fun k =>
    let e := edge9 k
    if e.1 == v then o k else if e.2 == v then !(o k) else true

/-- Flip every edge incident to `v : Fin 9` in orientation `o`. -/
def flipNode (v : Fin 9) (o : Fin 8 → Bool) : Fin 8 → Bool :=
  fun k =>
    let e := edge9 k
    if e.1 == v || e.2 == v then !(o k) else o k

theorem linRefl9_add (v : Fin 9) (x y : Fin 8 → ℤ) :
    linRefl9 v (x + y) = linRefl9 v x + linRefl9 v y := by
  match v with
  | ⟨0, _⟩ => exact sTheta_add x y
  | ⟨j + 1, hj⟩ => exact s8_add ⟨j, by omega⟩ x y

theorem linRefl9_smul (v : Fin 9) (c : ℤ) (x : Fin 8 → ℤ) :
    linRefl9 v (c • x) = c • linRefl9 v x := by
  match v with
  | ⟨0, _⟩ => exact sTheta_smul c x
  | ⟨j + 1, hj⟩ => exact s8_smul ⟨j, by omega⟩ c x

theorem linRefl9_sum {ι : Type*} (v : Fin 9) (s : Finset ι) (f : ι → (Fin 8 → ℤ)) :
    linRefl9 v (∑ k ∈ s, f k) = ∑ k ∈ s, linRefl9 v (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : linRefl9 v 0 = 0 := by
      have := linRefl9_smul v 0 0; simpa using this
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, linRefl9_add, ih, Finset.sum_insert ha]

/-- **Universal source-to-sink flip theorem on `EDGES9` (`CRY-298`):**
whenever node `v : Fin 9` is a source in orientation `o`, reflecting `dayVec o` by `linRefl9 v`
equals `dayVec (flipNode v o)` identically. This is the exact algebraic reason every one of the
256 day vectors is a signed sum of the 8 orthogonal edge vectors `u_0..u_7`. -/
theorem linRefl9_source_flip (v : Fin 9) (o : Fin 8 → Bool) (hs : isSource v o = true) :
    linRefl9 v (dayVec o) = dayVec (flipNode v o) := by
  suffices h2 : linRefl9 v (twoEdgeSum o) = twoEdgeSum (flipNode v o) by
    have hmul : (2 : ℤ) • linRefl9 v (dayVec o) = (2 : ℤ) • dayVec (flipNode v o) := by
      rw [← linRefl9_smul, two_smul_dayVec, two_smul_dayVec, h2]
    ext i
    have hi := congrFun hmul i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    omega
  unfold twoEdgeSum
  rw [linRefl9_sum]
  simp only [linRefl9_smul]
  -- Each vertex fixes every non-incident edge vector and negates the outward sum of incident ones!
  have hfix : ∀ (k : Fin 8), (edge9 k).1 ≠ v → (edge9 k).2 ≠ v → linRefl9 v (twoU k) = twoU k := by
    intro k h1 h2
    fin_cases v <;> fin_cases k <;>
      first
      | (exfalso; exact h1 rfl)
      | (exfalso; exact h2 rfl)
      | (ext j; fin_cases j <;> decide +kernel)
  match v with
  | 0 =>
    have ho7 : o 7 = true := by
      simpa [isSource, edge9, List.finRange] using hs
    have h7 : linRefl9 0 (twoU 7) = -twoU 7 := by ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [hfix 0 (by decide) (by decide), hfix 1 (by decide) (by decide),
      hfix 2 (by decide) (by decide), hfix 3 (by decide) (by decide),
      hfix 4 (by decide) (by decide), hfix 5 (by decide) (by decide),
      hfix 6 (by decide) (by decide), h7]
    ext j; simp [flipNode, edge9, ho7, signOf]
  | 1 =>
    have ho0 : o 0 = true := by simpa [isSource, edge9, List.finRange] using hs
    have h0 : linRefl9 1 (twoU 0) = -twoU 0 := by ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [h0, hfix 1 (by decide) (by decide), hfix 2 (by decide) (by decide),
      hfix 3 (by decide) (by decide), hfix 4 (by decide) (by decide),
      hfix 5 (by decide) (by decide), hfix 6 (by decide) (by decide),
      hfix 7 (by decide) (by decide)]
    ext j; simp [flipNode, edge9, ho0, signOf]
  | 2 =>
    have ho2 : o 2 = false := by simpa [isSource, edge9, List.finRange] using hs
    have h2 : linRefl9 2 (twoU 2) = -twoU 2 := by ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [hfix 0 (by decide) (by decide), hfix 1 (by decide) (by decide), h2,
      hfix 3 (by decide) (by decide), hfix 4 (by decide) (by decide),
      hfix 5 (by decide) (by decide), hfix 6 (by decide) (by decide),
      hfix 7 (by decide) (by decide)]
    ext j; simp [flipNode, edge9, ho2, signOf]
  | 3 =>
    have hsrc : o 0 = false ∧ o 1 = true := by
      simpa [isSource, edge9, List.finRange] using hs
    have h01 : linRefl9 3 (-twoU 0 + twoU 1) = twoU 0 - twoU 1 := by
      ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [hfix 2 (by decide) (by decide), hfix 3 (by decide) (by decide),
      hfix 4 (by decide) (by decide), hfix 5 (by decide) (by decide),
      hfix 6 (by decide) (by decide), hfix 7 (by decide) (by decide)]
    have hcomb : signOf (o 0) • linRefl9 3 (twoU 0) + signOf (o 1) • linRefl9 3 (twoU 1) =
        twoU 0 - twoU 1 := by
      rw [hsrc.1, hsrc.2]
      have hlin := linRefl9_add 3 (-twoU 0) (twoU 1)
      have hneg : linRefl9 3 (-twoU 0) = -linRefl9 3 (twoU 0) := by
        simpa using linRefl9_smul 3 (-1) (twoU 0)
      rw [hneg] at hlin
      rw [← h01, hlin]; simp [signOf]
    rw [hcomb]
    ext j; simp [flipNode, edge9, hsrc.1, hsrc.2, signOf]; ring
  | 4 =>
    have hsrc : o 1 = false ∧ o 2 = true ∧ o 3 = true := by
      simpa [isSource, edge9, List.finRange] using hs
    have h123 : linRefl9 4 (-twoU 1 + twoU 2 + twoU 3) = twoU 1 - twoU 2 - twoU 3 := by
      ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [hfix 0 (by decide) (by decide), hfix 4 (by decide) (by decide),
      hfix 5 (by decide) (by decide), hfix 6 (by decide) (by decide),
      hfix 7 (by decide) (by decide)]
    have hcomb : signOf (o 1) • linRefl9 4 (twoU 1) + signOf (o 2) • linRefl9 4 (twoU 2) +
        signOf (o 3) • linRefl9 4 (twoU 3) = twoU 1 - twoU 2 - twoU 3 := by
      rw [hsrc.1, hsrc.2.1, hsrc.2.2]
      have hlin : linRefl9 4 (-twoU 1 + twoU 2 + twoU 3) =
          -linRefl9 4 (twoU 1) + linRefl9 4 (twoU 2) + linRefl9 4 (twoU 3) := by
        rw [linRefl9_add, linRefl9_add]
        have hneg : linRefl9 4 (-twoU 1) = -linRefl9 4 (twoU 1) := by
          simpa using linRefl9_smul 4 (-1) (twoU 1)
        rw [hneg]
      rw [← h123, hlin]; simp [signOf]
    ext j
    have hj := congrFun hcomb j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    simp [flipNode, edge9, hsrc.1, hsrc.2.1, hsrc.2.2, signOf] at hj ⊢
    linarith
  | 5 =>
    have hsrc : o 3 = false ∧ o 4 = true := by
      simpa [isSource, edge9, List.finRange] using hs
    have h34 : linRefl9 5 (-twoU 3 + twoU 4) = twoU 3 - twoU 4 := by
      ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [hfix 0 (by decide) (by decide), hfix 1 (by decide) (by decide),
      hfix 2 (by decide) (by decide), hfix 5 (by decide) (by decide),
      hfix 6 (by decide) (by decide), hfix 7 (by decide) (by decide)]
    have hcomb : signOf (o 3) • linRefl9 5 (twoU 3) + signOf (o 4) • linRefl9 5 (twoU 4) =
        twoU 3 - twoU 4 := by
      rw [hsrc.1, hsrc.2]
      have hlin := linRefl9_add 5 (-twoU 3) (twoU 4)
      have hneg : linRefl9 5 (-twoU 3) = -linRefl9 5 (twoU 3) := by
        simpa using linRefl9_smul 5 (-1) (twoU 3)
      rw [hneg] at hlin; rw [← h34, hlin]; simp [signOf]
    ext j
    have hj := congrFun hcomb j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    simp [flipNode, edge9, hsrc.1, hsrc.2, signOf] at hj ⊢
    linarith
  | 6 =>
    have hsrc : o 4 = false ∧ o 5 = true := by
      simpa [isSource, edge9, List.finRange] using hs
    have h45 : linRefl9 6 (-twoU 4 + twoU 5) = twoU 4 - twoU 5 := by
      ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [hfix 0 (by decide) (by decide), hfix 1 (by decide) (by decide),
      hfix 2 (by decide) (by decide), hfix 3 (by decide) (by decide),
      hfix 6 (by decide) (by decide), hfix 7 (by decide) (by decide)]
    have hcomb : signOf (o 4) • linRefl9 6 (twoU 4) + signOf (o 5) • linRefl9 6 (twoU 5) =
        twoU 4 - twoU 5 := by
      rw [hsrc.1, hsrc.2]
      have hlin := linRefl9_add 6 (-twoU 4) (twoU 5)
      have hneg : linRefl9 6 (-twoU 4) = -linRefl9 6 (twoU 4) := by
        simpa using linRefl9_smul 6 (-1) (twoU 4)
      rw [hneg] at hlin; rw [← h45, hlin]; simp [signOf]
    ext j
    have hj := congrFun hcomb j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    simp [flipNode, edge9, hsrc.1, hsrc.2, signOf] at hj ⊢
    linarith
  | 7 =>
    have hsrc : o 5 = false ∧ o 6 = true := by
      simpa [isSource, edge9, List.finRange] using hs
    have h56 : linRefl9 7 (-twoU 5 + twoU 6) = twoU 5 - twoU 6 := by
      ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [hfix 0 (by decide) (by decide), hfix 1 (by decide) (by decide),
      hfix 2 (by decide) (by decide), hfix 3 (by decide) (by decide),
      hfix 4 (by decide) (by decide), hfix 7 (by decide) (by decide)]
    have hcomb : signOf (o 5) • linRefl9 7 (twoU 5) + signOf (o 6) • linRefl9 7 (twoU 6) =
        twoU 5 - twoU 6 := by
      rw [hsrc.1, hsrc.2]
      have hlin := linRefl9_add 7 (-twoU 5) (twoU 6)
      have hneg : linRefl9 7 (-twoU 5) = -linRefl9 7 (twoU 5) := by
        simpa using linRefl9_smul 7 (-1) (twoU 5)
      rw [hneg] at hlin; rw [← h56, hlin]; simp [signOf]
    ext j
    have hj := congrFun hcomb j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    simp [flipNode, edge9, hsrc.1, hsrc.2, signOf] at hj ⊢
    linarith
  | 8 =>
    have hsrc : o 6 = false ∧ o 7 = false := by
      simpa [isSource, edge9, List.finRange] using hs
    have h67 : linRefl9 8 (-twoU 6 - twoU 7) = twoU 6 + twoU 7 := by
      ext j; fin_cases j <;> decide +kernel
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rw [hfix 0 (by decide) (by decide), hfix 1 (by decide) (by decide),
      hfix 2 (by decide) (by decide), hfix 3 (by decide) (by decide),
      hfix 4 (by decide) (by decide), hfix 5 (by decide) (by decide)]
    have hcomb : signOf (o 6) • linRefl9 8 (twoU 6) + signOf (o 7) • linRefl9 8 (twoU 7) =
        twoU 6 + twoU 7 := by
      rw [hsrc.1, hsrc.2]
      have hlin : linRefl9 8 (-twoU 6 - twoU 7) = -linRefl9 8 (twoU 6) - linRefl9 8 (twoU 7) := by
        have hsub : -twoU 6 - twoU 7 = (-twoU 6) + (-twoU 7) := by ext j; simp; ring
        rw [hsub, linRefl9_add]
        have hn6 : linRefl9 8 (-twoU 6) = -linRefl9 8 (twoU 6) := by
          simpa using linRefl9_smul 8 (-1) (twoU 6)
        have hn7 : linRefl9 8 (-twoU 7) = -linRefl9 8 (twoU 7) := by
          simpa using linRefl9_smul 8 (-1) (twoU 7)
        rw [hn6, hn7]; ext j; simp; ring
      rw [← h67, hlin]; ext j; simp [signOf]; ring
    ext j
    have hj := congrFun hcomb j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    simp [flipNode, edge9, hsrc.1, hsrc.2, signOf] at hj ⊢
    linarith

/-- One 9-mirror step along an ordered list `ord` of nodes (applying `ord.head` first). -/
def stepOrd (ord : List (Fin 9)) (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ord.foldl (fun acc v => reflect9 v acc) x

theorem stepOrd_append (l1 l2 : List (Fin 9)) (x : Fin 8 → ℤ) :
    stepOrd (l1 ++ l2) x = stepOrd l2 (stepOrd l1 x) :=
  List.foldl_append

/-- Conjugating an iterated map by an involution `r`: `(r ∘ f ∘ r)^[n] x = r (f^[n] (r x))`. -/
theorem iter_conj (r f : (Fin 8 → ℤ) → (Fin 8 → ℤ)) (hr : ∀ x, r (r x) = x) (n : ℕ)
    (x : Fin 8 → ℤ) :
    (fun y => r (f (r y)))^[n] x = r (f^[n] (r x)) := by
  induction n generalizing x with
  | zero => simp [hr]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hr]

/-- Moving the leading mirror `v` to the back conjugates `stepOrd` by `reflect9 v`, hence turns
a 30-step pure translation `x + dayVec o` into `x + dayVec (flipNode v o)` whenever `v` is a source! -/
theorem source_flip_iter30 (v : Fin 9) (rest : List (Fin 9)) (o : Fin 8 → Bool)
    (hs : isSource v o = true)
    (h30 : ∀ x, (stepOrd (v :: rest))^[30] x = x + dayVec o) :
    ∀ x, (stepOrd (rest ++ [v]))^[30] x = x + dayVec (flipNode v o) := by
  intro x
  have hconj : stepOrd (rest ++ [v]) = fun y => reflect9 v (stepOrd (v :: rest) (reflect9 v y)) := by
    funext y
    unfold stepOrd
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_cons, reflect9_invol]
  rw [hconj, iter_conj (reflect9 v) (stepOrd (v :: rest)) (reflect9_invol v) 30 x,
    h30 (reflect9 v x), reflect9_conj_trans, linRefl9_source_flip v o hs]

/-- Base case: 30 bipartite 9-mirror turns (`G9` then `F9`, matching `bipOrient`) equal exact
translation `x + dayVec bipOrient = x + Tday` for EVERY `x : Fin 8 → ℤ`! -/
def bipOrd : List (Fin 9) := [1, 4, 6, 8, 3, 2, 5, 7, 0]

/-- Plain function view of `E8lit` to avoid `Matrix` semireducibility under `rw`. -/
def e8Entry (i j : Fin 8) : ℤ := E8lit i j

/-- Affine matrix of `reflect9 v` embedded in `GL(9, Z)` acting on `(x, 1)`. -/
def affRefl9 (v : Fin 9) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j =>
    match v with
    | ⟨0, _⟩ =>
      if hi : i.val < 8 then
        if j.val < 8 then
          (if i = j then 1 else 0) - θ ⟨i.val, hi⟩ * (if j.val = 7 then 1 else 0)
        else θ ⟨i.val, hi⟩
      else if i = j then 1 else 0
    | ⟨k + 1, hk⟩ =>
      if hi : i.val < 8 then
        if hj : j.val < 8 then
          (if i = j then 1 else 0) - (if i.val = k then e8Entry ⟨k, by omega⟩ ⟨j.val, hj⟩ else 0)
        else 0
      else if i = j then 1 else 0

def embedAff (x : Fin 8 → ℤ) : Fin 9 → ℤ :=
  fun i => if hi : i.val < 8 then x ⟨i.val, hi⟩ else 1

theorem affRefl9_mulVec (v : Fin 9) (x : Fin 8 → ℤ) :
    affRefl9 v *ᵥ embedAff x = embedAff (reflect9 v x) := by
  match v with
  | ⟨0, _⟩ =>
    have hpair_th : pair8 x θ = x 7 := by
      simp [pair8, θ, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [affRefl9, embedAff, reflect9, sTheta, hpair_th, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
      simp [θ, Matrix.vecHead, Matrix.vecTail]
      try ring
  | ⟨k + 1, hk⟩ =>
    ext i
    simp only [affRefl9, embedAff, reflect9, Matrix.mulVec, dotProduct, Matrix.of_apply]
    by_cases hi : i.val < 8
    · simp only [hi, dite_true]
      rw [Fin.sum_univ_castSucc]
      have h8 : ¬ (Fin.last 8).val < 8 := by simp [Fin.last]
      simp only [h8, dite_false, zero_mul, add_zero]
      have hterm : ∀ j : Fin 8,
          (if hj : (Fin.castSucc j).val < 8 then
              (if i = Fin.castSucc j then (1 : ℤ) else 0) -
                (if i.val = k then e8Entry ⟨k, by omega⟩ ⟨(Fin.castSucc j).val, hj⟩ else 0)
            else 0) * (if hj : (Fin.castSucc j).val < 8 then x ⟨(Fin.castSucc j).val, hj⟩ else 1) =
            (if j = ⟨i.val, hi⟩ then x j else 0) -
            (if i.val = k then e8Entry ⟨k, by omega⟩ j * x j else 0) := by
        intro j
        simp only [Fin.val_castSucc, j.isLt, dite_true, Fin.eta]
        have hEq : (i = Fin.castSucc j) ↔ (j = ⟨i.val, hi⟩) := by
          simp [Fin.ext_iff, eq_comm]
        rw [if_congr hEq rfl rfl]
        by_cases hji : j = ⟨i.val, hi⟩ <;> by_cases hik : i.val = k <;>
          (simp only [hji, ite_true, ite_false]; simp only [hik, ite_true, ite_false]; ring)
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      rw [s8_eq_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hik : i.val = k
      · simp [hik, e8Entry, p8, Matrix.mulVec, dotProduct]
      · have hfin : (⟨i.val, hi⟩ : Fin 8) ≠ ⟨k, by omega⟩ := fun h => hik (congrArg Fin.val h)
        simp [hfin, hik]
    · simp only [hi, dite_false]
      have hi8 : i = Fin.last 8 := Fin.ext (by simp [Fin.last]; omega)
      subst hi8
      rw [Fin.sum_univ_castSucc]
      rw [Finset.sum_eq_zero (fun j _ => by
        have hne : (8 : Fin 9) ≠ Fin.castSucc j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]), zero_add]
      simp [Fin.last]

def M_bipAff : Matrix (Fin 9) (Fin 9) ℤ :=
  bipOrd.foldl (fun acc v => affRefl9 v * acc) 1

theorem stepOrd_bip_aff (x : Fin 8 → ℤ) :
    M_bipAff *ᵥ embedAff x = embedAff (stepOrd bipOrd x) := by
  simp only [M_bipAff, stepOrd, bipOrd, List.foldl_cons, List.foldl_nil, Matrix.mul_one]
  simp only [← Matrix.mulVec_mulVec, affRefl9_mulVec]

theorem M_bipAff_pow30 : M_bipAff ^ 30 =
    Matrix.of (fun i j : Fin 9 =>
      if i = j then 1 else if hi : i.val < 8 then if j = 8 then Tday ⟨i.val, hi⟩ else 0 else 0) := by
  decide +kernel

theorem stepOrd_bip_iter30 (x : Fin 8 → ℤ) :
    (stepOrd bipOrd)^[30] x = x + dayVec bipOrient := by
  have hiter : ∀ n : ℕ, (M_bipAff ^ n) *ᵥ embedAff x = embedAff ((stepOrd bipOrd)^[n] x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, stepOrd_bip_aff, Function.iterate_succ_apply']
  have h30 := hiter 30
  rw [M_bipAff_pow30] at h30
  rw [dayVec_bip]
  ext k
  have hk := congrFun h30 (Fin.castSucc k)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, embedAff] at hk
  rw [Fin.sum_univ_castSucc] at hk
  simp only [Fin.val_castSucc, k.isLt, dite_true, Fin.eta, Fin.last] at hk
  have hne8 : Fin.castSucc k ≠ ⟨8, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hsum : ∑ j : Fin 8,
      (if Fin.castSucc k = Fin.castSucc j then (1 : ℤ)
       else if Fin.castSucc j = 8 then Tday k else 0) * x j = x k := by
    have hterm : ∀ j : Fin 8,
        (if Fin.castSucc k = Fin.castSucc j then (1 : ℤ)
         else if Fin.castSucc j = 8 then Tday k else 0) * x j =
          if j = k then x j else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp
      · have h1 : Fin.castSucc k ≠ Fin.castSucc j := fun h => hjk (Fin.castSucc_inj.mp h).symm
        have h2 : Fin.castSucc j ≠ (8 : Fin 9) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [h1, h2, hjk]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  have hlast : (if Fin.castSucc k = ⟨8, by omega⟩ then (1 : ℤ)
      else if (⟨8, by omega⟩ : Fin 9) = 8 then Tday k else 0) *
      (if h : (8 : ℕ) < 8 then x ⟨8, h⟩ else 1) = Tday k := by
    simp only [hne8, ite_false]
    simp
  have hsum' : ∑ j : Fin 8,
      (if Fin.castSucc k = Fin.castSucc j then (1 : ℤ)
       else if Fin.castSucc j = 8 then Tday k else 0) *
        (if hj : j.val < 8 then x ⟨j.val, hj⟩ else 1) = x k := by
    convert hsum using 2 with j
    simp [j.isLt]
  rw [hsum', hlast] at hk
  exact hk.symm

/-- Bitmask encoding of an orientation `o : Fin 8 → Bool` into `Fin 256` (`0..255`). -/
def maskOfOrient (o : Fin 8 → Bool) : ℕ :=
  (if o 0 then 1 else 0) + (if o 1 then 2 else 0) + (if o 2 then 4 else 0) +
  (if o 3 then 8 else 0) + (if o 4 then 16 else 0) + (if o 5 then 32 else 0) +
  (if o 6 then 64 else 0) + (if o 7 then 128 else 0)

def orientOfMask (m : ℕ) : Fin 8 → Bool := fun k => m.testBit k.val

/-- BFS reachability step from a visited boolean list of length `256` via valid `isSource` flips. -/
def reachStep (vis : List Bool) : List Bool :=
  (List.range 256).map fun m =>
    (vis.getD m false) ||
    (List.finRange 9).any fun v =>
      let o := orientOfMask m
      let prev := flipNode v o
      let pm := maskOfOrient prev
      (vis.getD pm false) && isSource v prev

def reachFromBip : List Bool :=
  let init := (List.range 256).map fun m => m == maskOfOrient bipOrient
  Nat.repeat reachStep 19 init

/-- **All 256 acyclic orientations of `EDGES9` are connected to `bipOrient` by valid source-to-sink
flips (`CRY-298`, graph diameter `19`):** together with `stepOrd_bip_iter30` and `source_flip_iter30`,
this proves that every one of the 256 cuts of `EDGES9` has 30-step day translation equal to `dayVec o`. -/
theorem all_256_orientations_reachable :
    reachFromBip.count true = 256 := by
  decide +kernel

/-! ## §2 Electroweak `3/8` and universal 256-cut charge anatomy (CRY-285, CRY-298) -/

/-- Cleared-denominator integer dual vectors of the put-in SM and room linear forms:
`pair8 x w_c1 = c1 x`, `pair8 x w_c2 = c2 x`, `pair8 x wT3_2 = 2*T3 x`, `pair8 x wY_6 = 6*Y x`,
`pair8 x wQ_3 = 3*Q x`, `pair8 x wZ_8 = 8*Z_GUT x`, `pair8 x wZalt_8 = 8*Z_alt x`,
`pair8 x wBL_3 = 3*BL x`, `pair8 x wHML_3 = 3*HML x`, and `v1D` (1D room complement of `A_3`). -/
def wC1 : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 0, 0, 0]
def wC2 : Fin 8 → ℤ := ![0, 0, 1, 0, 0, 0, 0, 0]
def wT3_2 : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]
def wY_6 : Fin 8 → ℤ := ![-2, -3, -4, -6, 0, 0, 0, 0]
def wQ_3 : Fin 8 → ℤ := ![-1, 0, -2, -3, 0, 0, 0, 0]
def wZ_8 : Fin 8 → ℤ := ![1, 4, 2, 3, 0, 0, 0, 0]
def wZalt_8 : Fin 8 → ℤ := ![-1, 1, -2, -3, 0, 0, 0, 0]
def wBL_3 : Fin 8 → ℤ := ![4, 6, 8, 12, 12, 9, 6, 3]
def wHML_3 : Fin 8 → ℤ := ![-2, -3, -4, -6, -3, 0, 0, 0]
def v1D : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 0, 0, 0]

/-- Direct linear forms on `x : Fin 8 → ℤ` (cleared of denominators). -/
def c1 (x : Fin 8 → ℤ) : ℤ := pair8 x wC1
def c2 (x : Fin 8 → ℤ) : ℤ := pair8 x wC2
def twoT3 (x : Fin 8 → ℤ) : ℤ := 2 * x 1 - x 3
def sixY (x : Fin 8 → ℤ) : ℤ := 6 * x 4 - 5 * x 3
def threeQ (x : Fin 8 → ℤ) : ℤ := 3 * x 1 - 4 * x 3 + 3 * x 4
def fortyEightZ (x : Fin 8 → ℤ) : ℤ := 15 * twoT3 x - 3 * sixY x
def bl3 (x : Fin 8 → ℤ) : ℤ := 3 * x 4 - 2 * x 3
def hml3 (x : Fin 8 → ℤ) : ℤ := 3 * x 5 - 2 * x 3
def c2Col (x : Fin 8 → ℤ) : ℤ := c1 x ^ 2 + c1 x * c2 x + c2 x ^ 2

/-- Every cleared-denominator dual vector reproduces its exact linear form on ALL `x : Fin 8 → ℤ`. -/
theorem dual_forms_eq (x : Fin 8 → ℤ) :
    pair8 x wT3_2 = twoT3 x ∧
    pair8 x wY_6 = sixY x ∧
    pair8 x wQ_3 = threeQ x ∧
    6 * pair8 x wZ_8 = fortyEightZ x ∧
    pair8 x wBL_3 = bl3 x ∧
    pair8 x wHML_3 = hml3 x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [pair8, wT3_2, wY_6, wQ_3, wZ_8, wBL_3, wHML_3, twoT3, sixY, threeQ, fortyEightZ,
      bl3, hml3, E8lit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring)

/-- **Textbook electroweak geometry and `sin^2(theta_W) = 3/8` (`CRY-298`, shape not a result):**
`w_T3 ⊥ w_Y`, `w_T3^2 = 1/2`, `w_Y^2 = 5/6`, `w_Q^2 = 4/3`, `w_T3^2 / w_Q^2 = 3/8`,
`w_Q ⊥ w_Z`, `w_Z^2 = 5/16`, `w_HML^2 = 4/3`, `w_BL^2 = 4/3`, and `v_1D^2 = 20`. -/
theorem ew_geometry_and_sin2 :
    pair8 wT3_2 wY_6 = 0 ∧
    q8 wT3_2 = 2 ∧
    q8 wY_6 = 30 ∧
    q8 wQ_3 = 12 ∧
    pair8 wQ_3 wZ_8 = 0 ∧
    q8 wZ_8 = 20 ∧
    q8 wHML_3 = 12 ∧
    q8 wBL_3 = 12 ∧
    q8 v1D = 20 ∧
    ((q8 wT3_2 : ℚ) / 4) / ((q8 wQ_3 : ℚ) / 9) = 3 / 8 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  have h1 : q8 wT3_2 = 2 := by decide +kernel
  have h2 : q8 wQ_3 = 12 := by decide +kernel
  rw [h1, h2]; norm_num

/-- Exact closed formulas for every SM and room charge evaluated on `dayVec o` across all 256 cuts. -/
theorem dayVec_charge_formulas (o : Fin 8 → Bool) :
    c1 (dayVec o) = 2 * signOf (o 0) ∧
    c2 (dayVec o) = -signOf (o 0) + 3 * signOf (o 1) ∧
    twoT3 (dayVec o) = -3 * signOf (o 2) ∧
    sixY (dayVec o) = -15 * signOf (o 3) ∧
    2 * threeQ (dayVec o) = -9 * signOf (o 2) - 15 * signOf (o 3) ∧
    2 * pair8 (dayVec o) wZ_8 = -15 * signOf (o 2) + 15 * signOf (o 3) ∧
    2 * pair8 (dayVec o) wZalt_8 = -15 * signOf (o 2) - 15 * signOf (o 3) ∧
    hml3 (dayVec o) = -6 * signOf (o 3) - 6 * signOf (o 4) := by
  have h2 := two_smul_dayVec o
  have hmul : ∀ w : Fin 8 → ℤ,
      2 * pair8 (dayVec o) w = ∑ k : Fin 8, signOf (o k) * pair8 (twoU k) w := by
    intro w
    calc 2 * pair8 (dayVec o) w = pair8 ((2 : ℤ) • dayVec o) w := (pair8_smul_left 2 _ _).symm
      _ = pair8 (twoEdgeSum o) w := by rw [h2]
      _ = ∑ k : Fin 8, pair8 (signOf (o k) • twoU k) w := pair8_sum_left _ _ _
      _ = ∑ k : Fin 8, signOf (o k) * pair8 (twoU k) w := by
          refine Finset.sum_congr rfl fun k _ => pair8_smul_left _ _ _
  have hc1 : 2 * c1 (dayVec o) = 4 * signOf (o 0) := by
    change 2 * pair8 (dayVec o) wC1 = _
    rw [hmul wC1, Fin.sum_univ_eight]
    have : pair8 (twoU 0) wC1 = 4 ∧ pair8 (twoU 1) wC1 = 0 ∧ pair8 (twoU 2) wC1 = 0 ∧
      pair8 (twoU 3) wC1 = 0 ∧ pair8 (twoU 4) wC1 = 0 ∧ pair8 (twoU 5) wC1 = 0 ∧
      pair8 (twoU 6) wC1 = 0 ∧ pair8 (twoU 7) wC1 = 0 := by decide +kernel
    rcases this with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rw [a0, a1, a2, a3, a4, a5, a6, a7]; ring
  have hc2 : 2 * c2 (dayVec o) = -2 * signOf (o 0) + 6 * signOf (o 1) := by
    change 2 * pair8 (dayVec o) wC2 = _
    rw [hmul wC2, Fin.sum_univ_eight]
    have : pair8 (twoU 0) wC2 = -2 ∧ pair8 (twoU 1) wC2 = 6 ∧ pair8 (twoU 2) wC2 = 0 ∧
      pair8 (twoU 3) wC2 = 0 ∧ pair8 (twoU 4) wC2 = 0 ∧ pair8 (twoU 5) wC2 = 0 ∧
      pair8 (twoU 6) wC2 = 0 ∧ pair8 (twoU 7) wC2 = 0 := by decide +kernel
    rcases this with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rw [a0, a1, a2, a3, a4, a5, a6, a7]; ring
  have ht3 : 2 * twoT3 (dayVec o) = -6 * signOf (o 2) := by
    rw [← (dual_forms_eq (dayVec o)).1, hmul wT3_2, Fin.sum_univ_eight]
    have : pair8 (twoU 0) wT3_2 = 0 ∧ pair8 (twoU 1) wT3_2 = 0 ∧ pair8 (twoU 2) wT3_2 = -6 ∧
      pair8 (twoU 3) wT3_2 = 0 ∧ pair8 (twoU 4) wT3_2 = 0 ∧ pair8 (twoU 5) wT3_2 = 0 ∧
      pair8 (twoU 6) wT3_2 = 0 ∧ pair8 (twoU 7) wT3_2 = 0 := by decide +kernel
    rcases this with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rw [a0, a1, a2, a3, a4, a5, a6, a7]; ring
  have hy : 2 * sixY (dayVec o) = -30 * signOf (o 3) := by
    rw [← (dual_forms_eq (dayVec o)).2.1, hmul wY_6, Fin.sum_univ_eight]
    have : pair8 (twoU 0) wY_6 = 0 ∧ pair8 (twoU 1) wY_6 = 0 ∧ pair8 (twoU 2) wY_6 = 0 ∧
      pair8 (twoU 3) wY_6 = -30 ∧ pair8 (twoU 4) wY_6 = 0 ∧ pair8 (twoU 5) wY_6 = 0 ∧
      pair8 (twoU 6) wY_6 = 0 ∧ pair8 (twoU 7) wY_6 = 0 := by decide +kernel
    rcases this with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rw [a0, a1, a2, a3, a4, a5, a6, a7]; ring
  have hq : 2 * threeQ (dayVec o) = -9 * signOf (o 2) - 15 * signOf (o 3) := by
    rw [← (dual_forms_eq (dayVec o)).2.2.1, hmul wQ_3, Fin.sum_univ_eight]
    have : pair8 (twoU 0) wQ_3 = 0 ∧ pair8 (twoU 1) wQ_3 = 0 ∧ pair8 (twoU 2) wQ_3 = -9 ∧
      pair8 (twoU 3) wQ_3 = -15 ∧ pair8 (twoU 4) wQ_3 = 0 ∧ pair8 (twoU 5) wQ_3 = 0 ∧
      pair8 (twoU 6) wQ_3 = 0 ∧ pair8 (twoU 7) wQ_3 = 0 := by decide +kernel
    rcases this with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rw [a0, a1, a2, a3, a4, a5, a6, a7]; ring
  have hz : 2 * pair8 (dayVec o) wZ_8 = -15 * signOf (o 2) + 15 * signOf (o 3) := by
    rw [hmul wZ_8, Fin.sum_univ_eight]
    have : pair8 (twoU 0) wZ_8 = 0 ∧ pair8 (twoU 1) wZ_8 = 0 ∧ pair8 (twoU 2) wZ_8 = -15 ∧
      pair8 (twoU 3) wZ_8 = 15 ∧ pair8 (twoU 4) wZ_8 = 0 ∧ pair8 (twoU 5) wZ_8 = 0 ∧
      pair8 (twoU 6) wZ_8 = 0 ∧ pair8 (twoU 7) wZ_8 = 0 := by decide +kernel
    rcases this with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rw [a0, a1, a2, a3, a4, a5, a6, a7]; ring
  have hzalt : 2 * pair8 (dayVec o) wZalt_8 = -15 * signOf (o 2) - 15 * signOf (o 3) := by
    rw [hmul wZalt_8, Fin.sum_univ_eight]
    have : pair8 (twoU 0) wZalt_8 = 0 ∧ pair8 (twoU 1) wZalt_8 = 0 ∧ pair8 (twoU 2) wZalt_8 = -15 ∧
      pair8 (twoU 3) wZalt_8 = -15 ∧ pair8 (twoU 4) wZalt_8 = 0 ∧ pair8 (twoU 5) wZalt_8 = 0 ∧
      pair8 (twoU 6) wZalt_8 = 0 ∧ pair8 (twoU 7) wZalt_8 = 0 := by decide +kernel
    rcases this with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rw [a0, a1, a2, a3, a4, a5, a6, a7]; ring
  have hhml : 2 * hml3 (dayVec o) = -12 * signOf (o 3) - 12 * signOf (o 4) := by
    rw [← (dual_forms_eq (dayVec o)).2.2.2.2.2, hmul wHML_3, Fin.sum_univ_eight]
    have : pair8 (twoU 0) wHML_3 = 0 ∧ pair8 (twoU 1) wHML_3 = 0 ∧ pair8 (twoU 2) wHML_3 = 0 ∧
      pair8 (twoU 3) wHML_3 = -12 ∧ pair8 (twoU 4) wHML_3 = -12 ∧ pair8 (twoU 5) wHML_3 = 0 ∧
      pair8 (twoU 6) wHML_3 = 0 ∧ pair8 (twoU 7) wHML_3 = 0 := by decide +kernel
    rcases this with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    rw [a0, a1, a2, a3, a4, a5, a6, a7]; ring
  exact ⟨by omega, by omega, by omega, by omega, hq, hz, hzalt, by omega⟩

/-- **Zero of 256 cuts keep any single SM charge steady off the stack (`CRY-285, CRY-298`):**
for EVERY orientation `o`, all five of `c1`, `c2`, `T3`, `Y`, and `Q` drift strictly nonzero. -/
theorem no_single_SM_charge_invariant (o : Fin 8 → Bool) :
    c1 (dayVec o) ≠ 0 ∧ c2 (dayVec o) ≠ 0 ∧ twoT3 (dayVec o) ≠ 0 ∧
    sixY (dayVec o) ≠ 0 ∧ threeQ (dayVec o) ≠ 0 := by
  rcases dayVec_charge_formulas o with ⟨hc1, hc2, ht3, hy, hq, _, _, _⟩
  have h0 : signOf (o 0) = 1 ∨ signOf (o 0) = -1 := by cases o 0 <;> simp [signOf]
  have h1 : signOf (o 1) = 1 ∨ signOf (o 1) = -1 := by cases o 1 <;> simp [signOf]
  have h2 : signOf (o 2) = 1 ∨ signOf (o 2) = -1 := by cases o 2 <;> simp [signOf]
  have h3 : signOf (o 3) = 1 ∨ signOf (o 3) = -1 := by cases o 3 <;> simp [signOf]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **`Z_GUT` invariance criterion (`CRY-298`):** across all 256 cuts, `Z_GUT = (5*T3 - 3*Y)/8`
is day-invariant if and only if `o 2 = o 3` (`128/256` cuts), while `Z_alt = (5*T3 + 3*Y)/8` is
day-invariant if and only if `o 2 ≠ o 3` (`128/256` cuts). -/
theorem Z_GUT_invariant_iff (o : Fin 8 → Bool) :
    (pair8 (dayVec o) wZ_8 = 0 ↔ o 2 = o 3) ∧
    (pair8 (dayVec o) wZalt_8 = 0 ↔ o 2 ≠ o 3) := by
  rcases dayVec_charge_formulas o with ⟨_, _, _, _, _, hz, hzalt, _⟩
  constructor <;> (cases h2 : o 2 <;> cases h3 : o 3 <;> simp [signOf, h2, h3] at hz hzalt ⊢ <;> omega)

/-- **Colour invariance criterion (`CRY-298`):** `c1 - c2` is day-invariant iff `o 0 = o 1`,
while `2*c1 + c2` is day-invariant iff `o 0 ≠ o 1`. -/
theorem colour_invariant_iff (o : Fin 8 → Bool) :
    (c1 (dayVec o) - c2 (dayVec o) = 0 ↔ o 0 = o 1) ∧
    (2 * c1 (dayVec o) + c2 (dayVec o) = 0 ↔ o 0 ≠ o 1) := by
  rcases dayVec_charge_formulas o with ⟨hc1, hc2, _, _, _, _, _, _⟩
  constructor <;> (cases h0 : o 0 <;> cases h1 : o 1 <;> simp [signOf, h0, h1] at hc1 hc2 ⊢ <;> omega)

/-- **`HML` invariance criterion (`CRY-298`):** `heavy - light` is day-invariant iff `o 3 ≠ o 4`. -/
theorem HML_invariant_iff (o : Fin 8 → Bool) :
    hml3 (dayVec o) = 0 ↔ o 3 ≠ o 4 := by
  rcases dayVec_charge_formulas o with ⟨_, _, _, _, _, _, _, hhml⟩
  cases h3 : o 3 <;> cases h4 : o 4 <;> simp [signOf, h3, h4] at hhml ⊢ <;> omega

/-- **Constant `(8, 12, 5, 5)` orthogonal `(col, EW, 1D-room, A_3-room)` square split across all
256 orientations (`CRY-285, CRY-298`):** `2*T = twoCol + twoEW + two1D + twoA3` with all four
pieces pairwise orthogonal and squared norms `(32, 48, 20, 20) = 4 * (8, 12, 5, 5)`. -/
theorem room_split_5_5_all_cuts (o : Fin 8 → Bool) :
    let twoCol := signOf (o 0) • twoU 0 + signOf (o 1) • twoU 1
    let twoEW  := signOf (o 2) • twoU 2 + signOf (o 3) • twoU 3
    let two1D  := signOf (o 4) • twoU 4
    let twoA3  := signOf (o 5) • twoU 5 + signOf (o 6) • twoU 6 + signOf (o 7) • twoU 7
    (2 : ℤ) • dayVec o = twoCol + twoEW + two1D + twoA3 ∧
    q8 twoCol = 4 * 8 ∧ q8 twoEW = 4 * 12 ∧ q8 two1D = 4 * 5 ∧ q8 twoA3 = 4 * 5 ∧
    pair8 twoCol twoEW = 0 ∧ pair8 twoCol two1D = 0 ∧ pair8 twoCol twoA3 = 0 ∧
    pair8 twoEW two1D = 0 ∧ pair8 twoEW twoA3 = 0 ∧ pair8 two1D twoA3 = 0 := by
  intro twoCol twoEW two1D twoA3
  have hsum : (2 : ℤ) • dayVec o = twoCol + twoEW + two1D + twoA3 := by
    rw [two_smul_dayVec]
    simp only [twoEdgeSum, Fin.sum_univ_eight, twoCol, twoEW, two1D, twoA3]
    ext k; simp; ring
  have hpair : ∀ a b : Fin 8,
      pair8 (signOf (o a) • twoU a) (signOf (o b) • twoU b) =
        if a = b then twoUdiag a else 0 := by
    intro a b
    rw [pair8_smul_left, pair8_smul_right, twoU_gram]
    by_cases hab : a = b
    · subst hab; simp only [ite_true]
      calc signOf (o a) * (signOf (o a) * twoUdiag a)
          = (signOf (o a) * signOf (o a)) * twoUdiag a := by ring
        _ = twoUdiag a := by rw [signOf_sq, one_mul]
    · simp only [hab, ite_false, mul_zero]
  have hpair_right : ∀ x y z : Fin 8 → ℤ, pair8 x (y + z) = pair8 x y + pair8 x z := by
    intro x y z; rw [pair8_symm, pair8_add_left, pair8_symm y, pair8_symm z]
  refine ⟨hsum, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change pair8 twoCol twoCol = _
    simp only [twoCol, pair8_add_left, hpair_right, hpair]; decide +kernel
  · change pair8 twoEW twoEW = _
    simp only [twoEW, pair8_add_left, hpair_right, hpair]; decide +kernel
  · change pair8 two1D two1D = _
    simp only [two1D, hpair]; decide +kernel
  · change pair8 twoA3 twoA3 = _
    simp only [twoA3, pair8_add_left, hpair_right, hpair]; decide +kernel
  · simp only [twoCol, twoEW, pair8_add_left, hpair_right, hpair]; decide +kernel
  · simp only [twoCol, two1D, pair8_add_left, hpair]; decide +kernel
  · simp only [twoCol, twoA3, pair8_add_left, hpair_right, hpair]; decide +kernel
  · simp only [twoEW, two1D, pair8_add_left, hpair]; decide +kernel
  · simp only [twoEW, twoA3, pair8_add_left, hpair_right, hpair]; decide +kernel
  · simp only [two1D, twoA3, hpair_right, hpair]; decide +kernel

/-! ## §3 Universal `halfF` invariance of `HML` on ALL of `Z^8` (CRY-298) -/

/-- The frame-counting half-step `halfF` on `Z^8` (`s_3 o s_2 o s_5 o s_7 o s_theta`, mutually
commuting mirrors of `F9`). -/
def halfF8 (x : Fin 8 → ℤ) : Fin 8 → ℤ :=
  s8 2 (s8 1 (s8 4 (s8 6 (sTheta x))))

/-- **Universal `halfF` invariance of `heavy - light` (`CRY-298`):** `hml3 (halfF8 x) = hml3 x`
identically for EVERY `x : Fin 8 → ℤ` (in particular, `d_HML = 0` on all 240 roots of E8), because
`w_HML` is orthogonal to all five mirrors `{theta, 7, 5, 2, 3}` of `halfF`. -/
theorem halfF8_preserves_HML (x : Fin 8 → ℤ) : hml3 (halfF8 x) = hml3 x := by
  have h1 : ∀ y : Fin 8 → ℤ, hml3 (s8 2 y) = hml3 y := fun y => by simp [hml3, s8]
  have h2 : ∀ y : Fin 8 → ℤ, hml3 (s8 1 y) = hml3 y := fun y => by simp [hml3, s8]
  have h3 : ∀ y : Fin 8 → ℤ, hml3 (s8 4 y) = hml3 y := fun y => by simp [hml3, s8]
  have h4 : ∀ y : Fin 8 → ℤ, hml3 (s8 6 y) = hml3 y := fun y => by simp [hml3, s8]
  have h5 : ∀ y : Fin 8 → ℤ, hml3 (sTheta y) = hml3 y := fun y => by
    simp [hml3, sTheta, θ]; ring
  unfold halfF8
  rw [h1, h2, h3, h4, h5]

/-! ## §4 Exact linear and cubic anomaly traces across the 4 matter copies (CRY-298) -/

/-- The four 16-root matter copies `(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)` filtered from
E8's `240` certified roots `E8Storeys.rootList (k := 8) P8`. -/
def copyRoots (a b c : ℤ) : List (Fin 8 → ℤ) :=
  (rootList (k := 8) P8).filter fun r => decide (r 5 = a ∧ r 6 = b ∧ r 7 = c)

def copy1 : List (Fin 8 → ℤ) := copyRoots 1 0 0
def copy2 : List (Fin 8 → ℤ) := copyRoots 1 1 0
def copy3 : List (Fin 8 → ℤ) := copyRoots 1 1 1
def copy4 : List (Fin 8 → ℤ) := copyRoots (-3) (-2) (-1)

/-- Linear, cubic, weak-mixed `(2*T3)^2 * X`, and colour-mixed `C2_col * X` anomaly sums on a list. -/
def anomQuad (L : List (Fin 8 → ℤ)) (f : (Fin 8 → ℤ) → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (L.foldl (fun acc r => acc + f r) 0,
   L.foldl (fun acc r => acc + f r ^ 3) 0,
   L.foldl (fun acc r => acc + twoT3 r ^ 2 * f r) 0,
   L.foldl (fun acc r => acc + c2Col r * f r) 0)

def sumPow5 (L : List (Fin 8 → ℤ)) (f : (Fin 8 → ℤ) → ℤ) : ℤ :=
  L.foldl (fun acc r => acc + f r ^ 5) 0

/-- Each of the 4 matter copies contains exactly 16 certified E8 roots. -/
theorem copy_sizes_16 :
    copy1.length = 16 ∧ copy2.length = 16 ∧ copy3.length = 16 ∧ copy4.length = 16 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Exact linear and cubic anomaly traces across all 4 copies (`CRY-298`, Hostile Read E2):**
on every copy `C1..C4`, `(sum X, sum X^3, sum (2*T3)^2 * X, sum C2_col * X) = (0, 0, 0, 0)` for
`Y` (`sixY`), `Q` (`threeQ`), `Z_GUT` (`fortyEightZ`), and `HML` (`hml3`); meanwhile `bl3` splits
`3 + 1` as `(12, 54, 6, 9)` (i.e. `(4, 2, 1/2, 3)` for `bl3/3`) on `C1, C2, C3` vs
`(-36, -324, -18, -27)` (`(-12, -12, -3/2, -9)`) on `C4`; and 5th-power `sum (sixY^5) = 4320 != 0`
(`sum(Y^5) = 5/9`) on `copy1` (confirming Hostile Read E2's single-copy higher-odd-power catch). -/
theorem copy_anomaly_traces :
    (anomQuad copy1 sixY = (0, 0, 0, 0) ∧ anomQuad copy2 sixY = (0, 0, 0, 0) ∧
     anomQuad copy3 sixY = (0, 0, 0, 0) ∧ anomQuad copy4 sixY = (0, 0, 0, 0)) ∧
    (anomQuad copy1 threeQ = (0, 0, 0, 0) ∧ anomQuad copy2 threeQ = (0, 0, 0, 0) ∧
     anomQuad copy3 threeQ = (0, 0, 0, 0) ∧ anomQuad copy4 threeQ = (0, 0, 0, 0)) ∧
    (anomQuad copy1 fortyEightZ = (0, 0, 0, 0) ∧ anomQuad copy2 fortyEightZ = (0, 0, 0, 0) ∧
     anomQuad copy3 fortyEightZ = (0, 0, 0, 0) ∧ anomQuad copy4 fortyEightZ = (0, 0, 0, 0)) ∧
    (anomQuad copy1 hml3 = (0, 0, 0, 0) ∧ anomQuad copy2 hml3 = (0, 0, 0, 0) ∧
     anomQuad copy3 hml3 = (0, 0, 0, 0) ∧ anomQuad copy4 hml3 = (0, 0, 0, 0)) ∧
    (anomQuad copy1 bl3 = (12, 54, 6, 9) ∧ anomQuad copy2 bl3 = (12, 54, 6, 9) ∧
     anomQuad copy3 bl3 = (12, 54, 6, 9) ∧ anomQuad copy4 bl3 = (-36, -324, -18, -27)) ∧
    sumPow5 copy1 sixY = 4320 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

#print axioms twoU_gram
#print axioms dayVec_sq
#print axioms dayVec_bip
#print axioms dayVec_hub
#print axioms reflect9_conj_trans
#print axioms linRefl9_source_flip
#print axioms source_flip_iter30
#print axioms stepOrd_bip_iter30
#print axioms all_256_orientations_reachable
#print axioms dual_forms_eq
#print axioms ew_geometry_and_sin2
#print axioms dayVec_charge_formulas
#print axioms no_single_SM_charge_invariant
#print axioms Z_GUT_invariant_iff
#print axioms colour_invariant_iff
#print axioms HML_invariant_iff
#print axioms room_split_5_5_all_cuts
#print axioms halfF8_preserves_HML
#print axioms copy_sizes_16
#print axioms copy_anomaly_traces

end Physics.Particles.EdgeAxes
