import Physics.SpaceTime.FourCopiesAndFourLinks

/-!
# Joining the four copies via the neutral colourless linking roots

**Records:** CRY-885
**Shows:**
- **Shown (exact integer checks over `rl`, `twelveRoots`, and `cp (lab j)` via `decide +kernel`, plus structural algebra; no `sorry`, no axiom, no `native_decide`).**
- §1 `otherPair`, `linkRoot`, `IsColourless`, `IsNeutralColourless`, `linkRoot_symm`: symmetric linking root `linkRoot j k v` defined for all `j, k : Fin 4` and `v : V`.
- §2 `linkRoot_unique`: for every `j ≠ k`, `v ∈ Copy (lab j)`, and any neutral colourless root `h` of E8 (`IsRoot E8 h ∧ elecAVec ⬝ᵥ h = 0 ∧ pairD h nodeOne = 0 ∧ pairD h nodeThree = 0`), `h - v ∈ Copy (lab k)` forces `h = linkRoot j k v` (first reducing any such `h` into `twelveRoots` via `trip h = lab j + lab k ∈.
- §3 `joins_other_copies`, `joins_in_twelveRoots`, `colourless_copy_card`, `colourless_members_join_other_copies`: every member `v ∈ Copy (lab j)` (and in particular each of the 4 colourless members `ν_L, e_L, ν^c, e^c`) joins uniquely via `h = linkRoot j k v ∈ twelveRoots` to `w = h - v ∈ Copy (lab k)` for each of the.
- §4 `joins_mirror_copies`: the `CRY-824` (`run1773`) mirror-copy reading: `v + r ∈ Copy (-lab k)` has unique neutral colourless root `r = -linkRoot j k v ∈ twelveRoots`, with `pairD v r = -1`, `pairD v (v + r) = 1`, and `-(v + r) ∈ Copy (lab k)` the mass partner of `v`.
**Does not show:**
- Any Higgs field, scalar potential, vev, or Yukawa coupling (`CRY-824`).
- Coupling to the walk (numeric in run 1773) or mass hierarchies / mixing angles.
- Why there are four copies (`lab`) or why chirality is read as `sg v 3 * sg v 4`.
**Rests on:** none (mathematics only)
-/

namespace Physics.Matter.MassPartnerLinks

open Physics.E8.Storeys
open Physics.Tick.ThreeSixtyFours (V pairD)
open Physics.Particles.Families (Trip trip Copy lab eight mem_rl copy_neg_eq)
open Physics.Particles.ThreeAndFamilies (rl cp mem_cp)
open Physics.Particles.ThreeAndTheFourth (nodeOne nodeTwo nodeThree tensT)
open Physics.Particles.Sixteen (sg)
open Physics.Tick.ChargeAbove (elecAVec)
open Physics.Particles.TwoFives (addr higgsList hyp6 hyp6_eq)
open Physics.SpaceTime.FourCopiesAndFourLinks
  (rPlusInt pairs6 twelveRoots IsMassPartner compPair)

/-! ## §1 Symmetric linking root and colourlessness predicates -/

/-- A vector in E8 is colourless if it pairs to nought with the colour nodes `nodeOne` and
`nodeThree` (`TwoFives`, `ThreeAndTheFourth`). -/
abbrev IsColourless (v : V) : Prop :=
  pairD v nodeOne = 0 ∧ pairD v nodeThree = 0

/-- A neutral colourless root of E8: `IsRoot E8 h`, electric charge `0` (`elecAVec ⬝ᵥ h = 0`),
and colour `0` (`pairD h nodeOne = 0 ∧ pairD h nodeThree = 0`). -/
abbrev IsNeutralColourless (h : V) : Prop :=
  IsRoot E8 h ∧ elecAVec ⬝ᵥ h = 0 ∧ IsColourless h

/-- Symmetric complementary pair `{a, b} = {0, 1, 2, 3} \ {j, k}` with `a < b`, for `j ≠ k`. -/
def otherPair (j k : Fin 4) : Fin 4 × Fin 4 :=
  if j < k then compPair j k else compPair k j

/-- The neutral colourless linking root joining `v ∈ Copy (lab j)` to its mass partner in
`Copy (lab k)` (`k ≠ j`): `+rPlusInt j k` for up-type / neutrino (`sg v 4 = -1`), and
`-rPlusInt a b` on `(a, b) = otherPair j k` for down-type / charged lepton (`sg v 4 = 1`). -/
def linkRoot (j k : Fin 4) (v : V) : V :=
  if sg v 4 = -1 then rPlusInt j k else -rPlusInt (otherPair j k).1 (otherPair j k).2

theorem rPlusInt_symm (j k : Fin 4) : rPlusInt j k = rPlusInt k j := by
  funext a
  simp only [rPlusInt, add_comm]

theorem otherPair_symm (j k : Fin 4) : otherPair j k = otherPair k j := by
  revert j k
  decide

theorem linkRoot_symm (j k : Fin 4) (v w : V) (hsg : sg w 4 = sg v 4) :
    linkRoot j k v = linkRoot k j w := by
  unfold linkRoot
  rw [hsg, rPlusInt_symm j k, otherPair_symm j k]

/-! ## §2 Finite checks and global uniqueness over all neutral colourless roots -/

private theorem trip_sub (x y : V) : trip (x - y) = trip x - trip y := rfl

private theorem trip_add (x y : V) : trip (x + y) = trip x + trip y := rfl

private theorem rl_norm_two : ∀ w ∈ rl, pairD w w = 2 := by
  decide +kernel

private theorem lab_sum_mem_tensT : ∀ j k : Fin 4, j ≠ k → lab j + lab k ∈ tensT := by
  decide

private theorem neutral_colourless_tensT_mem_twelveRoots :
    ∀ h ∈ rl, elecAVec ⬝ᵥ h = 0 → pairD h nodeOne = 0 → pairD h nodeThree = 0 →
      trip h ∈ tensT → h ∈ twelveRoots := by
  decide +kernel

private theorem twelveRoots_neutral_colourless :
    ∀ h ∈ twelveRoots,
      h ∈ rl ∧ elecAVec ⬝ᵥ h = 0 ∧ pairD h nodeOne = 0 ∧ pairD h nodeThree = 0 ∧
      addr h ∈ higgsList := by
  decide +kernel

private theorem twelveRoots_neg : ∀ h ∈ twelveRoots, -h ∈ twelveRoots := by
  decide +kernel

private theorem twelveRoots_with_trip_sum :
    ∀ j k : Fin 4, j ≠ k → ∀ h ∈ twelveRoots, trip h = lab j + lab k →
      h = rPlusInt j k ∨ h = -rPlusInt (otherPair j k).1 (otherPair j k).2 := by
  decide +kernel

private theorem wrong_not_root :
    ∀ j k : Fin 4, j ≠ k → ∀ v ∈ cp (lab j),
      if sg v 4 = -1 then
        pairD (-rPlusInt (otherPair j k).1 (otherPair j k).2 - v)
              (-rPlusInt (otherPair j k).1 (otherPair j k).2 - v) = 4
      else
        pairD (rPlusInt j k - v) (rPlusInt j k - v) = 4 := by
  decide +kernel

private theorem joins_all_check :
    ∀ j k : Fin 4, j ≠ k →
      ∀ v ∈ cp (lab j),
        (sg v 4 = -1 ∨ sg v 4 = 1) ∧
        linkRoot j k v ∈ twelveRoots ∧
        linkRoot j k v - v ∈ cp (lab k) ∧
        IsMassPartner v (linkRoot j k v - v) ∧
        pairD v (linkRoot j k v) = 1 ∧
        pairD v (linkRoot j k v - v) = -1 ∧
        elecAVec ⬝ᵥ v + elecAVec ⬝ᵥ (linkRoot j k v - v) = 0 ∧
        pairD v nodeOne + pairD (linkRoot j k v - v) nodeOne = 0 ∧
        pairD v nodeThree + pairD (linkRoot j k v - v) nodeThree = 0 ∧
        sg (linkRoot j k v - v) 3 * sg (linkRoot j k v - v) 4 = -(sg v 3 * sg v 4) ∧
        pairD (linkRoot j k v) nodeTwo = (if sg v 4 = -1 then 1 else -1) ∧
        6 * (linkRoot j k v) 4 - 5 * (linkRoot j k v) 3 = (if sg v 4 = -1 then -3 else 3) := by
  decide +kernel

/-- Uniqueness of the neutral colourless linking root `h` joining `v ∈ Copy (lab j)` to
`Copy (lab k)` (`k ≠ j`): any neutral colourless root `h` of E8 with `h - v ∈ Copy (lab k)`
equals `linkRoot j k v`. -/
theorem linkRoot_unique {j k : Fin 4} (hjk : j ≠ k) {v : V} (hv : v ∈ Copy (lab j))
    {h : V} (hnc : IsNeutralColourless h) (hw : h - v ∈ Copy (lab k)) :
    h = linkRoot j k v := by
  have hrl : h ∈ rl := mem_rl.1 hnc.1
  have htrip : trip h = lab j + lab k := by
    have h1 : trip (h - v) = lab k := hw.2
    have h2 : trip v = lab j := hv.2
    rw [trip_sub, h2] at h1
    calc trip h = (trip h - lab j) + lab j := (sub_add_cancel (trip h) (lab j)).symm
      _ = lab k + lab j := by rw [h1]
      _ = lab j + lab k := add_comm _ _
  have htens : trip h ∈ tensT := by
    rw [htrip]
    exact lab_sum_mem_tensT j k hjk
  have h12 : h ∈ twelveRoots :=
    neutral_colourless_tensT_mem_twelveRoots h hrl hnc.2.1 hnc.2.2.1 hnc.2.2.2 htens
  have htwo := twelveRoots_with_trip_sum j k hjk h h12 htrip
  have hw_norm : pairD (h - v) (h - v) = 2 := rl_norm_two (h - v) (mem_rl.1 hw.1)
  have hwrong := wrong_not_root j k hjk v (mem_cp.2 hv)
  have hsg : sg v 4 = -1 ∨ sg v 4 = 1 := (joins_all_check j k hjk v (mem_cp.2 hv)).1
  rcases hsg with hup | hdn
  · have hlink : linkRoot j k v = rPlusInt j k := by
      unfold linkRoot
      simp only [hup, ↓reduceIte]
    rw [hlink]
    rcases htwo with hpos | hneg
    · exact hpos
    · exfalso
      simp only [hup, ↓reduceIte] at hwrong
      rw [hneg, hwrong] at hw_norm
      norm_num at hw_norm
  · have hne : sg v 4 ≠ -1 := by omega
    have hlink : linkRoot j k v = -rPlusInt (otherPair j k).1 (otherPair j k).2 := by
      unfold linkRoot
      simp only [hne, ↓reduceIte]
    rw [hlink]
    rcases htwo with hpos | hneg
    · exfalso
      simp only [hne, ↓reduceIte] at hwrong
      rw [hpos, hwrong] at hw_norm
      norm_num at hw_norm
    · exact hneg

/-! ## §3 Main theorems: every member (and every colourless member) joins all three other copies -/

/-- **Main theorem (`HL-26.2`, `CRY-824` delta).** For every copy `j : Fin 4`, every member
`v ∈ Copy (lab j)`, and every other copy `k : Fin 4` with `k ≠ j`:
1. There exists a unique neutral colourless root `h` (`IsNeutralColourless h`) such that
   `h - v ∈ Copy (lab k)`, namely `h = linkRoot j k v`.
2. `h` lies in `twelveRoots` and has Higgs-shaped address (`addr h ∈ higgsList`).
3. For `w := linkRoot j k v - v ∈ Copy (lab k)`: `IsMassPartner v w`, `pairD v h = 1`,
   `pairD v w = -1`, electric charge and colour cancel (`elecAVec ⬝ᵥ v + elecAVec ⬝ᵥ w = 0`,
   `pairD v nodeOne + pairD w nodeOne = 0`, `pairD v nodeThree + pairD w nodeThree = 0`),
   and the hand sign flips (`sg w 3 * sg w 4 = -(sg v 3 * sg v 4)`).
4. The linking root's weak pairing is `+1` (`+1/2`) for up-type / neutrino (`sg v 4 = -1`) and
   `-1` (`-1/2`) for down-type / charged lepton (`sg v 4 = 1`), with `hyp6 h = ∓3`. -/
theorem joins_other_copies (j k : Fin 4) (hjk : j ≠ k) (v : V) (hv : v ∈ Copy (lab j)) :
    (∃! h : V, IsNeutralColourless h ∧ h - v ∈ Copy (lab k)) ∧
    IsNeutralColourless (linkRoot j k v) ∧
    linkRoot j k v ∈ twelveRoots ∧
    addr (linkRoot j k v) ∈ higgsList ∧
    linkRoot j k v - v ∈ Copy (lab k) ∧
    IsMassPartner v (linkRoot j k v - v) ∧
    pairD v (linkRoot j k v) = 1 ∧
    pairD v (linkRoot j k v - v) = -1 ∧
    elecAVec ⬝ᵥ v + elecAVec ⬝ᵥ (linkRoot j k v - v) = 0 ∧
    pairD v nodeOne + pairD (linkRoot j k v - v) nodeOne = 0 ∧
    pairD v nodeThree + pairD (linkRoot j k v - v) nodeThree = 0 ∧
    sg (linkRoot j k v - v) 3 * sg (linkRoot j k v - v) 4 = -(sg v 3 * sg v 4) ∧
    pairD (linkRoot j k v) nodeTwo = (if sg v 4 = -1 then 1 else -1) ∧
    hyp6 (linkRoot j k v) = (if sg v 4 = -1 then -3 else 3) := by
  obtain ⟨_, h12, hw_cp, hmp, hpvh, hpvw, hq, hc1, hc3, hhand, hweak, hhyp⟩ :=
    joins_all_check j k hjk v (mem_cp.2 hv)
  obtain ⟨hrl, helec, hn1, hn3, haddr⟩ := twelveRoots_neutral_colourless _ h12
  have hnc : IsNeutralColourless (linkRoot j k v) := ⟨mem_rl.2 hrl, helec, hn1, hn3⟩
  have hw : linkRoot j k v - v ∈ Copy (lab k) := mem_cp.1 hw_cp
  have huniq : ∃! h : V, IsNeutralColourless h ∧ h - v ∈ Copy (lab k) :=
    ⟨linkRoot j k v, ⟨hnc, hw⟩, fun y ⟨hy1, hy2⟩ => linkRoot_unique hjk hv hy1 hy2⟩
  have hhyp' : hyp6 (linkRoot j k v) = (if sg v 4 = -1 then -3 else 3) := by
    rw [hyp6_eq]
    exact hhyp
  exact ⟨huniq, hnc, h12, haddr, hw, hmp, hpvh, hpvw, hq, hc1, hc3, hhand, hweak, hhyp'⟩

/-- Restatement over the certified lists `cp (lab j)` and `twelveRoots` (`ExactClaimsToLean.md`,
`HL-26.2`). -/
theorem joins_in_twelveRoots (j k : Fin 4) (hjk : j ≠ k) (v : V) (hv : v ∈ cp (lab j)) :
    (∃! h : V, h ∈ twelveRoots ∧ h - v ∈ cp (lab k)) ∧
    (∀ h ∈ twelveRoots, h - v ∈ cp (lab k) →
      IsMassPartner v (h - v) ∧ pairD v h = 1 ∧ pairD v (h - v) = -1) := by
  have hv' : v ∈ Copy (lab j) := mem_cp.1 hv
  obtain ⟨_, _, h12, _, hw, hmp, hpvh, hpvw, _⟩ := joins_other_copies j k hjk v hv'
  refine ⟨⟨linkRoot j k v, ⟨h12, mem_cp.2 hw⟩, ?_⟩, ?_⟩
  · intro y ⟨hy12, hyw⟩
    obtain ⟨hy_rl, hy_e, hy_c1, hy_c3, _⟩ := twelveRoots_neutral_colourless y hy12
    exact linkRoot_unique hjk hv' ⟨mem_rl.2 hy_rl, hy_e, hy_c1, hy_c3⟩ (mem_cp.1 hyw)
  · intro y hy12 hyw
    obtain ⟨hy_rl, hy_e, hy_c1, hy_c3, _⟩ := twelveRoots_neutral_colourless y hy12
    have hy_eq : y = linkRoot j k v :=
      linkRoot_unique hjk hv' ⟨mem_rl.2 hy_rl, hy_e, hy_c1, hy_c3⟩ (mem_cp.1 hyw)
    subst hy_eq
    exact ⟨hmp, hpvh, hpvw⟩

/-- Each copy `Copy (lab j)` holds `4` colourless members (`ν_L, e_L, ν^c, e^c`). -/
theorem colourless_copy_card (j : Fin 4) :
    ((cp (lab j)).filter fun v => decide (IsColourless v)).length = 4 := by
  fin_cases j <;> decide +kernel

/-- Specialising `joins_other_copies` to the colourless members of `Copy (lab j)`: each colourless
member joins uniquely via `linkRoot j k v ∈ twelveRoots` to a colourless mass partner in each of
the three other copies `k ≠ j`. -/
theorem colourless_members_join_other_copies (j k : Fin 4) (hjk : j ≠ k) (v : V)
    (hv : v ∈ Copy (lab j)) (hc : IsColourless v) :
    (∃! h : V, IsNeutralColourless h ∧ h - v ∈ Copy (lab k)) ∧
    IsColourless (linkRoot j k v - v) ∧
    IsMassPartner v (linkRoot j k v - v) ∧
    pairD v (linkRoot j k v) = 1 ∧
    pairD v (linkRoot j k v - v) = -1 := by
  obtain ⟨huniq, _, _, _, _, hmp, hpvh, hpvw, _, hc1, hc3, _⟩ :=
    joins_other_copies j k hjk v hv
  refine ⟨huniq, ⟨?_, ?_⟩, hmp, hpvh, hpvw⟩
  · have h1 : pairD v nodeOne = 0 := hc.1
    omega
  · have h3 : pairD v nodeThree = 0 := hc.2
    omega

/-! ## §4 Mirror-copy formulation (`CRY-824` / run 1773) -/

private theorem pairD_neg_right (x y : V) : pairD x (-y) = -pairD x y := by
  unfold pairD
  simp only [Pi.neg_apply]
  ring

private theorem pairD_neg_left (x y : V) : pairD (-x) y = -pairD x y := by
  unfold pairD
  simp only [Pi.neg_apply]
  ring

private theorem pairD_add_right (x y z : V) : pairD x (y + z) = pairD x y + pairD x z := by
  unfold pairD
  simp only [Pi.add_apply]
  ring

private theorem isNeutralColourless_neg {h : V} (hnc : IsNeutralColourless h) :
    IsNeutralColourless (-h) := by
  refine ⟨hnc.1.neg Physics.E8.Storeys.cert8.diag, ?_, ?_, ?_⟩
  · simp only [dotProduct_neg, hnc.2.1, neg_zero]
  · rw [pairD_neg_left, hnc.2.2.1, neg_zero]
  · rw [pairD_neg_left, hnc.2.2.2, neg_zero]

private theorem mem_copy_neg_iff {t : Trip} {u : V} : u ∈ Copy (-t) ↔ -u ∈ Copy t := by
  rw [copy_neg_eq]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hwu : -u = w := by rw [← heq, neg_neg]
    rwa [hwu]
  · intro hu
    exact ⟨-u, hu, neg_neg u⟩

private theorem neg_add_eq_neg_sub (v r : V) : -(v + r) = (-r) - v := by
  funext a
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- **`CRY-824` mirror-copy formulation.** For every `j ≠ k` and `v ∈ Copy (lab j)`, there is a
unique neutral colourless root `r` (namely `r = -linkRoot j k v ∈ twelveRoots`) such that
`v + r ∈ Copy (-lab k)`; its opposite `-(v + r) = linkRoot j k v - v` is the mass partner of `v`
in `Copy (lab k)`, and `pairD v r = -1`, `pairD v (v + r) = 1`. -/
theorem joins_mirror_copies (j k : Fin 4) (hjk : j ≠ k) (v : V) (hv : v ∈ Copy (lab j)) :
    (∃! r : V, IsNeutralColourless r ∧ v + r ∈ Copy (-lab k)) ∧
    IsNeutralColourless (-linkRoot j k v) ∧
    -linkRoot j k v ∈ twelveRoots ∧
    v + (-linkRoot j k v) ∈ Copy (-lab k) ∧
    -(v + (-linkRoot j k v)) ∈ Copy (lab k) ∧
    IsMassPartner v (-(v + (-linkRoot j k v))) ∧
    pairD v (-linkRoot j k v) = -1 ∧
    pairD v (v + (-linkRoot j k v)) = 1 := by
  obtain ⟨_, hnc, h12, _, hw, hmp, hpvh, hpvw, _⟩ := joins_other_copies j k hjk v hv
  have hr_nc : IsNeutralColourless (-linkRoot j k v) := isNeutralColourless_neg hnc
  have hr_12 : -linkRoot j k v ∈ twelveRoots := twelveRoots_neg _ h12
  have hopp : -(v + (-linkRoot j k v)) = linkRoot j k v - v := by
    funext a
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hmem_neg : v + (-linkRoot j k v) ∈ Copy (-lab k) := by
    rw [mem_copy_neg_iff, hopp]
    exact hw
  have huniq : ∃! r : V, IsNeutralColourless r ∧ v + r ∈ Copy (-lab k) := by
    refine ⟨-linkRoot j k v, ⟨hr_nc, hmem_neg⟩, ?_⟩
    intro r ⟨hr1, hr2⟩
    rw [mem_copy_neg_iff, neg_add_eq_neg_sub] at hr2
    have hneg_r : -r = linkRoot j k v :=
      linkRoot_unique hjk hv (isNeutralColourless_neg hr1) hr2
    calc r = -(-r) := (neg_neg r).symm
      _ = -linkRoot j k v := by rw [hneg_r]
  have hpvr : pairD v (-linkRoot j k v) = -1 := by
    rw [pairD_neg_right, hpvh]
  have hpvu : pairD v (v + (-linkRoot j k v)) = 1 := by
    rw [pairD_add_right, rl_norm_two v (mem_rl.1 hv.1), hpvr]
    norm_num
  refine ⟨huniq, hr_nc, hr_12, hmem_neg, ?_, ?_, hpvr, hpvu⟩
  · rwa [hopp]
  · rwa [hopp]

/-! ## §5 No self-joining within one copy, and full coverage of `twelveRoots` -/

private theorem no_root_double_lab : ∀ j : Fin 4, ∀ r ∈ rl, trip r ≠ lab j + lab j := by
  decide +kernel

/-- Inside a single copy `Copy (lab j)`, no two members sum to a root of E8 (generalising
`Sixteen.up_sum_not_root` to all four copies), and no root `h` joins `v` to `h - v ∈ Copy (lab j)`. -/
theorem no_joining_within_copy (j : Fin 4) (v : V) (hv : v ∈ Copy (lab j)) :
    (∀ w ∈ Copy (lab j), ¬ IsRoot E8 (v + w)) ∧
    (∀ h : V, IsRoot E8 h → h - v ∉ Copy (lab j)) := by
  refine ⟨?_, ?_⟩
  · intro w hw hr
    apply no_root_double_lab j (v + w) (mem_rl.1 hr)
    rw [trip_add, hv.2, hw.2]
  · intro h hr hmem
    apply no_root_double_lab j h (mem_rl.1 hr)
    have h1 : trip (h - v) = lab j := hmem.2
    rw [trip_sub, hv.2] at h1
    calc trip h = (trip h - lab j) + lab j := (sub_add_cancel (trip h) (lab j)).symm
      _ = lab j + lab j := by rw [h1]

private theorem pairs6_ne : ∀ p ∈ pairs6, p.1 ≠ p.2 := by
  decide

private theorem compPair_inv_pairs6 :
    ∀ p ∈ pairs6, (compPair p.1 p.2).1 ≠ (compPair p.1 p.2).2 ∧
      otherPair (compPair p.1 p.2).1 (compPair p.1 p.2).2 = p := by
  decide

private theorem copy_has_both_types :
    ∀ j : Fin 4, (∃ v ∈ cp (lab j), sg v 4 = -1) ∧ (∃ v ∈ cp (lab j), sg v 4 = 1) := by
  decide +kernel

/-- Every one of the twelve neutral colourless roots `h ∈ twelveRoots` joins at least one pair of
mass partners between two distinct copies `j ≠ k`. -/
theorem twelveRoots_each_joins (h : V) (hh : h ∈ twelveRoots) :
    ∃ j k : Fin 4, j ≠ k ∧
      ∃ v ∈ Copy (lab j), h = linkRoot j k v ∧ h - v ∈ Copy (lab k) ∧
        IsMassPartner v (h - v) ∧ pairD v h = 1 ∧ pairD v (h - v) = -1 := by
  simp only [twelveRoots, List.mem_append, List.mem_map] at hh
  rcases hh with ⟨⟨a, b⟩, hab, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩
  · have hne : a ≠ b := pairs6_ne (a, b) hab
    obtain ⟨⟨v, hv, hsg⟩, _⟩ := copy_has_both_types a
    have hv' : v ∈ Copy (lab a) := mem_cp.1 hv
    have hlink : linkRoot a b v = rPlusInt a b := by
      unfold linkRoot
      simp only [hsg, ↓reduceIte]
    obtain ⟨_, _, _, _, hw, hmp, hpvh, hpvw, _⟩ := joins_other_copies a b hne v hv'
    rw [hlink] at hw hmp hpvh hpvw
    exact ⟨a, b, hne, v, hv', hlink.symm, hw, hmp, hpvh, hpvw⟩
  · obtain ⟨hne, hoth⟩ := compPair_inv_pairs6 (a, b) hab
    let j := (compPair a b).1
    let k := (compPair a b).2
    obtain ⟨_, ⟨v, hv, hsg⟩⟩ := copy_has_both_types j
    have hv' : v ∈ Copy (lab j) := mem_cp.1 hv
    have hsg_ne : sg v 4 ≠ -1 := by omega
    have hlink : linkRoot j k v = -rPlusInt a b := by
      have hoth' : otherPair j k = (a, b) := hoth
      unfold linkRoot
      simp only [hsg_ne, ↓reduceIte, hoth']
    obtain ⟨_, _, _, _, hw, hmp, hpvh, hpvw, _⟩ := joins_other_copies j k hne v hv'
    rw [hlink] at hw hmp hpvh hpvw
    exact ⟨j, k, hne, v, hv', hlink.symm, hw, hmp, hpvh, hpvw⟩

end Physics.Matter.MassPartnerLinks
