import Mathlib
import Physics.Tick.NoFamilySafeTickFrame
import Physics.SpaceTime.ShiftsAnticommute

/-!
# Three links repaired: 256 orientations, distinct `W`, and explicit `GL32` matrices

**Records:** CRY-1039
**Shows:**
- `entries256_all_perms`: every order `ord` in `entries256` is a permutation of `[0,1,2,3,4,5,6,7,8]`.
- `orient_bijection_256`: `orientBits` maps `entries256.map Prod.fst` bijectively onto `allBits8` (`256` distinct bit vectors covering all `2^8` join orientations; no two distinct bit vectors give the same permutation word).
- `entries256 eq canon Ord W`, `entries256_W_all_256_distinct`: every `entries256` order produces the same `WOfOrd` matrix as the canonical topological fold `canon Ord (orient Of Ord ord)`, and all `256` `WOfOrd` matrices are pairwise distinct.
- `repGL32_one`, `repGL32_negOne`, `repGL32_mul`, `repGL32_injective`, `repGL32_card_32`: explicit `16 × 16` signed permutation matrices give an injective monoid homomorphism on `GL32` of image cardinality `32`.
- `shiftMat_relations`, `GL32_generated_by_shiftGen`, `repGL32_generated_by_shiftMat`: the four `16 × 16` matrices `shiftMat i` obey `shiftMat i * shiftMat i = 1`, `shiftMat i * shiftMat j = -(shiftMat j * shiftMat i)` (`i ≠ j`), and generate `Set.range repGL32`.
**Does not show:**
- `NoFamilySafeTickFrame.entries256` and `WOfOrd`; `ShiftsAnticommute.GL32`, `negOne`, `shiftGen`.
- B3(b) Weyl conjugacy of all `256` `W_ord` matrices to the outward tick `W` inside `W(E8)`: checked for all `256` via explicit simple-reflection words (length `≤ 127`) in `sims/earlier stage/ThreeUnprovedLinks/`.
- Physical identification of the abstract basis `toGL k` (`L / 2L` with `e^{2 n_i} = 1`) with the infinite-lattice shift operators `e^{n_i}` on `ℂ[E8 + L]` remains an identification by name.
**Rests on:** none (mathematics only)
-/

namespace Physics.Tick.ThreeUnprovedLinks

open Matrix
open Physics.Tick.NoFamilySafeTickFrame
  (entries256 WOfOrd entries256_meta chunk0 chunk1 chunk2 chunk3 chunk4 chunk5 chunk6 chunk7)
open Physics.SpaceTime.ShiftsAnticommute (GL32 negOne shiftGen bLink GL32_card GL32_gens_relations)

/-! ## (a) Bijection of the `256` join orientations and `256` distinct `WOfOrd` -/

/-- The `8` joins `(hubSide, farSide)` of `E9` in `0`-based node indices (`hub = 3`). -/
def EDG0 : List (ℕ × ℕ) := [(3, 2), (2, 0), (3, 1), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

/-- Position of node `k` in `ord`. -/
def posInOrd (ord : List ℕ) (k : ℕ) : ℕ := ord.idxOf k

/-- `8`-bit orientation vector read from a `9`-node order `ord`
(`true` iff the hub-side node comes before the far-side node). -/
def orientBits (ord : List ℕ) : List Bool :=
  EDG0.map fun e => decide (posInOrd ord e.1 < posInOrd ord e.2)

/-- Functional form `(Fin 8 → Bool)` of `orientBits ord`. -/
def orientOfOrd (ord : List ℕ) (i : Fin 8) : Bool :=
  let e := EDG0[i.1]'(Nat.lt_of_lt_of_eq i.2 rfl)
  decide (posInOrd ord e.1 < posInOrd ord e.2)

/-- Canonical `256` bit vectors of length `8`. -/
def allBitsAux : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := allBitsAux n
    (rest.map (false :: ·)) ++ (rest.map (true :: ·))

def allBits8 : List (List Bool) := allBitsAux 8

/-- Edge relation encoded by orientation `f : Fin 8 → Bool`: `a` precedes `b`. -/
def canGoBefore (f : Fin 8 → Bool) (a b : ℕ) : Bool :=
  (List.finRange 8).any fun i =>
    let e := EDG0[i.1]'(Nat.lt_of_lt_of_eq i.2 rfl)
    if f i then (e.1 == a && e.2 == b) else (e.2 == a && e.1 == b)

/-- Single topological-sort step for `canonOrd`. -/
def canonStep (f : Fin 8 → Bool) (remAcc : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let rem := remAcc.1
  let acc := remAcc.2
  let ready := rem.filter fun k => rem.all fun prev => !canGoBefore f prev k
  match ready with
  | [] => (rem, acc)
  | nxt :: _ => (rem.erase nxt, nxt :: acc)

/-- Canonical topological sort of `[0..8]` for join orientation `f : Fin 8 → Bool`. -/
def canonOrd (f : Fin 8 → Bool) : List ℕ :=
  ((List.range 9).foldl (fun st _ => canonStep f st) ([0, 1, 2, 3, 4, 5, 6, 7, 8], [])).2.reverse

def ordList : List (List ℕ) := entries256.map Prod.fst

theorem entries256_all_perms :
    ∀ ord ∈ ordList, ord.Perm [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
  have hall : (ordList.all fun ord =>
      ord.Nodup &&
      ([0, 1, 2, 3, 4, 5, 6, 7, 8].all fun k => decide (k ∈ ord)) &&
      (ord.all fun k => decide (k ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ)))) = true := by
    decide +kernel
  intro ord hord
  have h0 := List.all_eq_true.mp hall ord hord
  simp only [Bool.and_eq_true] at h0
  rcases h0 with ⟨⟨hnod, hsub1⟩, hsub2⟩
  have hnod9 : ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).Nodup := by decide
  refine (List.perm_ext_iff_of_nodup (of_decide_eq_true (by simp [hnod])) hnod9).mpr ?_
  intro a
  constructor
  · intro ha
    exact of_decide_eq_true (List.all_eq_true.mp hsub2 a ha)
  · intro ha
    exact of_decide_eq_true (List.all_eq_true.mp hsub1 a ha)

private lemma allBitsAux_nodup (n : ℕ) : (allBitsAux n).Nodup := by
  induction n with
  | zero => simp [allBitsAux]
  | succ k ih =>
    simp only [allBitsAux]
    refine List.nodup_append.mpr ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro x hx1 y hx2 hxy
    simp only [List.mem_map] at hx1 hx2
    rcases hx1 with ⟨a, _, rfl⟩
    rcases hx2 with ⟨b, _, rfl⟩
    cases hxy

private lemma allBitsAux_length (n : ℕ) : (allBitsAux n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [allBitsAux, List.length_append, List.length_map, ih]
    ring

private lemma nodup_of_subset_nodup_length_eq {α : Type*} [DecidableEq α]
    {a b : List α} (ha : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) (hlen : b.length ≤ a.length) :
    b.Nodup := by
  have hfs : a.toFinset ⊆ b.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hcard1 : a.toFinset.card = a.length := List.toFinset_card_of_nodup ha
  have hcard2 : a.toFinset.card ≤ b.toFinset.card := Finset.card_le_card hfs
  have hdedup : b.dedup.length = b.toFinset.card := rfl
  have hsubl : List.Sublist b.dedup b := List.dedup_sublist b
  have hlen_le : b.dedup.length ≤ b.length := hsubl.length_le
  have hlen_eq : b.dedup.length = b.length := by omega
  have heq : b.dedup = b := hsubl.eq_of_length hlen_eq
  rw [← heq]
  exact List.nodup_dedup b

theorem orient_bijection_256 :
    allBits8.length = 256 ∧
    allBits8.Nodup ∧
    ordList.length = 256 ∧
    ordList.Nodup ∧
    (ordList.map orientBits).Nodup ∧
    (∀ b ∈ allBits8, b ∈ ordList.map orientBits) ∧
    (∀ o ∈ ordList, orientBits o ∈ allBits8) := by
  have hlenA : allBits8.length = 256 := by simpa [allBits8] using allBitsAux_length 8
  have hnodA : allBits8.Nodup := allBitsAux_nodup 8
  have hlenO : ordList.length = 256 := by simpa [ordList] using entries256_meta.1
  have hnodO : ordList.Nodup := entries256_meta.2
  have h1 : (allBits8.all fun b => decide (b ∈ ordList.map orientBits)) = true := by
    decide +kernel
  have hsub : ∀ b ∈ allBits8, b ∈ ordList.map orientBits := fun b hb =>
    of_decide_eq_true (List.all_eq_true.mp h1 b hb)
  have hnodB : (ordList.map orientBits).Nodup :=
    nodup_of_subset_nodup_length_eq hnodA hsub (by simp [hlenA, hlenO])
  have h2 : ((ordList.map orientBits).all fun b => decide (b ∈ allBits8)) = true := by
    decide +kernel
  refine ⟨hlenA, hnodA, hlenO, hnodO, hnodB, hsub, ?_⟩
  intro o ho
  exact of_decide_eq_true (List.all_eq_true.mp h2 (orientBits o) (List.mem_map_of_mem ho))

private lemma chunk0_canon :
    (chunk0.all fun e => decide (WOfOrd e.1 = WOfOrd (canonOrd (orientOfOrd e.1)))) = true := by
  decide +kernel
private lemma chunk1_canon :
    (chunk1.all fun e => decide (WOfOrd e.1 = WOfOrd (canonOrd (orientOfOrd e.1)))) = true := by
  decide +kernel
private lemma chunk2_canon :
    (chunk2.all fun e => decide (WOfOrd e.1 = WOfOrd (canonOrd (orientOfOrd e.1)))) = true := by
  decide +kernel
private lemma chunk3_canon :
    (chunk3.all fun e => decide (WOfOrd e.1 = WOfOrd (canonOrd (orientOfOrd e.1)))) = true := by
  decide +kernel
private lemma chunk4_canon :
    (chunk4.all fun e => decide (WOfOrd e.1 = WOfOrd (canonOrd (orientOfOrd e.1)))) = true := by
  decide +kernel
private lemma chunk5_canon :
    (chunk5.all fun e => decide (WOfOrd e.1 = WOfOrd (canonOrd (orientOfOrd e.1)))) = true := by
  decide +kernel
private lemma chunk6_canon :
    (chunk6.all fun e => decide (WOfOrd e.1 = WOfOrd (canonOrd (orientOfOrd e.1)))) = true := by
  decide +kernel
private lemma chunk7_canon :
    (chunk7.all fun e => decide (WOfOrd e.1 = WOfOrd (canonOrd (orientOfOrd e.1)))) = true := by
  decide +kernel

theorem entries256_eq_canonOrd_W :
    ∀ ord ∈ ordList, WOfOrd ord = WOfOrd (canonOrd (orientOfOrd ord)) := by
  intro ord hord
  simp only [ordList, entries256, List.mem_map, List.mem_append] at hord
  rcases hord with ⟨e, he, rfl⟩
  rcases he with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact of_decide_eq_true (List.all_eq_true.mp chunk0_canon e h0)
  · exact of_decide_eq_true (List.all_eq_true.mp chunk1_canon e h1)
  · exact of_decide_eq_true (List.all_eq_true.mp chunk2_canon e h2)
  · exact of_decide_eq_true (List.all_eq_true.mp chunk3_canon e h3)
  · exact of_decide_eq_true (List.all_eq_true.mp chunk4_canon e h4)
  · exact of_decide_eq_true (List.all_eq_true.mp chunk5_canon e h5)
  · exact of_decide_eq_true (List.all_eq_true.mp chunk6_canon e h6)
  · exact of_decide_eq_true (List.all_eq_true.mp chunk7_canon e h7)

/-- Integer probe vector & key distinguishing all `256` Coxeter matrices `WOfOrd ord`. -/
def probeVec : Fin 8 → ℤ := ![1, 2, 4, 8, 16, 32, 64, 128]
def probeKey (ord : List ℕ) : ℤ :=
  (WOfOrd ord *ᵥ probeVec) ⬝ᵥ ![1, 13, 137, 1021, 8191, 65537, 524287, 4194301]

private def keys0 : List ℤ := [(-1028386147), (-1028385876), (-1028385402), (-1028383087), (-1028390809), (-1028390534), (-1028389499), (-1028387158), (-1028294965), (-1028294702), (-1028287133), (-1028268436), (-1028332287), (-1028332020), (-1028323890), (-1028305167), (-1027712251), (-1027711996), (-1027713714), (-1027711399), (-1027716705), (-1027716446), (-1027717603), (-1027715262), (-1026984243), (-1026983980), (-1026910874), (-1026761103), (-1027283713), (-1027283446), (-1027209779), (-1027059982)]
private def keys1 : List ℤ := [(-1017601171), (-1017600932), (-1017604842), (-1017602527), (-1017605417), (-1017605174), (-1017608523), (-1017606182), (-1017547077), (-1017546814), (-1017539245), (-1017520548), (-1017584399), (-1017584132), (-1017576002), (-1017557279), (-1013032179), (-1013031924), (-1013033642), (-1013031327), (-1013036633), (-1013036374), (-1013037531), (-1013035190), (-1007061301), (-1007061038), (-1006463645), (-1005265300), (-1009457919), (-1009457652), (-1008859698), (-1007661327)]
private def keys2 : List ℤ := [(-855821379), (-855821172), (-855829466), (-855827151), (-855825209), (-855824998), (-855832731), (-855830390), (-855804373), (-855804110), (-855796541), (-855777844), (-855841695), (-855841428), (-855833298), (-855814575), (-855745883), (-855745628), (-855747346), (-855745031), (-855750337), (-855750078), (-855751235), (-855748894), (-855017875), (-855017612), (-854944506), (-854794735), (-855317345), (-855317078), (-855243411), (-855093614)]
private def keys3 : List ℤ := [(-782720355), (-782720116), (-782724026), (-782721711), (-782724601), (-782724358), (-782727707), (-782725366), (-782666261), (-782665998), (-782658429), (-782639732), (-782703583), (-782703316), (-782695186), (-782676463), (-744596955), (-744596700), (-744598418), (-744596103), (-744601409), (-744601150), (-744602307), (-744599966), (-696683067), (-696682804), (-691891110), (-682304163), (-715856889), (-715856622), (-711064367), (-701477394)]
private def keys4 : List ℤ := [330135005, 330135404, 330153414, 330155729, 330128679, 330129082, 330147653, 330149994, 330374539, 330374802, 330382371, 330401068, 330337217, 330337484, 330345614, 330364337, 332005701, 332005956, 332004238, 332006553, 332001247, 332001506, 332000349, 332002690, 332733709, 332733972, 332807078, 332956849, 332434239, 332434506, 332508173, 332657970]
private def keys5 : List ℤ := [350505517, 350505756, 350501846, 350504161, 350501271, 350501514, 350498165, 350500506, 350559611, 350559874, 350567443, 350586140, 350522289, 350522556, 350530686, 350549409, 355074509, 355074764, 355073046, 355075361, 355070055, 355070314, 355069157, 355071498, 361045387, 361045650, 361643043, 362841388, 358648769, 358649036, 359246990, 360445361]
private def keys6 : List ℤ := [250713053, 250713260, 250704966, 250707281, 250709223, 250709434, 250701701, 250704042, 250730059, 250730322, 250737891, 250756588, 250692737, 250693004, 250701134, 250719857, 250788549, 250788804, 250787086, 250789401, 250784095, 250784354, 250783197, 250785538, 251516557, 251516820, 251589926, 251739697, 251217087, 251217354, 251291021, 251440818]
private def keys7 : List ℤ := [159473581, 159473820, 159469910, 159472225, 159469335, 159469578, 159466229, 159468570, 159527675, 159527938, 159535507, 159554204, 159490353, 159490620, 159498750, 159517473, 115426733, 115426988, 115425270, 115427585, 115422279, 115422538, 115421381, 115423722, 60627811, 60628074, 55148487, 44192872, 82539113, 82539380, 77060354, 66104765]

private def sk0 : List ℤ := [(-1028390809), (-1028390534), (-1028389499), (-1028387158), (-1028386147), (-1028385876), (-1028385402), (-1028383087), (-1028332287), (-1028332020), (-1028323890), (-1028305167), (-1028294965), (-1028294702), (-1028287133), (-1028268436), (-1027717603), (-1027716705), (-1027716446), (-1027715262), (-1027713714), (-1027712251), (-1027711996), (-1027711399), (-1027283713), (-1027283446), (-1027209779), (-1027059982), (-1026984243), (-1026983980), (-1026910874), (-1026761103)]
private def sk1 : List ℤ := [(-1017608523), (-1017606182), (-1017605417), (-1017605174), (-1017604842), (-1017602527), (-1017601171), (-1017600932), (-1017584399), (-1017584132), (-1017576002), (-1017557279), (-1017547077), (-1017546814), (-1017539245), (-1017520548), (-1013037531), (-1013036633), (-1013036374), (-1013035190), (-1013033642), (-1013032179), (-1013031924), (-1013031327), (-1009457919), (-1009457652), (-1008859698), (-1007661327), (-1007061301), (-1007061038), (-1006463645), (-1005265300)]
private def sk2 : List ℤ := [(-855841695), (-855841428), (-855833298), (-855832731), (-855830390), (-855829466), (-855827151), (-855825209), (-855824998), (-855821379), (-855821172), (-855814575), (-855804373), (-855804110), (-855796541), (-855777844), (-855751235), (-855750337), (-855750078), (-855748894), (-855747346), (-855745883), (-855745628), (-855745031), (-855317345), (-855317078), (-855243411), (-855093614), (-855017875), (-855017612), (-854944506), (-854794735)]
private def sk3 : List ℤ := [(-782727707), (-782725366), (-782724601), (-782724358), (-782724026), (-782721711), (-782720355), (-782720116), (-782703583), (-782703316), (-782695186), (-782676463), (-782666261), (-782665998), (-782658429), (-782639732), (-744602307), (-744601409), (-744601150), (-744599966), (-744598418), (-744596955), (-744596700), (-744596103), (-715856889), (-715856622), (-711064367), (-701477394), (-696683067), (-696682804), (-691891110), (-682304163)]
private def sk4 : List ℤ := [44192872, 55148487, 60627811, 60628074, 66104765, 77060354, 82539113, 82539380, 115421381, 115422279, 115422538, 115423722, 115425270, 115426733, 115426988, 115427585, 159466229, 159468570, 159469335, 159469578, 159469910, 159472225, 159473581, 159473820, 159490353, 159490620, 159498750, 159517473, 159527675, 159527938, 159535507, 159554204]
private def sk5 : List ℤ := [250692737, 250693004, 250701134, 250701701, 250704042, 250704966, 250707281, 250709223, 250709434, 250713053, 250713260, 250719857, 250730059, 250730322, 250737891, 250756588, 250783197, 250784095, 250784354, 250785538, 250787086, 250788549, 250788804, 250789401, 251217087, 251217354, 251291021, 251440818, 251516557, 251516820, 251589926, 251739697]
private def sk6 : List ℤ := [330128679, 330129082, 330135005, 330135404, 330147653, 330149994, 330153414, 330155729, 330337217, 330337484, 330345614, 330364337, 330374539, 330374802, 330382371, 330401068, 332000349, 332001247, 332001506, 332002690, 332004238, 332005701, 332005956, 332006553, 332434239, 332434506, 332508173, 332657970, 332733709, 332733972, 332807078, 332956849]
private def sk7 : List ℤ := [350498165, 350500506, 350501271, 350501514, 350501846, 350504161, 350505517, 350505756, 350522289, 350522556, 350530686, 350549409, 350559611, 350559874, 350567443, 350586140, 355069157, 355070055, 355070314, 355071498, 355073046, 355074509, 355074764, 355075361, 358648769, 358649036, 359246990, 360445361, 361045387, 361045650, 361643043, 362841388]

private def sortedKeys : List ℤ := sk0 ++ sk1 ++ sk2 ++ sk3 ++ sk4 ++ sk5 ++ sk6 ++ sk7

private lemma chunk0_keys_eq : chunk0.map (fun e => probeKey e.1) = keys0 := by decide +kernel
private lemma chunk1_keys_eq : chunk1.map (fun e => probeKey e.1) = keys1 := by decide +kernel
private lemma chunk2_keys_eq : chunk2.map (fun e => probeKey e.1) = keys2 := by decide +kernel
private lemma chunk3_keys_eq : chunk3.map (fun e => probeKey e.1) = keys3 := by decide +kernel
private lemma chunk4_keys_eq : chunk4.map (fun e => probeKey e.1) = keys4 := by decide +kernel
private lemma chunk5_keys_eq : chunk5.map (fun e => probeKey e.1) = keys5 := by decide +kernel
private lemma chunk6_keys_eq : chunk6.map (fun e => probeKey e.1) = keys6 := by decide +kernel
private lemma chunk7_keys_eq : chunk7.map (fun e => probeKey e.1) = keys7 := by decide +kernel

private def allKeysFlat : List ℤ :=
  keys0 ++ keys1 ++ keys2 ++ keys3 ++ keys4 ++ keys5 ++ keys6 ++ keys7

private lemma ordList_probeKey_eq : ordList.map probeKey = allKeysFlat := by
  simp only [ordList, entries256, List.map_map, Function.comp_def, List.map_append]
  simp only [chunk0_keys_eq, chunk1_keys_eq, chunk2_keys_eq, chunk3_keys_eq,
    chunk4_keys_eq, chunk5_keys_eq, chunk6_keys_eq, chunk7_keys_eq, allKeysFlat]

private lemma sortedKeys_nodup : sortedKeys.Nodup := by
  have h0 : sk0.Nodup := by decide +kernel
  have h1 : sk1.Nodup := by decide +kernel
  have h2 : sk2.Nodup := by decide +kernel
  have h3 : sk3.Nodup := by decide +kernel
  have h4 : sk4.Nodup := by decide +kernel
  have h5 : sk5.Nodup := by decide +kernel
  have h6 : sk6.Nodup := by decide +kernel
  have h7 : sk7.Nodup := by decide +kernel
  have b0 : (sk0.all fun x => decide (x ≤ -1026761103)) = true := by decide +kernel
  have b1 : (sk1.all fun x => decide (-1017608523 ≤ x ∧ x ≤ -1005265300)) = true := by decide +kernel
  have b2 : (sk2.all fun x => decide (-855841695 ≤ x ∧ x ≤ -854794735)) = true := by decide +kernel
  have b3 : (sk3.all fun x => decide (-782727707 ≤ x ∧ x ≤ -682304163)) = true := by decide +kernel
  have b4 : (sk4.all fun x => decide (44192872 ≤ x ∧ x ≤ 159554204)) = true := by decide +kernel
  have b5 : (sk5.all fun x => decide (250692737 ≤ x ∧ x ≤ 251739697)) = true := by decide +kernel
  have b6 : (sk6.all fun x => decide (330128679 ≤ x ∧ x ≤ 332956849)) = true := by decide +kernel
  have b7 : (sk7.all fun x => decide (350498165 ≤ x)) = true := by decide +kernel
  have hm : ∀ (l₁ l₂ : List ℤ) (hi lo : ℤ), hi < lo →
      (l₁.all fun x => decide (x ≤ hi)) = true →
      (l₂.all fun x => decide (lo ≤ x)) = true →
      ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y := by
    intro l₁ l₂ hi lo hlt hhi hlo x hx1 y hx2 hxy
    subst hxy
    have p1 := of_decide_eq_true (List.all_eq_true.mp hhi x hx1)
    have p2 := of_decide_eq_true (List.all_eq_true.mp hlo x hx2)
    omega
  have d67 := hm sk6 sk7 332956849 350498165 (by decide)
    (List.all_eq_true.mpr fun x hx => decide_eq_true (of_decide_eq_true (List.all_eq_true.mp b6 x hx)).2) b7
  have n67 : (sk6 ++ sk7).Nodup := List.nodup_append.mpr ⟨h6, h7, d67⟩
  have d5 := hm sk5 (sk6 ++ sk7) 251739697 330128679 (by decide)
    (List.all_eq_true.mpr fun x hx => decide_eq_true (of_decide_eq_true (List.all_eq_true.mp b5 x hx)).2)
    (List.all_eq_true.mpr fun x hx => by
      rcases List.mem_append.mp hx with hx6 | hx7
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b6 x hx6); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b7 x hx7); omega))
  have n57 : (sk5 ++ sk6 ++ sk7).Nodup := by
    simpa [List.append_assoc] using List.nodup_append.mpr ⟨h5, n67, d5⟩
  have d4 := hm sk4 (sk5 ++ sk6 ++ sk7) 159554204 250692737 (by decide)
    (List.all_eq_true.mpr fun x hx => decide_eq_true (of_decide_eq_true (List.all_eq_true.mp b4 x hx)).2)
    (List.all_eq_true.mpr fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with (hx5 | hx6) | hx7
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b5 x hx5); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b6 x hx6); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b7 x hx7); omega))
  have n47 : (sk4 ++ sk5 ++ sk6 ++ sk7).Nodup := by
    simpa [List.append_assoc] using List.nodup_append.mpr ⟨h4, n57, d4⟩
  have d3 := hm sk3 (sk4 ++ sk5 ++ sk6 ++ sk7) (-682304163) 44192872 (by decide)
    (List.all_eq_true.mpr fun x hx => decide_eq_true (of_decide_eq_true (List.all_eq_true.mp b3 x hx)).2)
    (List.all_eq_true.mpr fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with ((hx4 | hx5) | hx6) | hx7
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b4 x hx4); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b5 x hx5); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b6 x hx6); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b7 x hx7); omega))
  have n37 : (sk3 ++ sk4 ++ sk5 ++ sk6 ++ sk7).Nodup := by
    simpa [List.append_assoc] using List.nodup_append.mpr ⟨h3, n47, d3⟩
  have d2 := hm sk2 (sk3 ++ sk4 ++ sk5 ++ sk6 ++ sk7) (-854794735) (-782727707) (by decide)
    (List.all_eq_true.mpr fun x hx => decide_eq_true (of_decide_eq_true (List.all_eq_true.mp b2 x hx)).2)
    (List.all_eq_true.mpr fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with (((hx3 | hx4) | hx5) | hx6) | hx7
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b3 x hx3); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b4 x hx4); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b5 x hx5); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b6 x hx6); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b7 x hx7); omega))
  have n27 : (sk2 ++ sk3 ++ sk4 ++ sk5 ++ sk6 ++ sk7).Nodup := by
    simpa [List.append_assoc] using List.nodup_append.mpr ⟨h2, n37, d2⟩
  have d1 := hm sk1 (sk2 ++ sk3 ++ sk4 ++ sk5 ++ sk6 ++ sk7) (-1005265300) (-855841695) (by decide)
    (List.all_eq_true.mpr fun x hx => decide_eq_true (of_decide_eq_true (List.all_eq_true.mp b1 x hx)).2)
    (List.all_eq_true.mpr fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with ((((hx2 | hx3) | hx4) | hx5) | hx6) | hx7
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b2 x hx2); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b3 x hx3); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b4 x hx4); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b5 x hx5); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b6 x hx6); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b7 x hx7); omega))
  have n17 : (sk1 ++ sk2 ++ sk3 ++ sk4 ++ sk5 ++ sk6 ++ sk7).Nodup := by
    simpa [List.append_assoc] using List.nodup_append.mpr ⟨h1, n27, d1⟩
  have d0 := hm sk0 (sk1 ++ sk2 ++ sk3 ++ sk4 ++ sk5 ++ sk6 ++ sk7) (-1026761103) (-1017608523) (by decide)
    b0
    (List.all_eq_true.mpr fun x hx => by
      simp only [List.mem_append] at hx
      rcases hx with (((((hx1 | hx2) | hx3) | hx4) | hx5) | hx6) | hx7
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b1 x hx1); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b2 x hx2); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b3 x hx3); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b4 x hx4); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b5 x hx5); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b6 x hx6); omega)
      · exact decide_eq_true (by have := of_decide_eq_true (List.all_eq_true.mp b7 x hx7); omega))
  simpa [sortedKeys, List.append_assoc] using List.nodup_append.mpr ⟨h0, n17, d0⟩

theorem entries256_W_all_256_distinct :
    (ordList.map probeKey).Nodup ∧
    (∀ o1 ∈ ordList, ∀ o2 ∈ ordList, WOfOrd o1 = WOfOrd o2 → o1 = o2) := by
  have hnodS : sortedKeys.Nodup := sortedKeys_nodup
  have hlenS : sortedKeys.length = 256 := by decide +kernel
  have hlenO : ordList.length = 256 := by simpa [ordList] using entries256_meta.1
  have hsub0 : (sk0.all fun x => decide (x ∈ allKeysFlat)) = true := by decide +kernel
  have hsub1 : (sk1.all fun x => decide (x ∈ allKeysFlat)) = true := by decide +kernel
  have hsub2 : (sk2.all fun x => decide (x ∈ allKeysFlat)) = true := by decide +kernel
  have hsub3 : (sk3.all fun x => decide (x ∈ allKeysFlat)) = true := by decide +kernel
  have hsub4 : (sk4.all fun x => decide (x ∈ allKeysFlat)) = true := by decide +kernel
  have hsub5 : (sk5.all fun x => decide (x ∈ allKeysFlat)) = true := by decide +kernel
  have hsub6 : (sk6.all fun x => decide (x ∈ allKeysFlat)) = true := by decide +kernel
  have hsub7 : (sk7.all fun x => decide (x ∈ allKeysFlat)) = true := by decide +kernel
  have hsub : ∀ x ∈ sortedKeys, x ∈ ordList.map probeKey := by
    rw [ordList_probeKey_eq]
    intro x hx
    simp only [sortedKeys, List.mem_append] at hx
    rcases hx with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact of_decide_eq_true (List.all_eq_true.mp hsub0 x h)
    · exact of_decide_eq_true (List.all_eq_true.mp hsub1 x h)
    · exact of_decide_eq_true (List.all_eq_true.mp hsub2 x h)
    · exact of_decide_eq_true (List.all_eq_true.mp hsub3 x h)
    · exact of_decide_eq_true (List.all_eq_true.mp hsub4 x h)
    · exact of_decide_eq_true (List.all_eq_true.mp hsub5 x h)
    · exact of_decide_eq_true (List.all_eq_true.mp hsub6 x h)
    · exact of_decide_eq_true (List.all_eq_true.mp hsub7 x h)
  have hnodK : (ordList.map probeKey).Nodup :=
    nodup_of_subset_nodup_length_eq hnodS hsub (by simp [hlenS, hlenO])
  have hnodO : ordList.Nodup := entries256_meta.2
  refine ⟨hnodK, ?_⟩
  intro o1 ho1 o2 ho2 hW
  by_contra hne
  have hpe : probeKey o1 = probeKey o2 := by simp [probeKey, hW]
  have hf := List.nodup_map_iff_inj_on hnodO |>.mp hnodK
  exact hne (hf o1 ho1 o2 ho2 hpe)

/-! ## (c) Explicit `16 × 16` signed permutation matrix group for `GL32` -/

/-- Standard `L / 2L` representative in `GL32` indexed by `Fin 16`. -/
def toGL (k : Fin 16) : GL32 :=
  ⟨false, k.1 % 2 == 1, (k.1 / 2) % 2 == 1, (k.1 / 4) % 2 == 1, (k.1 / 8) % 2 == 1⟩

/-- Projection `GL32 → Fin 16` (mod `negOne`). -/
def ofGL (g : GL32) : Fin 16 :=
  ⟨(if g.b0 then 1 else 0) + (if g.b1 then 2 else 0) +
   (if g.b2 then 4 else 0) + (if g.b3 then 8 else 0), by
    cases g.b0 <;> cases g.b1 <;> cases g.b2 <;> cases g.b3 <;> decide⟩

/-- Explicit `16 × 16` signed permutation matrix representation of `GL32` on `ℤ¹⁶ ≅ ℤ[G_L] / ⟨negOne + 1⟩`. -/
def repGL32 (g : GL32) : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun row col =>
    let p := g * toGL col
    if row = ofGL p then (if p.sign then -1 else 1) else 0

/-- The four `16 × 16` signed permutation generators representing `{e^{n₁}, e^{n₂}, e^{n₃}, e^{n₄}}`. -/
def shiftMat (i : Fin 4) : Matrix (Fin 16) (Fin 16) ℤ :=
  repGL32 (shiftGen i)

private lemma toGL_ofGL (g : GL32) : toGL (ofGL g) = ⟨false, g.b0, g.b1, g.b2, g.b3⟩ := by
  rcases g with ⟨s, b0, b1, b2, b3⟩
  cases s <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem repGL32_one : repGL32 1 = 1 := by decide +kernel

theorem repGL32_negOne : repGL32 negOne = -1 := by decide +kernel

private lemma gl32_sign_mul (a b : GL32) :
    let q := a * toGL (ofGL b)
    (a * b).b0 = q.b0 ∧ (a * b).b1 = q.b1 ∧ (a * b).b2 = q.b2 ∧ (a * b).b3 = q.b3 ∧
    (a * b).sign = xor b.sign q.sign := by
  have h1 : toGL (ofGL b) = ⟨false, b.b0, b.b1, b.b2, b.b3⟩ := toGL_ofGL b
  rcases a with ⟨sa, a0, a1, a2, a3⟩
  rcases b with ⟨sb, b0, b1, b2, b3⟩
  have hlink : ((⟨sa, a0, a1, a2, a3⟩ : GL32) * toGL (ofGL ⟨sb, b0, b1, b2, b3⟩)).sign =
      xor sa (bLink a0 a1 a2 b1 b2 b3) := by
    rw [h1]
    change xor sa (xor false (bLink a0 a1 a2 b1 b2 b3)) = xor sa (bLink a0 a1 a2 b1 b2 b3)
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h1]; rfl
  · rw [h1]; rfl
  · rw [h1]; rfl
  · rw [hlink]
    change xor sa (xor sb (bLink a0 a1 a2 b1 b2 b3)) = xor sb (xor sa (bLink a0 a1 a2 b1 b2 b3))
    cases sa <;> cases sb <;> cases bLink a0 a1 a2 b1 b2 b3 <;> rfl

theorem repGL32_mul (a b : GL32) : repGL32 (a * b) = repGL32 a * repGL32 b := by
  ext row col
  simp only [Matrix.mul_apply, repGL32, Matrix.of_apply]
  rw [Finset.sum_eq_single (ofGL (b * toGL col))]
  · have hm := gl32_sign_mul a (b * toGL col)
    have hab : a * (b * toGL col) = (a * b) * toGL col := (mul_assoc a b (toGL col)).symm
    have hof : ofGL ((a * b) * toGL col) = ofGL (a * toGL (ofGL (b * toGL col))) := by
      rw [← hab]
      rcases hm with ⟨hb0, hb1, hb2, hb3, _⟩
      apply Fin.ext
      simp only [ofGL, hb0, hb1, hb2, hb3]
      rfl
    have hsg : ((a * b) * toGL col).sign =
        xor (b * toGL col).sign (a * toGL (ofGL (b * toGL col))).sign := by
      rw [← hab]; exact hm.2.2.2.2
    rw [hof, hsg]
    simp only [↓reduceIte]
    by_cases hr : row = ofGL (a * toGL (ofGL (b * toGL col)))
    · simp only [hr, ↓reduceIte]
      cases (b * toGL col).sign <;> cases (a * toGL (ofGL (b * toGL col))).sign <;> decide
    · simp [hr]
  · intro k _ hk
    simp [hk]
  · intro hk0
    exact False.elim (hk0 (Finset.mem_univ _))

theorem repGL32_injective : Function.Injective repGL32 := by
  intro a b hab
  have hcol := congrFun (congrFun hab (ofGL a)) 0
  have hto0 : toGL (0 : Fin 16) = (1 : GL32) := by decide
  simp only [repGL32, Matrix.of_apply, hto0, mul_one] at hcol
  simp only [↓reduceIte] at hcol
  by_cases heq : ofGL a = ofGL b
  · simp only [heq, ↓reduceIte] at hcol
    have hs : a.sign = b.sign := by
      cases hsa : a.sign <;> cases hsb : b.sign <;> simp [hsa, hsb] at hcol ⊢
    rcases a with ⟨sa, a0, a1, a2, a3⟩
    rcases b with ⟨sb, b0, b1, b2, b3⟩
    have hto := congrArg toGL heq
    rw [toGL_ofGL, toGL_ofGL] at hto
    simp only [GL32.mk.injEq] at hto
    rcases hto with ⟨_, rfl, rfl, rfl, rfl⟩
    simp at hs
    subst hs
    rfl
  · simp only [heq, ↓reduceIte] at hcol
    cases hsa : a.sign <;> simp [hsa] at hcol

theorem repGL32_card_32 : (Finset.univ.image repGL32).card = 32 := by
  rw [Finset.card_image_of_injective _ repGL32_injective, Finset.card_univ]
  exact GL32_card

theorem shiftMat_relations (i j : Fin 4) :
    shiftMat i * shiftMat i = 1 ∧
    (i ≠ j → shiftMat i * shiftMat j = -(shiftMat j * shiftMat i)) := by
  obtain ⟨_, hii, hij⟩ := GL32_gens_relations i j
  refine ⟨?_, ?_⟩
  · rw [shiftMat, ← repGL32_mul, hii, repGL32_one]
  · intro hne
    have h1 := hij hne
    calc shiftMat i * shiftMat j = repGL32 (shiftGen i * shiftGen j) := by
          rw [shiftMat, shiftMat, repGL32_mul]
      _ = repGL32 (negOne * shiftGen j * shiftGen i) := by rw [h1]
      _ = repGL32 negOne * (repGL32 (shiftGen j) * repGL32 (shiftGen i)) := by
          rw [mul_assoc, repGL32_mul, repGL32_mul]
      _ = -(shiftMat j * shiftMat i) := by
          rw [repGL32_negOne, shiftMat, shiftMat]; simp

/-- Explicit word in `{0, 1, 2, 3}` for every `g : GL32`. -/
def wordOfGL32 (g : GL32) : List (Fin 4) :=
  (if g.sign then [0, 1, 0, 1] else []) ++
  (if g.b3 then [3] else []) ++
  (if g.b2 then [2] else []) ++
  (if g.b1 then [1] else []) ++
  (if g.b0 then [0] else [])

theorem GL32_generated_by_shiftGen (g : GL32) :
    g = (wordOfGL32 g).foldl (fun x i => x * shiftGen i) 1 := by
  revert g
  decide

private lemma foldl_repGL32 (w : List (Fin 4)) (x : GL32) :
    repGL32 (w.foldl (fun acc i => acc * shiftGen i) x) =
    w.foldl (fun M i => M * shiftMat i) (repGL32 x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (x * shiftGen a), repGL32_mul]
    rfl

theorem repGL32_generated_by_shiftMat (g : GL32) :
    repGL32 g = (wordOfGL32 g).foldl (fun M i => M * shiftMat i) 1 := by
  have hg := GL32_generated_by_shiftGen g
  conv_lhs => rw [hg]
  rw [foldl_repGL32, repGL32_one]

#print axioms entries256_all_perms
#print axioms orient_bijection_256
#print axioms entries256_eq_canonOrd_W
#print axioms entries256_W_all_256_distinct
#print axioms repGL32_one
#print axioms repGL32_negOne
#print axioms repGL32_mul
#print axioms repGL32_injective
#print axioms repGL32_card_32
#print axioms shiftMat_relations
#print axioms GL32_generated_by_shiftGen
#print axioms repGL32_generated_by_shiftMat

end Physics.Tick.ThreeUnprovedLinks
