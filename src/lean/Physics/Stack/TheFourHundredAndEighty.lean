import Mathlib
import Physics.Tick.BitsRoundTheSquare
import Physics.Stack.TheFrameIsALoop
import Physics.Tick.BothSquaresCommute

/-!
# The Four Hundred and Eighty (`TheFourHundredAndEighty`)

**Records:** CRY-1543
**Shows:**
- §1 `two_design_per_tick_120`: for every unit root `u ∈ rl`, `∑_{v ∈ rl} (pair v u)^2 = 120`. Hence at every tick `t < 30`, each of the 4 copies (and 16 settings) sums over `rl` to `120`, so `4 × 120 = 480 = 2 × 240` at a tick is an identity of the E8 root 2-design (`60 * <u, u>`).
- §2 `single_root_480_loop_bounds`: summed over the `4 × 4 × 30 = 480`-tick rendering of a SINGLE root across `grp16 × [0..29]`, `∑ g^2` lies in `[144, 312]` (never `480`) and averages to `240` (`57600 / 240`).
**Does not show:**
- `rl` (`240` roots), `grp16` (`16` matrices of `<s_1, s_2, C4>`), and `row7At` (`W^t` tick functional).
- Explicit `14`-bin distribution `{144..312}` (recorded in `computation script`).
**Rests on:** none (mathematics only)
-/

namespace Physics.Stack.TheFourHundredAndEighty

open Matrix Physics.E8.Storeys
open Physics.E8.Roof (pair)
open Physics.Particles.ThreeAndFamilies (rl)
open Physics.Stack.TheStoreysWeylGroups (Vec8 Mat8 mulVec8 E8Tab pair8 pair_eq_pair8)
open Physics.Tick.BitsRoundTheSquare (dot8 bitseq)
open Physics.Stack.TheFrameIsALoop (sumSq30 tick_sum_sq_120_at)
open Physics.Tick.BothSquaresCommute (grp16)

set_option maxHeartbeats 4000000

private def e8 (j : Fin 8) : Vec8 := fun r => if r = j then 1 else 0

private lemma pair8_add_left (a b w : Vec8) : pair8 (a + b) w = pair8 a w + pair8 b w := by
  simp only [pair8, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma pair8_smul_left (c : ℤ) (a w : Vec8) : pair8 (c • a) w = c * pair8 a w := by
  simp only [pair8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma dot8_add_right (w a b : Vec8) : dot8 w (a + b) = dot8 w a + dot8 w b := by
  simp only [dot8, Pi.add_apply]; ring

private lemma dot8_smul_right (c : ℤ) (w a : Vec8) : dot8 w (c • a) = c * dot8 w a := by
  simp only [dot8, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot8_add_left (a b w : Vec8) : dot8 (a + b) w = dot8 a w + dot8 b w := by
  simp only [dot8, Pi.add_apply]; ring

private lemma dot8_smul_left (c : ℤ) (a w : Vec8) : dot8 (c • a) w = c * dot8 a w := by
  simp only [dot8, Pi.smul_apply, smul_eq_mul]; ring

private lemma pair8_add_right (w a b : Vec8) : pair8 w (a + b) = pair8 w a + pair8 w b := by
  simp only [pair8, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma pair8_smul_right (c : ℤ) (w a : Vec8) : pair8 w (c • a) = c * pair8 w a := by
  simp only [pair8, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma mulVec8_add (M : Mat8) (a b : Vec8) :
    mulVec8 M (a + b) = mulVec8 M a + mulVec8 M b := by
  ext i; simp only [mulVec8, Pi.add_apply]; ring

private lemma mulVec8_smul (M : Mat8) (c : ℤ) (a : Vec8) :
    mulVec8 M (c • a) = c • mulVec8 M a := by
  ext i; simp only [mulVec8, Pi.smul_apply, smul_eq_mul]; ring

private lemma eq_of_lin (L1 L2 : Vec8 → ℤ)
    (h1a : ∀ a b, L1 (a + b) = L1 a + L1 b) (h1s : ∀ c a, L1 (c • a) = c * L1 a)
    (h2a : ∀ a b, L2 (a + b) = L2 a + L2 b) (h2s : ∀ c a, L2 (c • a) = c * L2 a)
    (he : ∀ j : Fin 8, L1 (e8 j) = L2 (e8 j)) (v : Vec8) : L1 v = L2 v := by
  have hv : v = ∑ j : Fin 8, v j • e8 j := by ext r; simp [e8, Finset.sum_apply]
  have hsum1 : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Vec8),
      L1 (∑ j ∈ s, f j) = ∑ j ∈ s, L1 (f j) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty =>
      have h0 : L1 0 = L1 0 + L1 0 := by simpa using h1a 0 0
      have : L1 0 = 0 := by linarith
      simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h1a, ih]
  have hsum2 : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Vec8),
      L2 (∑ j ∈ s, f j) = ∑ j ∈ s, L2 (f j) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty =>
      have h0 : L2 0 = L2 0 + L2 0 := by simpa using h2a 0 0
      have : L2 0 = 0 := by linarith
      simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h2a, ih]
  conv_lhs => rw [hv, hsum1]
  conv_rhs => rw [hv, hsum2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1s, h2s, he j]

private lemma eq_of_bilin (B1 B2 : Vec8 → Vec8 → ℤ)
    (hl1 : ∀ a b c, B1 (a + b) c = B1 a c + B1 b c)
    (hs1 : ∀ r a c, B1 (r • a) c = r * B1 a c)
    (hr1 : ∀ a b c, B1 a (b + c) = B1 a b + B1 a c)
    (ht1 : ∀ r a c, B1 a (r • c) = r * B1 a c)
    (hl2 : ∀ a b c, B2 (a + b) c = B2 a c + B2 b c)
    (hs2 : ∀ r a c, B2 (r • a) c = r * B2 a c)
    (hr2 : ∀ a b c, B2 a (b + c) = B2 a b + B2 a c)
    (ht2 : ∀ r a c, B2 a (r • c) = r * B2 a c)
    (he : ∀ j k : Fin 8, B1 (e8 j) (e8 k) = B2 (e8 j) (e8 k))
    (u w : Vec8) : B1 u w = B2 u w :=
  eq_of_lin (fun x => B1 x w) (fun x => B2 x w)
    (fun a b => hl1 a b w) (fun r a => hs1 r a w)
    (fun a b => hl2 a b w) (fun r a => hs2 r a w)
    (fun j => eq_of_lin (fun y => B1 (e8 j) y) (fun y => B2 (e8 j) y)
      (fun a b => hr1 (e8 j) a b) (fun r a => ht1 r (e8 j) a)
      (fun a b => hr2 (e8 j) a b) (fun r a => ht2 r (e8 j) a)
      (he j) w) u

private lemma dot8_comm (a b : Vec8) : dot8 a b = dot8 b a := by
  simp only [dot8]; ring

private def listBilin (rows : List Vec8) (u w : Vec8) : ℤ :=
  (rows.map fun r => dot8 r u * dot8 r w).sum

private lemma listBilin_add_left (rows : List Vec8) (a b c : Vec8) :
    listBilin rows (a + b) c = listBilin rows a c + listBilin rows b c := by
  induction rows with
  | nil => simp [listBilin]
  | cons r rs ih =>
    simp only [listBilin, List.map_cons, List.sum_cons] at ih ⊢
    rw [dot8_comm r (a + b), dot8_add_left, dot8_comm a r, dot8_comm b r, ih]; ring

private lemma listBilin_smul_left (rows : List Vec8) (s : ℤ) (a c : Vec8) :
    listBilin rows (s • a) c = s * listBilin rows a c := by
  induction rows with
  | nil => simp [listBilin]
  | cons r rs ih =>
    simp only [listBilin, List.map_cons, List.sum_cons] at ih ⊢
    rw [dot8_comm r (s • a), dot8_smul_left, dot8_comm a r, ih]; ring

private lemma listBilin_add_right (rows : List Vec8) (a b c : Vec8) :
    listBilin rows a (b + c) = listBilin rows a b + listBilin rows a c := by
  induction rows with
  | nil => simp [listBilin]
  | cons r rs ih =>
    simp only [listBilin, List.map_cons, List.sum_cons] at ih ⊢
    rw [dot8_comm r (b + c), dot8_add_left, dot8_comm b r, dot8_comm c r, ih]; ring

private lemma listBilin_smul_right (rows : List Vec8) (s : ℤ) (a c : Vec8) :
    listBilin rows a (s • c) = s * listBilin rows a c := by
  induction rows with
  | nil => simp [listBilin]
  | cons r rs ih =>
    simp only [listBilin, List.map_cons, List.sum_cons] at ih ⊢
    rw [dot8_comm r (s • c), dot8_smul_left, dot8_comm c r, ih]; ring

private lemma qf_add_left (M : Mat8) (a b c : Vec8) :
    dot8 (a + b) (mulVec8 M c) = dot8 a (mulVec8 M c) + dot8 b (mulVec8 M c) :=
  dot8_add_left a b (mulVec8 M c)

private lemma qf_smul_left (M : Mat8) (s : ℤ) (a c : Vec8) :
    dot8 (s • a) (mulVec8 M c) = s * dot8 a (mulVec8 M c) :=
  dot8_smul_left s a (mulVec8 M c)

private lemma qf_add_right (M : Mat8) (a b c : Vec8) :
    dot8 a (mulVec8 M (b + c)) = dot8 a (mulVec8 M b) + dot8 a (mulVec8 M c) := by
  rw [mulVec8_add, dot8_add_right]

private lemma qf_smul_right (M : Mat8) (s : ℤ) (a c : Vec8) :
    dot8 a (mulVec8 M (s • c)) = s * dot8 a (mulVec8 M c) := by
  rw [mulVec8_smul, dot8_smul_right]

private lemma listBilin_eq_mat (rows : List Vec8) (M : Mat8)
    (he : ((List.finRange 8).all fun j => (List.finRange 8).all fun k =>
      decide (listBilin rows (e8 j) (e8 k) = dot8 (e8 j) (mulVec8 M (e8 k)))) = true)
    (u w : Vec8) : listBilin rows u w = dot8 u (mulVec8 M w) :=
  eq_of_bilin (listBilin rows) (fun x y => dot8 x (mulVec8 M y))
    (listBilin_add_left rows) (listBilin_smul_left rows)
    (listBilin_add_right rows) (listBilin_smul_right rows)
    (qf_add_left M) (qf_smul_left M) (qf_add_right M) (qf_smul_right M)
    (fun j k => of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp he j (List.mem_finRange j)) k (List.mem_finRange k)))
    u w

private def G_rlTab : Mat8 :=
  !![240, 300, 420, 600, 480, 360, 240, 120;
     300, 480, 600, 900, 720, 540, 360, 180;
     420, 600, 840, 1200, 960, 720, 480, 240;
     600, 900, 1200, 1800, 1440, 1080, 720, 360;
     480, 720, 960, 1440, 1200, 900, 600, 300;
     360, 540, 720, 1080, 900, 720, 480, 240;
     240, 360, 480, 720, 600, 480, 360, 180;
     120, 180, 240, 360, 300, 240, 180, 120]

private lemma G_rlTab_check :
    ((List.finRange 8).all fun j => (List.finRange 8).all fun k =>
      decide (listBilin rl (e8 j) (e8 k) = dot8 (e8 j) (mulVec8 G_rlTab (e8 k)))) = true := by
  decide +kernel

private lemma pair8_symm_dot (v u : Vec8) :
    pair8 v u = dot8 (mulVec8 E8Tab u) v := by
  refine eq_of_lin (fun x => pair8 x u) (fun x => dot8 (mulVec8 E8Tab u) x)
    (fun a b => pair8_add_left a b u) (fun c a => pair8_smul_left c a u)
    (fun a b => dot8_add_right (mulVec8 E8Tab u) a b)
    (fun c a => dot8_smul_right c (mulVec8 E8Tab u) a) (fun j => ?_) v
  refine eq_of_lin (fun y => pair8 (e8 j) y) (fun y => dot8 (mulVec8 E8Tab y) (e8 j))
    (fun a b => pair8_add_right (e8 j) a b) (fun c a => pair8_smul_right c (e8 j) a)
    (fun a b => by rw [mulVec8_add, dot8_add_left])
    (fun c a => by rw [mulVec8_smul, dot8_smul_left])
    (fun k => by fin_cases j <;> fin_cases k <;> decide) u

private lemma foldl_sq_dot_eq (d : Vec8) : ∀ (l : List Vec8) (acc : ℤ),
    l.foldl (fun a v => a + (dot8 d v) ^ 2) acc = acc + listBilin l d d := by
  intro l; induction l with
  | nil => intro acc; simp [listBilin]
  | cons v vs ih =>
    intro acc
    simp only [List.foldl_cons, listBilin, List.map_cons, List.sum_cons, ih, dot8_comm v d]
    ring

theorem two_design_per_tick_120 :
    rl.all (fun u => decide ((rl.foldl (fun acc v => acc + (pair8 v u) ^ 2) 0) = 120)) = true := by
  have hfold : ∀ (u : Vec8) (l : List Vec8) (acc : ℤ),
      l.foldl (fun a v => a + (pair8 v u) ^ 2) acc =
      l.foldl (fun a v => a + (dot8 (mulVec8 E8Tab u) v) ^ 2) acc := by
    intro u l; induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, pair8_symm_dot]
  have hfn : (fun u : Vec8 => decide ((rl.foldl (fun a v => a + (pair8 v u) ^ 2) 0) = 120)) =
      (fun u : Vec8 =>
        let du := mulVec8 E8Tab u
        decide (dot8 du (mulVec8 G_rlTab du) = 120)) := by
    funext u
    rw [hfold u rl 0, foldl_sq_dot_eq (mulVec8 E8Tab u) rl 0, zero_add,
        listBilin_eq_mat rl G_rlTab G_rlTab_check]
  rw [hfn]
  decide +kernel

theorem four_copies_tick_480 (t : ℕ) (ht : t < 30) :
    4 * Physics.Stack.TheFrameIsALoop.tickSumSq t = 480 := by
  rw [tick_sum_sq_120_at t ht]
  norm_num

private def G0Tab : Mat8 :=
  !![14, -1, -8, 2, 1, -3, 1, 1;
     -1, 15, -1, -3, -5, 4, -5, 4;
     -8, -1, 14, -4, -3, 1, 1, -3;
     2, -3, -4, 6, -5, 1, 1, 1;
     1, -5, -3, -5, 19, -12, 3, -2;
     -3, 4, 1, 1, -12, 19, -12, 3;
     1, -5, 1, 1, 3, -12, 19, -12;
     1, 4, -3, 1, -2, 3, -12, 19]

private def Q480Tab : Mat8 :=
  !![224, 0, -112, 0, 0, 0, 0, 0;
     0, 240, 0, -120, 0, 0, 0, 0;
     -112, 0, 208, -60, -40, -12, 0, 0;
     0, -120, -60, 168, -120, 48, 0, 0;
     0, 0, -40, -120, 304, -160, 0, 0;
     0, 0, -12, 48, -160, 240, -144, 32;
     0, 0, 0, 0, 0, -144, 288, -176;
     0, 0, 0, 0, 0, 32, -176, 288]

private def r30Scan : ℕ → Vec8 → List Vec8
  | 0, _ => []
  | n + 1, cur => cur :: r30Scan n (Physics.Tick.BitsRoundTheSquare.wVecMul cur)

private def r30Fast : List Vec8 := r30Scan 30 ![0, 0, 0, 0, 0, 0, 0, 1]

private lemma r30_eq : (List.range 30).map Physics.Tick.BitsRoundTheSquare.row7At = r30Fast := by
  decide +kernel

private lemma G0Tab_check :
    ((List.finRange 8).all fun j => (List.finRange 8).all fun k =>
      decide (listBilin r30Fast (e8 j) (e8 k) = dot8 (e8 j) (mulVec8 G0Tab (e8 k)))) = true := by
  decide +kernel

private lemma foldl_sumSq30_eq : ∀ (l : List Vec8) (w : Vec8) (acc : ℤ),
    (l.map fun r => dot8 r w).foldl (fun a x => a + x * x) acc = acc + listBilin l w w := by
  intro l w; induction l with
  | nil => intro acc; simp [listBilin]
  | cons r rs ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, listBilin, List.sum_cons, ih]
    ring

private lemma sumSq30_bitseq_eq (w : Vec8) :
    sumSq30 (bitseq w) = dot8 w (mulVec8 G0Tab w) := by
  have hb : bitseq w = r30Fast.map fun r => dot8 r w := by
    rw [bitseq, ← r30_eq, List.map_map]; rfl
  rw [sumSq30, hb, foldl_sumSq30_eq, zero_add, listBilin_eq_mat r30Fast G0Tab G0Tab_check]

private def matBilin (ms : List Mat8) (G : Mat8) (u w : Vec8) : ℤ :=
  (ms.map fun M => dot8 (mulVec8 M u) (mulVec8 G (mulVec8 M w))).sum

private lemma matBilin_add_left (ms : List Mat8) (G : Mat8) (a b c : Vec8) :
    matBilin ms G (a + b) c = matBilin ms G a c + matBilin ms G b c := by
  induction ms with
  | nil => simp [matBilin]
  | cons m ms ih =>
    simp only [matBilin, List.map_cons, List.sum_cons] at ih ⊢
    rw [mulVec8_add, dot8_add_left, ih]; ring

private lemma matBilin_smul_left (ms : List Mat8) (G : Mat8) (s : ℤ) (a c : Vec8) :
    matBilin ms G (s • a) c = s * matBilin ms G a c := by
  induction ms with
  | nil => simp [matBilin]
  | cons m ms ih =>
    simp only [matBilin, List.map_cons, List.sum_cons] at ih ⊢
    rw [mulVec8_smul, dot8_smul_left, ih]; ring

private lemma matBilin_add_right (ms : List Mat8) (G : Mat8) (a b c : Vec8) :
    matBilin ms G a (b + c) = matBilin ms G a b + matBilin ms G a c := by
  induction ms with
  | nil => simp [matBilin]
  | cons m ms ih =>
    simp only [matBilin, List.map_cons, List.sum_cons] at ih ⊢
    rw [mulVec8_add, mulVec8_add, dot8_add_right, ih]; ring

private lemma matBilin_smul_right (ms : List Mat8) (G : Mat8) (s : ℤ) (a c : Vec8) :
    matBilin ms G a (s • c) = s * matBilin ms G a c := by
  induction ms with
  | nil => simp [matBilin]
  | cons m ms ih =>
    simp only [matBilin, List.map_cons, List.sum_cons] at ih ⊢
    rw [mulVec8_smul, mulVec8_smul, dot8_smul_right, ih]; ring

private lemma Q480Tab_check :
    ((List.finRange 8).all fun j => (List.finRange 8).all fun k =>
      decide (matBilin grp16 G0Tab (e8 j) (e8 k) = dot8 (e8 j) (mulVec8 Q480Tab (e8 k)))) = true := by
  decide +kernel

private lemma loop480SumSq_eq (v : Vec8) :
    (grp16.map fun M => sumSq30 (bitseq (mulVec8 M v))).sum = dot8 v (mulVec8 Q480Tab v) := by
  have hmap : (grp16.map fun M => sumSq30 (bitseq (mulVec8 M v))).sum = matBilin grp16 G0Tab v v := by
    simp only [matBilin, sumSq30_bitseq_eq]
  rw [hmap]
  exact eq_of_bilin (matBilin grp16 G0Tab) (fun x y => dot8 x (mulVec8 Q480Tab y))
    (matBilin_add_left grp16 G0Tab) (matBilin_smul_left grp16 G0Tab)
    (matBilin_add_right grp16 G0Tab) (matBilin_smul_right grp16 G0Tab)
    (qf_add_left Q480Tab) (qf_smul_left Q480Tab) (qf_add_right Q480Tab) (qf_smul_right Q480Tab)
    (fun j k => of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp Q480Tab_check j (List.mem_finRange j)) k (List.mem_finRange k)))
    v v

def loop480SumSq (v : Vec8) : ℤ :=
  (grp16.map fun M => sumSq30 (bitseq (mulVec8 M v))).sum

private lemma loop480_check :
    rl.all (fun v => decide (144 ≤ loop480SumSq v ∧ loop480SumSq v ≤ 312 ∧ loop480SumSq v ≠ 480)) = true ∧
    (rl.map loop480SumSq).sum = 57600 := by
  have hfn : loop480SumSq = fun v => dot8 v (mulVec8 Q480Tab v) := funext loop480SumSq_eq
  rw [hfn]
  refine ⟨by decide +kernel, by decide +kernel⟩

theorem single_root_480_loop_bounds (v : Vec8) (hv : v ∈ rl) :
    144 ≤ loop480SumSq v ∧ loop480SumSq v ≤ 312 ∧ loop480SumSq v ≠ 480 :=
  of_decide_eq_true (List.all_eq_true.mp loop480_check.1 v hv)

theorem single_root_480_mean_240 :
    (rl.map loop480SumSq).sum = 240 * 240 := by
  exact loop480_check.2

end Physics.Stack.TheFourHundredAndEighty
