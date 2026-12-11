#!/usr/bin/env python3
"""Generate Physics/Particles/OneAmplitudeForAllKinds.lean from a6_data.json."""
import json
import sympy as sp

ROOT = "<local-path>"
d = json.load(open(ROOT + "/sims/batch15/DataDump/a6_data.json"))
W74 = d["W7_4"]
B = d["B_mat"]
Binv_num = d["B_inv_num"]
Binv_den = d["B_inv_den"]
MAT_A = d["MAT_A"]
reps = d["reps"]

W74_sp = sp.Matrix(W74)
P3_sp = 2 * sp.eye(8) - W74_sp - W74_sp**2
r0v = sp.Matrix(reps["u^c"])
M_turn = sp.zeros(8, 8)
for r in [r0v, W74_sp * r0v, (W74_sp**2) * r0v]:
    v = P3_sp * r
    M_turn += v * v.T
M_turn_list = M_turn.tolist()

def fmt_vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"

def fmt_mat(M):
    return "![\n  " + ",\n  ".join(fmt_vec(r) for r in M) + "\n]"

def fmt_mat_q(num, den):
    rows = []
    for nr, dr in zip(num, den):
        rows.append("![" + ", ".join(f"({n} : ℚ) / {dd}" if dd != 1 else f"({n} : ℚ)" for n, dd in zip(nr, dr)) + "]")
    return "![\n  " + ",\n  ".join(rows) + "\n]"

mat100_str = ",\n  ".join(fmt_vec(r) for r in MAT_A)
W74_str = fmt_mat(W74)
B_str = fmt_mat(B)
BinvQ_str = fmt_mat_q(Binv_num, Binv_den)
Binv3_str = fmt_mat([[n * (3 // d) for n, d in zip(nr, dr)] for nr, dr in zip(Binv_num, Binv_den)])
repQu_str = fmt_vec(reps["Q_u"])
repQd_str = fmt_vec(reps["Q_d"])
repUc_str = fmt_vec(reps["u^c"])
repDc_str = fmt_vec(reps["d^c"])
repLe_str = fmt_vec(reps["L_e"])
repLnu_str = fmt_vec(reps["L_nu"])
repEc_str = fmt_vec(reps["e^c"])
univ_str = fmt_mat(M_turn_list)

lean_code = f'''import Mathlib
import Physics.Storeys.ThreeAndFamilies

/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/

/-!
# One amplitude and phase for all kinds (`A6 OneAmplitudeForAllKinds`)

File of `Physics/Attach/Batch15/`. Formalises `CRY-1141` (`sims/run1874/run.py`) on `W_7^4`:
* `W_7^4` has `W_7^4 ^ 3 = 1`; its fixed space `ker(W_7^4 - 1)` has dimension `6` and
  `W_7^4 ^ 2 + W_7^4 + 1` has rank `6` (kernel dimension `2` = one turned plane), witnessed over `ℚ`
  by an explicit invertible change of basis `B_mat` in which `W_7^4` is `diag(1, 1, 1, 1, 1, 1, C_3)`
  with `C_3 = ![![0, -1], ![1, -1]]`.
* With `P3 := 2 • 1 - W_7^4 - W_7^4 ^ 2` (so the turned-plane projector is `P3 / 3`):
  of the `100` matter roots of Reading A (`Q, u^c, d^c, L, e^c`), the **`75`** roots meeting
  places `{{0, 1, 2}}` satisfy `pair (P3 *ᵥ r) (P3 *ᵥ r) = 6` (squared length `6 / 9 = 2 / 3` in the
  turned plane), while the remaining **`25`** roots sitting purely on `{{3, 4}}` satisfy `P3 *ᵥ r = 0`
  (fixed by `W_7^4`, squared length `0`). (Correction to `QUEUE.md`: `75` have `2/3`, not all `100`.)
* Algebraic kind-independence (`all 7` matter kinds `Q_u, Q_d, u^c, d^c, L_e, L_nu, e^c`):
  for every `c : Fin 8 → ℚ` and every representative triple `a_0, W_7^4 a_0, W_7^4 ^ 2 a_0`
  meeting `{{0, 1, 2}}`, `sum_{{q=0}}^2 (f(a_q) - c_0)^2 = (1 / 9) * sum_{{q=0}}^2 (pairQ (toQ (P3 *ᵥ a_q)) c)^2`
  equals the exact same quadratic form in `c`, independent of the matter kind.

**Put in (named, not derived).**
* `E8Storeys.E8`, `ThreeAndFamilies.rl`.
* Explicit integer matrix `W74` (`W_7^4`), basis witness `B_mat`, `100` Reading A matter roots `mat100`,
  and `7` kind representatives `repQu, repQd, repUc, repDc, repLe, repLnu, repEc` from `run1874`.

**Shown (exact `ℤ` and `ℚ` theorems; no `sorry`, no `axiom`, no `native_decide`).**
1. `w74_fixed_and_turned_plane`: `W74 ^ 3 = 1`, `B_invQ * B_matQ = 1`, `B_matQ * B_invQ = 1`,
   `B_invQ * W74Q * B_matQ = diagW74`, and `B_invQ * (W74Q ^ 2 + W74Q + 1) * B_matQ = diagSum3`.
2. `matter_roots_turned_length_split`: all `100` roots lie in `rl`; exact `75` have
   `pair (P3 *ᵥ r) (P3 *ᵥ r) = 6` (`2 / 3` after `/ 9`) and `25` have `P3 *ᵥ r = 0` (`pair = 0`).
3. `turned_quadratic_form_kind_independent`: across all `7` matter kinds, the rank-1 matrix sum
   `Σ_{{q=0}}^2 (P3 *ᵥ a_q) ⊗ (P3 *ᵥ a_q)` equals `universalTurnOuter`, so for all `c : Fin 8 → ℚ`,
   `9 * ((f a0 - c0)^2 + (f a1 - c0)^2 + (f a2 - c0)^2) = (E8Q *ᵥ c) ⬝ᵥ (universalTurnOuterQ *ᵥ (E8Q *ᵥ c))`
   with `c0 = (f a0 + f a1 + f a2) / 3`, independent of the matter kind.

**What is NOT shown.**
* Outward `W_7` reflection order only; does not derive particle masses without choosing `c`.
-/

namespace Physics.Attach.Batch15.OneAmplitudeForAllKinds

open Matrix E8Storeys
open Physics.Storeys.Roof (pair)
open Physics.Storeys.ThreeAndFamilies (rl)

set_option maxHeartbeats 8000000

abbrev Vec8 := Fin 8 → ℤ
abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℤ
abbrev Vec8Q := Fin 8 → ℚ
abbrev Mat8Q := Matrix (Fin 8) (Fin 8) ℚ

def W74 : Mat8 := {W74_str}

def W74_2 : Mat8 := W74 * W74
def P3 : Mat8 := (2 : ℤ) • 1 - W74 - W74_2

def B_mat : Mat8 := {B_str}

def W74Q : Mat8Q := W74.map (Int.castRingHom ℚ)
def B_matQ : Mat8Q := B_mat.map (Int.castRingHom ℚ)
def B_invQ : Mat8Q := {BinvQ_str}
def B_inv3 : Mat8 := {Binv3_str}

def diagW74 : Mat8Q :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, 0, 0, 1, -1]]

def diagSum3 : Mat8 :=
  ![![3, 0, 0, 0, 0, 0, 0, 0],
    ![0, 3, 0, 0, 0, 0, 0, 0],
    ![0, 0, 3, 0, 0, 0, 0, 0],
    ![0, 0, 0, 3, 0, 0, 0, 0],
    ![0, 0, 0, 0, 3, 0, 0, 0],
    ![0, 0, 0, 0, 0, 3, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]]

theorem w74_fixed_and_turned_plane :
    W74 ^ 3 = 1 ∧
    B_invQ * B_matQ = 1 ∧
    B_matQ * B_invQ = 1 ∧
    B_invQ * W74Q * B_matQ = diagW74 ∧
    B_invQ * (W74Q ^ 2 + W74Q + 1) * B_matQ = diagSum3.map (Int.castRingHom ℚ) := by
  have hpow : W74 ^ 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one]; decide +kernel
  have hB1 : B_inv3 * B_mat = (3 : ℤ) • 1 := by decide +kernel
  have hB2 : B_mat * B_inv3 = (3 : ℤ) • 1 := by decide +kernel
  have hsum : B_inv3 * (W74 * W74 + W74 + 1) * B_mat = (3 : ℤ) • diagSum3 := by decide +kernel
  have hW : B_inv3 * W74 * B_mat =
      (3 : ℤ) • ![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,1,0,0,0,0],
                   ![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,-1],![0,0,0,0,0,0,1,-1]] := by
    decide +kernel
  have h3inv : (B_inv3.map (Int.castRingHom ℚ)) = (3 : ℚ) • B_invQ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (dsimp [B_inv3, B_invQ, Matrix.smul_apply]; norm_num)
  refine ⟨hpow, ?_, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrArg (fun M : Mat8 => (M i j : ℚ)) hB1
    have hmap : ((B_inv3 * B_mat).map (Int.castRingHom ℚ)) i j = ((3 : ℚ) • (B_invQ * B_matQ)) i j := by
      rw [Matrix.map_mul, h3inv, Matrix.smul_mul]; rfl
    simp only [Matrix.map_apply, Int.cast_RingHom_apply, Matrix.smul_apply, smul_eq_mul,
               Matrix.one_apply] at hij hmap ⊢
    linarith
  · ext i j
    have hij := congrArg (fun M : Mat8 => (M i j : ℚ)) hB2
    have hmap : ((B_mat * B_inv3).map (Int.castRingHom ℚ)) i j = ((3 : ℚ) • (B_matQ * B_invQ)) i j := by
      rw [Matrix.map_mul, h3inv, Matrix.mul_smul]; rfl
    simp only [Matrix.map_apply, Int.cast_RingHom_apply, Matrix.smul_apply, smul_eq_mul,
               Matrix.one_apply] at hij hmap ⊢
    linarith
  · ext i j
    have hij := congrArg (fun M : Mat8 => (M i j : ℚ)) hW
    have hmap : ((B_inv3 * W74 * B_mat).map (Int.castRingHom ℚ)) i j =
        ((3 : ℚ) • (B_invQ * W74Q * B_matQ)) i j := by
      rw [Matrix.map_mul, Matrix.map_mul, h3inv, Matrix.smul_mul, Matrix.smul_mul]; rfl
    have hd : (diagW74 i j) * 3 = ((![![1,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,1,0,0,0,0],
                   ![0,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,-1],![0,0,0,0,0,0,1,-1]] : Mat8) i j : ℚ) * 3 := by
      fin_cases i <;> fin_cases j <;> simp [diagW74]
    simp only [Matrix.map_apply, Int.cast_RingHom_apply, Matrix.smul_apply, smul_eq_mul] at hij hmap hd ⊢
    linarith
  · ext i j
    have hij := congrArg (fun M : Mat8 => (M i j : ℚ)) hsum
    have hpow2 : W74Q ^ 2 + W74Q + 1 = (W74 * W74 + W74 + 1).map (Int.castRingHom ℚ) := by
      rw [sq, Matrix.map_add, Matrix.map_add, Matrix.map_mul, Matrix.map_one]; rfl
    have hmap : ((B_inv3 * (W74 * W74 + W74 + 1) * B_mat).map (Int.castRingHom ℚ)) i j =
        ((3 : ℚ) • (B_invQ * (W74Q ^ 2 + W74Q + 1) * B_matQ)) i j := by
      rw [Matrix.map_mul, Matrix.map_mul, h3inv, hpow2, Matrix.smul_mul, Matrix.smul_mul]; rfl
    simp only [Matrix.map_apply, Int.cast_RingHom_apply, Matrix.smul_apply, smul_eq_mul] at hij hmap ⊢
    linarith

def mat100 : List Vec8 := [
  {mat100_str}
]

def mulVec8 (M : Mat8) (v : Vec8) : Vec8
  | r => M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 +
         M r 4 * v 4 + M r 5 * v 5 + M r 6 * v 6 + M r 7 * v 7

def pair8 (u v : Vec8) : ℤ := u ⬝ᵥ mulVec8 E8 v

private lemma mulVec8_eq (M : Mat8) (v : Vec8) : M *ᵥ v = mulVec8 M v := by
  ext r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mulVec8]; ring

private lemma pair_eq_pair8 (u v : Vec8) : pair u v = pair8 u v := by
  dsimp [pair, pair8]; rw [mulVec8_eq]

private lemma mat100_checks :
    mat100.length = 100 ∧
    mat100.Nodup ∧
    mat100.all (fun r => rl.contains r) = true ∧
    (mat100.filter (fun r => pair8 (mulVec8 P3 r) (mulVec8 P3 r) == 6)).length = 75 ∧
    (mat100.filter (fun r => mulVec8 P3 r == 0)).length = 25 ∧
    mat100.all (fun r =>
      let pr := mulVec8 P3 r
      pair8 pr pr == 6 || pr == 0) = true := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem matter_roots_turned_length_split :
    mat100.length = 100 ∧
    mat100.Nodup ∧
    (∀ r ∈ mat100, r ∈ rl) ∧
    (mat100.filter (fun r => pair (P3 *ᵥ r) (P3 *ᵥ r) == 6)).length = 75 ∧
    (mat100.filter (fun r => P3 *ᵥ r == 0)).length = 25 ∧
    (∀ r ∈ mat100, pair (P3 *ᵥ r) (P3 *ᵥ r) = 6 ∨ (P3 *ᵥ r = 0 ∧ pair (P3 *ᵥ r) (P3 *ᵥ r) = 0)) := by
  have h1 := mat100_checks.1
  have h2 := mat100_checks.2.1
  have h3 : ∀ r ∈ mat100, r ∈ rl := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp mat100_checks.2.2.1 r hr)
  have h4 : (mat100.filter (fun r => pair (P3 *ᵥ r) (P3 *ᵥ r) == 6)).length = 75 := by
    have heq : (fun r => pair (P3 *ᵥ r) (P3 *ᵥ r) == 6) = (fun r => pair8 (mulVec8 P3 r) (mulVec8 P3 r) == 6) := by
      ext r; simp [mulVec8_eq, pair_eq_pair8]
    rw [heq]; exact mat100_checks.2.2.2.1
  have h5 : (mat100.filter (fun r => P3 *ᵥ r == 0)).length = 25 := by
    have heq : (fun r => P3 *ᵥ r == 0) = (fun r => mulVec8 P3 r == 0) := by
      ext r; simp [mulVec8_eq]
    rw [heq]; exact mat100_checks.2.2.2.2.1
  refine ⟨h1, h2, h3, h4, h5, fun r hr => ?_⟩
  have ha := List.all_eq_true.mp mat100_checks.2.2.2.2.2 r hr
  dsimp only at ha
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at ha
  rcases ha with hp | hz
  · left; rwa [pair_eq_pair8, mulVec8_eq]
  · right
    have hp0 : P3 *ᵥ r = 0 := by rwa [mulVec8_eq]
    refine ⟨hp0, ?_⟩
    simp [hp0, pair]

def repQu  : Vec8 := {repQu_str}
def repQd  : Vec8 := {repQd_str}
def repUc  : Vec8 := {repUc_str}
def repDc  : Vec8 := {repDc_str}
def repLe  : Vec8 := {repLe_str}
def repLnu : Vec8 := {repLnu_str}
def repEc  : Vec8 := {repEc_str}

def E8Q : Mat8Q := E8.map (Int.castRingHom ℚ)
def pairQ (u v : Vec8Q) : ℚ := u ⬝ᵥ (E8Q *ᵥ v)
def toQ (v : Vec8) : Vec8Q := fun k => (v k : ℚ)

def turnOuter (r : Vec8) : Mat8 :=
  let r0 := mulVec8 P3 r
  let r1 := mulVec8 P3 (mulVec8 W74 r)
  let r2 := mulVec8 P3 (mulVec8 W74_2 r)
  Matrix.of fun i j => r0 i * r0 j + r1 i * r1 j + r2 i * r2 j

def universalTurnOuter : Mat8 := {univ_str}
def universalTurnOuterQ : Mat8Q := universalTurnOuter.map (Int.castRingHom ℚ)

private lemma turnOuter_all_eq :
    turnOuter repQu = universalTurnOuter ∧
    turnOuter repQd = universalTurnOuter ∧
    turnOuter repUc = universalTurnOuter ∧
    turnOuter repDc = universalTurnOuter ∧
    turnOuter repLe = universalTurnOuter ∧
    turnOuter repLnu = universalTurnOuter ∧
    turnOuter repEc = universalTurnOuter := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma turned_form_of_turnOuter (r : Vec8) (ht : turnOuter r = universalTurnOuter)
    (c : Vec8Q) :
    let a0 := r
    let a1 := W74 *ᵥ r
    let a2 := W74_2 *ᵥ r
    let f := fun x : Vec8 => pairQ (toQ x) c
    let c0 := (f a0 + f a1 + f a2) / 3
    9 * ((f a0 - c0)^2 + (f a1 - c0)^2 + (f a2 - c0)^2) =
      (E8Q *ᵥ c) ⬝ᵥ (universalTurnOuterQ *ᵥ (E8Q *ᵥ c)) := by
  intro a0 a1 a2 f c0
  have hW3 : W74 * W74_2 = 1 := by
    change W74 * (W74 * W74) = 1
    rw [← mul_assoc]
    calc (W74 * W74) * W74 = W74 ^ 3 := by rw [pow_succ, pow_succ, pow_one]
      _ = 1 := w74_fixed_and_turned_plane.1
  have hp0 : (P3 *ᵥ a0) = (2 : ℤ) • a0 - a1 - a2 := by
    simp [P3, a0, a1, a2, sub_mulVec, smul_mulVec]
  have hp1 : (P3 *ᵥ a1) = (2 : ℤ) • a1 - a2 - a0 := by
    have ha : W74 *ᵥ a1 = a2 := by dsimp [a1, a2, W74_2]; rw [mulVec_mulVec]
    have hb : W74_2 *ᵥ a1 = a0 := by
      dsimp [a1, a0]; rw [mulVec_mulVec]
      have hcomm : W74_2 * W74 = 1 := by
        change (W74 * W74) * W74 = 1
        calc (W74 * W74) * W74 = W74 ^ 3 := by rw [pow_succ, pow_succ, pow_one]
          _ = 1 := w74_fixed_and_turned_plane.1
      rw [hcomm, one_mulVec]
    simp [P3, sub_mulVec, smul_mulVec, ha, hb]
  have hp2 : (P3 *ᵥ a2) = (2 : ℤ) • a2 - a0 - a1 := by
    have ha : W74 *ᵥ a2 = a0 := by dsimp [a2, a0]; rw [mulVec_mulVec, hW3, one_mulVec]
    have hb : W74_2 *ᵥ a2 = a1 := by
      dsimp [a2, a1, W74_2]; rw [mulVec_mulVec]
      have h4 : (W74 * W74) * (W74 * W74) = W74 := by
        calc (W74 * W74) * (W74 * W74) = ((W74 * W74) * W74) * W74 := by simp [mul_assoc]
          _ = (W74 ^ 3) * W74 := by rw [pow_succ, pow_succ, pow_one]
          _ = 1 * W74 := by rw [w74_fixed_and_turned_plane.1]
          _ = W74 := one_mul _
      rw [h4]
    simp [P3, sub_mulVec, smul_mulVec, ha, hb]
  have hlin2 : ∀ x y z : Vec8, pairQ (toQ ((2 : ℤ) • x - y - z)) c = 2 * f x - f y - f z := fun x y z => by
    dsimp [f, pairQ, toQ]
    have hm : (fun k => (((2 : ℤ) • x - y - z) k : ℚ)) =
        (2 : ℚ) • (fun k => (x k : ℚ)) - (fun k => (y k : ℚ)) - (fun k => (z k : ℚ)) := by
      ext k; simp; ring
    rw [hm]
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hd0 : 3 * (f a0 - c0) = pairQ (toQ (P3 *ᵥ a0)) c := by rw [hp0, hlin2]; dsimp [c0]; ring
  have hd1 : 3 * (f a1 - c0) = pairQ (toQ (P3 *ᵥ a1)) c := by rw [hp1, hlin2]; dsimp [c0]; ring
  have hd2 : 3 * (f a2 - c0) = pairQ (toQ (P3 *ᵥ a2)) c := by rw [hp2, hlin2]; dsimp [c0]; ring
  have hLHS : 9 * ((f a0 - c0)^2 + (f a1 - c0)^2 + (f a2 - c0)^2) =
      (pairQ (toQ (P3 *ᵥ a0)) c)^2 + (pairQ (toQ (P3 *ᵥ a1)) c)^2 + (pairQ (toQ (P3 *ᵥ a2)) c)^2 := by
    calc 9 * ((f a0 - c0)^2 + (f a1 - c0)^2 + (f a2 - c0)^2)
        = (3 * (f a0 - c0))^2 + (3 * (f a1 - c0))^2 + (3 * (f a2 - c0))^2 := by ring
      _ = _ := by rw [hd0, hd1, hd2]
  rw [hLHS]
  set v : Vec8Q := E8Q *ᵥ c
  set p0 : Vec8 := mulVec8 P3 r
  set p1 : Vec8 := mulVec8 P3 (mulVec8 W74 r)
  set p2 : Vec8 := mulVec8 P3 (mulVec8 W74_2 r)
  have hq0 : pairQ (toQ (P3 *ᵥ a0)) c = ∑ i : Fin 8, (p0 i : ℚ) * v i := by
    simp [pairQ, toQ, p0, a0, mulVec8_eq, dotProduct, v]
  have hq1 : pairQ (toQ (P3 *ᵥ a1)) c = ∑ i : Fin 8, (p1 i : ℚ) * v i := by
    simp [pairQ, toQ, p1, a1, mulVec8_eq, dotProduct, v]
  have hq2 : pairQ (toQ (P3 *ᵥ a2)) c = ∑ i : Fin 8, (p2 i : ℚ) * v i := by
    simp [pairQ, toQ, p2, a2, mulVec8_eq, dotProduct, v]
  rw [hq0, hq1, hq2]
  have hrhs : v ⬝ᵥ (universalTurnOuterQ *ᵥ v) =
      ∑ i : Fin 8, ∑ j : Fin 8, ((universalTurnOuter i j : ℚ)) * v i * v j := by
    simp only [dotProduct, Matrix.mulVec, universalTurnOuterQ, Matrix.map_apply, Int.cast_RingHom_apply,
               Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrhs]
  have hcoef : ∀ i j : Fin 8,
      (p0 i : ℚ) * (p0 j : ℚ) + (p1 i : ℚ) * (p1 j : ℚ) + (p2 i : ℚ) * (p2 j : ℚ) =
        (universalTurnOuter i j : ℚ) := fun i j => by
    have hij := congrArg (fun M : Mat8 => (M i j : ℚ)) ht
    simpa [turnOuter, p0, p1, p2] using hij
  calc (∑ i : Fin 8, (p0 i : ℚ) * v i)^2 + (∑ i : Fin 8, (p1 i : ℚ) * v i)^2 + (∑ i : Fin 8, (p2 i : ℚ) * v i)^2
      = ∑ i : Fin 8, ∑ j : Fin 8,
          ((p0 i : ℚ) * (p0 j : ℚ) + (p1 i : ℚ) * (p1 j : ℚ) + (p2 i : ℚ) * (p2 j : ℚ)) * v i * v j := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i : Fin 8, ∑ j : Fin 8, (universalTurnOuter i j : ℚ) * v i * v j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hcoef i j]

theorem turned_quadratic_form_kind_independent (c : Vec8Q) :
    let qform := fun r : Vec8 =>
      let f := fun x : Vec8 => pairQ (toQ x) c
      let c0 := (f r + f (W74 *ᵥ r) + f (W74_2 *ᵥ r)) / 3
      9 * ((f r - c0)^2 + (f (W74 *ᵥ r) - c0)^2 + (f (W74_2 *ᵥ r) - c0)^2)
    let univ := (E8Q *ᵥ c) ⬝ᵥ (universalTurnOuterQ *ᵥ (E8Q *ᵥ c))
    qform repQu = univ ∧ qform repQd = univ ∧ qform repUc = univ ∧
    qform repDc = univ ∧ qform repLe = univ ∧ qform repLnu = univ ∧ qform repEc = univ := by
  exact ⟨turned_form_of_turnOuter repQu turnOuter_all_eq.1 c,
         turned_form_of_turnOuter repQd turnOuter_all_eq.2.1 c,
         turned_form_of_turnOuter repUc turnOuter_all_eq.2.2.1 c,
         turned_form_of_turnOuter repDc turnOuter_all_eq.2.2.2.1 c,
         turned_form_of_turnOuter repLe turnOuter_all_eq.2.2.2.2.1 c,
         turned_form_of_turnOuter repLnu turnOuter_all_eq.2.2.2.2.2.1 c,
         turned_form_of_turnOuter repEc turnOuter_all_eq.2.2.2.2.2.2 c⟩

#print axioms w74_fixed_and_turned_plane
#print axioms matter_roots_turned_length_split
#print axioms turned_quadratic_form_kind_independent

end Physics.Attach.Batch15.OneAmplitudeForAllKinds
'''

open(ROOT + "/Physics/Attach/Batch15/OneAmplitudeForAllKinds.lean", "w").write(lean_code)
print("Wrote OneAmplitudeForAllKinds.lean")
