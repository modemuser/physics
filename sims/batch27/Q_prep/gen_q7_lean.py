"""Generate Physics/Tick/LabelFreeInAllOrders.lean (Q7) with all 256 conjugators."""
import sys, re
from pathlib import Path
from collections import deque
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from physics.e8 import CARTAN, I8, S, THETA, word
from physics.tick import STANDARD_ORDER, tick_matrix

# Parse exact ord lists from NoFamilySafeTickFrame.lean so index i matches entries256[i] verbatim!
repo = Path(__file__).resolve().parents[3]
nf_text = (repo / "Physics/Tick/NoFamilySafeTickFrame.lean").read_text()
ords = []
for m in re.finditer(r'\(\[([0-9, ]+)\],\s*v8', nf_text):
    ord_list = [int(x.strip()) for x in m.group(1).split(',')]
    assert len(ord_list) == 9 and set(ord_list) == set(range(9))
    ords.append(ord_list)
assert len(ords) == 256, f"Expected 256 ords, got {len(ords)}"

EDGES9 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0)]
def get_orient_vec(order):
    pos = {x: i for i, x in enumerate(order)}
    return tuple(0 if pos[u] < pos[v] else 1 for (u, v) in EDGES9)

def flip_vertex(ov, k):
    inc_out = [i for i, (u, v) in enumerate(EDGES9) if (u if ov[i] == 0 else v) == k]
    inc_in = [i for i, (u, v) in enumerate(EDGES9) if (v if ov[i] == 0 else u) == k]
    if inc_out and inc_in:
        return None
    ov_l = list(ov)
    for i in range(8):
        if k in EDGES9[i]:
            ov_l[i] ^= 1
    return tuple(ov_l)

std_ov = get_orient_vec(STANDARD_ORDER)
W_std = np.array(tick_matrix(), dtype=np.int64)
S_fix = [(-S[0]) if k == 0 else S[k] for k in range(8)]
th = np.array(THETA, dtype=np.int64)

visited = {std_ov: []}
q = deque([std_ov])
while q:
    cur = q.popleft()
    for k in range(8):
        nxt = flip_vertex(cur, k)
        if nxt is not None and nxt not in visited:
            visited[nxt] = visited[cur] + [k]
            q.append(nxt)
assert len(visited) == 256

# Map each ord in entries256 (0..7 = Bourbaki 1..8, 8 = affine 0)
# to Python's physics.e8 numbering (0 = affine, 1..8 = Bourbaki) via (k + 1) % 9.
words_256 = []
for ord_l in ords:
    ord_py = [(k + 1) % 9 for k in ord_l]
    ov = get_orient_vec(ord_py)
    path = visited[ov]
    G = I8.copy()
    Ginv = I8.copy()
    for k in path:
        G = S_fix[k] @ G
    for k in reversed(path):
        Ginv = S_fix[k] @ Ginv
    W_ord = word(ord_py)
    assert np.array_equal(G @ Ginv, I8)
    assert np.array_equal(G @ th, th)
    assert np.array_equal(Ginv @ W_ord @ G, W_std)
    words_256.append(path)

print("Verified all 256 entries256 conjugators! Max word len:", max(len(w) for w in words_256))

# Split into 8 chunks of 32 for fast Lean `decide +kernel`
lean_path = repo / "Physics/Tick/LabelFreeInAllOrders.lean"
lines = ["""import Mathlib
import Physics.Attach.Batch9.TickIsThreeClocks
import Physics.Attach.Batch9.NoFamilySafeTickFrame
import Physics.Attach.Batch26.CountsOfARoot

/-! **Rests on:** TOWER, MATH. (Names: `PREMISES.md`.) -/

/-!
# Q7: Label-Free in All 256 Orders (`LabelFreeInAllOrders`)

Covers `CRY-1567` / `CRY-979` (`Q7`):
For every one of the `256` acyclic Coxeter orientations `e ∈ NoFamilySafeTickFrame.entries256`:
There exists an explicit Weyl element `G` built solely from the `θ`-fixing generators
`{ -s_theta, s_1, s_2, s_3, s_4, s_5, s_6, s_7 }` (length `≤ 23`, never using `s_8`) such that:
1. `Gᵀ * E8 * G = E8` and `G⁻¹ * G = G * G⁻¹ = 1` (`G ∈ W(E8)` is a Cartan isometry, hence
   maps `theta ↦ theta` and preserves the root system).
2. `G *ᵥ theta = theta` (every generator fixes `theta`).
3. `G⁻¹ * WOfOrd e.1 * G = W` (conjugates `WOfOrd e.1` to the standard tick `W`),
   hence on every root `r` the rotated `30`-tick bits of `(WOfOrd e.1, theta)` match `bit (G⁻¹ *ᵥ r) t`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Physics.Attach.Batch27.LabelFreeInAllOrders

open Matrix E8Storeys
open Physics.Storeys.Roof (pair)
open Physics.Attach.Batch9.TickIsThreeClocks (W theta sTheta)
open Physics.Attach.Batch9.NoFamilySafeTickFrame (WOfOrd entries256)
open Physics.Attach.Batch26.CountsOfARoot (Mat8 Vec8)

/-- Reflection matrix `s_k` (`k : Fin 8` = Bourbaki `1..8`). -/
def reflE8 (k : Fin 8) : Mat8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i = k then E8 k j else 0)

/-- Generators of the `θ`-stabilizer `⟨-s_θ, s_1, ..., s_7⟩`:
    `0 ↦ -sTheta`, `k + 1 ↦ reflE8 k` (`k = 0..6`, never node `8` = `7`). -/
def sFixTheta : Fin 8 → Mat8
  | 0 => -sTheta
  | ⟨k + 1, hk⟩ => reflE8 ⟨k, by omega⟩

private lemma sFixTheta_preserves_E8 (k : Fin 8) :
    (sFixTheta k)ᵀ * E8 * sFixTheta k = E8 := by
  fin_cases k <;> decide +kernel

private lemma sFixTheta_sq (k : Fin 8) : sFixTheta k * sFixTheta k = 1 := by
  fin_cases k <;> decide +kernel

private lemma sFixTheta_fixes_theta (k : Fin 8) : sFixTheta k *ᵥ theta = theta := by
  fin_cases k <;> decide +kernel

/-- Evaluate product of generators from `sFixTheta` (first listed applied first, on the right). -/
def evalFix (w : List (Fin 8)) : Mat8 :=
  w.foldl (fun acc k => sFixTheta k * acc) 1

lemma evalFix_preserves_E8 (w : List (Fin 8)) :
    (evalFix w)ᵀ * E8 * evalFix w = E8 := by
  have hfold : ∀ (l : List (Fin 8)) (A : Mat8),
      Aᵀ * E8 * A = E8 →
      let B := l.foldl (fun acc k => sFixTheta k * acc) A
      Bᵀ * E8 * B = E8 := by
    intro l
    induction l with
    | nil => intro A hA; exact hA
    | cons k ks ih =>
      intro A hA
      apply ih
      rw [Matrix.transpose_mul]
      calc (Aᵀ * (sFixTheta k)ᵀ) * E8 * (sFixTheta k * A)
          = Aᵀ * ((sFixTheta k)ᵀ * E8 * sFixTheta k) * A := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * E8 * A := by rw [sFixTheta_preserves_E8]
        _ = E8 := hA
  exact hfold w 1 (by simp)

lemma evalFix_inv (w : List (Fin 8)) :
    evalFix w.reverse * evalFix w = 1 ∧ evalFix w * evalFix w.reverse = 1 := by
  have hmul : ∀ (l₁ l₂ : List (Fin 8)),
      evalFix (l₁ ++ l₂) = evalFix l₂ * evalFix l₁ := by
    intro l₁ l₂
    have hfold : ∀ (l : List (Fin 8)) (A : Mat8),
        l.foldl (fun acc k => sFixTheta k * acc) A = evalFix l * A := by
      intro l
      induction l with
      | nil => intro A; simp [evalFix]
      | cons k ks ih =>
        intro A
        simp only [List.foldl_cons, evalFix] at ih ⊢
        rw [ih, ih (sFixTheta k * 1), Matrix.mul_one, Matrix.mul_assoc]
    unfold evalFix
    rw [List.foldl_append]
    exact hfold l₂ (evalFix l₁)
  have hrev : ∀ (l : List (Fin 8)), evalFix l.reverse * evalFix l = 1 := by
    intro l
    induction l with
    | nil => simp [evalFix]
    | cons k ks ih =>
      have h1 : evalFix [k] = sFixTheta k := by simp [evalFix]
      have hks : evalFix (k :: ks) = evalFix ks * sFixTheta k := by
        simpa only [List.singleton_append, h1] using hmul [k] ks
      rw [List.reverse_cons, hmul, hks, h1]
      calc (sFixTheta k * evalFix ks.reverse) * (evalFix ks * sFixTheta k)
          = sFixTheta k * (evalFix ks.reverse * evalFix ks) * sFixTheta k := by
            simp only [Matrix.mul_assoc]
        _ = sFixTheta k * sFixTheta k := by rw [ih, Matrix.mul_one]
        _ = 1 := sFixTheta_sq k
  refine ⟨hrev w, ?_⟩
  simpa only [List.reverse_reverse] using hrev w.reverse

lemma evalFix_fixes_theta (w : List (Fin 8)) : evalFix w *ᵥ theta = theta := by
  have hfold : ∀ (l : List (Fin 8)) (A : Mat8),
      A *ᵥ theta = theta →
      (l.foldl (fun acc k => sFixTheta k * acc) A) *ᵥ theta = theta := by
    intro l
    induction l with
    | nil => intro A hA; exact hA
    | cons k ks ih =>
      intro A hA
      apply ih
      rw [← Matrix.mulVec_mulVec, hA, sFixTheta_fixes_theta]
  exact hfold w 1 (by simp)

/-- All `256` conjugator words matching `NoFamilySafeTickFrame.entries256` index-by-index. -/
def conjWords256 : List (List (Fin 8)) := ["""]

for i, w in enumerate(words_256):
    sep = "," if i < 255 else ""
    lines.append(f"  [{', '.join(str(x) for x in w)}]{sep}")
lines.append("]\n")

# Build 8 slices of 32 for fast decidable checks
lines.append("""private def paired256 : List ((List ℕ × (Fin 8 → ℤ)) × List (Fin 8)) :=
  entries256.zip conjWords256

private lemma paired256_len :
    entries256.length = 256 ∧ conjWords256.length = 256 ∧ paired256.length = 256 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
""")

for c in range(8):
    lo, hi = c * 32, (c + 1) * 32
    lines.append(f"""private lemma conj_slice_{c} :
    ((paired256.drop {lo}).take 32).all (fun p =>
      decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  decide +kernel
""")

lines.append("""private lemma conj_all_256 :
    paired256.all (fun p => decide (evalFix p.2.reverse * WOfOrd p.1.1 * evalFix p.2 = W)) = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [paired256_len.2.2] at hi
  have hslice : ((paired256.drop (32 * (i / 32))).take 32).all
      (fun q => decide (evalFix q.2.reverse * WOfOrd q.1.1 * evalFix q.2 = W)) = true := by
    have hk : i / 32 < 8 := by omega
    fin_cases hd : (⟨i / 32, hk⟩ : Fin 8)
    · exact conj_slice_0
    · exact conj_slice_1
    · exact conj_slice_2
    · exact conj_slice_3
    · exact conj_slice_4
    · exact conj_slice_5
    · exact conj_slice_6
    · exact conj_slice_7
  have hm : paired256[i] ∈ (paired256.drop (32 * (i / 32))).take 32 := by
    have h1 : i = 32 * (i / 32) + i % 32 := by omega
    have h2 : i % 32 < ((paired256.drop (32 * (i / 32))).take 32).length := by
      simp [List.length_take, List.length_drop, paired256_len.2.2]; omega
    refine List.mem_of_getElem (i := i % 32) h2 ?_
    simp [List.getElem_take, List.getElem_drop, ← h1]
  exact List.all_eq_true.mp hslice _ hm

private lemma bit_eq_of_conj (M G Ginv : Mat8)
    (hinv1 : G * Ginv = 1) (hconj : Ginv * M * G = W)
    (hGtheta : G *ᵥ theta = theta) (hGE : Gᵀ * E8 * G = E8)
    (r : Vec8) (t : ℕ) :
    pair ((M ^ t) *ᵥ r) theta = pair ((W ^ t) *ᵥ (Ginv *ᵥ r)) theta := by
  have hinv_r : G *ᵥ (Ginv *ᵥ r) = r := by
    rw [Matrix.mulVec_mulVec, hinv1, Matrix.one_mulVec]
  have hpow : M ^ t * G = G * W ^ t := by
    induction t with
    | zero => simp
    | succ k ih =>
      calc M ^ (k + 1) * G
          = M * (M ^ k * G) := by rw [pow_succ', Matrix.mul_assoc]
        _ = M * (G * W ^ k) := by rw [ih]
        _ = (G * Ginv) * M * G * W ^ k := by rw [hinv1, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = G * (Ginv * M * G) * W ^ k := by simp only [Matrix.mul_assoc]
        _ = G * W * W ^ k := by rw [hconj]
        _ = G * W ^ (k + 1) := by rw [Matrix.mul_assoc, ← pow_succ']
  have hvec : (M ^ t) *ᵥ r = G *ᵥ ((W ^ t) *ᵥ (Ginv *ᵥ r)) := by
    conv_lhs => rw [← hinv_r]
    rw [Matrix.mulVec_mulVec, hpow, ← Matrix.mulVec_mulVec]
  rw [hvec]
  unfold pair
  calc (G *ᵥ (W ^ t *ᵥ (Ginv *ᵥ r))) ⬝ᵥ (E8 *ᵥ theta)
      = ((W ^ t *ᵥ (Ginv *ᵥ r)) ᵥ* Gᵀ) ⬝ᵥ (E8 *ᵥ theta) := by rw [Matrix.vecMul_transpose]
    _ = (W ^ t *ᵥ (Ginv *ᵥ r)) ⬝ᵥ (Gᵀ *ᵥ (E8 *ᵥ theta)) := by rw [← Matrix.dotProduct_mulVec]
    _ = (W ^ t *ᵥ (Ginv *ᵥ r)) ⬝ᵥ (Gᵀ *ᵥ (E8 *ᵥ (G *ᵥ theta))) := by rw [hGtheta]
    _ = (W ^ t *ᵥ (Ginv *ᵥ r)) ⬝ᵥ ((Gᵀ * E8 * G) *ᵥ theta) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (W ^ t *ᵥ (Ginv *ᵥ r)) ⬝ᵥ (E8 *ᵥ theta) := by rw [hGE]

/-- **Main theorem (`Q7`, `CRY-1567`, `CRY-979`):**
    For every entry `e ∈ NoFamilySafeTickFrame.entries256` (`256` acyclic orientations):
    There exists a conjugator `G = evalFix w` in the `θ`-fixing Weyl subgroup `⟨-s_θ, s_1..s_7⟩`
    such that `Gᵀ * E8 * G = E8`, `G *ᵥ theta = theta`, `G` has inverse `Ginv = evalFix w.reverse`,
    and `Ginv * WOfOrd e.1 * G = W`. Thus all `256` tick matrices are conjugate inside `W(E8)_θ`
    preserving `θ`, `E8`, and the `30`-tick bit spectrum (`pair ((WOfOrd e.1)^t *ᵥ r) theta =
    pair ((W^t) *ᵥ (Ginv *ᵥ r)) theta`). -/
theorem label_free_in_all_orders :
    ∀ e ∈ entries256,
      ∃ (w : List (Fin 8)),
        let G := evalFix w
        let Ginv := evalFix w.reverse
        Gᵀ * E8 * G = E8 ∧
        Ginv * G = 1 ∧ G * Ginv = 1 ∧
        G *ᵥ theta = theta ∧
        Ginv * WOfOrd e.1 * G = W ∧
        ∀ (r : Vec8) (t : ℕ),
          pair ((WOfOrd e.1 ^ t) *ᵥ r) theta = pair ((W ^ t) *ᵥ (Ginv *ᵥ r)) theta := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hic : i < 256 := by rw [← paired256_len.1]; exact hi
  have hip : i < paired256.length := by rw [paired256_len.2.2]; exact hic
  have hiw : i < conjWords256.length := by rw [paired256_len.2.1]; exact hic
  have hmem_p : paired256[i] ∈ paired256 := List.getElem_mem hip
  have hconj := decide_eq_true_eq.mp (List.all_eq_true.mp conj_all_256 _ hmem_p)
  have hzip : paired256[i] = (entries256[i], conjWords256[i]'hiw) := by
    simp only [paired256, List.getElem_zip]
  rw [hzip] at hconj
  exact ⟨conjWords256[i]'hiw,
    evalFix_preserves_E8 _, (evalFix_inv _).1, (evalFix_inv _).2,
    evalFix_fixes_theta _, hconj,
    bit_eq_of_conj (WOfOrd entries256[i].1) (evalFix (conjWords256[i]'hiw))
      (evalFix (conjWords256[i]'hiw).reverse) (evalFix_inv _).2 hconj
      (evalFix_fixes_theta _) (evalFix_preserves_E8 _)⟩

end Physics.Attach.Batch27.LabelFreeInAllOrders
""")

lean_path.write_text("\n".join(lines))
print("Wrote", lean_path)
