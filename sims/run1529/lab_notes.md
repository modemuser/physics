# Lab Notes: Run 1529 (All 256 `EDGES9` Cuts' Half-Day Reflections, Spherical `t`-Design Audit, and 16D Lifts `J(o)`)

Date: 2026-11-28
Status: Completed (`26.99s`, pure Python 3.9.6 stdlib, `sims/run1529/run.py`, `sims/run1529/results.json`)

## Searched first (from coordinator)
1. `"Lyapunov spherical design 727 halfday reflection"` -> 0 records.
2. `"ergodicity BKL fourth moment singlet 148"` -> 0 records.

Prior clean crystal records used as base: `tower/` (`e8.py`, `stack.py`, `charges.py`, `standard_model.py`, `wires.py`), `sims/run1516/run.py` (all `256` day vectors of `EDGES9`), `sims/run1519/run.py` (`CRY-301`: all `256` `EDGES9` cuts in `SO(16)` and `(|+> (+) |->) tensor C^4_{D_5} tensor C^2_{A_3}` tensor basis), `sims/run1526/run.py` (`W_9(bip)^{15} = s_{r_bip}`, `W_9(hub)^{15} = s_{r_hub}`, and `J` controlled-Hadamard), and `sims/run1527/run.py` (`P_F = -1` and `P_F = +1` as exact spherical 2-designs).

## What is put in
- Clean crystal only: `tower/` (`e8.py`, `stack.py`, `charges.py`, `standard_model.py`, `wires.py`) plus exact builders and helpers from `sims/run1512/run.py`, `sims/run1519/run.py`, `sims/run1523/run.py`, and `sims/run1526/run.py`.
- Pure Python 3.9 stdlib only (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`). No `numpy`, no `sympy`, no `.venv`, no old-map files, no comparison with experimental measurements.
- Orientation convention: `EDGES9_1BASED = e8.EDGES + [(8, 9)]` (`CRY-301` / `run1519` / `run1526` convention, where node `9` is the closing node on node `8`, `o_k = 1` means `a -> b` and `o_k = 0` means `b -> a` in evaluation order; note `o_7` is `1 - o_7^{1516}` relative to `run1516`'s `(0, 8)`).
- Physics labels ("matter", "mirror", "quarks", "leptons", "weakpair", "entanglement", "controlled-Hadamard", "Pauli", "qubit") are marked **shape, not a result**.

## Predictions (stated before running)

### P1: All `256` `EDGES9` cuts' half-day involutions `W_9(o)^{15}` on `E8` and affine `T_{half}(o)`
1. **Every cut's half-day linear map is a single E8 root reflection:** Because all `256` acyclic orientations `o` of the tree `EDGES9` are conjugate in `W(E9)` via source-to-sink flips, and conjugation in `W(E9)` projects to conjugation in `W(E8)`, we predict that **all `256/256` half-day linear maps `W_9(o)^{15}` are single E8 root reflections `s_{r(o)}`** (`Tr = 6`, eigenvalues `(+1)^7, (-1)^1`, `det = -1`).
2. **Distinct roots `+-r(o)` and bit dependence:** We will determine how many distinct positive roots (out of `120`) appear across the `256` cuts, their multiplicities, heights, `P_F` parities, SM groups, `q_e8` / wire signatures, and whether `r(o)` depends on only a proper subset of the `8` orientation bits `o_0..o_7`.
3. **Affine half-day translation `T_{half}(o) = (stepOrd o)^{15}(0)`:** Since `(stepOrd o)^{30}(0) = dayVec(o) = s_{r(o)}(T_{half}(o)) + T_{half}(o)` and `s_{r(o)}^2 = I`, we predict **`s_{r(o)}(dayVec(o)) = +dayVec(o)`** and **`pair_8(dayVec(o), r(o)) = 0`** for **all `256/256` cuts**. We will also record `pair_8(T_{half}(o), T_{half}(o))` and `pair_8(T_{half}(o), r(o))`.

### P2: Spherical `t`-design audit (`2k = 2, 4, 6`) on E8 root subsets
1. **All `240` E8 roots (and `120` positive roots):** We predict `mean_{r in 240} <v, r>^{2k} / ||v||^{2k}` (using E8 inner product `pair_8`, where `||r||^2 = 2`) is exact and isotropic for `k = 1, 2, 3` (`2k = 2, 4, 6`) with exact constants **`c_2 = 1/4`**, **`c_4 = 3/20`** (noting `||r||^4 / 20 = 4 * 3/80 = 3/20`, testing against the tentative `3/40` in the prompt), and **`c_6 = 1/8`** (`8 * 1/64 = 1/8`), and fails isotropy at `2k = 8`. The `120` positive roots have identical even moments `k = 1, 2, 3`.
2. **`P_F = -1` (`128`) vs `P_F = +1` (`112`) at `2k = 4`:** While both are exact spherical `2`-designs (`k = 1`, `c_2 = 1/4`, `run 1527`), we predict **both BREAK spherical design at `2k = 4` (degree 4)**, with:
   - `mean_{PF=+1} <v, r>^4 = (3/28) ||v||^4 + (1/7) sum_i v_i^4` (in wire coordinates `v_i`),
   - `mean_{PF=-1} <v, r>^4 = (3/16) ||v||^4 - (1/8) sum_i v_i^4`,
   - exact anisotropy `Delta_4(v) = mean_{PF=-1} <v, r>^4 - mean_{PF=+1} <v, r>^4 = (9/112) ||v||^4 - (15/56) sum_i v_i^4`.
   Consequently, we predict **`|Delta_4(v)| / ||v||^4` is NOT maximized by `kMatter = alpha_2 + alpha_5`** (which has `4` nonzero wire coordinates `+-1`, giving `Delta_4 / ||v||^4 = 3/224`), and instead achieves its global maximum **`3/16`** along the **`8` wire axes `+-e_i`** (`sum v_i^4 / ||v||^4 = 1`, `Delta_4 / ||v||^4 = -3/16`), while its positive maximum **`+3/64`** occurs where `|v_i|` are all equal (including all `128` `P_F = -1` roots, `sum v_i^4 / ||v||^4 = 1/8`).
3. **`64` matter, `4` copies (`16` each), `quarks (48)` vs `leptons (16)`:** Because none of these subsets is antipodal or `W(E8)`-symmetric, we predict **all of them already break isotropy at `k = 1` (`2k = 2`)** as well as `k = 2` (`2k = 4`).

### P3: 16D lift `J(o) = U_W9(o)^{15}` across ALL `256` cuts
1. **Conjugacy and distinct matrices:** Using `SO(16)` source-flip conjugation (`CRY-301`), all `256` `J(o)` are symmetric involutions in `N_{SO(16)}(2^{1+8}_+) \ 2^{1+8}_+` inducing `s_{r(o)} mod 2` on `F_2^8`. We will count the exact number of distinct `16 x 16` matrices `J(o)` among the `256` cuts.
2. **Tensor-Basis disentanglement across all `256` cuts (`shape, not a result`):** Because `U_6` entangles `P_F` with `A_3` (`op_rank = 2` across `(P_F, D_5) | A_3`, `CRY-301`) while `U_1..U_5` act on `D_5` and `U_7..U_9` act on `A_3`, conjugating `J_bip` across the `256` cuts will mix Tensor-Basis factors for many cuts. Therefore we predict **NOT all `256` cuts map all `16` computational Tensor-Basis states `|pf>|a>|b>` to `S = 0` product states**, and only a proper subset of the `256` cuts share `op_rank = 2` controlled-Hadamard structure with all `16` computational states at `S = 0`.

---

## Results (computed in `sims/run1529/run.py`, `26.99s`)

### P1 Results (P1.1 and P1.3 HELD; P1.2 revealed an 8-root weakpair cube)
- **All `256/256` half-day linear maps are single E8 root reflections:** `all_256_are_single_E8_reflections = True` (`Tr = 6`, eigenvalues `(+1)^7, (-1)^1`, `det = -1`).
- **Only `8` distinct positive roots appear across all `256` cuts (each with exact multiplicity `32`):**
  Every `r(o)` has the exact form `r(a, b, c) = (1, 1 + a, 2, 3, 2 + b, 2, 1 + c, 1)` for `(a, b, c) in {0, 1}^3` (`= (1,1,2,3,2,2,1,1) + a*alpha_2 + b*alpha_5 + c*alpha_7`), forming an exact `Z_2^3` orbit under the three pairwise orthogonal simple mirrors `<s_2, s_5, s_7>`:
  - Heights: `13` (`1` root), `14` (`3` roots), `15` (`3` roots), `16` (`1` root). All lie in `storey 8`.
  - **`100%` `P_F = +1` (non-matter)**, **`100%` `sm_group = weakpair`** (`(1, 2)_{+-1/2}`, `colour = (0, 0)`, `T3 = -1/2 + a`, `Y = -1/2 + b`, `Q = -1 + a + b`), **`100%` `q_e8 = 1`**, and **`100%` `half_8` wire shape** (all `8` wire coordinates `+-1/2`).
  - **Exact orientation-bit rules:** Bits `o_0` (`[1, 3]`) and `o_1` (`[3, 4]`) never change `r(o)` (`diff_count = 0`), while toggling any of bits `o_2..o_7` always changes `r(o)` (`diff_count = 256`). Minimal determining subset is `[2, 3, 4, 5, 6, 7]` (`6` bits), via exact `F_2` XOR rules:
    - `c` (`node 7`, `alpha_7`) = `o_6 ^ o_7`,
    - `b` (`node 5`, `alpha_5`) = `o_4 ^ o_5 ^ o_6 ^ o_7`,
    - `a` (`node 2`, `alpha_2`) = `1 ^ o_2 ^ o_3 ^ o_4 ^ o_5 ^ o_6 ^ o_7`.
- **Affine `T_{half}(o) = (stepOrd o)^{15}(0)`:**
  - `pair_8(dayVec(o), r(o)) = 0` (`s_{r(o)}(dayVec(o)) = +dayVec(o)`) for **`256/256`** cuts (HELD).
  - Across all `256/256` cuts: `pair_8(T_{half}(o), T_{half}(o)) = 8` and `pair_8(T_{half}(o), r(o)) = 1` (yielding `pair_8(dayVec, dayVec) = 4*8 - 2*1 = 30`).
  - Under `(colour, T3/Y, A3, v_1D)`, `T_{half}(o)` has squared-norm split `(2, 16/5, 1, 9/5)` for `128` cuts and `(2, 16/5, 2, 4/5)` for `128` cuts.

### P2 Results (P2.1 HELD; P2.2 FAILED on `kMatter` / `r[5]` vs `r[0]`; P2.3 PARTIALLY FAILED on `matter_64`)
- **All `240` E8 roots and `120` positive roots (P2.1 HELD):**
  - Exact polynomial identities verified across all monomials in `R^8`: isotropic `2`-design (`c_2 = 1/4`), `4`-design (`c_4 = 3/20`, NOT `3/40`), and `6`-design (`c_6 = 1/8`).
  - Fails isotropy at `2k = 8` (`15` distinct ratios across test vectors, from `19/160` at `kMatter` to `13/80` at `alpha_1`).
- **`P_F = -1` (`128`) and `P_F = +1` (`112`) at `2k = 4` (P2.2 PARTIALLY FAILED: breaks at `2k = 4`, formula differs and `kMatter` IS the global maximizer!):**
  - Both are exact `2`-designs (`M^{(2)} = (1/4) I_8`) and both break at `2k = 4`.
  - However, `P_F = -1` (`r[5]` odd) is NOT the `D_8` spinor set (`r[0]` odd). Its exact 4th-moment anisotropy `Delta_4(v) = mean_{PF=-1} <v, r>^4 - mean_{PF=+1} <v, r>^4` has `38` nonzero monomials in the `4 + 4` wire split `x = (v_0..v_3)` (forces' wires), `y = (v_4..v_7)` (room wires), obeying the exact SOS identity verified across all `330` degree-4 monomials:
    `Delta_4(x, y) = (3/224) ||v||^4 + (15/112) ||x||^2 ||y||^2 - (15/56) * [ (x_0 x_1 - x_2 x_3)^2 + (x_0 x_2 - x_1 x_3)^2 + (x_0 x_3 - x_1 x_2)^2 + (y_4 y_5 - y_6 y_7)^2 + (y_4 y_6 - y_5 y_7)^2 + (y_4 y_7 - y_5 y_6)^2 ]`.
  - This proves exact global bounds `-3/16 <= Delta_4(v) / ||v||^4 <= +3/64` for all `v in R^8 \ {0}`:
    - **`kMatter = alpha_2 + alpha_5` (`(1, 1, -1, 1, 0, 0, 0, 0)` in wire coordinates) achieves the exact global minimum `-3/16` (`|Delta_4| / ||v||^4 = 3/16`)**, where `<kMatter, r>^2 / 4 = 1/4` on `PF=-1` (`pair = +-1` for all `128`) vs `{0, 1}` (`mean = 1/4` for all `2k`) on `PF=+1`, giving `1/16 - 1/4 = -3/16`!
    - All `128` `P_F = -1` roots (and `RHO`, `alpha_6`) achieve the global maximum `+3/64`; all `112` `P_F = +1` roots (and `w_T3`) give `-3/56`; each single wire axis `e_k` gives `+3/224`.
- **`matter_64`, `mirror_64`, `C1..C4`, `quarks_48`, `leptons_16` (P2.3 PARTIALLY FAILED):**
  - **`matter_64` (`64`) and `mirror_64` (`64`) ARE exact spherical `2`-designs** (`M^{(2)} = (1/4) I_8`, `2des = True`) and share the exact same even moments (`2k = 2, 4, 6`) as `PF_minus_128` (because `mirror_64 = -matter_64` and `(-r)_i (-r)_j = r_i r_j`), breaking isotropy at `2k = 4`.
  - `C1_16..C4_16` (`diag_wire = [1/4,1/4,1/4,1/4, ...]`, with `5/8` on one room wire and `1/8` on the other three), `quarks_48` (`diag_wire = [7/24, 7/24, 5/24, 5/24, 1/4, 1/4, 1/4, 1/4]`), and `leptons_16` (`diag_wire = [1/8, 1/8, 3/8, 3/8, 1/4, 1/4, 1/4, 1/4]`) all break isotropy at `k = 1` (`2k = 2`) as predicted.

### P3 Results (P3.1 HELD; P3.2 HELD WITH CLEANER `128 / 128` AND `op_rank = 2` STRUCTURE)
- **Distinct `J(o)` matrices across `256` cuts (`computed`):**
  - **`111` distinct `16 x 16` matrices `J(o)`** (`72` `{+J, -J}` classes: `39` antipodal pairs and `33` singletons).
  - Multiplicity of `J(o)` per root `r(o)` distributes as `{6: 1, 7: 1, 12: 3, 14: 1, 24: 2}` (`= 111`); cut counts per `J(o)` distribute as `{1: 32, 2: 52, 4: 24, 8: 3}` (`= 256`).
- **Tensor-Basis ranks and disentanglement (`shape, not a result`):**
  - **`256/256` cuts preserve `P_F`** (`Vpm = Vmp = 0`, because every `r(o)` has `P_F = +1`).
  - **`256/256` cuts have `op_rank((P_F, D_5) | A_3) = 2` AND `op_rank(D_5 | (P_F, A_3)) = 2`** (zero cuts have `op_rank = 4`).
  - The `256` cuts split into four exact **`64`-cut** quadrants (`30, 24, 31, 26` distinct `J`):
    1. **Disentangling ALL `16/16` computational TB states to `S = 0` (`128/256` cuts, `54` distinct `J`) vs entangling ALL `16/16` (`0/16` at `S = 0`, `128/256` cuts, `57` distinct `J`):** Exact XOR rule is **`o_2 == o_3`** (`1 ^ o_2 ^ o_3 = 1`, edges `(4,2)` and `(4,5)` oriented consistently at node `4`), which is equivalent to `a != b`, i.e., **`Q(r(o)) = 0` (electrically neutral `weakpair` root)**! Holds identically for both 3-factor `(P_F, D_5, A_3)` and 4-qubit `(P_F, D_{5,0}, D_{5,1}, A_3)` product states.
    2. **`op_rank(P_F | (D_5, A_3)) = 1` (`128` cuts, `55` distinct `J`) vs `2` (`128` cuts, `56` distinct `J`):** Exact XOR rule is **`o_4 ^ o_5 ^ o_6 ^ o_7 = 0`** (rank `1`, `b = 0`, `Y(r(o)) = -1/2`) vs **`1`** (rank `2`, `b = 1`, `Y(r(o)) = +1/2`).
  - Representative `4`-qubit Pauli formulas all have `2` terms (`-(1/sqrt(2)) (...)`), e.g. `ZIXX - ZZXZ` (`bip`: `(2,2,1), S=0`), `IIYZ - ZZYX` (`(2,2,2), S=0` via `{I, Z}` on both `P_F` and `D_{5,0}`), `IIYY + IYIZ` (`(2,2,1), 0/16 S=0` via off-diagonal `Y_{D0}`), and `IYIZ - ZIYX` (`(2,2,2), 0/16 S=0`).

## Failed predictions (reported plainly)
1. **P2.2 (`Delta_4` formula and `kMatter` maximizer):** Failed. Pre-run algebra mistakenly used the `128` `D_8` spinor roots (`r[0]` odd) instead of `P_F = -1` (`r[5]` odd), predicting `A||v||^4 + B sum v_i^4` and that `kMatter` would not maximize `|Delta_4|/||v||^4`. In fact, `Delta_4` splits `4 + 4` in wire space with `38` monomials and exact SOS bounds `[-3/16, +3/64]`, and **`kMatter` DOES achieve the global maximum magnitude `|-3/16| = 3/16`**.
2. **P2.3 (`matter_64` and `mirror_64` at `k = 1`):** Partially failed. Predicted all non-antipodal SM subsets would break `2`-design isotropy; in fact **`matter_64` and `mirror_64` ARE exact spherical `2`-designs** (`M^{(2)} = (1/4) I_8`) because `mirror_64 = -matter_64` preserves all even moments of `PF_minus_128`.
3. **P1.2 and P3.2 surprises (not strict failures, sharper than predicted):** Only `8` distinct positive roots (all `weakpair`, `P_F = +1`, `q_e8 = 1`) appear across all `256` cuts (`32` each), and NO cut has `op_rank = 4`; instead, `256` cuts split `128/128` (`16/16` `S=0` vs `0/16` `S=0`) by `o_2 == o_3` (`Q(r(o)) = 0`).

## Slips fixed before final run
1. Removed bad `assert is_exact_d4_formula` (stemming from the `r[5]` vs `r[0]` slip above); replaced with exact monomial export, float search, and exact SOS identity check.
2. First optimization pass cut runtime from `>45s` to `24.16s` (and `26.99s` with final checks) by using pure `int` arithmetic on `W2_ALL = 2 * W_ALL` in Part 2 and sparse coset conjugation, `op_rank_only`, and profile-representative Pauli expansion in Part 3.
3. Fixed a `16` vs `256` (`2^4` vs `4^4`) denominator slip in `d4_roots_pfm` / `d4_roots_pfp` caught by cross-checking `electron_C1 = 3/64` against `PF_minus_128 = 3/4` -> corrected to `3/64` and `-3/56`.

## Limits
- Pure Python 3.9.6 exact arithmetic (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`).
- One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
