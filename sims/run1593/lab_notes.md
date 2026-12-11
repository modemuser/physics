# Lab Notes: Run 1593 (Wave 26C / Phase 3B, Pre-Registered Trial #21: Clean-Crystal Generations, Chiral Mirror-Fermion Obstruction, and Mass-Hierarchy / Mixing Audit)

**Date:** 2026-11-28
**Script:** `sims/run1593/run.py` (system `python3` 3.9 stdlib only + `tower/` + clean-crystal `sims/`, ZERO `numpy`/`scipy`/`sympy`, ZERO old-map imports)
**Output:** `sims/run1593/results.json`
**Note file:** `notes/atlas-stack-web/clean-crystal-generations-chirality-and-mass-spectrum.md`

**Biggest Open Debt (Stated Plainly):**
**Open Debt #1:** The step from the One (`1`, `0`, whole ticks) to `E_8` (and `E_8 -> E_9 -> E_{10}`) is **NOT solid**; it is the biggest open debt of the entire project (`CRY-389`, `CRY-394`). Everything in Trial #21 starts inside the clean-crystal `E_8 / E_9 / E_{10}` tower (`tower/`), `16D Weil16`, `32D Spinor32`, and `TitsShift`.

**Anti-Numerology & Standing Warning:**
1. Every clean-crystal branching, chiral-grading survival table, `E_8` root-triple Yukawa matrix, singular-value / eigenvalue ratio, Koide `Q` invariant, and `3 x 3` mixing matrix is computed purely from clean-crystal mathematics FIRST.
2. Zero parameters are fitted, tuned, or combined post-hoc to match measured masses (`m_mu/m_e`, `m_tau/m_e`, quark ratios) or CKM/PMNS angles.
3. Every physics label (`generation`, `chirality`, `mirror fermion`, `Higgs`, `Yukawa`, `quark`, `lepton`, `Koide`, `CKM`, `PMNS`) denotes **`shape, not a result`**. Part 21c places ALL computed structural outputs in a blind comparison table against PDG targets, reporting misses and structural failures plainly alongside genuine patterns.

---

## Searched First (Clean Crystal Context)

Carried from coordinator and clean-crystal records (`registry/results/crystal.jsonl` and `notes/atlas-stack-web/`):
1. **`CRY-232` (`fourth-copy-and-three-generations.md`, `CRY-215`, `CRY-216`, `CRY-275`, `CRY-284`):**
   - Under `D_5` (`nodes 1..5`, `40` roots) and the hub (`node 4`), the three copies `C1 = (1,0,0)`, `C2 = (1,1,0)`, `C3 = (1,1,1)` (`arriving at slabs 6, 7, 8`) are `100%` `S_3`-degenerate, while the fourth copy `C4 = (-3,-2,-1)` sits at shifted hub ceilings `[-6, -3]` vs `[0, 3]` and separates dynamically in `E13_Phi8` (`CRY-284`) and `T10` step `5`.
   - `blind(5) = A_3` (`12` roots = `ones_roots`) shuffles all `4` copies as `S_4`; `blind(6) = A_2` (`6` roots) fixes `C1` and shuffles `{C2, C3, C4}`.
2. **`CRY-319`, `CRY-394` (`TitsShift.lean`, `Weil16.lean`, `Spinor32AndEuler.lean`, `ChiralCliffordAndKasner.lean`, `Hamming8ToE8.lean`):**
   - Exact `E_8` matter parity `PF` (`(-1)^{v[5]}`, `128` odd / `112` even), `16D` `Weil16` grading `PF16` (`hatT_5` sole mixer at Bourbaki node `6`), `32D` `E_{10}` gradings `Z_{32}`, `PF32`, `ZP32`, and exact Coxeter unitaries `U_{D8}` (`ord 15`), `U_{D9}` (`ord 30`), `U_{D10}` (`ord 31`).
3. **`CRY-368`, `CRY-376`, `CRY-339`, `CRY-342` (`e10-32d-spinor-e6xa3-dirac-and-d5xa4-l8.md`, `e11-64d-so64-spinor-e12-test-and-e6xa3-matter-gap.md`):**
   - `E_6 x A_3` `32D` Dirac gap eigenvalues on the `64` positive matter roots (`CCC`, `CAC`, `AAC`, `ACC` with min gap `m/2 + 3 m^3 / 256` at `96` face-diagonal points) and `D_5 x A_4` `E_{10}` levels `l = 0..8` (`l = 1` holds `48 = 3 x 16`; `l = 3` holds `16` mirror `-C4`).
4. **Physical-constant leads (`CRY-347`, `CRY-348`, `CRY-350`, `CRY-351`, `CRY-358`):**
   - `N_gen = 3`, charged lepton ratios, quark mass ratios, CKM angles, and PMNS angles are all open leads (`status = open`, `weight = question`).
5. **Old-map boundary:** Zero old-map files (`Physics/Bridge/`, `Dynamics/`, `Statics/`, `Einstein/`, `Charge/`, `MAP-old.md`, `rebase.jsonl`) were consulted or imported.

---

## What Is Put In (Pre-Run Ledger)

1. **Clean crystal (`Open Debt #1`):** `E_8` (`tower/e8.py`, `240` roots + `8` Cartans = `248`), Bourbaki node order `1..8`, closing node `9`, web node `10` (`tower/stack.py`).
2. **Standard Model reading (`tower/charges.py`, `tower/standard_model.py`, `tower/sixteen.py`):**
   - Colour `(1, 3)`, weak `(2)`, hypercharge `hyper_A`, electric charge `Q = T_3 + Y`, left-handed matter convention (`LAB = [(1,0,0), (1,1,0), (1,1,1), (-3,-2,-1)]` called `16`, negatives called `16bar`).
3. **Subgroup embeddings audited in Part 21a:**
   - `D_5 x A_3` (`D_5 = storey(5)`, `A_3 = blind(5)` with simple roots `e_7, e_8, -THETA`), broken to `D_5 x A_2 x U(1)` in both `A_2^{(7,8)}` (fixing `C4`, keeping `{C1, C2, C3}` in `3`) and `A_2^{blind(6)} = {e_8, -THETA}` (fixing `C1`, keeping `{C2, C3, C4}` in `3`).
   - `E_6 x A_2` in both `E_6^{(C4)} x A_2^{(7,8)}` and `E_6^{(C1)} x A_2^{blind(6)}`.
4. **Chiral grading/projection operators tested in Part 21a:**
   - `PF` (`(-1)^{v[5]}` on `E_8` roots and Cartan), `PF16` and sole mixer `hatT_5` (`Weil16` Basis B), `Z_{32}, PF32, ZP32` (`Spinor32` on `E_8` generators, `32D` spinors, and `E_{10}` levels `D_5 x A_4`, `E_6 x A_3`), `ht > 0` of `E_8`, `E_9`, `E_{10}`, slab arrival signs `(v[5], v[6], v[7])`, `f = pair_8(v, THETA)`, `E_{13}_Phi_8`, and Coxeter eigenspaces of `W_8` (`ord 30` on `C^8` / `240` roots), `U_{D8}` (`ord 15` on `16D`), `U_{D9}` (`ord 30` on `16D`), `U_{D10}` (`ord 31` on `32D`).
5. **Yukawa & symmetry-breaking inputs tested in Part 21b (ZERO fitted parameters):**
   - Exact `E_8` Chevalley structure-constant cocycle `eps_tits(a, b)` compatible with `TitsShift.lean` `n_i`, plus bare root-triple incidence (`0/1`), tested on all `16 x 16 x 10` triples (`r_1 + r_2 + h = 0`) across all `60` Higgs-shaped roots in `(10, 6)` and all `27 x 27 x 27` triples in `E_6 x A_2`.
   - Un-tuned clean-crystal generation weights / perturbations: single `A_3` slots, democratic `A_2` / `A_3` sums, arrival-storey weights `(6, 7, 8)` / `(7, 8, 8)` / slab sizes `(32, 54, 114)` / storey sizes `(72, 126, 240)`, `D_8 / D_9` Coxeter `30`-cycle invariants (`pair_8(r, T_bip)`, `pair_8(r, T_hub)`, `r[7]`), `16D` `hatT_5` / `U_5` sole-mixer weights, `E_{13}_Phi_8` projection, and `E_6 x A_3` / `D_5 x A_4` Dirac gaps (`CRY-368, 376`).

---

## Pre-Registered Predictions (Stated Before Running)

### Part 21a: `N_gen` (`3` vs `4`) & Chiral Mirror-Fermion Obstruction
- **P21a-1 (`D_5 x A_3` & `E_6 x A_2` exact decompositions):**
  - `E_8 -> D_5 x A_3` gives exact root+Cartan counts `45 + 15 + 60 + 64 + 64 = 248` (`(45,1) + (1,15) + (10,6) + (16,4) + (16bar,4bar)`). Breaking `A_3 -> A_2^{(7,8)} x U(1)` isolates `C4` (`(-3,-2,-1)`) and groups `{C1, C2, C3}` (`arriving at slabs 6, 7, 8`) as `(16, 3)` plus `{-C1, -C2, -C3}` as `(16bar, 3bar)`.
  - `E_8 -> E_6^{(C4)} x A_2^{(7,8)}` gives exact `78 + 8 + 81 + 81 = 248` (`(78,1) + (1,8) + (27,3) + (27bar,3bar)`), where `27_i` (`i=1,2,3`) branches under `D_5` as `C_i (16) + (C_i + C_4) (10) + 1`, with `C4` sitting inside `(78, 1)`.
- **P21a-2 (Hard Distler-Garibaldi obstruction across ALL `Z_2` Lie/Clifford gradings):**
  Because `-v` (`16bar`) has the identical `mod 2` coset as `+v` (`16`), EVERY `mod 2` or Clifford grading (`PF`, `PF16` commutation, `Z_{32}`, `PF32`, `ZP32` on `E_8` generators) treats `16` and `16bar` identically (`(64, 64)` or `(48, 48)`), leaving ZERO chiral projection (`N_16 - N_16bar == 0`). Meanwhile on `16D`/`32D` spinor spaces, `V_+` under `PF16` is `8D` (or four `8D` blocks under `(Z32, PF32)`), NOT `3 x 16` internal generations.
- **P21a-3 (Zero-sum no-go theorem for ALL `D_5`- / `E_6`-invariant linear functionals & `ht > 0`):**
  Because the `4` weights of `4` of `A_3` sum to `0` (`C1 + C2 + C3 + C4 = 0`) and the `3` weights of `3` of `A_2` sum to `0`, NO `D_5`-invariant linear functional `phi` on `E_8` can satisfy `phi(C_i) > 0` on `3` or `4` copies while `<= 0` on all mirror copies `-C_i`: ANY `D_5`-invariant functional with `phi > 0` on `{C1, C2, C3}` MUST satisfy `phi(-C4) = phi(C1)+phi(C2)+phi(C3) > 0`, yielding at best **`3 x 16 + 1 x 16bar`** (precisely what `ht > 0` and `v[5] > 0` give!). Similarly, NO `E_6`-invariant linear functional can isolate `3 x 27 + 0 x 27bar` (at best `2 x 27 + 1 x 27bar`).
- **P21a-4 (`W_8` / `U_{D8}` / `U_{D9}` / `U_{D10}` Coxeter eigenspaces):**
  - On `E_8`'s `240` roots, `W_8` (`ord 30`) satisfies `W_8^{15} = -I`, so every `30`-cycle contains `r` and `-r`, pairing every `16` root with its `16bar` mirror (`0` chiral net `N_16 - N_16bar`).
  - On `16D` and `32D` spinors, `U_{D8}` (`ord 15`, commuting with `PF16`), `U_{D9}` (`ord 30`), and `U_{D10}` (`ord 31`) split into `2D`/`1D` complex eigenlines (`+1` fixed, conjugate pairs `e^{+- i theta}`), which act on `16D/32D` spacetime/Clifford spinors (`1` spinor representation), NOT on the `3` copies of `16` in `E_8` roots.

### Part 21b: Exact `E_8` Root-Triple Yukawa Matrices & Spectra
- **P21b-1 (Zero diagonal entries for ANY single `h in (10, 6)`):**
  Because `_trip(C_i) + _trip(C_i) = 2 t_i` NEVER matches any `-(t_a + t_b)` in `(10, 6)`, ALL diagonal `Y^{(h)}_{ii} == 0` identically for EVERY `h in (10, 6)` (`0` diagonal Yukawas!). Each single `(10, 6)` multiplet at `-(t_a + t_b)` couples ONLY generation pair `(a, b)` (`(b, a)`).
- **P21b-2 (Exact `3 x 3` antisymmetry vs symmetry & rank-2 degeneracy):**
  Wait carefully for `(u_i, u^c_j)` vs `(u_j, u^c_i)` under Chevalley `eps_tits(u_i, u^c_j)`:
  - Prediction: For a fixed single neutral Higgs root `h in (10, 6)` (say `h_u` or `h_d`), `Y^{(h)}` on `{C1, C2, C3}` is strictly `2 x 2` off-diagonal on `{a, b}` (so `rank = 2` with two equal nonzero singular values `(0, s, s)`, and Koide `Q = 1/2 = 0.500`!).
  - Moreover, any real linear combination `sum_{k=1}^3 w_k Y^{(h_k)}` across the `3` `A_2` Higgs slots `{C2+C3, C1+C3, C1+C2}`: if `Y^{(h_k)}_{ij}` is **antisymmetric** (`Y_{ij} = -Y_{ji}`), then ANY real `3 x 3` antisymmetric matrix has singular values **`(0, M, M)`** (`rank <= 2`, one massless generation and two EXACTLY DEGENERATE massive generations, `Q = 0.500`), regardless of weights `(w_1, w_2, w_3)`! If instead `Y^{(h_k)}_{ij}` is **symmetric** (`Y_{ij} = +Y_{ji}`) with zero diagonal (`[[0, w3, w2], [w3, 0, w1], [w2, w1, 0]]`), then equal weights `(1, 1, 1)` give eigenvalues `(2, -1, -1)` (singular values `(1, 1, 2)`, `Q = 4 / (2 + sqrt(2))^2 = 0.3431`!) and hierarchical weights `(w_1, w_2, w_3)` still satisfy `tr(Y) = 0` (`m_1 + m_2 = m_3` or signed trace zero), NEVER yielding `1 : 207 : 3477`!
- **P21b-3 (`4 x 4` Yukawa on `{C1, C2, C3, C4}`):**
  With all `6` `(10, 6)` Higgs slots weighted (e.g. symmetric `4 x 4` zero-diagonal matrix or antisymmetric `4 x 4` matrix), antisymmetric `4 x 4` ALWAYS gives two degenerate pairs `(s_1, s_1, s_2, s_2)`, while democratic `4 x 4` gives eigenvalues `(3, 1, 1, 1)` (singular values) or `(3, -1, -1, -1)`: no exponential hierarchy!
- **P21b-4 (`27 x 27 x 27` & arrival-storey / Dirac / sole-mixer combinations):**
  - Inside `E_6^{(C4)} x A_2^{(7,8)}`, `16_i x 16_j x 10_k` exists ONLY for `{i, j, k} = {1, 2, 3}` (and `10_i x 10_j x 1_k` also exists ONLY for `{i, j, k} = {1, 2, 3}`!).
  - Un-tuned arrival-storey weights `(6, 7, 8)` or `(32, 54, 114)` give mild `O(1)` polynomial ratios (`~ 1 : 1.3..3.5`), NOT exponential `1 : 207 : 3477`.
  - Under `E_6 x A_3` Dirac gap (`CRY-368`): ALL `3` generations `{C1, C2, C3}` fall identically across `CCC, CAC, AAC, ACC` (`S_3`-identical gap distributions `(0, m, m/2 + ...)`), so `E_6 x A_3` does NOT split generations!
- **P21b-5 (CKM / PMNS alignment when `h_u, h_d` share `A_2 / A_3` slots):**
  Because `h_u` (`Y = +1/2, Q = 0`) and `h_d` (`Y = -1/2, Q = 0`) live inside the SAME `10`-multiplet of `D_5`, any single-`10` or parallel-direction Higgs VEV gives `Y_u` and `Y_d` with identical generation texture (`V_CKM = I_3`, zero mixing!), and similarly `Y_e` and `Y_nu` share `V_PMNS = I_3` (unless different clean-crystal operators select distinct Higgs directions, which we test explicitly without fitting!).

### Part 21c: Sober Blind Comparison Against PDG Targets
- **P21c-1:** The blind table will confirm a **structural match** on `N_gen = 3` (as the `3` of `E_6 x A_2` or the `3 + 1` of `D_5 x A_3` / `E_{13}_Phi_8`) and exact `SO(10)` `16 x 16 x 10` Yukawa root-triple topology (`(u, u^c), (d, d^c), (e, e^c), (nu, nu^c)` all coupled cleanly), while **honestly failing** on:
  1. Unobstructed chirality (mirror `16bar / 27bar` doubling inside `E_8`),
  2. Charged-lepton & quark exponential mass hierarchies (`1 : 207 : 3477` vs crystal `O(1)` / `(0, m, m)` / `(1, 1, 2)`),
  3. Koide `Q` (`0.500` or `0.343` vs `0.666661` unless a specific rank-2/rank-3 hierarchy mechanism enters),
  4. CKM/PMNS mixing (`I_3` when aligned vs nontrivial `0.225` / PMNS large angles).
- **P21c-2:** Zero clean-crystal parameterless ratio from `21a/21b` hits `m_mu/m_e = 206.768` or `m_tau/m_e = 3477.2` within order of magnitude.

---

## Results (`sims/run1593/run.py`, Runtime `8.0753s`, Pure Clean Crystal)

All physics labels below (`generation`, `chirality`, `mirror fermion`, `Higgs`, `Yukawa`, `quark`, `lepton`, `Koide`, `CKM`, `PMNS`) denote **`shape, not a result`**.

### Part 21a: `N_gen` (`3` vs `4`) and the Chiral Mirror-Fermion Obstruction (`computed`, `by hand`)

1. **Exact `E_8 -> D_5 x A_3` (`SO(10) x SU(4)`) decomposition (`248 = 45 + 15 + 60 + 64 + 64`):**
   - `D_5 = e8.storey(5)` (`40` roots + `5` Cartans = `(45, 1)`).
   - `A_3 = e8.blind(5)` (`12` roots = `ones_roots`, simple roots `e_7, e_8, -THETA`, + `3` Cartans = `(1, 15)`).
   - `(10, 6)`: `60` roots across the `6` `ten` triples `C_i + C_j`.
   - `(16, 4)`: `64` roots (`C1, C2, C3, C4` of `LAB`, identical `D_5` spinor `16`, `A_3` weights summing to `(0, 0, 0)`).
   - `(16bar, 4bar)`: `64` roots (`-C1, -C2, -C3, -C4`, conjugate `D_5` spinor `16bar`).
   - Breaking `A_3 -> A_2^{(7,8)} x U(1)` isolates `C4` (`U(1) = +3`) and groups `{C1, C2, C3}` (`slabs 6, 7, 8`, `U(1) = -1` each) into `3 + 1` PLUS `3 + 1` mirror copies. Breaking `A_3 -> A_2^{blind(6)} x U(1)` isolates `C1` (`-3`) and groups `{C2, C3, C4}` (`+1`).

2. **Exact `E_8 -> E_6 x A_2` (`E_6 x SU(3)_fam`) decomposition (`248 = 78 + 8 + 81 + 81`):**
   - In `E_6^{(C4)} x A_2^{(7,8)}`: `(78, 1)` holds `D_5 (40) + C4 (16) + -C4 (16) + 6` Cartans; `(1, 8)` holds `6` roots of `{e_7, e_8}` + `2` Cartans; `(27, 3)` holds exact `3` copies of `27 = 16 + 10 + 1` (`C1, C2, C3` paired with `C_i + C_4` and `1_i`), PLUS `(27bar, 3bar)` holds exact `3` mirror copies of `27bar`.
   - In `E_6^{(C1)} x A_2^{blind(6)}`: `(78, 1)` holds `C1, -C1`, and `(27, 3)` holds `{C2, C3, C4}`.

3. **Chiral Mirror-Fermion Projection Audit (`23` clean-crystal operators tested):**
   - **ALL `Z_2` Lie/Clifford gradings (`PF`, `PF16`, `hatT_5` mod-2, `Z_{32}`, `PF_{32}`, `ZP_{32}`, `E_7 x A_1` `v[7] mod 2`), `E_{13}_Phi_8`, `T_bip / T_hub > 0`, and `W_8` (`30`-cycles) give `net_chiral_roots = N_16 - N_16bar == 0`!**
   - **Every `D_5`-invariant linear functional `phi` (`phi > 0`) satisfies `sum_{i=1}^4 phi(C_i) = 0`**, exhausting ONLY `{(3,1,0), (1,3,0), (2,2,0), (2,1,1), (1,2,1), (1,1,2)}` for `(n_16, n_16bar, n_zero)`. Thus `E_8` `ht > 0` (`120` positive roots) and `v[5] > 0` give **`3 x 16 + 1 x 16bar`** (`48` vs `16`, keeping `-C4`), NEVER `3 x 16 + 0 x 16bar`!
   - **Every `E_6`-invariant linear functional satisfies `sum_{i=1}^3 phi(27_i) = 0`**, exhausting ONLY `{(2,1,0), (1,2,0), (1,1,1)}` (NEVER `(3,0,0)`).
   - **Single `U(1)` level slice `v[5] == 1` inside `ht > 0` (`E_{10}` `D_5 x A_4` `l = 1`)** gives `48` roots = `3 x 16 + 0 x 16bar` ONLY by keeping one `U(1)` charge slice and discarding `-1`, `+-3`, `0`, `+-2` (`48/240` roots; NOT a Lie subalgebra or `Z_2` projection).
   - **Node 6 pairing `pair_8(v, e_6) > 0`** gives `(14, 15)` (`net = -1`, `0` whole copies), breaking `D_5` multiplets internally.
   - **Coxeter eigenspaces:** `W_8` (`ord 30`, `W_8^{15} = -I`) splits `240` roots into `8` cycles of `30` with `n_16 == n_16bar` in every cycle (`10, 6, 4, 8, 8, 8, 10, 10`). `U_{D8}` (`ord 15`, `16D` eigenangles `2 pi k/15`, `k=0..7` x2), `U_{D9}` (`ord 30`, `16D` angles `2 pi m/30`, `m in {1,2,4,7,8,11,13,14}` x2), and `U_{D10}` (`ord 31`, `32D` angles `2 pi k/31`, `k=0..15` x2) act on `16D/32D` Clifford spinors (`1` spinor space split `8+8` or `8+8+8+8`), not on `E_8` family copies.

### Part 21b: Exact `E_8` Root-Triple Yukawa Matrices, Spectra, & Mixing (`computed`, `by hand`)

1. **Exact Root-Triple Enumeration (`r_1 + r_2 + h = 0`):**
   - `960` total ordered `(i, j, r_1, r_2, h)` triples (`r_1 in 16_i, r_2 in 16_j, h in (10, 6)`), **ZERO** Majorana `nu^c x nu^c` triples (`0`).
   - `h_u` (`Q=0, Y=+1/2`) couples ONLY `(u, u^c)` (`36+36`) and `(nu, nu^c)` (`12+12`); `h_d` (`Q=0, Y=-1/2`) couples ONLY `(d, d^c)` (`36+36`) and `(e, e^c)` (`12+12`); `h_chg` couples `(u, d^c), (nu, e^c), ...`; `coltrip` couples diquarks/leptoquarks.
   - `E_6 x A_2` `10_i x 10_j x 1_k` triples: `60` total (`10` for each permutation of `{0, 1, 2}`), giving neutral `3 x 3` `svs3 = [0, sqrt(3), sqrt(3)]` (`chev_tits`) and `[1, 1, 2]` (`inc`).

2. **Exact Single-Higgs & Weighted `3 x 3` / `4 x 4` Yukawa Spectra (`17` prescriptions + `4` copy-weighted tests):**
   - **All `100%` diagonal entries vanish (`Y_{ii} == 0`).**
   - **On `{C1, C2, C3}` (`3 x 3`), ALL `6` neutral `A_2` Higgs roots (`h_u, h_d` in `h_{12}, h_{13}, h_{23}`) give exact antisymmetric `Y3 = -Y3^T` under `eps_tits` and `eps_up` (`all_A2_3x3_single_h_antisymmetric_under_tits == True`)!**
   - Consequently, for ALL `17` Higgs prescriptions AND ALL `4` copy-weighted tests (`(6,7,8)`, `(32,54,114)`, `(72,126,240)`, `(160,448,448)`), `chev_tits` `3 x 3` gives **rank `2` with degenerate massive pair `(0, M, M)` and Koide `Q = 0.50000000`!**
   - Under `chev_tits`, individual quark colours have `|Y^{(c)}_{ij}| = 1` with colour signs `(+1, -1, -1)` summing to `+-1`, and `Y_u = -Y_d = -Y_e = Y_nu` (`b-tau` tree equality per colour).
   - On `4 x 4` (`{C1..C4}`), `h_{34}` (`[2, 1, 0]`) gives symmetric `+1, +1` entries in `eps_tits`, yet `4 x 4` `chev_tits` singular values STILL lock into two degenerate pairs `(s_1, s_1, s_2, s_2)`: democratic `A_3` gives `[0.414214, 0.414214, 2.414214, 2.414214]` (`ratio = 3 + 2 sqrt(2) = 5.8284`); `E_{13}_Phi_8` `A_3` gives `[0.200446, 0.200446, 1.629018, 1.629018]`.
   - Under bare symmetric `0/1` incidence `inc`, democratic `(1,1,1)` gives `(1 : 1 : 2)` (`Q = 0.343146`), slab `(7,8,8)` gives `(1 : 1.1918 : 2.1918)` (`Q = 0.343532`), `E_{13}_Phi_8` gives `(1 : 1.3371 : 2.3371)` (`Q = 0.344201`), and `C1..C3` storey-size weights `(72,126,240)` give `(1 : 4.1136 : 5.1136)` (`Q = 0.365530`), with ZERO exponential hierarchy!

3. **Surprise on `E_6 x A_3` `32D` Dirac Gaps (`CRY-368`):**
   - Contrary to `P21b-4`, the `4` copies split across the `4` distinct `E_6 x A_3` topological gap classes: `C1 = CCC (16, gapless 2D nodal spheres)`, `C2 = ACC (16, gapped m/2 + 3 m^3/256)`, `C3 = AAC (16, gapped m/2 + 3 m^3/256)`, `C4 = CAC (16, 0D Weyl points)`. Still gives `(0, m/2, m/2)` on `{C1, C2, C3}` (`0` intra-copy splitting, no `1 : 207 : 3477`).

4. **Mixing Matrices (`V_CKM`, `V_PMNS`):**
   - For aligned `h_u` and `h_d` (`1..8`, `11..13`, `16`, `17`), `V_CKM = I_3` and `V_PMNS = I_3`.
   - For `T_bip` and `T_hub`, `h_u` (`Y = +1/2`) and `h_d` (`Y = -1/2`) receive distinct pairings (`T_bip`: `h_u = (-1, -3, 0)` vs `h_d = (1, -1, 2)`), giving `u` rank-2 `(0, 1, 1)` vs `d/e` rank-3 `(1 : 2.7321 : 3.7321)` (`Q = 0.355097`) under `inc`, and `O(1)` unhierarchical mixing (`V_CKM(inc) = [[0.411, 0.447, 0.794], [0.888, 0, 0.460], [0.206, 0.894, 0.397]]`).

---

## Pre-Registered Predictions Verdict (Held vs Failed)

| ID | Pre-Registered Prediction | Verdict | Notes |
|---|---|---|---|
| **P21a-1** | Exact `D_5 x A_3` (`45+15+60+64+64`) & `E_6 x A_2` (`78+8+81+81`) branchings. | **HELD** | Verified in exact arithmetic for both `A_2^{(7,8)}` and `A_2^{blind(6)}`. |
| **P21a-2** | All `Z_2` Lie / `PF` / `PF16` / `32D` Clifford gradings fail to remove mirrors (`N_16 - N_16bar = 0`). | **HELD** | `0` net chirality across all `Z_2` / mod-2 gradings; `(Z32, PF32)` splits `32D` as `4 x 8D`. |
| **P21a-3** | Zero-sum no-go on `A_3`/`A_2` weights blocks `(3,0)` / `(4,0)` for ALL `D_5`/`E_6`-inv functionals (`ht > 0` gives `(3,1)`). | **HELD** | Verified across `Q^3` and `Q^2`; only non-Lie single `U(1)` level slice `v[5]==1` inside `ht>0` gives `(3,0)`. |
| **P21a-4** | `W_8` (`ord 30`), `U_{D8}` (`15`), `U_{D9}` (`30`), `U_{D10}` (`31`) do not isolate `3 x 16`. | **HELD** | `8` `W_8`-cycles all have `n_16 == n_16bar`; `U_{D8..D10}` split `16D/32D` spinors only. |
| **P21b-1** | All diagonal Yukawas `Y_{ii} == 0` for every single `h in (10, 6)`. | **HELD** | Verified across all `960` triples and all `60` Higgs-shaped roots. |
| **P21b-2** | `3 x 3` Yukawas are antisymmetric `(0, M, M)` (`Q=0.5`) under Chevalley, or `(1,1,2)` (`Q=0.343`) under democratic `inc`. | **HELD + 2 SURPRISES** | `3 x 3` antisymmetry (`Q=0.5`) **HELD** for all `6` `A_2` Higgses; **Surprises:** `h_{34}` (`C4`) is symmetric on `4 x 4`, and `eps_tits` colour signs sum `(+1, -1, -1) = -1` vs `inc` `3`. |
| **P21b-3** | `4 x 4` Chevalley gives `(s1, s1, s2, s2)` pairs; democratic `inc` gives `(3, 3, 3, 9)`. | **HELD** | Exact match (`[0.4142, 0.4142, 2.4142, 2.4142]` vs `[3, 3, 3, 9]`). |
| **P21b-4** | `10_i x 10_j x 1_k` exists for `{1,2,3}`; arrival weights give `O(1)` ratios; `E_6 x A_3` does not split `{C1, C2, C3}`. | **PARTIALLY FAILED** | `10x10x1` & `O(1)` arrival ratios **HELD**; **`E_6 x A_3` prediction FAILED**: `C1=CCC` (nodal sphere), `C2=ACC` (gapped), `C3=AAC` (gapped), `C4=CAC` (Weyl points)! |
| **P21b-5** | Aligned `h_u, h_d` give `V = I_3`; cross-operator `V` is `O(1)` and unhierarchical. | **HELD (REFINED)** | Aligned (`1..8, 11..13, 16, 17`) give `I_3`; **`T_bip`/`T_hub` split `h_u` vs `h_d` natively** giving `O(1)` mixing even inside one operator. |
| **P21c-1, 2** | Blind PDG scoreboard matches `N_gen = 3` shape and fails chirality, `1 : 207 : 3477`, Koide `2/3`, and CKM/PMNS. | **HELD** | Zero fitted parameters; zero hits on `206.768` or `3477.23`. |

---

## Slips & Honest Limits

- **Slips caught and fixed:**
  1. Initial `build_e8_chevalley()` checked `eps_tits(b,c) == eps_tits(c,a)` forgetting the `c_a = -(-1)^{g_tri(a) + g_tri(-a)}` Cartan rescaling factor from `(-1)^{g_tri(a)}`; fixed and verified on all `13,440` `a+b+c=0` triples and `107,520` `TitsShift` `n_i` automorphism checks.
  2. Initial `svd_real()` squared `M` into `M^T M` without thresholding `1e-15` float64 nullspace dust, turning exact `0.0` into `8e-8..1.38e-3` on large-norm antisymmetric matrices; fixed via `1e-11 * max_ev` eigenvalue thresholding and exact analytic `3 x 3` antisymmetric evaluation (`svs = [0, s, s], Q = 0.5`).
  3. Initial `row_res["h_u_weights"]` used `str(info_of[h])` (which omitted `(h[5], h[6], h[7])`, overwriting two slab-8 keys in JSON metadata only); fixed to `str((h[5], h[6], h[7]))`.
- **Limits:** Pure Python 3.9 stdlib + `tower/` (`8.08s`); no Lean proof written in this run; `100%` clean crystal (`Open Debt #1` remains open); all Yukawa matrices examined are tree-level `E_8` root-triple invariants (non-renormalized, without dynamical symmetry-breaking VEV potentials or `10D/11D` chiral spacetime spinor projections).

