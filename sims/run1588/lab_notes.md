# Run 1588 Lab Notes: Trial #16 (Open Debt #1 Round 2: Boolean Automata, `H_8` Forcing, Lifts, and Node-Order Gauge)

Date: 2026-11-28
Trial: Pre-Registered Trial #16 (`sims/run1588`, Round 2 of Open Debt #1)
**Open Debt #1 Status:** **`One -> E_8` is NOT solid.** Nothing here compares any number with measured physical constants.
Scope: 100% pure clean crystal ONLY (`tower/e8.py`, `tower/stack.py`, `tower/sixteen.py`, `tower/wires.py`, `tower/days.py`, plus pure Python 3.9 stdlib using system `python3`). Zero old-map `Bridge/`, `Dynamics/`, `Statics/`, `Einstein/`, `Charge/`, `MAP-old.md`, or `rebase.jsonl` files read, imported, or used as support. Zero `lake build`. Zero long dashes.

## Searched first

Before writing code, checked clean-crystal records and files:
1. Read `notes/atlas-stack-web/open-debt-one-to-e8-forcing-audit.md` (`CRY-389`, `sims/run1582`, Trial #10), `tower/*.py`, `notes/HANDOVER.md`, `notes/ATLAS-STACK-WEB.md`, `notes/nuts/put-ins-and-the-shortest-path.md`, and clean Lean headers (`HalfSteps.lean`, `TitsShift.lean`, `Weil16.lean`, `Spinor32AndEuler.lean`).
2. Ran `python3 scripts/registry.py find "Hamming"`, `"self-dual"`, `"Open Debt"` and `python3 scripts/seen.py "Hamming" "d_min" "type I"`, `"transvection" "F_2^8" "mod 2"`, `"F_8" "G_8" "D_8" "mod 2"`:
   - Found `CRY-389` (`run 1582`: `0` Type II codes below `n = 8`, `30` Type II = `H_8` out of `135` self-dual codes at `n = 8`, Construction A `L(H_8) -> E_8`, and `32` slab-matching permutations of `E_8`).
   - Found `CRY-286 / CRY-290 / CRY-294` (`TitsShift.lean`, `Weil16.lean`), `CRY-329` (`run 1548`: `1 + 120 + 135` `W(E_8)` orbits on `F_2^8`), and `CRY-367` (`Spinor32AndEuler.lean`: `refl8F2` and `q8` on `F_2^8`).
   - Found ZERO prior clean-crystal tests of: (a) the exact `256`-state mod-2 orbits of `(F_8 mod 2, G_8 mod 2, D_8 mod 2)` and irreducibility on `F_2^8`; (b) whether `d_min >= 4` alone across all `154` self-dual codes (`n = 1..8`) already eliminates Type I and forces `H_8` without assuming `4 | wt(c)`; (c) explicit alternative/indefinite `II_{4,4}`, `II_{7,1}`, and rank-16 lattice lifts of `H_8` / `(F_2^8, q_8)`; or (d) full `E_8, E_9, E_{10}, Weil16` equivalence across all `32` slab-matching permutations.

## What is put in

1. **Part 16a (Pure `{0, 1}^n` Reversible Bipartite Automaton & Self-Dual Code Forcing Census, `n = 1..8`):**
   - Pure `F_2^8` mod-2 reduction of `E_8` (`E_8 / 2 E_8`) and `L(H_8) / 2 L(H_8)` (`256` 8-bit states, zero real numbers, zero Euclidean norms): symplectic transvections `s_j(x) = x XOR (omega_8(x, e_j) * e_j)`, bipartite half-steps `F_8 mod 2` (nodes `{2, 3, 5, 7}`) and `G_8 mod 2` (nodes `{1, 4, 6, 8}`), and `D_8 mod 2 = (G_8 o F_8) mod 2`.
   - Exhaustive enumeration of ALL `154` self-dual (`C = C^perp`) binary linear codes for `n = 1..8` (`0, 1, 0, 3, 0, 15, 0, 135`), classifying every code by: (i) minimum Hamming distance `d_min` and full weight distribution, (ii) `4 | wt(c)` (Type I vs Type II), (iii) `PAut(C) <= S_n` size and transitivity on coordinates and weight classes, and (iv) existence of a pure `{0, 1}` bipartite XOR tick-pair `(F, G)` irreducible on `F_2^n` (both under dot-product/automorphism maps on `F_2^n` and under `L(C) / 2 L(C)` symplectic/quadratic structure, plus an independent census across all `48` trees `n = 1..8`).
   - Direct test of whether `d_min >= 4` (single-error-correcting + double-error-detecting) on self-dual codes already forces `n >= 8` and uniquely selects `H_8` without mentioning `4 | wt(c)`. (Also checks `n = 10` self-dual codes for `d_min >= 4` as a sanity check.)
2. **Part 16b (Put-In #2 Audit: Lifts of `H_8` / `(F_2^8, q_8)` and Rank `<= 16` Even Unimodular Pos-Def Lattices):**
   - Tests alternative bilinear lifts on the exact same integer set `L(H_8) = {x in Z^8 : x mod 2 in H_8}` and on `U^4` (`II_{4,4}`):
     - Euclidean `L_+(H_8) = E_8` (`sig = (8, 0, 0)`, `det = +1`, even, min norm `2`, `240` roots);
     - Indefinite even unimodular `II_{4,4}` (`sig = (4, 0, 4)`, `det = +1`, `Arf = 0`, constructed both directly on `L(H_8)` via a weight-4 sign twist `m in H_8` and as `U^4` with explicit `F_2`-isometry `U^4 / 2 U^4 ~= (F_2^8, omega_8, q_8)`);
     - Indefinite odd unimodular `II_{7,1}` (`det = -1`, odd, on `L(H_8)` via 1-coordinate sign flip);
     - Non-unimodular even sublattices (`D_8` with `det = 4`, `112` roots; scaled `2 L(H_8)` / `E_8(2)` with `det = 256`, min norm `4`).
   - Audits rank `<= 16` even unimodular positive-definite lattices (`0` for `n = 1..7`, `E_8` at `n = 8`, `0` for `n = 9..15`, and `E_8 + E_8` plus `D_{16}^+` at `n = 16`, verifying `480` norm-2 roots in both and testing root-sublattice rank/index).
3. **Part 16c (Put-In #3 Audit: All `32` Slab-Matching Permutations of `E_8`):**
   - Generates all `32` slab-matching permutations from `[2, 2, 4, 12, 20, 32, 54, 114]`, and tests every single one of the `32` for:
     - Ordered Cartan matrix uniqueness (`32` distinct) vs nested filtration isomorphism (`|Aut(E_8)| = 1`);
     - Unlabeled `E_8` isomorphism, bipartite split sizes, `D_8` charpoly and `h = 30`;
     - `E_9` extension (attaching closing node to `p[7]` = Bourbaki `8` vs `p[5]` adjacency, `det = 0`, `delta`, affine charpoly);
     - `E_{10}` extension (`det = -1`, `chi(W) = 0`, exact Lehmer polynomial and `lambda_Lehmer`);
     - `16D` `Weil16` representation in exact `Q(sqrt(2))` (`U_1..U_8`, `U_9`, `U_9 in G_{E_8}`, `(U_{W9})^{30} = +I`, `|2^{1+8}_+| = 512`, `PF16` split `112/128` both intrinsically and when naively indexed by permutation position `p[1]+p[4]`).

## Predictions (stated BEFORE running `run.py`)

- **P1 (Part 16a.1: `F_2^8` Mod-2 Automaton `(F_8, G_8, D_8)`):**
  1. `F_8 mod 2` and `G_8 mod 2` are involutions on `256` states, each with `16` fixed points (two complementary 4D Lagrangian subspaces `F8_masks` and `G8_masks` with `q_8 = {0: 8, 1: 8}`) and `120` 2-cycles.
  2. `D_8 mod 2 = (G_8 o F_8) mod 2` has exact order `15`, charpoly `Phi_{15}(x) = (x^4 + x + 1)(x^4 + x^3 + 1)` over `F_2`, `1` fixed point (`0`), and `17` orbits of size `15`: `9` orbits on `q_8 = 0` (`135` nonzero states) and `8` orbits on `q_8 = 1` (`120` root cosets).
  3. `D_8 mod 2` alone has `2` nontrivial invariant 4D subspaces (`V_1 = ker(D_8^4 + D_8 + I)` and `V_2 = ker(D_8^4 + D_8^3 + I)`), both totally singular (`q_8 = 0`, `omega_8 = 0`), and `(F_8 mod 2, G_8 mod 2)` swap `V_1 <-> V_2`, so the pair `(F_8 mod 2, G_8 mod 2)` is **irreducible** on `F_2^8` (zero fixed nontrivial common invariant subspaces).
  4. `D_8 mod 2` does NOT stabilize `H_8` (`16` cosets), `(2 Z^8)/2 L`, or `all1^perp` (`128` cosets); exact cycle intersection counts will be recorded.
- **P2 (Part 16a.2 and 16a.3: `d_min >= 4` and Irreducibility Census, `n = 1..8`):**
  1. Across all `154` self-dual codes for `n = 1..8`: `0` codes at `n = 2, 4, 6` have `d_min >= 4` (all `1, 3, 15` have `d_min = 2` and are isomorphic to `C_2^{n/2}`). At `n = 8`, ALL `105` Type I codes are isomorphic to `C_2^4` with `d_min = 2` (`|PAut| = 384`), and ONLY the `30` Type II codes (`H_8`, `|PAut| = 1344`) have `d_min = 4`. Thus `4 | wt(c)` dissolves completely into single-error-correction `d_min >= 4` at minimal self-dual length (`n = 8`).
  2. `PAut(C)` acts transitively on the `n` coordinates for all `154` codes (`n = 2, 4, 6, 8`), and for `H_8` acts transitively on the `14` weight-4 codewords (`all1` is fixed by every permutation, so not transitive on all `15` nonzero words).
  3. Over `(F_2^n, standard dot product)`, NO code `C` (`n = 2..8`) admits an irreducible `(F, G)` of `PAut(C)` or dot-product transvections (every such map fixes `span(all1)` and `all1^\perp`). Under `L(C)/2L(C)`, ONLY `H_8` gives a nondegenerate alternating symplectic/quadratic space (`Arf = 0`) admitting an irreducible bipartite transvection pair (`F_8, G_8`) on `F_2^8`. Separately, among all `48` trees `n = 1..8` without codes, `A_2, A_4, A_6, E_8` (and possibly others at `n = 6, 8`) have irreducible `(F, G)`, while `A_8` is reducible (`2 + 6` via `Phi_3 * Phi_9`).
- **P3 (Part 16b: Lifts of `H_8` / `(F_2^8, q_8)` and Rank `<= 16` Lattices):**
  1. `(F_2^8, omega_8, q_8)` lifts equally faithfully to `E_8` (`sig = (8, 0, 0)`, `det = +1`) AND to indefinite even unimodular `II_{4,4} = U^4` (`sig = (4, 0, 4)`, `det = +1`, `Arf = 0`), proving a sharp obstruction: `(F_2^8, omega_8, q_8)` CANNOT force positive-definiteness without an external positivity requirement.
  2. On `L(H_8)` directly, a 1-coordinate sign flip gives odd `II_{7,1}` (`det = -1`), a weight-4 `m in H_8` sign flip gives even `II_{4,4}` (`det = +1`, `sig = (4, 0, 4)`), and restricting/scaling gives non-unimodular `D_8` (`det = 4`) and `E_8(2)` (`det = 256`, min norm `4`).
  3. For rank `<= 16` positive-definite even unimodular lattices: `E_8` (`240` roots) is unique at rank `8`, and at rank `16`, both `E_8 + E_8` (`480` roots generating index `1`) and `D_{16}^+` (`480` roots generating index `2` sublattice `D_{16}`) are verified.
- **P4 (Part 16c: All `32` Slab-Matching Permutations of `E_8`):**
  1. All `32` permutations give `32` distinct ordered Cartan matrices and `32` pairwise non-isomorphic nested filtrations `S_1 < ... < S_8` (since `|Aut(E_8)| = 1`).
  2. All `32` satisfy `p[7] = 8`, `p[6] = 7`; `16` have `p[5] = 6` (attached to `7`) and `16` have `p[5] = 1` (not attached to `7`).
  3. As full `E_8, E_9, E_{10}, Weil16` crystals, ALL `32` are 100% isomorphic (pure coordinate gauge): identical `h = 30`, `Phi_{30}(x)`, `E_9` `det = 0`, `E_{10}` `det = -1`, `lambda_Lehmer ~ 1.176280818260`, `|2^{1+8}_+| = 512`, `U_9 in G_{E_8}`, `(U_{W9})^{30} = +I`, and `112/128` intrinsic `PF16` split.
  4. If `kMatter` is instead placed at permutation position `p[1] + p[4]` (`2nd + 5th` nodes in `p`), most of the `32` break the `E_{10}` sole-mixer property (`9` commuting / `1` anticommuting), proving the tower's intermediate labels (`1..7`) are tied to the filtration while the roof (`E_8..E_{10}`) is pure gauge.

---

## Results (`python3 sims/run1588/run.py`, `5.702s`, Python 3.9 stdlib, `sims/run1588/results.json`)

### Part 16a.1: Pure `{0, 1}^8` Mod-2 Automaton `(F_8, G_8, D_8)` on `E_8 / 2 E_8 ~= L(H_8) / 2 L(H_8)` (**computed**)

- **Exact orders & characteristic polynomial:**
  - `ord(F_8 mod 2) = 2`, `ord(G_8 mod 2) = 2`, **`ord(D_8 mod 2) = 15`** (the exact `F_2` shadow of `h = 30`, since `D_8^{15} = -I \equiv +I (mod 2)`).
  - Exact `F_2[x]` characteristic polynomial of `D_8 mod 2`: `[1, 1, 0, 1, 1, 1, 0, 1, 1]` = `Phi_{15}(x) = x^8 + x^7 + x^5 + x^4 + x^3 + x + 1`, factoring over `F_2` as `(x^4 + x + 1)(x^4 + x^3 + 1)`.
- **Orbits on all `256` states:**
  - `F_8 mod 2`: `16` fixed points (`8` with `q_8 = 0`, `8` with `q_8 = 1`; the 4D Lagrangian subspace `F8_masks`) and `120` 2-cycles.
  - `G_8 mod 2`: `16` fixed points (`8` with `q_8 = 0`, `8` with `q_8 = 1`; the complementary 4D Lagrangian subspace `G8_masks`) and `120` 2-cycles.
  - `D_8 mod 2`: **`1` fixed point (`0`)** + **`17` cycles of length `15`** (`1 + 17 * 15 = 256`):
    - On `q_8 = 0` (`136` states): `{0}` (`1`) + **`9` cycles of length `15`** (`136`).
    - On `q_8 = 1` (`120` root cosets, each covered 2-to-1 by the `240` roots of `L(H_8)`): **`8` cycles of length `15`** (`120`), exact mod-2 shadow of `E_8`'s `8` Coxeter orbits of length `30`.
- **Irreducibility & invariant subspaces on `F_2^8`:**
  - `D_8 mod 2` alone is **NOT irreducible**: `F_2^8 = V_1 (+) V_2` splits into two 4D `D_8`-invariant subspaces `V_1 = ker(D_8^4 + D_8 + I)` (`V1_basis = [113, 194, 100, 72]`) and `V_2 = ker(D_8^4 + D_8^3 + I)` (`V2_basis = [17, 130, 52, 232]`). Both `V_1` and `V_2` are totally singular (`q_8 = {0: 16}`, `omega_8 = {0: 256}`), and `D_8` cycles the `15` nonzero states of `V_1` in cycle #5 and `V_2` in cycle #3.
  - Because `F_8 mod 2` and `G_8 mod 2` exchange `V_1 <-> V_2`, the pair **`(F_8 mod 2, G_8 mod 2)` acts IRREDUCIBLY on `F_2^8`** (ZERO fixed nontrivial common invariant subspaces).
- **Action on `H_8`, `all1^perp`, and `(2 Z^8) / 2 L(H_8)`:**
  - NONE of these three sets is preserved by `D_8 mod 2`; each sweeps an orbit of `15` distinct sets under `D_8^k` (`H8_16_orbit_size = 15`, `all1_perp_128_orbit_size = 15`, `2Z8_mod_2L_16_orbit_size = 15`).
  - Cycle intersections: `H_8` (`16` cosets) hits `{0}` (`1` in cycle #0), `all1_coset` (`1` in `q_8 = 0` cycle #6), and the `14` weight-4 codewords distribute across all `8` `q_8 = 1` cycles (`[2, 1, 2, 2, 1, 1, 2, 3]` in cycles #10..#17). `(2 Z^8) / 2 L(H_8)` (`16` cosets) hits `{0}` (`1`), `q_8 = 0` cycles `[3, 1, 1, 1, 1]` (cycles #2,4,5,7,9), and `q_8 = 1` cycles `[2, 2, 2, 2]` (cycles #10,11,13,16). `all1^perp` (`128` cosets) hits `{0}` (`1`), `[11, 5, 7, 9, 7, 7, 9, 7, 9]` in `q_8 = 0`, and `[9, 7, 7, 7, 5, 5, 5, 11]` in `q_8 = 1`.

### Part 16a.2 & 16a.3: Exhaustive Self-Dual Code Census (`n = 1..8`, plus `n = 10`) & Tree XOR Irreducibility (**computed**)

- **All `154` self-dual binary codes (`n = 1..8`) fall into exact `S_n`-orbits:**
  - `n = 1, 3, 5, 7`: `0` codes.
  - `n = 2`: `1` code (`C_2`, `d_min = 2`, Type I, `|PAut| = 2`, weights `{0:1, 2:1}`).
  - `n = 4`: `3` codes (`1` `S_4`-orbit `C_2^2`, `d_min = 2`, Type I, `|PAut| = 8`, weights `{0:1, 2:2, 4:1}`).
  - `n = 6`: `15` codes (`1` `S_6`-orbit `C_2^3`, `d_min = 2`, Type I, `|PAut| = 48`, weights `{0:1, 2:3, 4:3, 6:1}`).
  - `n = 8`: `135` codes = **exact two `S_8`-orbits**:
    - `105` Type I codes (`1` orbit = `C_2^4`, `d_min = 2`, `|PAut| = 384`, weights `{0:1, 2:4, 4:6, 6:4, 8:1}`).
    - `30` Type II codes (`1` orbit = `H_8`, `d_min = 4`, `|PAut| = 1344`, weights `{0:1, 4:14, 8:1}`).
  - Bonus check at `n = 10`: all `2,295` self-dual codes have `d_min = 2` (`0` Type II, `0` with `d_min >= 4`).
- **Key dissolution result (`d_min >= 4` dissolves `4 | wt(c)`):**
  Requiring ONLY **"self-dual binary code `C = C^perp` with `d_min >= 4`"** (single-error-correcting + double-error-detecting, zero mention of `4 | wt(c)`) eliminates `100%` of `n = 1..7`, `105/105` Type I codes at `n = 8`, and `2,295/2,295` at `n = 10`, uniquely selecting **`H_8`** at minimal length **`n = 8`**!
- **Automorphism transitivity `(iii)`:**
  `PAut(C)` is transitive on the `n` coordinates and on minimal-weight codewords for every self-dual code `n = 2, 4, 6, 8`, and NOT transitive on all nonzero codewords for `n >= 4` (`all1` is fixed by every permutation). At `n = 8`, `H_8` (`|PAut| = 1344`) is irreducible/non-decomposable whereas `C_2^4` (`|PAut| = 384`) decomposes into 4 disjoint length-2 blocks.
- **Bipartite XOR irreducibility `(iv)`:**
  - Under `(F_2^n, standard dot product)` or `PAut(C)`: `0` of `154` codes admit an irreducible `(F, G)` on `F_2^n` (every `PAut(C)` involution and every even-weight dot-product transvection fixes `span(all1)` and `all1^perp`).
  - Under Construction A `L(C) / 2 L(C)`: ONLY the `30` `H_8` codes (`d_min >= 4`, Type II) make `L(C)` even unimodular, inducing `(F_2^8, omega_8, q_8)` where `(F_8, G_8)` acts irreducibly on `F_2^8`.
  - Independent pure `{0, 1}^n` bipartite tree XOR census (`48` trees, `n = 1..8`): ONLY `6` trees have irreducible `(F, G)` on `F_2^n`: `A_1` (`n=1, pos_def, det=2, ord=1`), `A_2` (`n=2, pos_def, det=3, ord=3`), `A_4` (`n=4, pos_def, det=5, ord=5`), `A_6` (`n=6, pos_def, det=7, ord=7`), **`E_8`** (`n=8, pos_def, det=1, ord=15`), and one Lorentzian `n=8` tree (`tree(n=8, maxd=3, d3=2, d4=0)`, `det=-11, ord=17`). Both `A_8` (`2 + 6`) and `E_6` (`4`) are reducible over `F_2`. Thus `E_8` is the **unique positive-definite 8-node tree** with irreducible `(F, G)` on `F_2^8`.

### Part 16b: Put-In #2 Audit (Lifts of `H_8` / `(F_2^8, q_8)` & Rank `<= 16` Lattices) (**computed**)

- **Exhaustive 256 diagonal sign twists on the fixed additive group `L(H_8)` (`det(L_basis) = 16`):**
  - `1` (`m = 0`): `sig = (8, 0, 0)`, `det = +1`, **even** (`E_8`).
  - `14` (`m in H_8, wt = 4`): `sig = (4, 0, 4)`, `det = +1`, **even** (`II_{4,4}`, e.g. `sign_mask = 15`).
  - `1` (`m = all1`): `sig = (0, 0, 8)`, `det = +1`, **even** (`-E_8`).
  - `240` (`m not in H_8`): ALL **odd** unimodular (`8` `II_{7,1}` with `det = -1`, `28` `II_{6,2}`, `56` `II_{5,3}`, `56` odd `II_{4,4}`, `56` `II_{3,5}`, `28` `II_{2,6}`, `8` `II_{1,7}`).
- **Sharp Obstruction Counterexample (`U^4` vs `E_8`):**
  Constructed explicit `T in GL(8, F_2)` (`hyper_vecs = [3, 6, 18, 34, 76, 78, 130, 208]`) proving `U^4 / 2 U^4` (`sig = (4, 0, 4)`, `det = +1`, even) is **100% isometric to `(F_2^8, omega_8, q_8)`** across all `256 x 256` pairs. Hence pure mod-2 `(F_2^8, omega_8, q_8)` CANNOT force positive-definiteness (`E_8`) over indefinite `II_{4,4}`, and `H_8` alone without evenness/unimodularity allows odd `II_{7,1}`/`Z^8`, non-unimodular `D_8` (`det=4, 112 roots`), and scaled `E_8(2)` (`det=256, min_norm=4`).
- **Rank `<= 16` positive-definite even unimodular audit:**
  `0` at ranks `1..7` and `9..15`; unique `E_8` at rank `8` (`240` roots, root sublattice `det = 1`); exact `2` at rank `16`: `E_8 + E_8` (`480` roots generating index `1`, `det = 1`) and `D_{16}^+` (`480` roots generating `D_{16}` of `det = 4`, index `2`).

### Part 16c: Put-In #3 Audit (All `32` Slab-Matching Permutations of `E_8`) (**computed**)

- **Structural filtration count:** `|Aut(E_8)| = 1`; all `32` permutations produce `32` **distinct** ordered `8x8` Cartan matrices and `32` **pairwise non-isomorphic** nested filtrations `S_1 < ... < S_8`. All `32` fix `p[6] = 7` (step 7) and `p[7] = 8` (step 8), while `16` have `p[5] = 6` (adjacent to `7`) and `16` have `p[5] = 1` (disconnected from `7`, swapped by `Aut(E_6)`).
- **100% Gauge Dissolution at `E_8, E_9, E_{10}, Weil16`:**
  Across ALL `32` permutations:
  - Identical `E_8` Coxeter charpoly (`[1, 1, 0, -1, -1, -1, 0, 1, 1]`), `ord(D_8) = 30`, `4 + 4` bipartite split;
  - Identical `E_9` extension (`det = 0`, `sig = (8, 1, 0)`, charpoly `[1, 1, 0, -1, -1, -1, -1, 0, 1, 1]`);
  - Identical `E_{10}` extension (`det = -1`, `sig = (9, 0, 1)`, `chi(W) = 0`, exact Lehmer charpoly `[1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]`, `lambda_Lehmer ~ 1.1762808182599176`);
  - Identical `16D` `Weil16` orders (`ord(U_{W8}) = 15`, `ord(U_{W9}) = 30`).
- **Filtration-dependent positional sensitivity (`kMatter_pos = alpha_{p[1]} + alpha_{p[4]}`):**
  While intrinsic `E_8` roles are `100%` invariant across all `32`, placing `kMatter` by arrival index (`p[1] + p[4]`) gives:
  - Anticommuting `E_9` mirrors count: `{1: 14, 2: 5, 3: 6, 4: 5, 5: 2}` (`18/32` fail sole-mixer uniqueness);
  - Root split (`0 mod 2 / 1 mod 2`): `112/128` for `28` permutations (`PF^2 = +I`) and `128/112` for `4` permutations where `p[1], p[4]` are adjacent (`PF^2 = -I`);
  - The `14` permutations with `PF^2 = +I` and `1` sole mixer consist of `7` with `{p[1], p[4]} = {2, 5}` (mixer `6`) and `7` with `{p[1], p[4]} = {2, 3}` (mixer `1`, `Aut(E_6)` image); `7` of those `14` have `p[5] = 6` and `7` have `p[5] = 1`.

## Failed predictions and slips

- **Predictions P1, P2, P3, P4:** All core quantitative predictions held (`100%` match in `run1588`).
- **Sharp caveat / refinement surfaced by P2.3:** Standalone irreducibility of `(F, G)` on `F_2^n` (without `H_8` or positive-definiteness) does NOT isolate `E_8`: it holds for `A_1, A_2, A_4, A_6` (`n < 8`) and also for one `n = 8` **Lorentzian** tree (`tree(n=8, maxd=3, d3=2, d4=0)`, `det = -11`, `ord(D mod 2) = 17`). `E_8` is singled out at `n = 8` only when combined with positive-definiteness (or `H_8` / `det = 1`).
- **Coding slips caught and fixed during script development:**
  1. In `build_weil16_basisB()`, initially asserted `A_k^2 == 2 * I_{16}`; fixed to `A_k A_k^T == 2 * I_{16}` and `A_k^2 == 2 * s_k * hatT_k` (matching `Weil16.lean` Theorem 1, since `hatT_k` is skew-symmetric).
  2. Initially asserted `hatT_1 * hatT_4 == -PF16`; fixed to `hatT_1 * hatT_4 == +PF16`.

## Limits

- Exhaustive self-dual code search covers all `154` codes for `n = 1..8` and all `2,295` codes at `n = 10` (for `d_min`); general `n > 10` even unimodular lattice classifications (`n = 16` `E_8 + E_8` vs `D_{16}^+`, `n = 8` uniqueness of `E_8`, Milnor's `n_+ - n_- = 0 mod 8`) are textbook theorems verified directly on explicit Gram matrices up to `n = 16`.
- Eigenvalue `lambda_Lehmer` uses `55` steps of exact rational Sturm bisection (`~10^{-16}` bracket), while all determinants, signatures, `charpoly`, `F_2` orbits/irreducibility, `256`-twist tests, `U^4` isometry, `Weil16` orders, and `32`-permutation checks are 100% exact integers/Fractions.
- Zero comparisons with measured physical constants; any physics wording (`matter`, `chirality`, `spinor`, `gauge`) denotes mathematical structure only (**shape, not a result**).
