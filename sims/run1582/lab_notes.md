# Run 1582 Lab Notes: Open Debt #1 (The Step From the One to E_8)

Date: 2026-11-28
Trial: Pre-Registered Trial #10 (`sims/run1582`)
Scope: Clean crystal only (`tower/` and `Physics/Storeys/*.lean` and `registry/results/crystal.jsonl`). No old-map `Bridge/` or `MAP-old.md` results used as support.

## Searched first

Ran searches before computation:
1. `python3 scripts/registry.py find "E8 one"` and `"Hamming unimodular"`:
   - Found `BOT-247` (old map, excluded as support); 0 clean-crystal matches for `"Hamming unimodular"`.
2. `python3 scripts/seen.py unimodular`, `hamming`, `arf`, `"put-in" E8`, `"E0 E8"`, `"Hamming Arf Weil"`:
   - Found `Physics/Stack/Nine.lean` (`E8_det`, `C9_det`, `C10_det`), `PlaceIsARoot.lean`, `Ten.lean`, `MirrorLadder.lean`, `RecurrenceAndLadder.lean` (`E10_plus_m_orthog_split`, `cartanCN_det_eq_neg_succ`), `BottPeriodicityAndL2.lean` (`CRY-372`, `CRY-383`: period-8 Bott periodicity and Arf invariant for `E_N`, `N >= 8`, plus `Open Debt #1` explicitly named as open in the file header).
   - Found `CRY-001..060`, `CRY-207`, `CRY-257..262`, `CRY-286`, `CRY-290`, `CRY-294`, `CRY-359`, `CRY-372`, `CRY-376`, `CRY-383` in `registry/results/crystal.jsonl`.
   - Found `notes/nuts/put-ins-and-the-shortest-path.md` (`CRY-207`: ledger of put-ins; notes 32 out of 40,320 node orders give the tower slab counts; left unchecked whether the 32 are alike under E8 symmetries).
   - Found `Physics/Counts/Zero.lean` (`CRY-039`: `E_0` has 0 nodes/roots; `E_0 -> E_1` puts in that ticks show `+-chiRoot`), `Ground.lean`, `Chi.lean`, `Latch.lean`, `Triangle.lean`, `Hub.lean`, `Four.lean`, `Sixteen.lean`, `Families.lean`, `Roof.lean`, `Space.lean`, `TitsShift.lean`, `Weil16.lean`, `HalfSteps.lean`.
   - Zero existing clean-crystal derivations of `E_8` from `(1, 0, whole ticks)` and zero clean-crystal Hamming `[8, 4, 4]` Construction-A checks.

## What is put in (Put-In Ledger classification)

Every candidate premise tested in this run is classified into one of three tiers:
- **(a) From `(1, 0, whole ticks)` alone:**
  - Two distinct symbols `{0, 1}` (`Z_2` binary distinction).
  - Unbounded whole tick count `T in N` (`c_0 + c_1 = T`, shares `alpha + omega = 1`, `4 * alpha * omega = 1 - (omega - alpha)^2`).
  - Finite binary words `x in F_2^n` of bit length `n`, Hamming weight `wt(x)` (count of `1`s), and mod-2 inner product `x . y mod 2` (XOR parity of shared `1`s).
- **(b) Minimal combinatorial / dynamical principles:**
  - Finite-dimensional binary linear code `C subset F_2^n` with bitwise self-duality (`C = C^perp`, zero leftover parity constraints) and doubly-even weights (`4 | wt(c)`, zero odd/half-odd norm vectors).
  - Connected bipartite reflection machine (`D = G o F`, two commuting involutive half-steps) on a simply-laced graph `Gamma` (`C_{ii} = 2`, `C_{ij} in {0, -1}`).
  - Ellipticity / finiteness of one frame (`D` has finite order, i.e., `C` is positive-definite).
  - Unimodularity / self-duality (`|det(C)| = 1`, zero fractional glue weights: weight lattice equals root lattice).
  - Minimal 1-node affine and 2-node hyperbolic closure (`Gamma -> Gamma_aff -> Gamma_hyp`) preserving real `SO` Weil spinor parity (`Arf = 0`).
- **(c) Geometric / lattice inputs:**
  - Euclidean squared norm `2` on simple roots and Cartan pairing `C = 2I - A` (representing `{0, 1}` at `E_1` as `{+alpha_1, -alpha_1}` with `<alpha_1, alpha_1> = 2`).
  - Bourbaki node ordering `[1..8]` for the storey chain `E_1..E_8` and its extensions `E_9` (closing node `-theta` on node 8) and `E_{10}` (web node on node 9).
  - Construction-A Euclidean metric `(1/sqrt(2)) (C + 2 Z^n)` lifting binary codewords to integer/half-integer vectors of squared length `wt(c) / 2`.

## What `sims/run1582/run.py` tests

1. **Part 1 (Clean-crystal `E_0..E_{10}` audit & node-order census):**
   - Recompute `det(C_n)` (`n = 1..10`), root counts, slab counts for `E_0..E_8`.
   - Test all `8! = 40,320` node permutations of `E_8` for matching slab counts `[2, 2, 4, 12, 20, 32, 54, 114]`, and classify which sub-prefixes are isomorphic to the Bourbaki tower `E_1..E_8`.
2. **Part 2 (Exhaustive tree & graph census, `N = 1..10` plus `N = 11` trees and `N = 1..7` all connected graphs):**
   - Enumerate all non-isomorphic trees on `N = 1..10` (`200` trees) and `N = 11` (`235` trees), plus all connected graphs on `N = 1..7` (`996` graphs).
   - Compute exact `(n_+, n_0, n_-)`, `det(C)`, bipartite half-step `D = G * F`, exact `chi_D(x)`, Coxeter classification (finite order `h` / affine / hyperbolic / higher-stretch, max real root), `F_2` quadratic space `(dim rad(omega), q|_{rad}, #(q=0), #(q=1), Arf)`, and Serre orbifold Euler characteristic `chi(W)` (`N = 1..10`).
   - Test all single-vertex and two-vertex closure chains `Gamma -> Gamma_aff -> Gamma_hyp` on all positive-definite trees (`N = 1..10`) for conditions `(i)-(iv)` independently and in combination.
3. **Part 3 (Constructive routes `Route 1, 2, 3`, especially binary code `1, 0 -> H_8 -> E_8`):**
   - Exhaustively enumerate all self-dual (`C = C^perp`) binary linear codes in `F_2^n` for `n = 1..8`, separating Type I (singly-even) and Type II (doubly-even, `4 | wt(c)`).
   - Build Construction-A lattice `L(H_8)` (`<x, y> = (x . y)/2`), enumerate all `240` minimal norm-2 vectors (`16 + 224`), construct explicit Euclidean/Bourbaki isometries to `e8.CARTAN` and `D_8 + S^+` (`112 + 128`), and inspect `H_8`, `(2 Z^8)/2L`, `112/128` (`P_F`), and `F_8 / G_8` inside `L(H_8) / 2 L(H_8)`.

## Numbered Predictions (written before running)

- **P1 (Node-order permutations):** Exactly `32` of `40,320` permutations of `E_8`'s nodes reproduce the slab counts `[2, 2, 4, 12, 20, 32, 54, 114]`. However, only a smaller subset (specifically those preserving the induced Cartan graph on every prefix `1..n`) are graph-isomorphic to Bourbaki's chain `[1..8]`; others share only slab counts (or swap node 2 and node 5 at `E_5`? wait: we will check exact prefix Cartan types of all 32!).
- **P2 (Unimodular trees on `N = 1..10`):**
  - Positive-definite + `|det C| = 1`: ONLY `E_8` (`N = 8`, `det = +1`) across all `200` trees (`N = 1..10`).
  - Affine (`det = 0, n_- = 0`): ONLY `tilde D_4..tilde D_9` (`6` trees) and `tilde E_6, tilde E_7, tilde E_8` (`3` trees), `9` trees total across `N = 1..10`.
  - Lorentzian + `det = -1`: `E_{10}` is Lorentzian unimodular (`det = -1`). We predict `E_{10}` is the ONLY Lorentzian tree with `det = -1` for `N <= 10`, though we will inspect all `200` trees for any `|det C| = 1` indefinite trees at `N = 6, 8, 10`.
- **P3 (Connected graphs with cycles, `N = 1..7`):** Across all `996` connected graphs on `N = 1..7`, ZERO graphs with a cycle are positive-definite, and the only positive-semidefinite graphs with cycles are the pure cycles `C_3..C_7` (`tilde A_2..tilde A_6`, `det = 0`).
- **P4 (`F_2` quadratic space and Arf invariant across ADE, `N = 1..10`):**
  - All `D_n` (`det = 4`) and all odd-rank `A_{2k-1}`, `E_7` (`det = 2`) have `rad(omega) != 0`, so ZERO real or quaternionic `2^{1+N}_{+-}` extraspecial lift.
  - Among even-rank nondegenerate ADE (`A_2, A_4, A_6, A_8, A_{10}, E_6, E_8`): `A_2, A_4, E_6` have `Arf = 1` (quaternionic), while `A_6, A_8, E_8` have `Arf = 0` (`SO(2^{N/2})`), and `A_{10}` has `Arf = 1`.
- **P5 (Minimal closure chain `(i)-(iv)`):**
  - Condition `(i)` alone (`pos-def` + `det = 1`) singles out `E_8`.
  - Conditions `(ii) + (iii)` (`Arf = 0` + tree affine extension `Gamma_aff` with `det = 0` and `U_{N+1} in <U_1..U_N>`) ALSO eliminate `A_6, A_8` (whose affine extension is a cycle, not a tree), `D_n`, `E_6`, `E_7`, singling out `E_8` uniquely.
  - Adding `(iv)` (`Gamma_hyp` has `det = -1`, `Arf = 0`, unique smallest Salem/Lehmer root `~1.1762808` among `N <= 10` Lorentzian trees) holds for `E_8 -> E_9 -> E_{10}` alone.
- **P6 (Orbifold Euler characteristic `chi(W)`):**
  - `chi(W(E_9)) = 0` exactly.
  - Because `E_{10}` acts on odd-dimensional hyperbolic space `H^9` with finite covolume / affine cusp `E_9`, we predict `chi(W(E_{10})) = 0` (to be checked directly by exact `Fraction` sum over all `1,024` subsets `J`).
- **P7 (Route 3: Binary codes `1, 0 -> H_8 -> E_8`):**
  - Exhaustively over `n = 1..8`, `0` doubly-even self-dual binary linear codes exist for `n = 1..7`; at `n = 8`, exactly `30` labeled codes exist, all in `1` `S_8`-orbit (`H_8`, `[8, 4, 4]`, `|Aut(H_8)| = 1344`, `16` codewords).
  - Type I (singly-even) self-dual codes exist already at `n = 2, 4, 6, 8`, confirming that self-duality alone does not select `n = 8`; doubly-even (`4 | wt(c)`, i.e. even lattice norm) is essential.
  - `L(H_8)` yields `240` norm-2 vectors (`16 + 224`), maps isometrically to Bourbaki `E_8` and `D_8 + S^+` (`112 + 128`), and inside `L(H_8) / 2 L(H_8)`, `H_8` and `2 Z^8 / 2 L(H_8)` provide canonical `16`-element structures with `112/128` `P_F`-type parity splits.

## Results (computed in `python3 sims/run1582/run.py`, 7.3s, saved in `results.json`)

1. **Part 1 (Clean-crystal `E_0..E_{10}` audit & 32 permutations):**
   - Exact determinants: `E_1..E_8` = `[2, 4, 6, 5, 4, 3, 2, 1]`, `E_9` = `0`, `E_{10}` = `-1`.
   - Storey root counts `E_0..E_8` = `[0, 2, 4, 8, 20, 40, 72, 126, 240]`, slab counts = `[2, 2, 4, 12, 20, 32, 54, 114]`.
   - Out of `40,320` node permutations of `E_8`, exactly `32` match the slab counts `[2, 2, 4, 12, 20, 32, 54, 114]`.
   - All `32` trace the exact same prefix Cartan isomorphism sequence `A_1 | A_1xA_1 | A_1xA_2 | A_4 | D_5 | E_6 | E_7 | E_8`.
   - Because `|Aut(E_8)| = 1` (no diagram automorphisms), all `32` permutations form `32` distinct nested subset chains AND `32` distinct ordered `8x8` Cartan matrices; ONLY `[1, 2, 3, 4, 5, 6, 7, 8]` gives the Bourbaki `E_8` Cartan matrix.
2. **Part 2 (Exhaustive tree & graph census, `N = 1..10`, plus `N = 11` trees & `N = 1..7` connected graphs):**
   - Tree counts `N = 1..11` match OEIS A000055: `[1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235]` (`201` trees for `N = 1..10`).
   - Connected graph counts `N = 1..7` match OEIS A001349: `[1, 1, 2, 6, 21, 112, 853]` (`996` graphs total; `971` contain cycles). Among all `971` cycle graphs for `N = 1..7`, `0` are positive-definite (`C > 0`), and `5` (`C_3..C_7 = tilde A_2..tilde A_6`) are affine (`det = 0, n_- = 0`).
   - Across all `201` trees (`N = 1..10`):
     - `20` positive-definite (`A_1..A_{10}`, `D_4..D_{10}`, `E_6, E_7, E_8`),
     - `9` affine (`tilde D_4..tilde D_9`, `tilde E_6, tilde E_7, E_9`),
     - `172` Lorentzian (`n_- = 1`), `0` degenerate Lorentzian, `0` higher-indefinite (`n_- >= 2`).
     - `2` unimodular (`|det C| = 1`) across all `201` (`N=1..10`) and `0` among `235` (`N=11`):
       - `E_8`: `N = 8`, `sig = (8, 0, 0)`, `det = +1`, elliptic (`h = 30`), `Arf = 0`, `chi(W) = 1/696729600`.
       - `E_{10}`: `N = 10`, `sig = (9, 0, 1)`, `det = -1`, hyperbolic (`lambda_max ~ 1.176280818260`, unique smallest among all `172` Lorentzian trees; degree-10 Lehmer polynomial), `Arf = 0`, `chi(W) = 0`.
     - `24` trees have nondegenerate `F_2` form (`rad(omega) = 0`); `9` have `Arf = 0` (`3` positive-definite: `A_6, A_8, E_8`; `6` Lorentzian including `E_{10}`); `15` have `Arf = 1`.
     - `16` trees have Serre orbifold Euler characteristic `chi(W) = 0` (`9` affine + `7` Lorentzian at `N = 6, 8, 10`). Only `E_{10}` has `chi(W) = 0` AND `det = -1`.
   - Closure chain `(i)-(iv)` across all `20` ADE trees (`N = 1..10`):
     - `(i)` (`det = 1`): `1` (`E_8` only).
     - `(ii)` (`N` even, `rad = 0`, `Arf = 0`): `3` (`A_6, A_8, E_8`).
     - `(iii)_any` (1-node affine extension, graph or cycle, keeping `U_{N+1}` in `SO(2^{N/2})`): `3` (`A_6, A_8, E_8`).
     - `(iii)_tree` (1-node *tree* affine extension keeping `U_{N+1}` in `SO(2^{N/2})`): `2` (`A_8` via attaching to node 3 or 6 -> `E_9`; and `E_8` via attaching to node 8 -> `E_9`).
     - `(iv)_tree_hyp` (`Gamma_aff -> Gamma_hyp` attaching to closing node with `det = -1`, `Arf = 0`): `1` (`E_8 -> E_9 -> E_{10}` only; `A_8 -> E_9 -> T(2,2,5)` fails with `det = -9` and `chi(W) = 41/696729600`).
3. **Part 3 (Route 3: Self-dual binary codes `n = 1..8 -> H_8 -> E_8`):**
   - Exhaustive counts `(total self-dual, Type I singly-even, Type II doubly-even)`:
     - `n = 1, 3, 5, 7`: `(0, 0, 0)`.
     - `n = 2`: `(1, 1, 0)`.
     - `n = 4`: `(3, 3, 0)`.
     - `n = 6`: `(15, 15, 0)`.
     - `n = 8`: `(135, 105, 30)`.
   - All `30` Type II (`wt mod 4 = 0`) codes at `n = 8` lie in a single `S_8` orbit (`8! / |Aut(H_8)| = 40320 / 1344 = 30`): the unique `[8, 4, 4]` extended Hamming code `H_8` (`1` wt-0, `14` wt-4, `1` wt-8).
   - `L(H_8) = {x in Z^8 : x mod 2 in H_8}` with `<x, y> = (x . y)/2` has `det = 1`, `240` norm-2 vectors (`16` of `(+-2, 0^7)` + `224` of `((+-1)^4, 0^4)`), and matches `e8.CARTAN` entry-by-entry on an explicit simple root basis.
   - Under explicit isometry to `D_8 + S^+`, the `16` roots map into `D_8` (`112`), and the `224` split `96` into `D_8` + `128` into `S^+` (`16 + 96 = 112`, `128`).
   - Inside `L(H_8) / 2 L(H_8) ~= E_8 / 2 E_8`:
     - `(2 Z^8) / 2 L(H_8)` is a `16`-element (`4D`) abelian `omega`-Lagrangian subspace (`8` with `q = 0`, `8` with `q = 1`, matching the `8+8` `q`-distribution of `F_8` and `G_8` in `TitsShift.lean`).
     - `H_8` maps injectively to `16` cosets (`2` with `q = 0`: `{0, 11111111}`; `14` with `q = 1`); `H_8` lifted as `{0,1}^8` vectors is NOT closed under `L`-addition mod `2L`, and its `F_2` XOR closure in `E_8 / 2 E_8` is the `128`-element hyperplane `all1^perp`, matching `c_PF^perp` (`CRY-294`) under `W(E_8)` equivalence (`all1_coset` splits the `240` roots `112` commuting / `128` anticommuting).

## Failed predictions and slips

- **Failed sub-prediction in P5:** Predicted that `(ii) + (iii)_tree` (`Arf = 0` + tree affine extension keeping `U_{N+1}` in `SO(2^{N/2})`) would exclude `A_8` and isolate `E_8`. **FALSE:** `A_8` admits `2` tree affine extensions (attaching a leaf to node 3 or 6 of `A_8`, forming `E_9 = tilde E_8`), so `A_8` passes `(ii) + (iii)_tree`. Only `(i)` (`det = 1`) or `(iv)` (`det(Gamma_hyp) = -det(Gamma) = -1`) excludes `A_8` (`det = 9`, `det_hyp = -9`).
- **Counting slip in lab notes setup:** Wrote `200` trees for `N = 1..10` in the setup text; exact sum `1+1+1+2+3+6+11+23+47+106 = 201`.
- **Coding slips caught and fixed during script development:**
  1. `bipartite_coloring` had `adj[v].add(u)` on a `list` (fixed to `.append(u)`).
  2. `poly_gcd` broke before updating `a, b = b, r` on zero remainder (fixed).
  3. `om8_mask` used logical `or` instead of bitwise `XOR`, initially misreporting `all1_coset` root split as `120 / 120` instead of `112 / 128` and `H8_radical_size` as `1` instead of `2`. Fixed to `^` and cross-checked against direct `pair_L(all1, r) % 2`.

## Limits

- Exhaustive graph enumeration covers all `201` trees for `N = 1..10`, `235` trees at `N = 11` (for unimodularity), and all `996` connected simple graphs for `N = 1..7`. Classification of ADE / affine / unimodular positive-definite simply-laced graphs for ALL `N >= 1` is proven by hand (standard cycle + branching + determinant proof), not by finite search above `N = 11`.
- Eigenvalue stretch approximations `lambda_max` use 55 steps of exact rational Sturm bisection (`~10^{-16}` bracket), while root count `> 1`, cyclotomic factorization (`m <= 60`), determinants, signatures, `Arf`, `chi(W)`, and `H_8 -> E_8` checks are 100% exact integers/Fractions.
- Nothing here is compared with measured physical values; physics terms (`spinor`, `chirality`, `matter`) denote structural shapes only.

