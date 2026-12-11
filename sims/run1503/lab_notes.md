# Run 1503 Lab Notes: Searching for three directions of space across E8, E10, E11, E12, and E13

Date: 28 Nov 2026
Scope: Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/wires.py`, `tower/days.py`). Pure Python (`python3`, exact integers and `Fraction`, no numpy/sympy). Runtime: 5.82s (`sims/run1503/results.json`).

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice (carried from the run brief):
1. "three directions space frame four nine eight": found CRY-128 (three appears in E8 only once a chosen four D4 is put in; 315 fours hold a given root; every E8-only property of a root spans 0, 1, 7, or 8, never 3), CRY-190 (machine's own shifts span rank 6), CRY-052 (four wires give 1 + 3), CRY-264/CRY-267 (around a place in E10 there are 8 nearest E8 directions, 9 plus signs, no 3 singled out).
2. "energy two seats label drift double cover Tits": found CRY-269, CRY-278, CRY-279.

Nothing yet systematically checks all the newer clean-crystal structures (the room A4, the 3 copies A3, the E8/E9 day-turn eigenspaces and 3 radii, the E10 place-mirror loop subspaces, the matter-sign frame `(0,1,0,0,1,0,0,0)`, and the A3 chain beside the web at E13) to see whether any unforced structure in E8 to E13 singles out 3 positive space directions.

## What is put in

- E8 in the tower's Bourbaki node order (`tower/e8.py`), closing node (node 9, `E9`), tenth node (node 10, `E10`), and nodes 11 to 13 (`E11` to `E13`) extending the long arm (`tower/stack.py` and `mirror-storey-by-storey.md`).
- Standard-model charge readings (`tower/charges.py`: `colour`, `weak`, `hyper_A`, `electric`, `bl3`) and sector/copy readings (`tower/standard_model.py`).
- Frame and wire definitions (`tower/wires.py`: `UP`, `all_frames`, `first_four`, `aligned`).
- Bipartite turn definitions (`tower/days.py` for E8 `T8`; `what-moves.md` for E9's `T9` and its E8 linear part `W`; and `T10`, `T11` on `E10`, `E11`).

## Predictions (written before running `run.py`)

1. **P1 (Candidate 1: SM orthogonal complements inside E8, the room A4 and copy-carriers A3):**
   - Orthogonal to `colour + weak` (`nodes 1..3`, rank 3): rank 5, 30 roots (`A5`, `e8.blind(3)`).
   - Orthogonal to `colour + weak + hyper_A`: identical to `storey 4` (`nodes 1..4`) complement `e8.blind(4)`, rank 4, 20 roots (`A4`, the room).
   - Orthogonal to `storey 5 (D5)` (`nodes 1..5`, rank 5): rank 3, 12 roots (`A3`, `e8.blind(5)`, the 12 `nocharge` copy-carriers), isomorphic to the 3D FCC lattice `D3` (12 nearest neighbours of square 2).
   - Orthogonal to the 5 linear forms `{colour_1, colour_3, weak, hyper_A, bl3}`: also rank 3, 12 roots (`A3`), specifically the `A3` on `{node 6, node 7, node 8}` (distinct from `blind(5)` inside the room `A4`).
   - Restricting E10 places `p(x)` to `x in A3` (`blind(5)`) gives shell counts at `h = 1, 2, 3, 4` of `12, 6, 24, 12` (3D FCC ball growth `O(r^3)` rather than 8D `O(r^8)`). However, `A3` (`blind(5)`) is NOT invariant under `T8` or `T9`'s E8 part `W` (even though `THETA` itself lies in `blind(5)`), and under SM readings it is internal copy-shuffling (`S_4` permuting the 4 copies of 16), not external space.

2. **P2 (Candidate 2: bipartite turn invariant subspaces and the three squared radii):**
   - `T8` (`days.turn`) has exact characteristic polynomial `Phi_30(t) = t^8 + t^7 - t^5 - t^4 - t^3 + t + 1` (irreducible of degree 8 over Q), splitting over R into four 2D rotation planes (`2 + 2 + 2 + 2`), with zero 1D or 3D invariant subspaces.
   - `W` (the E8 linear part of `T9` from `what-moves.md`, `G_8 * F_8 * s_THETA`) has exact characteristic polynomial `(t - 1)(t + 1)(t^2 + t + 1)(t^4 + t^3 + t^2 + t + 1) = Phi_1 * Phi_2 * Phi_3 * Phi_5` (factors of degrees `1, 1, 2, 4`), splitting over R into `1 + 1 + 2 + 2 + 2`, with zero 3D irreducible invariant subspaces. The three squared radii of `p` (`1/8, 2/9, 2/5`, sum `269/360`) sit in the 1D `-1`, 2D 3-fold, and 4D 5-fold subspaces respectively, not 3 space axes.
   - `T9` (on all 9 dimensions of E9) has `(t - 1)^2 * (t + 1) * Phi_3 * Phi_5` with a size-2 Jordan block at `t = 1`.
   - `T10` (10x10) has irreducible degree-10 charpoly (splitting over R as `1 + 1 + 2 + 2 + 2 + 2`), and `T11` (11x11) has `(t + 1)` times an irreducible degree-10 factor (`1 + 1 + 1 + 2 + 2 + 2 + 2`). Neither has any 3D irreducible real invariant subspace.

3. **P3 (Candidate 3: the unique matter-sign frame `(0, 1, 0, 0, 1, 0, 0, 0)` and the 3 aligned frames):**
   - Out of 135 frames of 8 orthogonal doubled wires, exactly 3 are `aligned` with `first_four` (`nodes 2..5`), one of which is `(0, 1, 0, 0, 1, 0, 0, 0)`.
   - The 8 orthogonal wire pairs of `(0, 1, 0, 0, 1, 0, 0, 0)` have exact Gram matrix `4 * I_8`, split `4 + 4` under `first_four` vs `second_four`, and split `3 + 3 + 1 + 1` under SM charges: 3 neutral room wires (`Q = 0, colour = (0,0), T3 = 0, Y = 0`), 3 coloured wires (`Q = +-2/3, T3 = 0, Y = +-2/3`), 1 wire with `Q = +-2` (`T3 = +-1, Y = +-1`), and 1 wire with `Q = 0` (`T3 = +-1, Y = -+1`).
   - The 3 neutral room wires lie inside the 4D room `A4`, leaving a 1D complement in `A4` generated by a vector of square 20.
   - Under `W(E8)`, the 135 frames form one single orbit, so `(0, 1, 0, 0, 1, 0, 0, 0)` is only singled out once the tower's node order (`n_2^2 n_5^2`) and SM copy convention are put in, and its `3 + 3 + 1 + 1` split relies on the put-in SM charge labels.

4. **P4 (Candidate 4: place-mirror loops and E10's small Lorentzian subspaces):**
   - For `u, w` in `E8.ROOTS`, orthogonal squares (`pair8(u, w) = 0`) span 3D Euclidean subspaces (`Gram det = 4`), while rhombi (`pair8(u, w) = +-1`) span 4D Lorentzian `(+, +, +, -)` subspaces (`Gram det = -3`).
   - There are exactly 1120 distinct 4D Lorentzian `(3+1)` subspaces passing through `p(0)` generated by nearest-neighbour rhombi (one per `A2` 2-plane in E8), all equivalent under `W(E8)`, so no canonical `(3+1)` slice is singled out.

5. **P5 (Candidate 5: the `A3` chain beside the web at E13):**
   - In `E13 = E10 + A3`, the signature is `(12, 0, 1)` (12 plus and 1 minus, not 3 plus and 1 minus), because all 9 plus directions of `E10` remain beside `A3`.
   - The chain mirrors `s_12, s_13` fix `y = (x, L, f)` and `k_1`, acting only as `W(A2)` (rank 2) on `(k_1, k_2, k_3)`. Thus `A3` at `E13` behaves as an internal rank-3 label (multiplicity `3` for light, `m_web = 2`, `m_web = 3`), not 3D external space.

## Results (computed, `sims/run1503/results.json`)

All five predictions P1 to P5 held cleanly:

1. **Candidate 1 (SM complements inside E8):**
   - `colour + weak` (`nodes 1..3`, rank 3) complement = `e8.blind(3)`: rank 5, 30 roots, Cartan det 6 (`A5`).
   - `colour + weak + hyper_A` complement = `e8.blind(4)` (`room`, matching `nodes 1..4`): rank 4, 20 roots, Cartan det 5 (`A4`). Note `dual(hyper_A) = (-1/3, -1/2, -2/3, -1, 0, 0, 0, 0)`.
   - `storey 5 (D5)` (`nodes 1..5`, rank 5) complement = `e8.blind(5)`: rank 3, 12 roots, Cartan det 4 (`A3`), simple roots `{node 7, node 8, -THETA}`, all 12 roots are `nocharge` copy-carriers. Their mirrors fix all 40 roots of `D5` pointwise and permute the 4 copies `LAB` as `S_4 = W(A3)`.
   - `{colour_1, colour_3, weak, hyper_A, bl3}` (5 linear forms, where `dual(bl3) = (4, 6, 8, 12, 12, 9, 6, 3)`) complement = `{node 6, node 7, node 8}`: rank 3, 12 roots, Cartan det 4 (`A3`), containing 6 `nu^c`/mirror `nu^c` (`matter`) and 6 `nocharge` copy-carriers, distinct from `blind(5)` inside the room `A4`.
   - `blind(5)` (`A3`) matches the 3D FCC lattice `D3 = {(z1, z2, z3) in Z^3 : z1+z2+z3 even}` via `node 7 -> (0,1,-1), node 8 -> (1,-1,0), -THETA -> (0,1,1)`. Restricting E10 places `p(x)` to `x in blind(5)` gives shell counts `h = 0..6`: `{0: 1, 1: 12, 2: 6, 3: 24, 4: 12, 5: 24, 6: 8}` (cumulative `1, 13, 19, 43, 55, 79, 87`).
   - `s_9` (reflection in `THETA`) preserves `blind(5)`, whereas `T8` (`days.turn`) and `W` (E8 part of `T9`) do NOT preserve `blind(5)`. `T_day = (1,0,0,3,0,2,0,1)` pairs to `[2, -3, -4, 6, -5]` with nodes 1..5 and `[-3, 2, -1]` with `A3` simple roots.
   - Verdict: **IN PART** (exact 3D FCC lattice left untouched by `D5`, but under SM readings it is internal copy-shuffling and is not preserved by `T8` or `W`).

2. **Candidate 2 (Bipartite turns and 3 radii):**
   - `T8` (`days.turn`): `charpoly = t^8 + t^7 - t^5 - t^4 - t^3 + t + 1 = Phi_30(t)`, real irreducible dims `[2, 2, 2, 2]`.
   - `W` (E8 linear part of `T9` on `L=0`, with drift `t_drift = (-2,-3,-4,-6,-5,-4,-3,-1)`): `charpoly = t^8 + 2t^7 + 2t^6 + t^5 - t^3 - 2t^2 - 2t - 1 = Phi_1 * Phi_2 * Phi_3 * Phi_5` (`(t-1)(t+1)(t^2+t+1)(t^4+t^3+t^2+t+1)`), Q-subspaces of dims `1 + 1 + 2 + 4`, real irreducible dims `[1, 1, 2, 2, 2]`.
   - `T9` (9x9 on `E9`): `charpoly = t^9 + t^8 - t^6 - t^5 - t^4 - t^3 + t + 1 = Phi_1^2 * Phi_2 * Phi_3 * Phi_5`, `rank(T9 - I) = 8`, `rank((T9 - I)^2) = 7` (size-2 Jordan block at `t = 1`), real dims `[1, 1, 1, 2, 2, 2]`.
   - `T10` (10x10 on `E10`): `charpoly = t^10 + t^9 - t^7 - t^6 - t^5 - t^4 - t^3 + t + 1`, no cyclotomic factors, 2 real roots (`lambda, 1/lambda`), real dims `[1, 1, 2, 2, 2, 2]`.
   - `T11` (11x11 on `E11`): `charpoly = (t + 1)(t^10 - t^7 - t^5 - t^3 + 1)`, real dims `[1, 1, 1, 2, 2, 2, 2]`.
   - Centre line point `p_centre` (node pairings `[0, -1/20, -1/15, 0, -1/12, 0, -1/20, 0]`) has squared radii `1/8` in `Phi_2` (1D), `2/9` in `Phi_3` (2D), `2/5` in `Phi_5` (4D), summing to `269/360`.
   - Verdict: **NO** (zero 3D irreducible invariant subspaces in `T8`, `W`, `T9`, `T10`, `T11`; the 3 radii sit in dimensions `1, 2, 4`, not 3 space axes).

3. **Candidate 3 (Matter-sign frame `(0, 1, 0, 0, 1, 0, 0, 0)` and 3 aligned frames):**
   - 135 frames total; 3 are `aligned` with `first_four` (`nodes 2..5`): `(0,0,1,0,1,0,0,0)`, `(0,1,1,0,0,0,0,0)` (`wires.UP`), and `(0,1,0,0,1,0,0,0)` (unique matter-sign coset among all 255 nonzero mod-2 classes).
   - Both `(0,0,1,0,1,0,0,0)` and `(0,1,1,0,0,0,0,0)` have `4 + 4` under `first_four / second_four`, and all 8 wires carry colour (`SM profile: colour 8`).
   - Only `(0,1,0,0,1,0,0,0)` splits `4 + 4` (`first_four / second_four`) AND `3 + 3 + 1 + 1` under SM charges:
     - 3 neutral room wires (all in `second_four`, `col=[0,0], T3=0, Y=0, Q=0, bl3=3`): `[2,3,4,6,5,4,2,0]`, `[2,3,4,6,5,4,2,2]`, `[2,3,4,6,5,4,4,2]`. All 3 lie inside `blind(5)` (`A3` copy-carriers!), spanning `blind(5)` orthogonally (`4 * I_3`). Their 1D orthogonal complement inside `room A4` is `(2, 3, 4, 6, 5, 0, 0, 0)` of square `20`.
     - 3 coloured wires (`T3=0, Y=-2/3, Q=-2/3, bl3=-1`): `[0,1,0,2,1,0,0,0]` (`col=[0,-2]`, `f4`), `[0,1,2,2,1,0,0,0]` (`col=[-2,2]`, `f4`), `[2,1,2,2,1,0,0,0]` (`col=[2,0]`, `s4`).
     - 1 weak/hypercharge `Q = +-2` wire (`col=[0,0], T3=1, Y=1, Q=2, bl3=3`, `f4`): `[0,1,0,0,1,0,0,0]`.
     - 1 weak/hypercharge `Q = 0` wire (`col=[0,0], T3=1, Y=-1, Q=0, bl3=-3`, `f4`): `[0,1,0,0,-1,0,0,0]`.
   - `W(E8)` acts transitively on all 135 frames (`orbit = 135`). The stabilizer of `(0,1,0,0,1,0,0,0)` among simple mirrors is `{s_1, s_2, s_3, s_4, s_5, s_7, s_8}` (all except `s_6`) and all 3 `A3` mirrors of `blind(5)`. Neither `T8` (sends it to `(0,1,0,0,0,1,1,0)`) nor `W(T9)` (sends it to `(0,1,0,0,1,1,0,0)`) preserves it.
   - Verdict: **IN PART** (clean `3 + 3 + 1 + 1` wire split whose 3 neutral wires are an orthogonal basis of `blind(5)` `A3`, but the frame is 1 of 135 `W(E8)`-equivalent frames selected by nodes 2, 5 and SM charge readings).

4. **Candidate 4 (Place-mirror loops and E10 `(3+1)` Lorentzian slices):**
   - 26,880 ordered `d=2` rhombus pairs (`pair8 = +-1`) span **1120** distinct 4D Lorentzian `(3, 0, 1)` slices through `p(0)` (Gram det `-3`), all forming a single `W(E8)` orbit (`1120 of 1120`).
   - 30,240 ordered `d=2` square pairs (`pair8 = 0`) span **3780** distinct 3D Euclidean `(3, 0, 0)` slices through `p(0)` (Gram det `4`).
   - Verdict: **NO** (1120 equivalent `(3+1)` slices, none singled out).

5. **Candidate 5 (`A3` chain beside the web at E13 `5/13`):**
   - `det(C13) = -4`, exact inertia `(12, 0, 1)` (12 plus, 1 minus; web retains 9 plus and 1 minus beside `A3`'s 3 plus).
   - `A3` vector counts at squares `0, 2, 4, 6, 8, 10`: `{0: 1, 2: 12, 4: 6, 6: 24, 8: 12, 10: 24}`.
   - `s_12, s_13` fix `(x, L, f)` and `k_1`, acting only as rank-2 `W(A2)` on `(k_2, k_3)`, while `s_11` couples `(L, f, k_1)`.
   - Verdict: **NO** (`E13` has 12 plus and 1 minus, not 3 plus and 1 minus; `A3` behaves as an internal rank-3 label).

## Failed predictions and slips

- **No prediction failed.** All five predictions (P1 through P5) held as stated.
- **Slips (fixed during development of `run.py`):**
  1. Initial `d3_basis` in Candidate 1 put `(1, -1, 0)` first instead of middle (`[(1,-1,0), (0,1,-1), (0,1,1)]`), failing `assert G_d3 == G_a3`. Fixed by reordering `d3_basis = [(0,1,-1), (1,-1,0), (0,1,1)]`.
  2. Initial Candidate 4 ran 4x10 Fraction `rref` on all 57,600 root pairs and took >15s. Replaced with exact integer Plucker keys for the 2-planes first, followed by full 4x10 Fraction `row_basis` verification on all 1120 rhombus and 3780 square representatives (total runtime 5.82s).
- **Surprise (consistent with P1 and P3):**
  - The 3 neutral room wires of the unique matter-sign frame `(0,1,0,0,1,0,0,0)` (Candidate 3) are NOT merely arbitrary vectors in the 4D room `A4`: all 3 lie inside `blind(5)` (`A3` copy-carriers, Candidate 1), forming an orthogonal basis of `A3`, whereas neither of the other two `aligned` frames contains a single room wire or weak-only wire (all 8 wires in both other aligned frames carry colour).

## Limits

- Irreducibility of the degree-10 Salem polynomials (`T10`, `T11`) was checked up to cyclotomic divisors `Phi_k` (`k <= 60`) and Sturm real-root counts (`2` real roots each), not with a full Galois/factorization over `Z[t]`; regardless, over `R` every orthogonal/Lorentzian matrix decomposes into 1D and 2D irreducible invariant subspaces, never 3D.
- Candidate 4 checked minimal nearest-neighbour `d=2` rhombi and squares around `p(0)`; larger `d >= 4` loops also span E8 2-planes plus `{e_L, e_f}` and remain `W(E8)`-equivalent.
- All standard-model names and charge assignments are PUT IN conventions (`tower/charges.py`, `tower/standard_model.py`); physics comparisons are shape, not a result.
