# D1 WhatForcesTheOrder: characterising the 8, the 32, and the outward order among all 256 orientations

Exploration; a lead, not a result. Exact integer / rational arithmetic (`sympy`, `numpy`, `fractions`); not Lean.

## Searched first
- `.venv/bin/python scripts/registry.py find order reflections 256 out from hub height` and `seen.py`: 88 records (`CRY-971`/run 1822, `CRY-255`, `CRY-968`, `CRY-973`), 15 lines.
- `.venv/bin/python scripts/registry.py find Coxeter length positive roots storey order 32 8` and `seen.py`: 337 records (`CRY-302`, `CRY-332`, `CRY-334`, `CRY-343`), 0 lines.
- Free check: `ls sims/batch8/WhatForcesTheOrder notes/batch8/WhatForcesTheOrder.md` — both free.

## Put-ins (count: 3)
1. E12 / affine E8 Cartan matrix and Bourbaki node order (`tower/e8.py`).
2. Definition of the tick as one product of the nine affine reflections `s_1..s_9` (all 256 acyclic orientations).
3. Choice of `E8` simple roots (`1..8`) and the seven seats (`E_1..E_7`) when examining the 8 and 32 subsets (`b` and the cuts).

## Tested
1. Enumerate all 256 orientations `bt = (A..H)` (`A=(4,3), B=(3,1), C=(4,2), D=(4,5), E=(5,6), F=(6,7), G=(7,8), H=(8,9)`, bit = 1 iff hub-side node applied first). Identify the `32` (`FGH = 111`), the `8` (`EFGH = 1111, C = D`), ours (`11111111`), its inverse (`00000000`), the **storey order** `1,2,3,4,5,6,7,8,9` and its reverse `9,8,7,6,5,4,3,2,1`, and bipartite orders.
2. **(a) Seat-free invariants across all 256**:
   - Coxeter length `ℓ(W)` in `W(E8)` (number of positive E8 roots made negative by `W`), and affine length `ℓ(c)` in `W(E9)` (`9` always).
   - `ht(b) = ∑ b_i` (in E8 simple-root coords), `|ht(b)|`, `||b||_1 = ∑ |b_i|`, `⟨b, ρ_{E8}⟩` (Wait: `⟨b, ρ_{E8}⟩ = ht(b)`? No: `ρ_{E8}` is the sum of fundamental weights `ω_i`, so `⟨α_i, ρ_{E8}⟩ = 1`, hence `⟨b, ρ_{E8}⟩ = ∑ b_i = ht(b)`? Check: `b` in simple-root coords vs `b` in weight coords! In simple-root coords `b = ∑ b_i α_i`, `<b, ρ_{E8}> = ∑ b_i` (`ht(b)`), whereas `ht` in weights is `⟨b, 2 ρ_{E8}⟩`! Let's compute BOTH `∑ b_i` (height in simple roots) and `∑ ⟨b, α_i⟩`!). Also check `ht(β_1)` where `c = t_{β_1} W`.
   - Graph-theoretic properties of the oriented affine E8 tree: number of sources, number of sinks, whether the hub (node 4) is the unique source (`11111111`) or unique sink (`00000000`), longest directed path, number of monotonic steps along the long arm `4..9`.
3. **(b) Fixing one tick `c` (`11111111`) and varying `(E8, seats)`**:
   - Under `U_o c U_o^{-1} = c_o` (`U_o ∈ W(E9)`), map `(E8, seats)` by `U_o^{-1}` to get the 256 configurations `(E8_o, seats_o)` for which the FIXED tick `c` acts as `c_o` acts on `(E8, seats)`.
   - Determine how many distinct `E8_o` sublattices and `(E8_o, seats_o)` configurations occur, how many belong to the 35 row cuts or are `W(E8)`/translation conjugates, and which belong to the `8` or `32` positions.

## Predictions (written BEFORE computing)
- **P1 (0.90)**: Because all 256 Coxeter elements `W_o` are conjugate in `W(E8)` (Carter/Bourbaki, tree), `ℓ(W_o)` is NOT constant (`9`? No, `W_o = s_θ c_{8, o}`, or wait: `ℓ(W_o)` varies over the 256!). Wait: our `c` has `b = (3, 6, 8, 15, 10, 6, 3, 1)` (`ht(b) = 52`, all entries `> 0`? Wait: in `b` = `Tvec`, ALL 8 entries are positive, so `||b||_1 = ht(b) = 52`!Wait: is `ht(b)` extremal among the 256?! Wait: `b` in `CRY-971` (storey order) was `(7, 9, 12, 15, 10, 6, 3, 1)` -> sum `= 63 > 52`!! So `52` is NOT the max `ht(b)` — check if `52` is minimal among positive `b`, or what!).
- **P2 (0.95)**: The **storey order** `1, 2, 3, 4, 5, 6, 7, 8, 9` has orientation bits `A=0, B=0, C=0, D=1, E=1, F=1, G=1, H=1` (`00011111`): inward on the 3 hub/branch edges `(4,3), (3,1), (4,2)` and outward along the long arm `4→5→6→7→8→9`! So it IS in the **`32`** (`FGH = 111`) and even has `EFGH = 1111`, **NOT in the `8`** (`C = 0 != D = 1`)! Its reverse `9..1` has bits `11100000` (`FGH = 000`), in neither the `32` nor the `8`.
- **P3 (0.95)**: What distinguishes **ours (`11111111`)** purely from the affine E8 diagram (with NO mention of seats!) is that **the hub (node 4, the unique degree-3 vertex) is the unique source** of the acyclic orientation (`sources = {4}`, `1` of `256`!). Wait: `00000000` (`c^{-1}`) has `{4}` as the unique **sink** (`1` of `256`). What about the `8` (`EFGH = 1111, C = D = 1` -> `**111111` or `**001111`? Wait: `C = D` means `C = D = 1` (4 orders) OR `C = D = 0` (4 orders)! Wait: check what `EFGH = 1111, C = D` means graphically: the entire long arm `4→5→6→7→8→9` is monotonic outward (`DEFGH` or `EFGH`), AND `(4,2)` has the same direction at the hub as `(4,5)`!).
- **P4 (0.90)**: For fixed tick `c`: since `U_o ∈ W(E9)` fixes `δ_1` and acts on `E8 + Z δ_1` as `t_{v_o} w_o` (`w_o ∈ W(E8)`), ALL 256 `E8_o` are `E8` **shifted along `δ_1` (`E8_o ⊂ E8 + Z δ_1`)** — specifically translates `t_{-v_o}(E8)` (NOT row-permutation cuts of the 35, except when `v_o` lands on one of the 4 translates `k = 0..3`!), while the 256 `seats_o` are `W(E9)` images (only `1` or a few in our 35 cuts!). Let's check exact counts!

## Outcome (verified after C12_np, Fraction readings, β_1 sign, & W(E8)-only conjugators)
- **P1 confirmed:** `ℓ(W_o)` varies from `49` to `63` (`ours = 55`); `ht(b) = 52` is neither max (`63` on storey `00011111`) nor min (`||b||_1` min is `7`, on `16` orientations). With consistent `t_v(y) = y - ⟨y, v⟩ δ_1` (`∑_{k=0}^{29} W^k β_1 = b`), `ht(β_1) ∈ [21, 29]` (`+29` on `128/256` including all `8`).
- **P2 confirmed:** Storey order `1..9` has bits `00011111` (`in_32 = True`, `in_8 = False`, `ht(b) = 63`), reading `(5/2, 3/2, 1/2, -1/2, -1/2, -1/2, -1/2)`.
- **P3 confirmed + sharpened:** `11111111` (`ours`) is the unique orientation (`1/256`) with `{4}` as sole source (`00000000` is the unique one with `{4}` as sole sink). Without seats, no tested numerical scalar (`ℓ(W)`, `ht(b)`, `|ht(b)|`, `||b||_1`, `ht(β_1)`, `num_sources`) isolates the `32` or the `8`. With exact `Fraction` seat readings, there are `48` distinct reading tuples (`16` integer × `8` + `32` half-integer × `4`); `(s, s-1, s-2, s-3, s-3, s-3, s-3)` for `s ∈ {-1/2, 1/2, 1, 2, 5/2, 7/2}` isolates all `32/256` (`FGH=111`), and `(1, 0, -1, -2, -2, -2, -2)` isolates all `8/256` (`EFGH=1111, C=D`, both `C=D=1` and `C=D=0`).
- **P4 confirmed + clarified:** Under BFS source-flip conjugators `U_o`, `3` distinct translates of `E8` (`239, 15, 2`) and `60` pairs appear as a BFS artifact. Under intrinsic `W(E8)`-only (`⟨s_1..s_8⟩`) conjugators, **`E8_o = E8` for `256/256`** (`1` distinct `E8_o`, `48` distinct `(E8_o, seats_o)` pairs), **`0/256`** match any of the other `34` cuts (`S != {4,5,6,7}`), and all `8` orientations in the `8`-set are conjugate inside `⟨s_1, s_3, s_4⟩` which fixes `E8` and all `7` seats pointwise (a single unchanged `(E8, seats)` placement).
