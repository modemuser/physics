# Run 1418: Level-two nets by standard-model name, the 135 light half-points, and the second kinds of inside vectors

Date: 28 Nov 2026
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `tower/wires.py`). Pure Python (`python3`), exact integers and Fractions.

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice (recorded from coordinator search):
1. `"level two net second kind inside vector body size"`: found CRY-266, CRY-270 (`notes/atlas-stack-web/levels-two-and-three.md`: 120 level-two nets one per chi, 135 light half-points including one mod-2 class separating the 128 roots of the eight copies of sixteen from the 112 outside), CRY-272 (`notes/atlas-stack-web/inside-vectors.md`: at level one body size does not see the particle name; multiple kinds start at level two: m=2 has (240,240) and (336,144), m=3 has (240,240) and (456,132), m=4 has three kinds).
2. `"commutator noncommuting sign exchange spin half loop curvature"`: found CRY-271 (quantum read-off) and old-map records.

Nothing yet classifies the 120 level-two nets (full adjacency matrix across standard-model classes and within/between copies) or the second kinds of inside vectors by standard-model name, or classifies all 135 light half-points (and 120 root cosets) by how their mod-2 pairing splits the 240 roots across standard-model sectors. Run folder `sims/run1418/` verified free.

## What is put in

- E8 with Bourbaki node order (`tower/e8.py`), closing node 9 on node 8, tenth node 10 on node 9 (`tower/stack.py`).
- Web coordinates `(x, L, f)` where `x = xpart(v)` (8 whole E8 node coefficients), `L = level(v) = v[9]`, `f = frame10(v) = v[8] - v[9]`.
- Half-square `h(x) = pair8(x, x) // 2`. Square of `(x, L, f)` is `2*h(x) - 2*L*f = -2*m_web`, where `m_web = L*f - h(x)`.
- Standard-model naming of the 240 E8 roots (`tower/standard_model.py`, `tower/charges.py`):
  - `colour` (6 roots, 3 chi), `weak` (2 roots, 1 chi), `leptoquark` / slab 4 (12 roots, 6 chi), `slab5` (20 roots, 10 chi), `matter` (128 roots = 4 copies x 16 + 4 mirrors x 16 = 64 chi: 16 per copy), `weakpair` / Higgs-shaped (24 roots, 12 chi), `coltrip` / triplets of the tens (36 roots, 18 chi), `nocharge` / copy-to-copy carriers (12 roots, 6 chi).
  - Read-off labels (`colour`, `weak T3`, `hypercharge Y`, `electric charge Q`, `copy triple`, `hub`) are linear on `x`.

## Predictions (written before running run.py)

1. **P1 (120 nets and copy-to-copy adjacency).** Every pair `{r, -r}` lies in one of 11 standard-model chi classes (`colour` 3, `weak` 1, `slab4` 6, `slab5` 10, `copy1` 16, `copy2` 16, `copy3` 16, `copy4` 16, `weakpair` 12, `coltrip` 18, `copy_carriers` 6; total 120). Each net has 56 neighbour nets (`|pair(r1, r2)| == 1`) and 63 orthogonal nets. Within a single copy of 16, two nets of the **same** copy DO touch: specifically, in the five-sign representation of one copy, 10 pairs out of 15 other roots differ in 2 signs (pairing +1) and 5 differ in 4 signs (pairing 0), so each matter net touches **10** other nets of its own copy, and **6** nets in each of the other 3 copies (total 28 matter neighbours: 22 in copies 1-3 + 6 in copy 4 for copies 1-3).
2. **P2 (Quark vs lepton and doublet vs singlet sub-profiles inside a copy).** Within each copy, the 16 nets split by their 56 neighbours into 4 sub-profiles according to `(coloured vs colourless) x (weak doublet vs weak singlet)`: quarks (`u, d, u^c, d^c`) each touch 2 colour chi while leptons (`nu, e, e^c, nu^c`) touch 0 colour chi; weak doublets (`u, d, nu, e`) touch the 1 weak chi and 3 slab-4 chi while weak singlets (`u^c, d^c, e^c, nu^c`) touch 0 weak and 0 slab-4.
3. **P3 (The 135 light half-points and the special matter-sign coset).** The 2160 vectors of square 4 (`h = 2`) partition into exactly 135 cosets of `2*E8` of size 16 each (8 opposite pairs). Each of the 135 light cosets splits the 240 roots mod 2 as 128 odd + 112 even; each of the 120 root cosets splits them as 112 odd + 128 even. Exactly one of all 255 nonzero cosets (the special light coset found in CRY-270) has its 128 odd roots equal to the 128 matter roots (all 8 copies of 16) and its 112 even roots equal to the 112 non-matter roots.
4. **P4 (Other mod-2 splits across standard-model sectors).** Among the remaining 134 light cosets and 120 root cosets, NO other coset cleanly separates a single copy or cleanly isolates all quarks from all leptons, though the weak root coset cleanly separates all weak doublets (`2*T3 = +-1`) from all weak singlets and weak triplets (`2*T3 = 0, +-2`). Predict no light coset cleanly separates quarks from leptons or copies 1-3 from copy 4.
5. **P5 (m = 2 second kind `(x_h2, 2, 2)`).** Regardless of which `x_h2` (`h = 2`, square 4) is chosen (charge-2 pair, meson pair, diquark pair, neutral carrier pair, or vector from the special matter-sign coset), EVERY `(x_h2, 2, 2)` has exact decomposition count `336 = 112 (0+2) + 224 (1+1)` (and 0 negative-level pairs) and exact orthogonal root count `144 = 112 (L=0) + 16 (L=1) + 16 (L=-1)`.
6. **P6 (m = 3 second kind `(r, 2, 2)`).** Regardless of which root `r` of E8 is chosen (copy-1 electron, copy-1 up quark, gluon, weak W, Higgs-shaped, copy carrier), EVERY `(r, 2, 2)` has exact decomposition count `456 = 112 (0+2) + 344 (1+1)` and exact orthogonal root count `132`.
7. **P7 (m = 4 all three kinds).** Square `-8` (`m = 4`) inside vectors have three exact invariant classes:
   - `(0, 1, 4)`: `(240 pairs, 240 orth)` (all `0+1`).
   - `(0, 2, 2)`: `(1320 pairs, 242 orth)` (`240` `0+2` + `1080` `1+1`; `240` `L=0` + `1` `L=1` + `1` `L=-1` orth).
   - `(x_h2, 2, 3)` (and `(x_h2, 3, 2)`): `(624 pairs, 112 orth)` (`112` `0+2` + `512` `1+1` at `L=2`; `112` `L=0` orth).
8. **P8 (Standard-model dependence of the inside decompositions).** While total counts (`336, 144`, `456, 132`, `624, 112`) are completely blind to the standard-model name of `x`, which standard-model species appear in the `112` `0+2` stack roots (and in the `1+1` pairs and orthogonal roots) DOES depend on `x`:
   - For `(x_h2, 2, 2)` and `(x_h2, 2, 3)`, the 112 stack roots in `0+2` (and 112 orthogonal stack roots) are the 112 roots pairing EVENLY with `x_h2`. When `x_h2` lies in the special matter-sign coset, 0 of those 112 stack roots are matter roots (all 112 are non-matter).
   - For `(r, 2, 2)`, the 112 stack roots in `0+2` are the 112 roots pairing to `+-1` with `r` (`56` at `f1=2` with `pair=+1`, `56` at `f1=1` with `pair=-1`).

## Results (computed in `sims/run1418/run.py`, 4.381s, saved to `results.json`)

- **E8 shells (`h = 0..7`)**: `[1, 240, 2160, 6720, 17520, 30240, 60480, 82560]` (exact match).
- **Part 1 (120 level-two nets)**:
  - Class counts: `colour: 3, weak: 1, slab4: 6, slab5: 10, copy_1..4: 16 each (64 total), weakpair: 12, coltrip: 18, copy_carriers: 6`.
  - Every copy net (`copy_1..copy_4`) touches **10** nets of its own copy (`pair = +1` for all 80 intra-copy pairs, `pair = 0` for the remaining 40 intra-copy pairs) and **6** nets in each of the other 3 copies (`16` at `+1`, `80` at `-1`, `160` at `0` for `sixteen` representatives between any two distinct copies).
  - Inside each copy, there are **6** distinct neighbour profiles (not 4): `u/d` (6), `u^c` (3), `d^c` (3), `nu/e` (2), `e^c` (1), `nu^c` (1). Across all 6, the counts in `(copy_own, copy_other_each, weakpair, coltrip, copy_carriers)` are fixed at `(10, 6, 6, 9, 3)`, and `(colour, weak, slab4, slab5)` always sum to `10` (the 10 storey-5 neighbours): `u/d: (2,1,3,4)`, `u^c: (2,0,4,4)`, `d^c: (2,0,2,6)`, `nu/e: (0,1,3,6)`, `e^c: (0,0,6,4)`, `nu^c: (0,0,0,10)`.
  - Each of the 6 `copy_carriers` touches all 16 nets of two copies and 0 of the other two, plus `weakpair: 8, coltrip: 12, copy_carriers: 4`.
  - Triangles: **1120** root-sum triangles (`r_i +- r_j +- r_k = 0`, 1 per edge, 28 per net, 49 distinct SM-triple types), plus **30240** orthogonal-sum graph triangles (`|pair| = 1` for all three pairs with third side orthogonal to the sum of the first two; **31360** graph triangles total).
- **Part 2 (135 light cosets and 120 root cosets mod 2)**:
  - All 135 light cosets have size 16 (8 opposite pairs) and split the 240 roots as `128 odd + 112 even` across **30** distinct sector signatures.
  - Only **1** of the 135 (`key = [0, 1, 0, 0, 1, 0, 0, 0]`, one of the 3 light cosets whose 8 wire lines are `aligned` with `first_four` of nodes 2..5, and NOT the standard `wires.UP` coset `[0, 1, 1, 0, 0, 0, 0, 0]`) gives an exact binary sector cut: `128 matter (odd)` vs `112 non-matter (even)`.
  - The 8 opposite pairs of square 4 in this special coset are: 3 room/copy-carrier pairs (`copy = [-4,-4,-2], [-4,-2,-2], [-4,-2,0]`, `Q = 0`, `hub = -6`), 3 colour-triplet pairs (`Y = Q = 2/3`, `hub = -2`), 1 weak-triplet `Q = -2` pair (`T3 = -1, Y = -1, hub = 0`), and 1 weak-triplet `Q = 0` pair (`T3 = -1, Y = 1, hub = 0`). Each is a sum of orthogonal roots in 14 ordered ways, NONE of them `matter + matter`.
  - All 120 root cosets split the 240 roots as `112 odd + 128 even` across **35** distinct sector signatures. Exactly **1** root coset (`weak`) gives an exact binary cut across all 240 roots: `112 weak doublets (odd)` vs `128 weak singlets/triplets (even)`. In addition: the 6 `copy_carriers` root cosets put two copies (`32+32=64`) all-odd and the other two copies (`0+0`) plus `colour, weak, slab4, slab5` all-even; the 3 `colour` and 3 `slab5` root cosets with `weakpair=0` put all 32 matter leptons all-even (along with other roots); 2 `slab5` cosets (`coltrip=0, copy_carriers=0`) put all 64 matter weak doublets all-even.
- **Part 3 (Inside vectors `m = 2, 3, 4`)**:
  - `m = 2`: `(0, 1, 2)` gives `(240, 240)`; all 6 named `(x_h2, 2, 2)` cases give exact `(336, 144)` with `0+2: 112, 1+1: 224` (`h` pairs `1+3: 84, 2+2: 140`) and `orth: -1: 16, 0: 112, +1: 16`.
  - `m = 3`: `(0, 1, 3)` gives `(240, 240)`; all 6 named `(r, 2, 2)` cases give exact `(456, 132)` with `0+2: 112, 1+1: 344` (`h` pairs `1+3: 56, 2+2: 288`) and `orth: -1: 2, 0: 128, +1: 2`.
  - `m = 4`: `(0, 1, 4)` and `(0, 4, 1)` give `(240, 240)`; `(0, 2, 2)` gives `(1320, 242)` (`0+2: 240, 1+1: 1080` all `2+2`; `orth: -1: 1, 0: 240, +1: 1`); all 6 named `(x_h2, 2, 3)` cases as well as `(x_h2, 3, 2)` and `(x_h4_non2r, 2, 4)` give `(624, 112)` (`0+2: 112, 1+1: 512` with `1+4: 64, 2+3: 448` at `L=2`; `0+3: 78, 1+2: 546` and `orth: -1: 14, 0: 84, +1: 14` at `L=3`).
  - SM dependence: total counts are completely invariant within each orbit, whereas the SM species inside `0+2` (112 stack roots), `L=0` orthogonal stack roots (`112` or `128`), and the `h=1` root-place members of `1+1` (`84` pairs for `m=2`, `56` pairs for `m=3`, `64` pairs for `m=4`) vary sharply with the coset/SM class of `x`: e.g., `special_matter_sign_coset` and `neutral_copy_carrier_pair` have **0** matter roots in their `112` `0+2` stack roots, `84` `1+3` root places, and `112` orthogonal stack roots, whereas `meson_d1_dc1` and `diquark_u1_d1` have **64** matter roots (`0` `copy_1` in their `84` `1+3` root places!), and `charge2_lepton_pair` has **56** matter roots (`20` `copy_1`, `12` each `copy_2..4`).

## Failed predictions and slips

- **P2 failed in part.** Predicted 4 neighbour profiles inside a copy (`weak singlets` touching `0` `slab4` roots). In fact, there are **6** profiles: weak singlets `u^c`, `d^c`, `e^c`, `nu^c` touch `4, 2, 6, 0` `slab4` roots respectively (`slab4 + slab5 + colour + weak = 10` for every member).
- **Slip 1 (triangles).** The first draft of `run.py` asserted `total_graph_triangles == 1120`, confusing the `1120` root-sum triangles (`r_i +- r_j +- r_k = 0`) with all graph triangles (`31360 = 1120 + 30240`). Fixed in `run.py` before final run.
- **Slip 2 (orthogonal charge-2 and meson choices).** Initial choice `e^c (copy 1) + e^c (copy 2)` had `pair = 1` (not orthogonal), and `u (copy 1) + mirror u (copy 2)` was not orthogonal with `Q = 0`; replaced by `e^c (copy 1) + weak W+` (`Q = 2`, `h = 2`) and `d + d^c` of copy 1 (`Q = 0`, `colour = (0,0)`, `h = 2`), and renamed the key from `meson_u1_ubar2` to `meson_d1_dc1`.
- **Unexpected finding (not predicted).** Two orthogonal `nocharge` copy-carriers (`neutral_copy_carrier_pair`) automatically landed inside the unique special matter-sign coset! (So we added `gauge_carrier_pair` = gluon + weak W as a non-special carrier example.) Also, for `m = 2` (`(x_h2, 2, 2)`), the multiset of SM classes of the 112 level-2 nets in `0+2` ALWAYS matches the multiset of SM classes of the 112 stack roots in `0+2` across all 135 cosets (because `a -> (x - a) mod 2` is an involution on the 56 even chi). Also, the `84` (`m=2`) and `56` (`m=3`) `h=1` root places in `1+1` are the exact same E8 roots as the `f1 = 1` slice of `0+2`.

## Limits

- Exact counts only; one round, not yet read by a hostile reader.
- The `1+1` decomposition at `m = 4` (`(x_h2, 2, 3)`) splits `64 (1+4) + 448 (2+3)`; only the `0+2` stack roots and `L=0` orthogonal stack roots were broken down by SM name for all 6 `m=4` cases (the `1+1` `1+4` root places follow the `64` roots with `pair(x_h2, a) = +-1`? Wait: `h(x_h2 - x1) = 2 + 1 - pair(x_h2, x1) = 4 => pair(x_h2, x1) = -1`, which is `64` roots!).
- Standard-model naming relies on `tower/standard_model.py` (`hyper_A` reading).
