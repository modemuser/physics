# Lab notes: Run 1554 (Wave 16A: Exact Clean-Crystal Dimensionless Invariants and Steinberg Euler Ladder)

Date: 28 Nov 2026
Status: Completed (`11.568s`, Python `3.9.6`, `sims/run1554/results.json`).

## Searched first (carried from coordinator)
- Coordinator pre-run searches: `0` records.
- Builds on clean-crystal records: `CRY-318` (run 1532), `CRY-321` (run 1534), `CRY-324` (Lean `HalfDayWeakpair.lean`), `CRY-337` (run 1549), `CRY-339` (run 1550), `CRY-343` (Lean `WeilMatterO8C.lean`), and the Place 6 rung `"names: physical constants"` (`CRY-152, CRY-344..358`).
- Clean crystal modules and reference scripts used: `tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/sixteen.py`, `tower/standard_model.py`, `tower/wires.py`, plus exact builders in `sims/run1512/run.py`, `sims/run1534/run.py`, `sims/run1549/run.py`, and `sims/run1550/run.py`.
- Strict rules: pure Python 3.9.6 stdlib only (`int`, `Fraction`, `Decimal`, `math`, `json`), zero long dashes, zero fitting or tuning against experimental measurements.

## What is put in
1. **Tower's own definitions (`tower/` and clean crystal):**
   - `E_8` Bourbaki node order `1..8`, `E_9` closing node `9` (the ninth mirror, where the flat stack `E_9` meets `E_8`), and `E_N` tail `10..N` (`stack.C10`, `build_cN`).
   - Charge linear forms (`tower/charges.py`): `weak` (`T_3 = v[1] - v[3]/2`), `hyper_A` (`Y_A = v[4] - 5*v[3]/6`), `electric` (`Q = T_3 + Y_A`), `bl3/3` (`B - L = v[4] - 2*v[3]/3`), `Z_GUT = (5*T_3 - 3*Y_A)/8 = (5*v[1] - 3*v[4])/8`, and `colour` (`c1, c2 = pair(v, node 1), pair(v, node 3)`). Physics names (`T_3`, `Y_A`, `Q`, `B - L`, `Z_GUT`, `colour`, `quark`, `lepton`, `up`, `down`, `generation`, `Koide`, `orbifold Euler`) are **shape, not a result** (put-in readings).
   - Matter parity `P_F = (-1)^{v[5]}` (`64` positive matter roots with `v[5]` odd, `56` positive gauge roots with `v[5]` even), four matter copies `C_1=(1,0,0), C_2=(1,1,0), C_3=(1,1,1), C_4=(-3,-2,-1)` (`16` roots each) and their four mirrors, and `16D` Basis B `hatT(r)` matrices (`sims/run1512/run.py`).
   - Turning pockets `E_{13}` (`V_8`, 4D), `E_{18}` (`V_{12}`, 4D), `E_{25}` (`V_{18}`, 6D), `E_{38}` (`V_{30}`, 8D) (`sims/run1534/run.py`).
2. **Textbook mathematics:**
   - Lie-algebra representation dimensions and trace normalizations (`SU(5) subset SO(10) subset E_8`), spherical `t`-designs on `E_8` roots, `SU(3)` Cartan basis `(c1/2, (c1 + 2*c2)/(2*sqrt(3)))` with Casimir `(c1^2 + c1*c2 + c2^2)/3`.
   - Steinberg Poincare series recursion for Coxeter groups, orbifold Euler characteristic `F_N(1) = sum_{J finite} (-1)^{|J|} / |W_J|` and rational specialization `1 / W(1)` at `t = 1`, cyclotomic polynomials `Phi_m`, Lehmer's polynomial, and the Plastic number `rho` (`x^3 - x - 1 = 0`).
   - Koide functional `Q(a, b, c) = (a + b + c) / (sqrt(a) + sqrt(b) + sqrt(c))^2`.

## Predictions (stated before running)
- **P1a (Charge traces & pocket projections):**
  1. Exact `Fraction` charge traces on `248`, `16` (each copy `C_1..C_4`), `56` positive gauge, and `64` positive matter give textbook ratios `Tr(T_3^2)/Tr(Q^2) = 3/8`, `Tr(Y_A^2)/Tr(T_3^2) = 5/3`, `Tr(Z_GUT^2)/Tr(Q^2) = 15/64`, and `Tr(T_3^2)/Tr((T_3^c)^2) = 1`, whereas `B - L` and individual `E_8` slabs / `D_5 x A_4` slices distinguish `C_1..C_3` (`l=1`) from `C_4` (`l=3`).
  2. Exact pocket projections onto `E_{13}`, `E_{18}`, `E_{25}`, and `E_{38}` yield exact rational centroid Gram matrices, subspace principal-angle cosines, `C_4` vs `C_{1..3}` norm ratios, and quark/lepton and up/down ratios. In `E_{13}`, copy norms `(5/7, 5/7, 5/7, 11/7)` hold across all `256` cuts (`C_4 / C_{1..3} = 11/5`), while `E_{18}, E_{25}, E_{38}` vary across cuts.
- **P1b (Steinberg Euler ladder `N = 8..38`):**
  Evaluating `1 / W_{E_N}(1)` from `sims/run1549/run.py`'s factored `O(N^2)` Steinberg Poincare series gives exact reduced `Fraction`s (`1 / 696,729,600` at `E_8`, `0` at `E_9`, exact nonzero rationals for `E_{10..38}`). Also predicted `1 / W_{E_{10}}(1) = - F_{10}(1)` (nonzero) and that `1 / W_{E_N}(1)` and `F_N(1)` would differ for `N >= 11`.
- **P1c (`16D` Weil, `Delta_4`, `E_{10}`, and Koide spectrum):**
  1. `(G_0^+)^T G_0^+` (`Tr = 384`) and `(G_0^-)^T G_0^-` (`Tr = 512`) each have exact squared quartic charpolys `(x - 32)^2 * p_3(x)^2` where `p_3^+(x)` and `p_3^-(x)` are irreducible cubics over `Z`.
  2. Evaluating `Q(a, b, c)` across all canonical 3-element positive triples (copy means, species means, `G_0^+`/`G_0^-` eigenvalues, `E_{10}` spectral constants) identifies the exact clean-crystal dimensionless spectrum with zero tuning.

## Results (verified against `sims/run1554/results.json`)
- **Part 1 (`0.18s`, `computed`):**
  - Dual weight square norms in `E_8`: `w_{T3}^2 = 1/2`, `w_{YA}^2 = 5/6`, `w_Q^2 = 4/3`, `w_{BL}^2 = 4/3`, `w_Z^2 = 5/16`.
  - Textbook ratios `Tr(T_3^2)/Tr(Q^2) = 3/8`, `Tr(Y_A^2)/Tr(T_3^2) = 5/3`, `Tr(Z_GUT^2)/Tr(Q^2) = 15/64`, `Tr(T_3^2)/Tr((T_3^c)^2) = 1` hold identically across `248` (`80` for `Tr(Q^2)`), `120` pos (`40`), `56` gauge (`56/3`), `64` matter (`64/3`), and every single copy `C_1..C_4` and mirror (`16/3`).
  - Tower-specific `B - L` split: on `248` (`80`), `120` (`40`), `56` (`56/3`), `64` (`64/3`), `Tr((B-L)^2)/Tr(Q^2) = 1` (`8/3` over `T_3^2`), whereas on `C_1..C_3` `Tr((B-L)^2) = 10/3` (`5/8` of `Tr(Q^2)`), and on `C_4` `Tr((B-L)^2) = 34/3` (`17/8` of `Tr(Q^2)`). Note: `(10/3)*3 + (34/3) = 64/3`!
  - `E_8` slabs `1..8`: counts `2, 2, 4, 12, 20, 32, 54, 114` (cumulative `2, 4, 8, 20, 40, 72, 126, 240`). Ratios `Tr(T_3^2)/Tr(Q^2)` are `1` (slab 2), `9/34` (slab 4), and `3/8` on all slabs `5..8`, while `Tr((B-L)^2)/Tr(Q^2)` climbs across `0, 8/17, 1/2, 5/8, 7/8, 25/16`.
  - `D_5 x A_4` (`l = 0..5`): total root-space dims `30, 80, 100, 160, 270, 528` (`P_F = (-1)^l` 100% pure); `E_8` 120-root slice across `l = 0..4` is `23, 48, 30, 16, 3` (`48 : 16 = 3 : 1` for `C_1..C_3` vs `-C_4`).
- **Part 2 (`3.77s`, `computed`):**
  - Sum of all `64` matter roots in `E_8` is `(0,0,0,0,0,0,0,0)`, forcing `mu_1 + mu_2 + mu_3 + mu_4 = 0` identically in every pocket and every cut.
  - `E_{13}` (`V_8`, 4D, `det = 196`): across ALL `256` `E_9` cuts, `copy_mean_sq = (5/7, 5/7, 5/7, 11/7)` (`C_4 / C_{1..3} = 11/5`), `copy_centroid_sq = (2/7, 2/7, 2/7, 8/7)` (`C_4 / C_{1..3} = 4`), `pooled q/l = 41/33` (`4/3` on `C_{1..3}`, `17/15` on `C_4`), `up/down = 1`, `L/R = 1`. The `4 x 4` centroid `cos^2` matrix takes exactly `2` patterns (`128` cuts each: `cos(C_1, C_2) = cos(C_2, C_3) = 1/4, cos(C_1, C_3) = 0, cos(C_2, C_4) = -3/4, cos(C_1, C_4) = cos(C_3, C_4) = -5/8`, or swapping `C_1` and `C_2`).
  - `E_{18}` (`V_{12}`, 4D, `det = 676`): `3` copy-mean tuples across `256` cuts: `(41/104, 41/104, 51/104, 99/104)` (`128` cuts, incl. `o_bip`), `(41/104, 51/104, 41/104, 99/104)` (`64` cuts), `(41/104, 51/104, 47/104, 93/104)` (`64` cuts, incl. `o_zero`). `q/l = 175/171` (`o_zero`) or `57/61` (`o_bip`).
  - `E_{25}` (`V_{18}`, 6D, `det = 15,987`): `2` copy-mean tuples across `256` cuts: `(211/438, 211/438, 211/438, 331/438)` (`192` cuts, incl. `o_bip`: `3 + 1`!) and `(211/438, 211/438, 131/219, 140/219)` (`64` cuts, incl. `o_zero`, where `C_3` spans only `5D` in `6D`).
  - `E_{38}` (`V_{30}`, 8D, `det = 2,927,521`): `2` copy-mean tuples across `256` cuts (`128 + 128`, swapping `C_2, C_3`), with `copy_means = (679/1711, 716/1711, 679/1711, 514/1711)` at `o_zero` and `(679/1711, 679/1711, 716/1711, 514/1711)` at `o_bip`; every copy spans `6D` inside `8D` with nontrivial `6 x 6` principal-angle `cos^2` charpolys!
  - All Koide functionals `Q(a, b, c)` across `E_{13..38}` copy means and species means lie in `[1/3, 0.349528]`.
- **Part 3 (`4.49s`, `computed`):**
  - Exact identity `1 / W_{E_N}(1) == F_N(1) = sum_{J finite} (-1)^{|J|} / |W_J|` holds for ALL `N = 8..38` (with `E_8, E_9, E_{10}` cross-checked directly over all `2^N` subsets).
  - Exact sequence: `E_8: 1/696,729,600`, `E_9: 0`, **`E_{10}: 0`**, `E_{11}: -1/183,936,614,400`, `E_{12}: -1/367,873,228,800`, `E_{13}: -1/2,484,338,688,000`, `E_{14}: +29/1,147,764,473,856,000` (positive for `N = 14..29`, negative for `N = 30..38`, reaching `-45,721,624,070,711 / 26,086,819,785,530,750,097,520,320,327,873,624,524,992,806,912,000,000,000` at `E_{38}`).
- **Part 4 (`3.12s`, `computed`):**
  - `M_0^T M_0 = 64 I_8` (`Tr = 512`).
  - `(G_0^+)^T G_0^+` (`Tr = 384`): exact minimal poly `(x - 32)(x^3 - 160 x^2 + 7168 x - 73728)`, `disc = 2^{26} * 3 * 47 = 9,462,349,824`, cubic `Q = 0.37065498016814`.
  - `(G_0^-)^T G_0^-` (`Tr = 512`): exact minimal poly `(x - 32)(x^3 - 224 x^2 + 13312 x - 204800)`, `disc = 2^{26} * 1613 = 108,246,597,632`, cubic `Q = 0.37282721512998`.
  - `Delta_4` bounds verified directly from `e8.pair`: `kMatter = alpha_2 + alpha_5 -> -3/16`, `P_F = -1` roots `-> +3/64` (`ratio = -4`), `alpha_1` and `w_{T3} -> -3/56`, `w_{YA} -> 1/56`, `w_Q -> -17/224`, `w_Z -> -3/32`, `w_{BL} -> 59/1792`.
  - `E_{10}` / `E_{38}` ledger (50-digit `Decimal` & `Fraction`): `gamma_{E10} = 1.13807874335567`, `lambda_{Lehmer} = 1.17628081825992`, `gamma_{E38} = 1.27257593101759`, `gamma_{inf, Aitken38} = 1.27265357929373`, `rho_{Plastic} = 1.32471795724475`, Koide `Q` on `(gamma_{E10}, lambda_{Lehmer}, rho_{Plastic}) = 0.33369420631641`.

## Failed predictions
1. **P1b (`chi(W(E_{10}))` nonzero & `1/W(1) != F_N(1)` for `N >= 11`):** FAILED on both counts!
   - `chi(W(E_{10})) = 1 / W_{E_{10}}(1) = F_{10}(1) = 0` identically (NOT a nonzero rational! Consistent with odd-dimensional hyperbolic `9`-orbifold `H^9 / W(E_{10})` having one affine cusp `E_9` of Euler characteristic `0`). The first nonzero Euler characteristic after `E_8` is `E_{11}` (`-1 / 183,936,614,400`), switching positive at `E_{14}` and negative again at `E_{30}`.
   - Moreover, `1 / W_{E_N}(1) == F_N(1)` holds identically for ALL `N = 8..38` (Serre/Chiswell theorem for Coxeter groups).
2. **P1c (Koide `Q` vs `2/3`):** Every canonical 3-tuple in the static/linear clean-crystal spectrum has `Q in [1/3, 0.391]`, nowhere near `2/3`, because static norms/eigenvalues span factors `<= 6.04` rather than hierarchical scales.

## Slips
- First execution of `sims/run1554/run.py` hit `KeyError: 'dim_total'` reading `run1550`'s `run_split_subalgebra` return dict (actual keys: `total_root_space_dim` and `pf_purity_by_level`), fixed cleanly.
- Second execution hit `AssertionError` on `kMatter_alpha2_plus_alpha5 == "-3/16"` due to a `16`-factor scaling slip in `eval_delta4_ratio` when using doubled wire vectors `2 * w`; replaced with exact `e8.pair` directly, after which all assertions passed in `11.568s`.
- Two inline inspection one-liners failed under Python 3.9's f-string backslash restriction before switching to heredoc syntax.

## Limits
- Exact `int` and `Fraction` arithmetic for all traces, projections, Gram matrices, principal-angle charpolys, Steinberg Euler characteristics (`N = 8..38`), `G_0^\pm` minimal polynomials, and `Delta_4` bounds; `60`-digit `Decimal` (rounded to `14` or `30` digits in outputs) for irrational square roots, cubic eigenvalues, Koide `Q`, and `E_{10}` growth constants.
- One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
