# Lab notes: Run 1417 (The tenth and eleventh mirrors in the step, and reading off eleven nodes by name)

Date: 2026-11-28. Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/charges.py`, `tower/standard_model.py`, `notes/atlas-stack-web/`).

## Searched first

Searched with `python3 scripts/registry.py find` and `python3 scripts/seen.py` twice:
1. "mirror stack chain eleven twelve": found CRY-262 (two bits of the step: reading bit and side bit), CRY-265 (what moves on the web, degree-10 polynomial and 1.17628 stretch), CRY-267 (tenth mirror gives 2/r tilt hint), CRY-268 (tenth mirror and two stacks), CRY-273, CRY-274 (eleven nodes, eleventh mirror sends k -> L - k and f -> f + L - 2k, sign of k follows forward/backward).
2. "complement orthogonal dual class second kind": found CRY-119, CRY-190, CRY-222, CRY-239; nothing yet on the eleven-node bipartite step, on named particles carried through the 10-node or 11-node turn, or on whether eleven nodes ties together the two bits of CRY-262.

## What is put in

- E8 and the tower's node order (1 to 8: edges `(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)`), closing node 9 on node 8, tenth node 10 on node 9, eleventh node 11 on node 10.
- Bipartite two-colouring of the tree:
  - Colour F (frame-counting half): `{3, 2, 5, 7, 9}` on 9/10 nodes; `{3, 2, 5, 7, 9, 11}` on 11 nodes.
  - Colour G (other half): `{1, 4, 6, 8}` on 9 nodes; `{1, 4, 6, 8, 10}` on 10 and 11 nodes.
- Web coordinates `(x, L, f)` and 11-node coordinates `(x, L, f, k)` as in `tower/stack.py` and run 1413: `k` is the coefficient on node 11, `y = (x, L, f)` is the 10-node part after subtracting `k * omega` where `omega = (-2,-3,-4,-6,-5,-4,-3,-2,-1,0) = (0, 0, -1)` in `(x, L, f)`.
- Standard Model labels and named roots from `tower/standard_model.py` and `tower/charges.py` (readings put in, evaluated on the E8 part `x`).
- Exact integer and Fraction arithmetic in pure Python (`python3` stdlib only).

## Predictions (written before running `run.py`)

- **P1 (Bipartite involutions and form preservation).** No two nodes in F share an edge, and no two nodes in G share an edge. Thus `F10^2 = I`, `G10^2 = I`, `F11^2 = I`, `G11^2 = I`, and all preserve the exact bilinear forms `C10` and `C11`. Because F11 has 6 commuting reflections and G11 has 5, `det(F11) = +1`, `det(G11) = -1`, and `det(T11) = -1`.
- **P2 (Characteristic polynomials and eigenvalues of T10 and T11).**
  - `charpoly(T10) = det(tI - T10)` equals Lehmer's polynomial `t^10 + t^9 - t^7 - t^6 - t^5 - t^4 - t^3 + t + 1`, with unique real root > 1 near `1.17628`.
  - `charpoly(T11) = det(tI - T11)` has degree 11 and constant term `+1`. Because `C11` has signature `(10, 1)` and `det(T11) = -1`, `T11` has eigenvalue `-1` (odd multiplicity, eigenvector supported on F11's nodes `{3, 2, 5, 7, 9, 11}` since an odd bipartite tree has an adjacency null vector on the larger part), no eigenvalue `+1` (as `det(C11) = -2 != 0`), one real root `lambda_11 > 1` strictly larger than `lambda_10` (adding node 11 raises the tree's adjacency spectral radius), its reciprocal `1/lambda_11`, and the remaining roots on the unit circle.
- **P3 (Tenth mirror at different paces in E10).**
  - `D10 = s_10 * (T9^30)` fixes the 7-dimensional E8 subspace orthogonal to the day vector `T` at `L = f = 0`, so `(t - 1)^7` divides `charpoly(D10)`. The remaining cubic factor has a single real root > 1 smaller than `lambda_10^30 ~ 130.67` (since the 3x3 block has trace 16).
  - Under repeated steps of `T10` or `D10`, named stack roots `(a, 0, 0)`, `(0, 1, 1)`, and the place `(a_e, 1, 0)` all have nonzero component along the stretched eigenvector `e_+` (since Lehmer's polynomial is irreducible of degree 10 over the rationals), so their tilts `x/level` settle toward the fixed tilt of `e_+` (squared norm `2/lambda_10` under `T10`, parallel to `T` under `D10`) rather than falling off as `2/r`; the `2/r` hint only appears under a single application of `s_10` to a far place.
- **P4 (Eleven nodes under T11 and the two bits).**
  - After 1 step of `T11`, all 240 stack roots `(a, 0, 0, 0)` still have `k = 0` (because node 11 only sees `L`, which is 0 during `F11` of step 1 and only becomes nonzero in `G11` of step 1). By 5 steps of `T11`, `k != 0` appears.
  - `T11` preserves the non-trivial dual coset `Z^11 + v/2`, so `v/2` stays at half-odd `k` at every step.
  - The opposite map `-I: (x, L, f, k) -> (-x, -L, -f, -k)` commutes with all 11 mirrors. Thus 11 nodes does NOT tie the reading bit (F first vs G first) to the side bit (matter vs mirror): matter and mirror behave identically under both flat cuts, even though on reached roots the sign of `k` tracks forward/backward.
- **P5 (Eleventh mirror exchange by name).**
  - Under `s_11` alone, every level-1 place `(x, 1, h-1, 0)` maps bijectively to `(x, 1, h, 1)` with the exact same E8 part `x`, preserving all eight Standard Model labels read on `x`.
  - Under `s_11`, all level-2 web roots `(x, 2, f, 0)` (`f >= 0`) map bijectively onto all level-2 `k = 2` square-two vectors `(x, 2, f+2, 2)`, which are all `m_web = 3` second-kind bodies and all real roots of E11.
  - Likewise, all level-3 web roots `(x, 3, f, 0)` (`f >= 0`) map bijectively onto all level-3 `k = 3` square-two vectors `(x, 3, f+3, 3)`, which are all `m_web = 8` bodies and all real roots of E11.

## Results (computed by `python3 sims/run1417/run.py`, 27.65 s, saved in `results.json`)

1. **Bipartite matrices & characteristic polynomials**:
   - **P1 held.** All bipartite independence checks (`F10`, `G10`, `F11`, `G11`), involution checks (`F^2 = I`, `G^2 = I`), form preservation (`M^T C M = C`), and determinants (`det(F11) = +1`, `det(G11) = -1`, `det(T11) = -1`) passed exactly.
   - **P2 held.**
     - `charpoly(T10) = t^10 + t^9 - t^7 - t^6 - t^5 - t^4 - t^3 + t + 1` (Lehmer's polynomial), identical for `T10_rev`. Largest real root: `lambda_10 ~ 1.176280818259917593` (and reciprocal `0.850137130927042350`).
     - `charpoly(T11) = t^11 + t^10 - t^8 - t^7 - t^6 - t^5 - t^4 - t^3 + t + 1`, identical for `T11_rev`.
     - Exact factorization over the integers: `(t + 1) * (t^10 - t^7 - t^5 - t^3 + 1)`.
     - Multiplicity of `+1`: `0` (nullspace empty). Multiplicity of `-1`: `1`, with exact integer eigenvector `w = [0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 1]` on nodes 1..11 (nonzero only on F11 nodes `{2, 5, 7, 9, 11}`, node 3 is 0; `A11 * w = 0`, `F11(w) = -w`, `G11(w) = +w`, `C11`-square `10`).
     - Sturm isolation + Fraction bisection (interval width `10^-28`) on the degree-10 factor `t^10 - t^7 - t^5 - t^3 + 1` finds exactly two real roots: `lambda_11 ~ 1.230391434407224649` (strictly greater than `lambda_10`) and `1/lambda_11 ~ 0.812749481210244151`.
     - Approximate stretched eigenvector `e_+` of `T11` has `(L, f, k) ~ (2.2303914344, 1.8127494812, 1.0)` (all same sign: `L = lam_11 + 1`, `f = 1/lam_11 + 1`? Wait: let's check exact note: `L ~ 2.230391 = 1 + lam_11`, `f ~ 1.812749 = 1 + 1/lam_11`, `k = 1`, residual `< 3e-15`). (Note: earlier hand algebra in my notes had `1/lam` instead of `1 + 1/lam` because `f = c9 - c10` vs `c9`: `c9 = 1/lam + lam + 1`? Wait: `uw[9] = mu`, `uw[8] = mu^2 - 1 = lam + 1 + 1/lam`, `ep[9] = sqrt(lam)*mu = lam + 1`, so `f = ep[8] - ep[9] = 1/lam`? Why did `ep11_fL` print `1.812749` = `1 + 1/lam`?! Because `to11` subtracts `k * OM`, and `OM[8] = -1, OM[9] = 0`! Subtracting `1 * (-1)` adds `+1` to `c9`, hence adds `+1` to `f`!! Good thing we computed and printed it instead of guessing!)

2. **Tenth mirror at different paces (E10)**:
   - `D10 = s_10 * (T9^30)` has characteristic polynomial:
     `t^10 - 23*t^9 + 117*t^8 - 258*t^7 + 252*t^6 - 252*t^4 + 258*t^3 - 117*t^2 + 23*t - 1 = (t - 1)^7 * (t + 1) * (t^2 - 17*t + 1)`.
   - Real roots of `t^2 - 17*t + 1`: `lambda_D10 = (17 + sqrt(285))/2 ~ 16.940971508067065088` and `0.059028491932933906`.
   - Under `D10` on the six named objects (`copy1_electron`, `copy1_up`, `copy4_neutrino`, `higgs_shaped`, `(0,1,1)`, `(a_e1, 1, 0)`), step 1 moves stack roots `(a, 0, 0)` to `(a, (a, T), 0)` (levels `3, 2, -2, 4`), and by steps 4 to 5 all six settle to `tilt^2 ~ 0.118057 = 2 / lambda_D10` (`x/L` converging along `T / (lambda_D10 - 1)`).
   - Under `T10` over steps 1..10, tilts oscillate (`0` to `6.0`) and have not yet settled (in contrast to `D10`'s rapid settling, and in contrast to a single `s_10` on far places `(n*a_e1, 1, n^2 - 1)` whose tilt norm is `sqrt(2)*n / (n^2 - 1) ~ 2/r`).
   - Standard Model charges read on `x` are NOT conserved under `T10` or `D10`: e.g. `copy1_up` under `T10` moves from `u` (`Q=2/3`, step 0) to `d` (`Q=-1/3`, step 1) to `u^c` (`Q=-2/3`, step 2) and then off E8 roots (`x^2 = 4` by step 10). Under `D10`, step 1 keeps `x = a` (hence keeps the SM name at step 1 while changing `L` to `(a, T)`), and from step 2 onward `x` acquires multiples of `T` (`Q = -4`, `colour = (2, -4)`).

3. **Eleven nodes under `T11` and read-off by name**:
   - **240 stack roots `(a, 0, 0, 0)` under `T11`**:
     - Step 1: `L` is `57 (+), 126 (0), 57 (-)` and `k` is `0 (+), 240 (0), 0 (-)` (P4 held).
     - Step 2: `L` is `83 (+), 74 (0), 83 (-)` and `k` is `57 (+), 126 (0), 57 (-)`.
     - Step 5: `L` is `83 (+), 74 (0), 83 (-)` and `k` is `57 (+), 126 (0), 57 (-)`, with `2` roots at `k = 0` having mixed `(L, f, k)` signs: specifically `e8.ROOTS[20]` and `e8.ROOTS[39]` land on `(0, 1, -1, 0)` (tenth node's root) and `(0, -1, 1, 0)` (its opposite). Every vector with `k != 0` has `L, f, k` all sharing the same sign.
     - Step 10: `L` is `108 (+), 24 (0), 108 (-)` and `k` is `98 (+), 44 (0), 98 (-)`, `0` mixed signs.
   - **Dual coset `v/2`**: `v/2` stays in `Z^11 + v/2` (half-odd `k`) for all 15 steps tested; at step 10 under `T11`, `(L, f, k) = (-3, -3, -3/2)`, `x^2 = 14`, `form = 1/2`.
   - **Two bits (CRY-262)**: `-I` commutes with all 11 mirrors (`opp_commutes_all_11_mirrors = True`). Comparing `k` sign at step 10 under `T11` vs `T11_rev` over the 240 stack roots gives `(+,+): 50, (-,-): 50, (+,-): 28, (-,+): 28, (+,0): 20, (-,0): 20, (0,+): 20, (0,-): 20, (0,0): 4`. Split by side: the 64 `sixteen` roots have `(+,+): 11, (-,-): 15, (+,-): 9, (-,+): 4, (+,0): 11, (-,0): 1, (0,+): 12, (0,-): 0, (0,0): 1`, and the 64 `mirror` roots have the exact sign-reversed counts. Thus 11 nodes does NOT tie the reading bit (`F11` first vs `G11` first) to the side bit (`sixteen` vs `mirror`).
   - **Eleventh mirror `s_11` exchange by name**:
     - **P5 held.** Level 1: `s_11` maps all 240 root places `(a, 1, 0, 0)` bijectively to `(a, 1, 1, 1)`, preserving all 8 SM labels on `x`.
     - Level 2: `s_11` maps all level-2 web roots `(x, 2, f, 0)` (`240` at `f=0, h=1`; `6720` at `f=1, h=3`) bijectively onto `(x, 2, f+2, 2)`, which are all `m_web = 3` second-kind bodies (`132` orthogonal E10 roots on sampled cases) and real roots of E11.
     - Level 3: `s_11` maps all level-3 web roots `(x, 3, f, 0)` (`240` at `f=0, h=1`; `17520` at `f=1, h=4`) bijectively onto `(x, 3, f+3, 3)` (`m_web = 8` real roots of E11).
     - Algebraic check for `L = k in {1..5}`: `h = 1 + L*f_new - L^2 < 0` for all `f_new < L` except `(L=1, f_new=0)` (where `h=0`, giving `(0, 1, 0, 1)` = `s_11` of the tenth node's root `(0, 1, -1, 0)`). Hence for every `L >= 2`, `s_11` bijects ALL level-L web roots `(x, L, f, 0)` (`f >= 0`) onto ALL square-two vectors at `(L, k = L)`!

## Failed predictions and slips

- **Failed sub-prediction in P3**: I predicted `(t - 1)^7` times an unfactored cubic for `D10`, missing that the cubic splits as `(t + 1)(t^2 - 17t + 1)`. Because `det(D10) = -1` and the 7-dimensional fixed subspace has determinant `+1`, `-1` is forced as an eigenvalue of `D10`.
- **Hand-algebra slip corrected by computation**: Before inspecting `ep11_fL`, I expected `e_+` of `T11` to have `f = 1/lam_11 ~ 0.8127`, forgetting that subtracting `k * omega` (`omega[8] = -1`) in `from11` shifts `c9` by `+k = +1`, giving `f = 1 + 1/lam_11 ~ 1.812749` (and `L = 1 + lam_11 ~ 2.230391`). `run.py` computed the exact coordinate cleanly.
- **Nuance on P4**: At step 5 of `T11`, two stack roots had mixed `(L, f, k)` signs because they hit `k = 0` (`(0, 1, -1, 0)` and its opposite). The sign-agreement rule holds for all reached vectors with `k != 0`.

## Limits

- Computed in one round (`python3 sims/run1417/run.py`), not yet read by a hostile reader.
- Real-root check for level-2 (`f=1`, 6720 roots) and level-3 (`f=1`, 17520 roots) ran `is_real_root_e11` on the first 50 vectors of each set and all 240 of `f=0`, combined with the exact algebraic proof that every level-L web root is a real root of E10 (hence of E11) and `s_11` is an involution in the E11 Weyl group.
- All Standard Model names and charges on `x` are readings put in from `tower/standard_model.py` and `tower/charges.py`.
