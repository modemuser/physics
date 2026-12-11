# Lab Notes: Run 1604 (Knot Wave 8 W8-2: Unifying `Z_5` `5bar`-Anarchy, `45 + 15` D-Flat Dimopoulos-Wilczek Escape, `3` Generations, and Proton Stability)

**Pre-registration date:** 2026-11-30 (written BEFORE creating or running `sims/run1604/run.py`)
**Clean-crystal status:** 100% pure clean crystal only (system `python3` 3.9 stdlib + `tower/` ONLY). Zero `.venv`, zero third-party packages (`numpy`, `scipy`, `sympy`), zero `lake`/`lean` calls, zero old-map imports or files, and zero comparisons with measured physical constants.
**Physics-label discipline (`shape, not a result`):** All physics labels (`E_8`, `D_5`, `SU(5)`, `G_{SM}`, `Dimopoulos-Wilczek`, `D`-flatness, `leptoquark`, `color triplet`, `Higgs doublet`, `RPV`, `dim-4`, `dim-5`, `proton decay`, `CKM`, `PMNS`, `5bar`-anarchy, `Coleman-Weinberg`, `Hosotani`) denote **shape, not a result**. Zero comparisons with experimental measurements appear anywhere.

---

## Searched First

1. `python3 scripts/registry.py find "Dimopoulos Wilczek" "Z_5" "anarchy"` -> returned `0` records.
2. `python3 scripts/registry.py find "Coleman Weinberg" "D-flat" "45"` -> returned `0` records.
3. `python3 scripts/registry.py find "CRY-157" "CRY-350" "CRY-351" "CRY-353" "CRY-358" "CRY-460"` -> returned `3` matching records (`CRY-358`, `CRY-403`, `CRY-460`) and clean-crystal references.
4. `python3 scripts/seen.py "Dimopoulos-Wilczek"` -> returned `4` matching lines in `notes/KNOT-WAVE-7-RESULTS.md` (linking `W7-2`).
5. `python3 scripts/seen.py "5bar-anarchy"` -> returned `0` lines.
6. Read directly:
   - `notes/storeys/knot-wave7-w1-su5-anarchy-and-full-pmns.md` (`W7-1`)
   - `notes/storeys/knot-wave7-w2-dimopoulos-wilczek-45-and-we8-scan.md` (`W7-2`)
   - `notes/storeys/knot-wave6-w1-nondegenerate-dt-flavor-and-kk-proton.md` (`W6-1`)
   - `notes/storeys/knot-wave6-w2-nonabelian-thooft-flux-and-d5-breaking.md` (`W6-2`)
   - `notes/storeys/knot-wave4-w5-dynamical-orbifold-selection-and-scale.md` (`W4-5`)
   - `tower/e8.py`, `tower/charges.py`, `tower/wires.py`, `tower/standard_model.py`.

---

## What Is Put In

- Exact `E_8` Bourbaki root system (`240` roots + `8` Cartan nodes) from `tower/e8.py`, exact SM charge forms (`weak`, `hyper_A`, `colour`, `bl3`) from `tower/charges.py`, and exact `D_5 x A_3` / `SU(5)_{vis} x SU(5)_{hid}` sector definitions (`smGauge8`, `d5Leptoquark12`, `d5Slab5_20`, `coltrip36`, `higgs24`, `a3Roots12`, `copy1..4` and mirrors) from `tower/standard_model.py` and `W7-1`/`W7-2`.
- Exact `E_8` Chevalley Lie algebra (`248` generators over `Q[i]`, real Hermitian basis `H_0..H_7`, `X_r^+`, `X_r^-` for `120` positive roots) with `epsTits(a, b)` and `cRoot8(a)` verified against Jacobi and `ad`-invariance identities.
- `W7-2`'s exact `V_YM = 0` D-flat `45 + 15` background: `V_DW(a, b) = a * (H_{B-L} + H_{A3}(1, 0, 0, -1)) + b * X^+_{nuc4}` (and also checking `b * (X^+_{nuc4} + X^-_{nuc4})`).
- `Z_5` Kac grading `k_1(v) = v_4 mod 5` (`SU(5)_{vis} x SU(5)_{hid}`) combined with exhaustive `Z_M` Cartan shifts `W_2(v) = (a_3 v_3 + a_4 v_4 + a_5 v_5 + a_6 v_6 + a_7 v_7) mod M` (`M = 2..7`), `Z_2` matter parity `P_F` twists, and `W(Phi_cent(G_{SM})) = W(A_4) = S_5` (`120` elements) Weyl twists.
- Exact 1-loop 4D Coleman-Weinberg potential `V_CW(a, b)` and 5D `R^4 x S^1` Hosotani effective potential `V_Hos(a, b)` evaluated from the exact `248 x 248` mass-squared spectrum `M_i^2(a, b)`.

---

## Pre-Registered Predictions

1. **P1 (Test 1: `248`-Dim Spectrum of `W7-2` `45 + 15` D-Flat Vacuum):**
   - **P1-1 (Gauge and Exotics):** `V_YM = 0` identically (`[H_{B-L} + H_{A3}, X^+_{nuc4}] = 0`). All `12` `G_{SM}` generators (`8` `smGauge8` + `4` `G_{SM}` Cartans) are exact zero modes (`M^2 = 0`), while all `12` `d5Leptoquark12`, all `20` `d5Slab5_20` (including `W_R^{+-}`), and `10 / 12` `a3Roots12` are strictly massive (`M^2 > 0`).
   - **P1-2 (`coltrip36` and `dim-5` `T <-> Tbar` Pairing):** All `36` `coltrip36` modes have zero projection onto `ker(M^2)` (strictly massive). However, because `H_{B-L}` gives `M^2 = 4/9` directly on `(T, Tbar)` pairs (`T = -Tbar`), the `T <-> Tbar` Dirac mass block that mediates `dim-5` proton decay (`Q Q Q L`, `u^c u^c d^c e^c`) is **preserved** (non-zero `T <-> Tbar` propagator), alongside `X^+_{nuc4}` mixing between `coltrip36` and `d^c` (`copy1..3`).
   - **P1-3 (`higgs24`, Matter `copy1..4`, and `R`-Parity):** Exactly `4` `higgs24` roots (`1 H_u + 1 H_d`) are massless (`20` massive). On `4 x (16 + 16bar)`: because `(B - L + a_p) != 0` on all `copy1..4` quarks and on `copy2,3` leptons, **zero quarks** (`u, d, u^c, d^c`) remain massless in the 4D `248`-dim spectrum (`copy1..4` quarks pair vectorlike with `-copy1..-4`), while `X^+_{nuc4}` pairs `nu^c_4` and mixes `copy1..3` leptons `(nu, e)` with `higgs24` (`R`-parity violation) and `d^c` with `coltrip36`. Thus `X^+_{nuc4}` in pure 4D `E_8` does NOT yield `3` massless chiral generations (`copy1..3`).

2. **P2 (Test 2: Exhaustive `Z_5 x Z_M` (`M = 2..7`) & `Z_5 x P_F` / `W(A_4)` Unified Scan):**
   - **P2-1 (`Z_5 x Z_M` at `k_2 = 0` and Multi-Sector):** Across all `29,007` shifts `W_2 = (a_3..a_7) mod M` (`M = 2..7`):
     - If `a_3 = 0 mod M` (`SU(5)_{vis}`-preserving), `0` shifts satisfy (b)+(c) (`sum k_2(10_a) = 0 mod M` forces `>= 4` `5bar`s whenever `3` `10`s sit at `k_2 = 0`, and `a_3 = 0` cannot split `H_u, H_d` from `T, Tbar`).
     - If `a_3 != 0 mod M` (`SU(5)_{vis}`-breaking DT twist), `W_2` can split doublets from triplets and remove leptoquarks, but **zero shifts** simultaneously satisfy all four criteria (a)-(d) (`0` leptoquarks, `3` chiral generations with `10` hierarchical and `5bar` anarchic, `1 H_u + 1 H_d` with `0` massless triplets, and `0/84` `dim-4` + `0/162` `dim-5`), because `k_1(5bar_{matter}) = k_1(H_{5bar}) = 2 mod 5` puts matter and Higgs in the same `Z_5` sector, and `a_3 != 0` splits `d^c` from `L` inside each `5bar_{ab}`.
   - **P2-2 (`W(A_4)` & `Z_5 x Z_M x Z_2` Obstruction):** Testing all `120` elements of `W(A_4) = S_5` and `Z_2` twists (`P_F`) yields an exact algebraic no-go for unifying all criteria inside a single `Z_5 x Z_M` (or `Z_5 x Z_M x Z_2`) projection on `E_8`, which we will isolate explicitly.

3. **P3 (Test 3: 1-Loop Coleman-Weinberg / Hosotani Potential Along the `45 + 15` D-Flat Valley):**
   - **P3-1 (Exact Trace Identities):** `Tr_{248}(M^2(a, b)) = 60 ||V_DW(a, b)||^2` exactly (proportional to the Killing norm `8/3 a^2 + 2 b^2` for `X^+_{nuc4}`, or `8/3 a^2 + 4 b^2` for `X^+_{nuc4} + X^-_{nuc4}`), whereas `Tr_{248}(M^4(a, b))` is a genuine quartic polynomial in `(a, b)` that breaks the `SO(2)` degeneracy between `a` and `b`.
   - **P3-2 (4D CW and 5D Hosotani Minima):**
     - For 4D pure `E_8` gauge bosons (`248` vectors), `Tr(M^4) > 0` guarantees a finite-field dimensional-transmutation minimum `(a_*, b_*) != (0, 0)` at fixed renormalization scale `mu`; along fixed Killing norm `||V_DW||^2 = 1`, the minimum will prefer either pure `a = 0` (`E_7 x U(1)`), pure `b = 0` (`H_{B-L} + H_{A3}`), or an intermediate `(a, b)` ratio (to be determined by exact evaluation!).
     - For 4D `E_8` with `P_F = (-1)^{r_5}` (`120` bosons, `128` fermions), `n_B = 3, n_F = 2` (gauge + Weyl) keeps `Str(M^4) > 0` (finite minimum), whereas `n_B = 1, n_F = 2` or `n_B = 3, n_F = 4` flips `Str(M^4) < 0` (UV runaway).
     - For 5D `R^4 x S^1` Hosotani (`P` vs `AP` fermion BCs), the non-Cartan `45 + 15` valley lowers the free energy relative to `(0, 0)` under `P` BCs, and we will test whether a genuine interior minimum `(a_*, b_*)` with `a_* != 0, b_* != 0` exists or whether it collapses to pure Cartan (`b = 0`) / `D_5`-preserving `H_{A3}`!

---

## Phase 1 Results, Slips Caught, and Phase 2 Pre-Registered Predictions (written BEFORE Phase 2 run)

### Phase 1 Observations (`sims/run1604/run.py`, `57.45s`)
1. **Test 1:** Confirmed `V_YM = 0`, `34` zero modes, all `12` `d5Leptoquark12` (`M^2 = 4/9`), all `20` `d5Slab5_20` (`W_R^{+-}` at `M^2 = 4`, others at `16/9, 25/9, 49/9`), and all `36` `coltrip36` massive (`M^2 in {1/9, 4/9, 16/9, 25/9}`). **Exact `D` matrix on `(T, dbar^c)` (`10 x 10`):** `D_TT` is strictly diagonal and invertible `diag(-5/3, 1/3, -2/3, -5/3, 1/3, -2/3)`, while `D_Td` mixes `(T_{12}, dbar^c_3)`, `(T_{13}, dbar^c_2)`, `(T_{23}, dbar^c_1)` (`M^2 = 16/9, 4/9, 1/9, 25/9`), confirming `T <-> Tbar` `dim-5` mediation is NOT zeroed out. **Slip / Surprise on `higgs24` + `copy1..4` zero modes:** Contrary to W7-2's rough wording ("`nu, e` of `copy1` / `-copy4` mixing"), the exact `0`-mode eigenvectors in `(1,2)_{-1/2}` are: `1` pure `H_d` (`trip = (-2,-2,-1)` or `(2,2,1)`; to verify exact root!), **`L(c2) + H_d` (`50-50` RPV)**, and **`L(c3) + H_d` (`50-50` RPV)** (`L(c1)` pairs with `H_d` at `M^2 = 1`!). Similarly `(1,2)_{+1/2}` has `1` pure `H_u` + `2` `Lbar(c-2,-3) + H_u` zero modes, and `Y=0` has `8` Cartan-like + `2` `A_3` + `4` `nu^c(c2,c3) +- A_3` + `nu^c_4 - nu^c_{-4}` (`14` neutral singlets). All `copy1..4` quarks are lifted (`0` massless quarks).
2. **Test 2:** Across all `28,697` primitive `Z_5 x Z_M` shifts (`M = 2..7`), **`0` shifts** give `3` chiral generations + DT splitting at `k_2 = 0` (`k2_zero_pure = 0`, `k2_zero_net = 0`), and **`0` shifts** survive `W(A_4) x Z_M` (`ord_w = 2, 3`, `M = 2..6`). However, allowing the `3` generations and `H_u, H_d` to sit in **distinct twisted `k_2` sectors** yielded **`3,920` `multi_3gen_dt` shifts** (`M = 4..7`) and **`1,520` combinations** with `0` leptoquarks, `0` `dim-4` RPV, `0` `dim-5` proton decay (by `(k_1, k_2)`), and `O(1)` Yukawas (`Q u^c H_u`, `Q d^c H_d`, `L e^c H_d`).
3. **Test 3:** Discovered exact **supersymmetric-like `b`-flatness** under `P_F`: because `X^+_{nuc4}` (`P_F = -1`, `m_H = 0`) pairs every `P_F = +1` boson with a `P_F = -1` fermion at the exact same `m_H`, **`Str_{PF}(M^2(a,b)) = -40/3 a^2`** and **`Str_{PF}(M^4(a,b)) = -1360/27 a^4`** are **identically independent of `b`**, and **`V_{Hos, P}(a, b)` is completely independent of `b`** (`-80.32` best at `a = 1.2` vs `-232.0` for `W_*` / `3/2 H_{B-L}`)! Under `4D` pure gauge CW, `theta = 90 deg` (`X^+_{nuc4}`, `E_7 x U(1)`, `-0.35968 mu^4`) beats `H_{sum}` (`-0.30625`) and `H_{BL}` (`-0.30834`), tying `H_{A3}(1,0,0,-1)` (`-0.35968`).

### Phase 1 Slips Caught
- In `build_root_sectors()`, `a3Roots12` includes `6` `A_3(+-4)` roots with `r[:5] != 0` (`r[5] = +-4`); fixed filter to `c==(0,0) and t2==0 and y==0 and r[5] in (0,4,-4)`.
- In `run_test1()`, `charges.bl3(r)/3` applies only at `r[5] = 0`; replaced assertion with exact `B - L` values on `copy1..4`.

### Phase 2 Pre-Registered Predictions (for Follow-Up Checks)
- **P2-F1 (Audit of Test 2's `1,520` Multi-Sector `Z_5 x Z_M` Solutions):** We predict that **ZERO (`0 / 1,520`)** of the multi-sector `Z_5 x Z_M` solutions simultaneously achieve `5bar`-anarchy (`q(5bar) = (0,0,0)` or `(1,0,0)` under an orthogonal `U(1)_{hid}`) + `10`-hierarchy (`(-1, 0, +1)`) + `0` `dim-4`/`dim-5` proton decay, because selecting `3` `Q, u^c, e^c` and `3` `d^c, L` via `a_3 != 0` either breaks `SU(5)` coherence (`I_Q != I_{uc}` or `P_{dc} != P_L`) or forces `5bar`s and `10`s into rigid index subsets incompatible with `(0,0,0)` + `(-1,0,+1)`, AND/OR turning on `(1, 24)` flavons for `10`-hierarchy re-opens `dim-5`!
- **P2-F2 (4D `gauge+Weyl (3, 2)` CW Ray Scan):** Along fixed Killing norm `R^2 = 1`, `4D` `gauge+Weyl` (`n_B = 3, n_F = 2`) has `A_4(theta) > 0` for all `theta in [0, 90] deg`, and will minimize at `theta = 90 deg` (`a = 0`, `X^+_{nuc4}`) rather than an interior `(a, b)` because `A_4(90 deg) = 28.0` dominates `A_4(0 deg) = 6.67`!
- **P2-F3 (Exact Higgs `0`-Mode Root Identification):** In Test 1, the pure `1 H_u + 1 H_d` zero mode is `(2, 2, 1)` (`copy2 + copy3` with `H_u`) and `(-2, -2, -1)` (`-copy2 - copy3` with `H_d`? Wait: check exact `trip` of pure `H_u` and pure `H_d` zero modes!).

---

## Final Results, Failed Predictions, Slips, and Limits (`sims/run1604/run.py`, `65.68s`)

### Final Summary of Results (`results.json`)
1. **Test 1 (`248`-Dim Spectrum of `W7-2`'s `V_YM = 0` D-Flat `45 + 15` Vacuum):**
   - **Exact eigenvalue census (`248`):** `{0: 34, 1/9: 60, 4/9: 36, 1: 30, 16/9: 30, 25/9: 30, 4: 20, 49/9: 6, 9: 2}`.
   - **Gauge & Exotics:** All `12` `G_{SM}` generators (`8` `smGauge8` + `4` `G_{SM}` Cartans) are exact `M^2 = 0`; all `12` `d5Leptoquark12` (`X, Y`) have `M^2 = 4/9`; all `20` `d5Slab5_20` are massive (`W_R^{+-}` at `M^2 = 4`, `slab_32` at `16/9, 25/9`, `slab_31` at `4/9, 49/9`); `10 / 12` `a3Roots12` are massive, leaving `2` `SU(2)_{fam}` roots (`copy2 <-> copy3`) massless.
   - **Color triplets (`36` `coltrip36`) and `dim-5` `T <-> Tbar` pairing:** All `36` `coltrip36` directions are strictly massive (`0` zero modes in `(3,1)_{-1/3}` / `(3bar,1)_{1/3}`). On the `10`-dim `(3,1)_{-1/3}` block (`6 T + 4 dbar^c` per color), `D_TT = diag(-5/3, 1/3, -2/3, -5/3, 1/3, -2/3)` (`6/6` invertible diagonal `T <-> Tbar` Dirac entries!) and `D_Td` mixes `(T_{12}, dbar^c_3)`, `(T_{13}, dbar^c_2)`, `(T_{23}, dbar^c_1)` (`+1, +1, -1`), giving eigenvalues `{1/9: 1, 4/9: 3, 16/9: 3, 25/9: 3}`. Thus `T <-> Tbar` `dim-5` mediation is NOT zeroed out.
   - **Higgs (`24` `higgs24`) & Matter (`4 x (16 + 16bar)`):** Exact `0`-mode eigenvectors in `(1,2)_{-1/2}` (`6 H_d + 4 L`) are: `1` pure `H_d[2, 2, 1]`, plus `L(c2) + H_d[-2, -1, -1]`, plus `L(c3) + H_d[-2, -1, 0]` (`50-50` maximally RPV-mixed zero modes!), while `L(c1)` pairs with `H_d[-2, -2, -1]` at `M^2 = 1` and `L(c4)` has `M^2 = 4`. Conjugately `(1,2)_{+1/2}` has `1` pure `H_u[-2, -2, -1]` + `Lbar(c-2) + H_u[2, 1, 1]` + `Lbar(c-3) + H_u[2, 1, 0]`. **All `copy1..4` quarks (`u, d, u^c, d^c`) and `e^c` are strictly massive (`0` massless quarks or charged leptons in 4D `248`)**, so `X^+_{nuc4}` does NOT isolate `3` chiral generations (`copy1..3`). Even under a chiral orbifold removing `-copy1..-3`, `X^+_{nuc4}` (`114` nonzero links) still induces `R`-parity-violating `L(c1..3) <-> H_d` (`6` links) and `d^c(c1..3) <-> Tbar` (`9` links).

2. **Test 2 (Exhaustive `Z_5 x Z_M` `M = 2..7` & `Z_5 x P_F` / `W(A_4)` Scan):**
   - **Untwisted `k_2 = 0` (`28,697` primitive shifts across `M = 2..7`):** **`0` pure (`0` net)** chiral `3`-gen + DT-split winners (`k2_zero_pure = 0, k2_zero_net = 0`). Exact proof: `k_2(-r) = -k_2(r) mod M` makes the `k_2 = 0` invariant sector automatically non-chiral (`c_Q = c_{Qbar}, c_{dc} = c_T, c_L = c_{Hu}`), and removing `X, Y` (`a_3 != 0`) shifts `Q, u^c, e^c` by `(0, +a_3, -a_3) mod M`, forcing `3 + 3 + 3 = 9 > 5` copies in `10_a` for `c_Q = c_{uc} = c_{ec} = 3` at `k_2 = 0`.
   - **`W(A_4) x Z_M` (`ord_w = 2, 3`, `M = 2..6`):** **`0`** hits (`wa4_plus_cartan_count = 0`).
   - **Multi-sector `Z_5 x Z_M` (`M = 4..7`):** Allowing `Q, u^c, e^c, d^c, L, H_u, H_d` in distinct `(k_1, k_2)` sectors yields `3,920` `multi_3gen_dt` shifts (`M = 4..7`), `9,620` `SU(5)`-coherent combinations, and **`1,520` combinations** with `0` leptoquarks, `0 / 84` `dim-4` RPV, `0 / 162` `dim-5` proton decay (by `(k_1, k_2)`), and `O(1)` Yukawas (`Q u^c H_u, Q d^c H_d, L e^c H_d`). **HOWEVER, `0 / 9,620` (`anarchy_same_sets = 0`) AND `0` overall (`anarchy_split_sets = 0`, `anarchy+proton_safe = 0`) allow simultaneous `5bar`-anarchy (`q(5bar) = (d, d, d)`) + `10`-hierarchy (`q(10) = (c, c+s, c+2s)`) under any orthogonal `U(1)_{hid}` (`|q_a| <= 2`)**, because `u^c_a - Q_a = +e_3`, `e^c_a - Q_a = -e_3`, `L_{ab} - d^c_{ab} = +e_3`, and `d^c_{ab} = Q_a + Q_b` in `Z^5`, so `a_3` never breaks the `W7-1` `10`-`5bar` difference lock.
   - **Exact `v_3 === 6 Y mod 6` parity obstruction:** Across all `240` `E_8` roots, `v_3 === 6 Y mod 6`, so `a_3 v_3` vanishes identically mod `6` on every `U(1)_Y`-neutral `dim-4` and `dim-5` operator (`v_3` sums to `6` on `a in {0..3}`).

3. **Test 3 (1-Loop CW & Hosotani Potential Along `V_DW(a, b)`):**
   - **Exact joint spectrum (`248` modes):** Verified `[A_H, A_X] = 0` and extracted all `248` exact eigenpairs `(m_H, m_X)`. Exact trace polynomials: `Tr(M^2(a, b)) = 200 a^2 + 120 b^2 = 60 ||V_DW||^2` and `Tr(M^4(a, b)) = 400 a^4 + 480 a^2 b^2 + 144 b^4`. For `X^+_{nuc4} + X^-_{nuc4}`, `b` scales identically by `sqrt(2)`.
   - **Exact `b`-flatness theorem under `P_F`:** Because `X^+_{nuc4}` (`P_F = -1`, `m_H = 0`) pairs every `P_F = +1` boson with a `P_F = -1` fermion at the identical `m_H` (`56` pairs at `|m_X| = 1`, `1` pair `(H_{nuc4}, X^-_{nuc4})` at `|m_X| = 2`), **`Str_{PF}(M^2(a, b)) = -(40/3) a^2`** (`0` in `b`), **`Str_{PF}(M^4(a, b)) = -(1360/27) a^4`** (`0` in `b`), and **5D `R^4 x S^1` periodic Hosotani `V_P(a, b)` is identically independent of `b`** (`V_P(a, b) = V_P(a, 0)` for all `b`, with minimum `-80.32` at `(a = 1.2, b = 0)` losing to unbroken `D_5` `W_*` at `-232.0`)!
   - **4D Coleman-Weinberg minima (`R^2 = 1` fixed norm):**
     - Pure `E_8` gauge (`248` vectors): `A_4 = 108` everywhere, global minimum at **`theta = 90 deg` (`a = 0`, `X^+_{nuc4}`, `E_7 x U(1)`!)** with `V_CW / mu^4 = -0.359684` (`R_*/mu = 1.43219`), beating `H_{sum}` (`-0.306254`), `H_{BL}` (`-0.308337`), and intermediate mixed rays (`-0.317427` at `30 deg`, barrier `-0.313323` at `45 deg`), and tying `H_{A3}(1,0,0,-1)` (`-0.359684`).
     - `4D` `gauge+Weyl` (`n_B = 3, n_F = 2`): `A_4 > 0` everywhere, global minimum at **`theta = 90 deg` (`a = 0`, `X^+_{nuc4}`)** with `V_CW / mu^4 = -4.165e-03` (`R_*/mu = 0.7353`), beating `H_{A3}(1,0,0,-1)` (`-3.494e-03`) and `H_{sum}` (`-3.495e-05`, `119x` shallower).
     - `4D` `4D_helicity (2,2)`, `scalar+Weyl (1,2)`, `gauge+Dirac (3,4)`: `A_4 < 0` on `V_DW` (`Str_{PF}(M^4) < 0`), giving UV runaway (`-infinity`).
     - `5D` `R^4 x S^1` `AP` and pure-gauge Hosotani: global minimum at the origin `(0, 0)` (`-232.0` for `AP`, `-248.0` for pure gauge).

### Failed Predictions & Honest Slips Caught
1. **Failed expectation (`P1-3` detail on `copy1` vs `copy2,3`):** In `higgs24 + L`, `L(c1)` did NOT remain massless; `X^+_{nuc4}` paired `L(c1)` with `H_d[-2,-2,-1]` (`M^2 = 1`), while `L(c2), L(c3)` mixed `50-50` with `H_d[-2,-1,-1]` and `H_d[-2,-1,0]` into massless RPV modes. Also in `P2-F3`, the pure `H_d` zero mode has `trip = [2, 2, 1]` and pure `H_u` has `[-2, -2, -1]` (conjugate pair, opposite sign convention to `copy2+copy3` label!).
2. **Failed expectation (`P2-1` on multi-sector `Z_5 x Z_M`):** Contrary to expecting `0` multi-sector solutions with `0` `dim-4`/`dim-5`, there ARE `1,520` multi-sector solutions (`M = 4..7`) with `0` leptoquarks, `3` degenerate generations, DT splitting, `O(1)` Yukawas, and `0` `dim-4`/`dim-5` proton decay; however, `0` of them allow `5bar`-anarchy + `10`-hierarchy (`P2-F1` confirmed!).
3. **Surprise (`P3-2`):** Neither 4D CW (`theta = 90 deg`, `E_7 x U(1)` wins) nor 5D Hosotani (`b`-flat under `P`, `-80.32` vs `-232.0` `W_*`) stabilizes an interior `45 + 15` (`a != 0, b != 0`) mixed vacuum over `E_7 x U(1)` or unbroken `D_5`.

### Limits
- `Z_5 x Z_M` scan covered single `Z_M` Cartan shifts for `M = 2..7` and `W(A_4)` twists of order `2, 3` (`M = 2..6`); higher products `Z_5 x Z_{M1} x Z_{M2}` or continuous `4D` stabilization with explicit tree-level `SU(5)`/`D_5` superpotentials were not scanned.
- All physics labels are `shape, not a result`; zero experimental comparisons were made.


