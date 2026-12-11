# Lab Notes: Run 1531 (`dayVec + r = 2 T_half`, `weakpair` Reflections on `64` Matter Roots, and 16D `J(o)` Circuit Anatomy)

Date: 2026-11-28
Status: Completed (`15.07s`, pure Python 3.9.6 stdlib, `sims/run1531/run.py`, `sims/run1531/results.json`)

## Searched first (from coordinator)
1. `"weakpair halfday Yukawa E38 4096 cusp transient"` -> 0 records.
2. `"Higgs congruent neutral Steinberg 4096 pocket ladder"` -> 0 records.

Prior clean crystal records used as base: `tower/` (`e8.py`, `charges.py`, `standard_model.py`, `wires.py`), `sims/run1516/run.py` (all `256` day vectors of `EDGES9` and `Z_GUT` invariance `o_2 == o_3`), `sims/run1519/run.py` (`CRY-301`: `SO(16)` source/sink conjugation and `4`-qubit Tensor Basis `(P_F, D_{5,0}, D_{5,1}, A_3)`), `sims/run1526/run.py` (Pauli expansion and half-day involution `J`), and `sims/run1529/run.py` (`CRY-314`: all `256` half-day reflections `W_9(o)^{15} = s_{r(o)}`, `T_{half}(o)`, and `111` distinct `J(o)` matrices).

## What is put in
- Clean crystal only: `tower/` (`e8.py`, `charges.py`, `standard_model.py`, `wires.py`), plus exact builders and helpers from `sims/run1512/run.py`, `sims/run1516/run.py`, `sims/run1519/run.py`, `sims/run1523/run.py`, `sims/run1526/run.py`, and `sims/run1529/run.py`.
- Pure Python 3.9 stdlib only (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`). No `numpy`, no `sympy`, no `.venv`, no old-map files, no comparison with experimental measurements.
- Orientation convention: `EDGES9_1BASED = e8.EDGES + [(8, 9)]` (`CRY-301` / `run 1519` / `run 1529`), where node `9` is the closing node on node `8`, `o_k = 1` means `a -> b` and `o_k = 0` means `b -> a` in topological evaluation order.
- Physics words ("matter", "mirror", "weakpair", "Higgs", "Yukawa", "L <-> R", "Z_GUT", "B-L", "HML", "entanglement", "Bell", "GHZ", "controlled-Hadamard", "Pauli", "qubit") are strictly marked **shape, not a result**.

## Predictions (stated before running)

### P1: Exact relation `dayVec(o) + r(o) = 2 * T_{half}(o)` and characterizing the `8` roots out of `24` `weakpair` roots
1. **Exact day-vector identity and mod-2 congruence:** Because `(stepOrd o)^{30}(0) = dayVec(o) = T_{half}(o) + s_{r(o)}(T_{half}(o))` and `pair_8(T_{half}(o), r(o)) = +1` (`run 1529`), `s_{r(o)}(T_{half}(o)) = T_{half}(o) - r(o)`. Hence **`dayVec(o) + r(o) = 2 * T_{half}(o)`** and **`dayVec(o) == r(o) (mod 2)`** hold identically across all `256/256` cuts, with `pair_8(dayVec, dayVec) = 4 * 8 - 4 * 1 + 2 = 30` and `q_{E8}(dayVec) = q_{E8}(r) = 1`.
2. **Distinguishing the `8` half-day `weakpair` roots among all `24` `weakpair` roots of `E8`:** The `24` `weakpair` roots (`12` positive, `12` negative) sit in the `6` `ten_pair` room triples `a + b` (`a != b in LAB`, size `10` each: `4` `weakpair` + `6` `coltrip`). The `12` positive `weakpair` roots split `4 + 4 + 4` across `C1 + C2 = (2, 1, 0)` (`storey 7`), `C1 + C3 = (2, 1, 1)` (`storey 8`), and `C2 + C3 = (2, 2, 1)` (`storey 8`). We predict the `8` half-day roots `r(a, b, c) = (1, 1+a, 2, 3, 2+b, 2, 1+c, 1)` are **precisely the `8` storey-8 positive `weakpair` roots** (`r[7] = 1`, `pair_8(r, THETA) = +1`, `c = 0` at `C1+C3` and `c = 1` at `C2+C3`), whereas the `4` omitted positive `weakpair` roots sit at `C1 + C2 = (2, 1, 0)` in `storey 7` (`r[7] = 0`, `pair_8(r, THETA) = 0`). We also predict `HML = 0` and `B-L = bl3/3 = b in {0, 1}` for all `8` roots `r(a, b, c)` (and will compare with the `4` storey-7 positive `weakpair` roots).

### P2: Action of `s_{r(a, b, c)}` on the `64` matter roots (`C1..C4`) and `64` mirror roots (`-C1..-C4`) (`shape, not a result`)
1. **Half moved, half fixed (correcting a naive guess of all `64` moving):** Because `r[5] = 2` (even), `s_{r(a, b, c)}` preserves `P_F = -1` (`128` matter+mirror roots) and colour `(c_1, c_2)`. However, for every `r(a, b, c)`, we predict `s_r` does NOT move all `64` matter roots to mirror roots: instead, **`32` of the `64` matter roots (`8` per copy) map to `32` mirror roots (`pair_8(v, r) = +-1`), and the other `32` matter roots (`8` per copy) are fixed (`pair_8(v, r) = 0`)**.
2. **Copy-to-copy pairing:**
   - When `c = 0` (`r[5..7] = (2, 1, 1)`): `C1 <-> -C3` (with `pair_8(v, r) = +1`) and `C2 <-> -C4` (with `pair_8(v, r) = -1`).
   - When `c = 1` (`r[5..7] = (2, 2, 1)`): `C1 <-> -C4` (with `pair_8(v, r) = -1`) and `C2 <-> -C3` (with `pair_8(v, r) = +1`).
3. **Species pairing (`L <-> R` Yukawa shape, `shape, not a result`):**
   - For the `4` neutral `Q = 0` roots (`a != b`, `o_2 == o_3`), `s_r` preserves `Q`. Specifically, `(a, b) = (1, 0)` (`T3 = +1/2, Y = -1/2`, including `r_bip` and `r_hub`) acts as **up-type** (`(u, nu) <-> (-u^c, -nu^c)`) on the `pair = +1` copy pair (`C1 <-> -C3` for `c=0`; `C2 <-> -C3` for `c=1`) and **down-type** (`(d, e) <-> (-d^c, -e^c)`) on the `pair = -1` copy pair (`C2 <-> -C4` for `c=0`; `C1 <-> -C4` for `c=1`), fixing the other `8` roots of each copy; `(a, b) = (0, 1)` reverses which pair gets up-type vs down-type.
   - For the `4` charged `Q = +-1` roots (`a = b`, `o_2 != o_3`), `s_r` shifts `Q` by `+-1` on the `32` moved roots, swapping `(u, nu) <-> (-d^c, -e^c)` on one copy pair and `(d, e) <-> (-u^c, -nu^c)` on the other.

### P3: 16D `J(o) = U_W9(o)^{15}` circuit anatomy across ALL `4` quadrants and `111` distinct `J(o)` matrices (`shape, not a result`)
1. **2-term Pauli anatomy:** Across ALL `111` distinct `J(o)` matrices (`256/256` cuts), every `J(o)` has a `2`-term `4`-qubit Pauli expansion `(g_u +- g_v) / sqrt(2)` in `(P_F, D_{5,0}, D_{5,1}, A_3)` where `g_u` and `g_v` are symmetric (`q_{E8} = 0`), anticommuting, and differ in `F_2^8` by `r(o) mod 2`.
2. **Algebraic mechanism of the `o_2 == o_3` (`Q = 0`, `Z_GUT`-invariant) split:** In the `4`-qubit Pauli basis `(P_F, D_{5,0}, D_{5,1}, A_3)`, `pair_mod2(r(a, b, c), c_PF) = 0`, `pair_mod2(r, c_XD) = 1`, `pair_mod2(r, c_ZD) = 1 ^ a ^ b = o_2 ^ o_3` (`Q(r) mod 2`), and `pair_mod2(r, alpha_7) = 1`. Consequently:
   - On `A_3`, `r(o)|_{A_3}` is always off-diagonal (`Y` for `c=0`, `X` for `c=1`), so `g_u` and `g_v` always act orthogonally on computational `|b>` states of `A_3`.
   - On `D_{5,0}`, `r(o)|_{D_{5,0}} = Z` iff `o_2 == o_3` (`Q(r) = 0`, same bit condition as `Z_GUT` invariance in `run 1516`), so `g_u` and `g_v` act with matching diagonal/off-diagonal parity on `(P_F, D_{5,0}, D_{5,1})`, yielding `S = 0` (`16/16` product states) across `(P_F, D_5) | A_3` and `D_5 | (P_F, A_3)` for all `54` `Q = 0` `J(o)` matrices (`128` cuts).
   - Conversely, when `o_2 != o_3` (`Q(r) = +-1`), `r(o)|_{D_{5,0}} = Y` mixes diagonal `{I, Z}` with off-diagonal `{X, Y}` on `D_{5,0}`, so every one of the `57` distinct `Q = +-1` matrices (`128` cuts) maps **all `16/16` computational Tensor-Basis states `|pf>|a_0>|a_1>|b>` to exact Bell states with `S / ln 2 = 1` (`eigenvalues (1/2, 1/2)`)** across `(P_F, D_5) | A_3` (and `D_5 | (P_F, A_3)`).

---

## Results (computed in `sims/run1531/run.py`, `15.07s`)

### P1 Results (P1.1 and P1.2 HELD 100%)
- **Exact identity and mod-2 congruence (`256/256` cuts):**
  - `dayVec(o) + r(o) == 2 * T_{half}(o)` holds for **`256/256`** cuts.
  - `dayVec(o) == r(o) (mod 2)` holds componentwise in `(Z/2Z)^8` for **`256/256`** cuts.
  - Across all `256/256` cuts: `pair_8(dayVec, dayVec) = 30`, `pair_8(T_{half}, T_{half}) = 8`, `pair_8(T_{half}, r) = 1`, `pair_8(r, r) = 2` (matching `4*8 - 4*1 + 2 = 30`), `q_{E8}(dayVec) = q_{E8}(r) = 1`, and `q_{E8}(T_{half}) = 0`.
  - For `bip`: `r = (1, 2, 2, 3, 2, 2, 2, 1)`, `T_{half} = (0, 1, 1, 0, 1, 0, 1, 0)`, `dayVec = (-1, 0, 0, -3, 0, -2, 0, -1)`. For `hub`: `r = (1, 2, 2, 3, 2, 2, 1, 1)`, `T_{half} = (2, 4, 5, 9, 6, 4, 2, 1)`, `dayVec = (3, 6, 8, 15, 10, 6, 3, 1)`.
- **Quadrant charge coupling between `dayVec(o)`, `r(o)`, and `T_{half}(o)`:**
  - When `o_2 == o_3` (`128` cuts, `Z_GUT`-invariant `day_Z_GUT = 0`): `Q(r) = 0`, `Z_GUT(r) = +-1/2`, `Q(dayVec) = +-4`, `Q(T_{half}) = +-2`, `Z_GUT(T_{half}) = +-1/4`.
  - When `o_2 != o_3` (`128` cuts, `day_Z_GUT = +-15/8`): `Q(r) = +-1`, `Z_GUT(r) = +-1/8`, `Q(dayVec) = +-1`, `Q(T_{half}) in {-1, 0, +1}`, `Z_GUT(T_{half}) in {-1, -7/8, +7/8, +1}`.
  - `HML(r) = 0` for all `8` roots `r(a, b, c)` (and for all `24` `weakpair` roots); `(HML(r), HML(dayVec), HML(T_{half}))` is `(0, 0, 0)` (`128` cuts, `o_3 != o_4`), `(0, -4, -2)` (`64` cuts), and `(0, 4, 2)` (`64` cuts).
- **Distinguishing the `8` half-day roots among all `24` `weakpair` roots of `E8`:**
  - The `12` positive `weakpair` roots split `4 + 4 + 4` across `C1 + C2 = (2, 1, 0)` (`storey 7`, `4` roots, heights `12, 13, 13, 14`), `C1 + C3 = (2, 1, 1)` (`storey 8`, `4` roots `r(a, b, 0)`, heights `13, 14, 14, 15`), and `C2 + C3 = (2, 2, 1)` (`storey 8`, `4` roots `r(a, b, 1)`, heights `14, 15, 15, 16`). The `12` negative `weakpair` roots sit at their negatives (`C3+C4`, `C2+C4`, `C1+C4`).
  - All `24` `weakpair` roots have `HML = 0`, and each `4`-root block carries the same `(T3, Y, Q, B-L)` set (`B-L = b in {0, 1}`).
  - What uniquely singles out the `8` half-day `weakpair` roots among the `12` positive `weakpair` roots is **`storey 8` (`r[7] = 1`, equivalently `pair_8(r, THETA) = +1`)**, i.e., coupling to the closing node `THETA` and copy `C3` (whereas the `4` omitted positive `weakpair` roots sit at `C1 + C2` in `storey 7` with `pair_8(r, THETA) = 0`).

### P2 Results (P2.1, P2.2, P2.3 HELD 100%; `shape, not a result`)
- For **all `8/8`** roots `r(a, b, c)`:
  - `s_r` preserves `P_F = -1` and colour `(c_1, c_2)`, and **moves exactly `32/64` matter roots (`8` per copy) to `32` mirror roots while fixing the other `32/64` matter roots (`8` per copy)**.
  - Copy pairing: `c = 0` (`r[5..7] = (2, 1, 1)`) swaps `C1 <-> -C3` (`pair = +1`) and `C2 <-> -C4` (`pair = -1`); `c = 1` (`r[5..7] = (2, 2, 1)`) swaps `C1 <-> -C4` (`pair = -1`) and `C2 <-> -C3` (`pair = +1`).
  - Species (`L <-> R`) pairing (`shape, not a result`):
    - **Neutral `Q = 0` (`a != b`, `o_2 == o_3`, `4` roots):** `s_r` preserves `Q` (`dQ = 0`) and `HML` (`dHML = 0`), shifts `dZ_GUT = +-1/2`, and shifts `d(B-L) = 0` (`b = 0`) or `+-1` (`b = 1`). For `(a, b) = (1, 0)` (`T3 = +1/2, Y = -1/2`, including `r_hub` at `c=0` and `r_bip` at `c=1`), `s_r` acts as **up-type `(u, nu) <-> (-u^c, -nu^c)`** on the `pair = +1` copy pair (`C1 <-> -C3` for `r_hub`; `C2 <-> -C3` for `r_bip`) and **down-type `(d, e) <-> (-d^c, -e^c)`** on the `pair = -1` copy pair (`C2 <-> -C4` for `r_hub`; `C1 <-> -C4` for `r_bip`). For `(a, b) = (0, 1)` (`T3 = -1/2, Y = +1/2`), up-type and down-type swap copy pairs.
    - **Charged `Q = +-1` (`a = b`, `o_2 != o_3`, `4` roots):** `s_r` shifts `Q` by `+-1` (`dZ_GUT = +-1/8`, `dHML = 0`, `d(B-L) = 0` for `b=0` and `+-1` for `b=1`), swapping `(u, nu) <-> (-d^c, -e^c)` on one copy pair and `(d, e) <-> (-u^c, -nu^c)` on the other.

### P3 Results (P3.1 and P3.2 HELD 100%, with 3-qubit GHZ sharpness; `shape, not a result`)
- **All `111/111` distinct `J(o)` matrices** (`256/256` cuts) have **exact `2`-term `4`-qubit Pauli expansions `(P_1 +- P_2) / sqrt(2)`** (`coeffs = +-(1/2)*sqrt(2)`), with `P_1 * P_2 = r(o) mod 2` (`111/111` exact matches).
- **Exact `4`-qubit dictionary of `r(a, b, c) mod 2` on `(P_F, D_{5,0}, D_{5,1}, A_3)`:**
  - `c_PF -> ZIII`, `c_ZD -> IZII`, `c_XD -> IXII`, `c_iD -> i * IIZI`, `c_jD -> -i * IIYI`, `alpha_7 -> i * IIIZ`, `alpha_8 -> -i * IIIY`.
  - Hence for every `(a, b, c) in {0, 1}^3`:
    - `Q = 0` (`a != b`, `o_2 == o_3`): `r(1,0,0) -> IZIX`, `r(1,0,1) -> IZIY`, `r(0,1,0) -> ZZIX`, `r(0,1,1) -> ZZIY`.
    - `Q = +-1` (`a == b`, `o_2 != o_3`): `r(0,0,0) -> IYYX`, `r(0,0,1) -> IYYY`, `r(1,1,0) -> ZYYX`, `r(1,1,1) -> ZYYY`.
  - In compact form: `r(a, b, c) mod 2` on `(P_F, D_{5,0}, D_{5,1}, A_3)` is `(I if b=0 else Z)_{PF} tensor (ZI if o_2==o_3 else YY)_{D5} tensor (X if c=0 else Y)_{A3}`.
- **Exact quadrant Pauli patterns and entanglement spectra across all `111` `J(o)` (`1776` computational states):**
  1. **`o_2 == o_3`, `b = 0` (`Q = 0, Y = -1/2`, `24` `J`, `64` cuts):** `P_F` in `{II, ZZ}` (`rank 1`), `D_{5,0}` in `{IZ}`, `D_{5,1}` in `{XX, YY}`, `A_3` in `{XZ, YZ}`. All `384/384` computational states have **`rank = 1, S / ln 2 = 0`** across all `5` bipartitions (`PFD5|A3`, `D5|PFA3`, `PF|D5A3`, `D50|rest`, `D51|rest`). Representative `bip`: `-(ZIXX + ZZXZ)/sqrt(2)`; `hub`: `-(IIYZ + IZYY)/sqrt(2)`.
  2. **`o_2 == o_3`, `b = 1` (`Q = 0, Y = +1/2`, `30` `J`, `64` cuts):** `P_F` in `{IZ}` (`rank 2` across `PF|rest`), `D_{5,0}` in `{IZ}`, `D_{5,1}` in `{XX, YY}`, `A_3` in `{XZ, YZ}`. All `480/480` computational states have **`rank = 1, S / ln 2 = 0`** across all `5` bipartitions. Representative: `(-IIYZ + ZZYX)/sqrt(2)`.
  3. **`o_2 != o_3`, `b = 0` (`Q = +-1, Y = -1/2`, `31` `J`, `64` cuts):** `P_F` in `{II, ZZ}`, `(D_{5,0}, D_{5,1})` in `{(IY, IY), (XZ, XZ)}`, `A_3` in `{XZ, YZ}`. All `496/496` computational states have **`PF|rest` at `rank = 1, S = 0`**, and **`PFD5|A3`, `D5|PFA3`, `D50|rest`, `D51|rest` ALL at `rank = 2, S / ln 2 = 1` (`eigenvalues (1/2, 1/2)`)**, i.e., an exact **`3`-qubit GHZ state** across `(D_{5,0}, D_{5,1}, A_3)`!
  4. **`o_2 != o_3`, `b = 1` (`Q = +-1, Y = +1/2`, `26` `J`, `64` cuts):** `P_F` in `{IZ}`, `(D_{5,0}, D_{5,1})` in `{(IY, IY), (XZ, XZ)}`, `A_3` in `{XZ, YZ}`. Again all `416/416` computational states have `PF|rest` at `S = 0` and all `4` remaining bipartitions at **`rank = 2, S / ln 2 = 1`** (`3`-qubit GHZ state on `(D_{5,0}, D_{5,1}, A_3)`).

## Failed predictions and slips
- **Failed predictions:** None of P1, P2, P3 failed. (Note: the prompt's preliminary question whether `s_r` maps all `matter (64) <-> mirror (64)` was already corrected in our pre-run P2 to `32` moved and `32` fixed, which held `8/8`. Also P3 revealed the sharper fact that the `57` `Q = +-1` operators produce `3`-qubit GHZ states on `(D_{5,0}, D_{5,1}, A_3)` rather than mere `2`-qubit Bell pairs.)
- **Slips:** None in code (`run.py` ran cleanly on first execution in `15.07s`).

## Limits
- Pure Python 3.9.6 exact arithmetic (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`).
- One round, not yet read by a hostile reader; no Lean proof; no comparison with experimental measurements.
