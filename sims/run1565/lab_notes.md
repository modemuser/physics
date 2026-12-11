# Run 1565 (Wave 19A) Lab Notes: Arf / Bott-Periodicity Ladder (`E_8..E_40`), `F_2` Coxeter Orders (`E_8..E_24`), and `128D` `SO(128)` / `SU(128)` Spinors (`E_12..E_15`)

**Date:** 2026-11-28  
**Standing:** Clean crystal only (`tower/e8.py`, `tower/stack.py`, `sims/run1512/run.py`, `sims/run1556/run.py`, `sims/run1558/run.py`, `sims/run1561/script.py`). Pure Python 3.9 stdlib (`int`, `math`, `random`, `collections`, `json`). Zero long dashes.

---

## Searched first (from coordinator)

- `python3 scripts/registry.py find Bott periodicity Arf invariant 128D O-minus Potts L=3 Lambda3` -> `0` records; `seen.py` -> `0` lines.
- `python3 scripts/registry.py find Mahler conductor elliptic curve Euler generating function Salem length 21 23` -> `0` records; `seen.py` -> `0` lines.

---

## What is put in

1. The clean-crystal `E_8` Cartan matrix and Bourbaki node order from `tower/e8.py` (edges `(1,3), (3,4), (4,2), (4,5), (5,6), (6,7), (7,8)`), extended as a chain `8-9-10-...-N` (`tower/stack.py` gives `E_9`, `E_{10}`), giving `C_N` for `N = 8..40`.
2. The `F_2` symplectic form `omega_N` (adjacency mod 2 of `C_N`) and quadratic form `q_N(x) = (sum_i x_i + sum_{i<j, adj} x_i x_j) mod 2` corresponding to `T_k^2 = -I` and `T_i T_j = (-1)^{omega(e_i, e_j)} T_j T_i`.
3. The explicit `32D` `E_{10}` generators `T_1^(32)..T_{10}^(32)` and `Z_{32}` from `sims/run1558/run.py` / `sims/run1561/script.py`, lifted to `64D` `SU(64)` (`E_{12}`, `E_{13}`) and `128D` `SO(128)` / `SU(128)` (`E_{12}`, `E_{13}`, `E_{14}`, `E_{15}`).
4. Textbook group classifications (`O^{+-}(2k, 2)`, `Sp(2k, 2)`, extraspecial `2`-groups `2^{1+2k}_{+-}`, Arf invariant, Frobenius-Schur indicator) used as standard mathematical structure (marked `textbook`).

---

## Predictions (before running code)

- **P1 (Exact Arf-invariant / Bott-periodicity ladder across `E_8..E_40`):**
  1. For all `N = 8..40`, `det(C_N) = -(N - 9)`, so `omega_N` has radical dimension `0` for even `N = 2k` and `1` for odd `N = 2k+1`.
  2. For every even `N = 2k` (`N = 8, 10, ..., 40`), the pairs `(a_m, b_m) = (e_2 + e_5 + e_7 + e_9 + ... + e_{2m-1}, e_{2m})` for `m = 5..k` form pairwise orthogonal hyperbolic pairs orthogonal to `E_8` with `q(b_m) = 1` and `q(a_m) = (m - 1) mod 2`. Because `Arf(E_8) = 0`, `Arf(E_{2k})` is **strictly periodic with period 8 in `N` (period 4 in `k`)**:
     - `N = 0, 2 (mod 8)`: `Arf = 0`, extraspecial group `2^{1+N}_+`, `FS = +1`, minimal complex dim `2^{N/2}` = minimal real dim `2^{N/2}` (`SO(2^{N/2})`), orthogonal group `O^+(N, 2)`.
     - `N = 4, 6 (mod 8)`: `Arf = 1`, extraspecial group `2^{1+N}_-`, `FS = -1` (quaternionic, NO `GL(2^{N/2}, R)` realization), minimal complex dim `2^{N/2}` vs minimal real dim `2^{N/2 + 1}` (`SO(2^{N/2 + 1})`), orthogonal group `O^-(N, 2)`.
  3. For every odd `N = 2k + 1` (`N = 9, 11, ..., 39`), the unique nonzero radical vector is `r_N = e_2 + e_5 + e_7 + e_9 + ... + e_N` (supported on `k` pairwise non-adjacent nodes), so `q_N(r_N) = k mod 2`:
     - When `k` is even (`N = 1 (mod 4)`), `q_N(r_N) = 0`, `q_N` descends to `F_2^{2k}`, and `<M_1..M_N>` stays inside `O^+(2k, 2)` (`N = 1 mod 8`) or `O^-(2k, 2)` (`N = 5 mod 8`).
     - When `k` is odd (`N = 3 (mod 4)`), `q_N(r_N) = 1`, `q_N` does not descend, and `<M_1..M_N>` widens `O^{+-}(2k, 2)` to `Sp(2k, 2)`.

- **P2 (`F_2` Coxeter order ladder across `N = 8..24`):**
  1. Sequential and bipartite Coxeter elements have identical `F_2` charpolys and multiplicative orders.
  2. Known rungs: `N=8: 15 (2^4 - 1)`, `N=9: 30` (on `F_2^9`; `15` or `30` on `F_2^8`), `N=10: 31 (2^5 - 1)`, `N=11: 33 (2^5 + 1)`, `N=12: 102 = 6*(2^4 + 1)`, `N=13: 68 = 4*(2^4 + 1)` on quotient (`68` or `136` on `F_2^{13}`).
  3. Across `N = 14..24`, self-reciprocal `F_2` charpolys split into self-reciprocal irreducibles of even degree `2m` (order dividing `2^m + 1`), reciprocal pairs of degree `m + m` (order dividing `2^m - 1`), and `(x+1)^e` Jordan blocks (powers of `2`).

- **P3 (`128D` `SO(128)` lift of `E_{12}, E_{13}` and `128D` test of `E_{14}, E_{15}`):**
  1. Direct realification `SU(64) -> SO(128)` for `E_{12}` and `E_{13}` gives exact `ord_{SO(128)}(U_{W12}) = 102` and `ord_{SO(128)}(U_{W13}) = 68`.
  2. `E_{14}` generates `H_{14}^- = 2^{1+14}_-` with `FS = -1` (`8,128` `q_-=0`, `8,256` `q_-=1` over `16,384` cosets), obstructed in `SO(128)` and `GL(128, R)` (minimal real dim `256`). Inside `H_{14}^+ = 2^{1+14}_+`, `E_{12}` embeds and any `E_{14}` completion has `q_+ = 0`.
  3. In `SU(128)`, `E_{14}` generates `O^-(14, 2)` and `E_{15}` widens to `Sp(14, 2)`, with `ord_{SU(128)}(U_{W14})` and `ord_{SU(128)}(U_{W15})` equal to small `2`-power / `8`-divisor multiples of their `F_2^{14}` orders.

---

## Results (`sims/run1565/run.py`, `42.954s`)

1. **Part 1 (`E_8..E_40` Arf / Bott ladder, `1.274s`, `computed`, `by hand`):**
   - `det(C_N) = -(N - 9)` exact for all `N = 8..40`; `rad_dim = 0` (even `N`), `1` (odd `N`).
   - **P1 confirmed:** `Arf(E_{2k}) = [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0]` for `N = 8, 10, ..., 40` (strict period 8 in `N`, period 4 in `k`).
   - For odd `N = 9..39`, `r_N = e_2 + e_5 + e_7 + ... + e_N` (`k` nodes) has `q_N(r_N) = k mod 2 = [0, 1, 0, 1, ...]`.
   - Direct orbit counts on `F_2^{2k}` verified for all `N = 8..17`:
     * `N = 8, 9`: `{1, 135, 120}` (`O^+(8, 2)`).
     * `N = 10`: `{1, 527, 496}` (`O^+(10, 2)`).
     * `N = 11`: `{1, 1023}` (`Sp(10, 2)`).
     * `N = 12, 13`: `{1, 2015, 2080}` (`O^-(12, 2)`).
     * `N = 14`: `{1, 8127, 8256}` (`O^-(14, 2)`).
     * `N = 15`: `{1, 16383}` (`Sp(14, 2)`).
     * `N = 16, 17`: `{1, 32895, 32640}` (`O^+(16, 2)`).

2. **Part 2 (`F_2` Coxeter order ladder `N = 8..24`, `0.576s`, `computed`):**
   - Sequential and bipartite orders and `F_2` charpolys agree across all `N = 8..24`, and all `F_2` charpolys are self-reciprocal.
   - Exact `(ord_full, ord_quot)` values:
     * `N=8: 15 (= 2^4-1)`
     * `N=9: (60, 30)` (`(x+1)^3` on `F_2^9` vs `(x+1)^2` on `F_2^8`)
     * `N=10: 31 (= 2^5-1)`
     * `N=11: (33, 33) (= 2^5+1)`
     * `N=12: 102 (= 6*17)`
     * `N=13: (136, 68) (= 8*17, 4*17)`
     * `N=14: 155 (= 5*31)`
     * `N=15: (63, 63) (= 2^6-1)`
     * `N=16: 99 (= 9*11)`
     * `N=17: (508, 254) (= 4*127, 2*127)`
     * `N=18: 780 (= 12*65)`
     * `N=19: (635, 635) (= 5*127)`
     * `N=20: 1025 (= 2^{10}+1)` (irreducible deg-20 self-reciprocal)
     * `N=21: (1032, 516) (= 8*129, 4*129)`
     * `N=22: 2015 (= 31*65)`
     * `N=23: (645, 645) (= 5*129)`
     * `N=24: 7710 (= 30*257)`
   - Notice the exact parity rule for odd `N = 9..23`: `N = 1 mod 4` (`9, 13, 17, 21`) has `ord_full = 2 * ord_quot` and `(x+1)` mult `3` or `5`; `N = 3 mod 4` (`11, 15, 19, 23`) has `ord_full = ord_quot` and `(x+1)` mult `1`.

3. **Part 3 (`128D` `SO(128)` and `SU(128)`, `38.330s`, `computed`, `by hand`):**
   - **3a (`SO(128)` realification, `3.725s`):** `E_{12}` and `E_{13}` lift cleanly to `SO(128)` (`12` edges, `66` non-edges verified on `S_k` and `T_k`), giving `ord_{SO(128)}(U_{W12}) = 102` and `ord_{SO(128)}(U_{W13}) = 68` (sequential & bipartite).
   - **3b (`H_{14}^+` obstruction vs `SU(128)` `E_{14}, E_{15}`, `34.605s`):**
     * `H_{14}^+ = 2^{1+14}_+` (`32,768` elements, `16,384` cosets: `8,256` `q_+=0`, `8,128` `q_+=1`, `FS = +1`) embeds `E_{12}`, and all `6` completions `(v_{13}, v_{14})` to `E_{14}` inside `H_{14}^+` have `q_+(v_{13}) = 0` (symmetric, obstructed in `so(128)`).
     * `H_{14}^- = 2^{1+14}_-` (`32,768` elements, `16,384` cosets: `8,128` `q_-=0`, `8,256` `q_-=1`, `FS = -1`) is proved directly by coset enumeration, excluding any `GL(128, R)` realization of `E_{14}`.
     * Genuine `E_{14}` and `E_{15}` in `SU(128)`: `14` edges & `91` non-edges verified; `T_{15} = -i (sigma_z x I_{64})` projects to `a_7` (`q_- = 0`), widening `O^-(14, 2)` to `Sp(14, 2)`.
     * Exact `SU(128)` orders (sequential & bipartite): `U_{W14}^{155} = -I_{128}` (`ord = 310 = 2 * 155`), and `U_{W15}^{63} = (-1 + i)/sqrt(2) * I_{128}` (`ord = 504 = 8 * 63`).

---

## Failed predictions and slips

- **Failed sub-prediction in P2 (`N=9`):** Predicted `ord_{F_2^9}(M_{W9}) = 30` (and `15` or `30` on `F_2^8`). Actual values are **`ord_{F_2^9}(M_{W9}) = 60`** (`(x+1)^3` factor gives `4` times `lcm(3,5)=15`) and **`ord_{F_2^8}(\bar{M}_{W9}) = 30`** (`(x+1)^2` gives `2` times `15`).
- **Minor slip in Part 3B test design (fixed):** Initially tried to test `E_{14}` completions inside `H_{14}^+` starting from a linearly dependent `E_{13}` embedding (`v_{13} = a_6`, where `r_{13} = 0` makes the 13th anticommutation equation inconsistent); corrected to start from the nondegenerate `E_{12}` embedding and enumerate all `6` pairs `(v_{13}, v_{14})` completing `E_{12}` to `E_{14}` inside `H_{14}^+`.
- **Minor coding slips (fixed before final run):** Operator precedence `|` vs `^` in `v11, v13` and 3-tuple unpacking of `gi_mat_pow_scaled`.

---

## Limits

- `128 x 128` charpolys in `Z[x]` / `Q(sqrt(2), i)[x]` were not computed in `run.py` to keep total runtime under ~45s (`42.954s` achieved).
- Direct `F_2` orbit enumeration was performed for `N = 8..17` (`<= 65,536` vectors); `O^{+-}(2k, 2)` and `Sp(2k, 2)` generation for `N = 18..40` rests on the `N <= 17` base cases plus textbook Dickson / McLaughlin transvection generation theorems (`textbook`).
- One round only; not yet checked by a hostile second read or Lean proof.
