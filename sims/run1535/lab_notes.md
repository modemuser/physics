# Lab Notes: Run 1535 (Half-Day `weakpair` Subgroup `<s_{r(a,b,c)}>`, `<J(o)>` in `G_E8`, 30-Step `Q = +-1` GHZ Day Entanglement, and Tits Spinor Signs)

Date: 2026-11-28
Status: Completed (`62.02s`, pure Python 3.9.6 stdlib, `sims/run1535/run.py`, `sims/run1535/results.json`).

## Searched first (carried from coordinator)
1. `"GHZ 61 double pocket theta weak"` -> 0 records.
2. `"E38 cuts 137 billion modular trace"` -> 0 records.

Prior clean-crystal records used as base: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, `Physics/SpaceTime/TitsShift.lean` (`CRY-282`, `CRY-286`, `CRY-287`, `CRY-290`), `sims/run1510/run.py`, `sims/run1512/run.py`, `sims/run1519/run.py` (`CRY-301`), `sims/run1523/run.py`, `sims/run1526/run.py`, `sims/run1529/run.py` (`CRY-314`), and `sims/run1531/run.py`.

## What is put in
- Clean crystal only: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, `Physics/SpaceTime/TitsShift.lean` (exact `n_i`, `n_i^{-1}`, `B_8`, `P_F = n_2^2 n_5^2`, `nRoot8` formulas), plus exact `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`, Tensor Basis, and `F_2^8` / Schreier-Sims builders from `sims/run1510/run.py`, `sims/run1512/run.py`, `sims/run1519/run.py`, `sims/run1523/run.py`, `sims/run1526/run.py`, `sims/run1529/run.py`, and `sims/run1531/run.py`.
- Pure Python 3.9 stdlib only (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`). No `numpy`, no `sympy`, no `.venv`, no old-map files, no comparison with experimental measurements.
- Orientation convention: `EDGES9_1BASED = e8.EDGES + [(8, 9)]` (`CRY-301`), where node `9` is the ninth, closing node `THETA` hung on node `8`.
- Every physics word ("weakpair", "matter", "mirror", "Yukawa", "L <-> R", "electric charge", "hypercharge", "weak isospin", "Z_GUT", "B-L", "HML", "entanglement", "GHZ", "spinor", "double cover", "Pauli", "qubit") is explicitly **shape, not a result**.

## Predictions (stated before running)

### P1: Subgroups `<s_{r(a,b,c)}>` in `W(E8)` and `<J(o)>` in `G_E8`
- **P1a (in `W(E8)`):** The `8` half-day `weakpair` roots `r(a, b, c) = (1, 1+a, 2, 3, 2+b, 2, 1+c, 1)` (`a, b, c in {0, 1}`) span a rank `<= 4` finite root system (`D_4`, `A_3`, or `A_2 + A_2`; specifically `r(a,b,c) = r(0,0,0) + a*e_1 + b*e_4 + c*e_6` lies in the `D_4` star `{r_0, e_1, e_4, e_6}`), so `H_8 = <s_{r(a,b,c)}>` is a small finite Weyl group with `|H_8| <= 192`. Meanwhile `H_neutral = <s_r : Q = 0>` (`4` roots) and `H_charged = <s_r : Q = +-1>` (`4` roots) each span rank `3` (`A_3`, order `24`, with orthogonal `pair = 0` and `A_2` `pair = +-1` pairs; `H_neutral` preserves `Q` and `HML`). We will also compute the exact orbits of `H_8`, `H_neutral`, and `H_charged` on the `128` matter+mirror roots (`64` matter + `64` mirror).
- **P1b (in `G_E8 <= SO(16)`):** Every `J(o)` (`111/111`) normalizes `2^{1+8}_+` and projects in `O^+(8, 2)` (`GL(8, F_2)`) onto `s_{r(o)} mod 2`. Thus `<J(o) : all 111>` projects onto `H_8 mod 2` in `O^+(8, 2)`, giving a small explicit subgroup of `G_E8` (at most `512 * |H_8 mod 2| <= 98,304`, vastly smaller than `|G_E8| = 178,362,777,600`), and similarly for `<J(o) : 54 neutral>` and `<J(o) : 57 charged>`.

### P2: Full 30-step lifted day `U_W9(o)^k` (`k = 0..30`) across all 4 quadrants `(o_2 == o_3, b)` (`shape, not a result`)
- **P2a:** Picking 1 canonical representative cut from each of the 4 quadrants (`(Q=0, Y=-1/2)` using `bip` as control, `(Q=0, Y=+1/2)`, `(Q=-1, Y=-1/2)`, and `(Q=+1, Y=+1/2)`), on the `Q = +-1` cuts `k = 15` stays entangled as an exact `3`-qubit GHZ state (`S / ln 2 = 0` on `P_F | rest`, `S / ln 2 = 1` on `(P_F, D_5) | A_3`, `D_5 | (P_F, A_3)`, `D_{5,0} | rest`, and `D_{5,1} | rest`), while `k = 30` revives to `S = 0` (`U_W9(o)^{30} = +I`).
- **P2b:** `<psi_k | P_F | psi_k>` stays `0` at all `k not in {0, 15, 30}` on ALL `4` quadrants (`16/16` computational states), and stays `+1` on `V_+` (`-1` on `V_-`, no sign flip) at `k = 15` because `J(o)` commutes with `P_F` on all `256/256` cuts.

### P3: Universal Tits double-cover lifts `n_{r(a,b,c)}` on the `64` matter + `64` mirror roots (`CRY-282`, `TitsShift.lean`)
- Constructing `n_r = n_{i_1} ... n_{i_k} n_j n_{i_k}^{-1} ... n_{i_1}^{-1}` from `TitsShift.lean`'s universal simply-laced Tits action `n_i(v, e)` for all `8` `weakpair` roots `r(a, b, c)`:
  1. Every `n_{r(a,b,c)}` commutes with `P_F = n_2^2 * n_5^2` on all `240` roots (`pair8(r, kMatter) = r[5] = 2` is even).
  2. Every `n_{r(a,b,c)}` satisfies `n_r^2(v, e) = (v, e + pair8(v, r) mod 2)` and `n_r^4 = +I` on all `240` roots, giving an exact double-cover `-1` spinor sign (`n_r^2 = -1`) on all `32` Yukawa-moved (`L <-> R`) matter roots and `+1` (`n_r^2 = +1`) on all `32` fixed matter roots.
  3. Among all `8 x 8` pairs `(r_1, r_2)` of half-day `weakpair` roots, orthogonal pairs (`pair8(r_1, r_2) = 0`) commute with `+1` (`[n_{r_1}, n_{r_2}] = +I` on all `240` roots), while `pair8(r_1, r_2) = +-1` pairs obey braid relations (and we inspect whether any pair anticommutes or twists by a torus sign).

---

## Results (computed in `sims/run1535/run.py`, `62.02s`)

### P1 Results (P1a and P1b HELD 100%)
- **P1a (`W(E8)` subgroups):**
  - Exact `8 x 8` pairing matrix: `pair8(r(a_1, b_1, c_1), r(a_2, b_2, c_2)) = 2 - d_H((a_1, b_1, c_1), (a_2, b_2, c_2))` (`64/64` pairs).
  - **`H_8 = <s_{r(a,b,c)}>`:** Exact group order **`192`** (`W(D_4)`), root subsystem size **`24`** (`12` positive), rank **`4`**, Dynkin degrees `[1, 1, 1, 3]` with `D_4` Cartan matrix `[[2,0,0,-1],[0,2,0,-1],[0,0,2,-1],[-1,-1,-1,2]]`. Injects isomorphically into `O^+(8, 2)` (`mod2_image_order = 192`). Preserves `P_F` (`128` matter+mirror) and `HML`, does NOT preserve `Q`. Partitions the `128` matter+mirror roots into **`16` orbits of size `8`** (`4` matter + `4` mirror per orbit: `2` each from `C1, C2, -C3, -C4` or `2` each from `-C1, -C2, C3, C4`), constant `HML`, and `Q` spanning two values `{q, q+1}`.
  - **`H_neutral = <s_r : Q = 0>` (`4` roots):** Exact group order **`24`** (`W(A_3) ~ S_4`), mod-2 image order **`24`**, root subsystem size **`12`** (`6` positive), rank **`3`**, Dynkin degrees `[1, 1, 2]` with `A_3` Cartan matrix `[[2,-1,-1],[-1,2,0],[-1,0,2]]`. Preserves `P_F`, `Q`, and `HML`. Partitions the `128` matter+mirror roots into **`32` orbits of size `4`** (`2` matter + `2` mirror per orbit: `1` each from `C1, C2, -C3, -C4` or `-C1, -C2, C3, C4`), each with constant `Q` and constant `HML`.
  - **`H_charged = <s_r : Q = +-1>` (`4` roots):** Exact group order **`24`** (`W(A_3) ~ S_4`), mod-2 image order **`24`**, root subsystem size **`12`** (`6` positive), rank **`3`**, `A_3` Cartan matrix. Preserves `P_F` and `HML`, does NOT preserve `Q`. Partitions the `128` matter+mirror roots into **`32` orbits of size `4`** (`2` matter + `2` mirror, `Q` spanning `{q, q+1}`).
- **P1b (`G_E8 <= SO(16)` subgroups):**
  - All `111/111` distinct `J(o)` matrices normalize `2^{1+8}_+` and match `s_{r(o)} mod 2` in `O^+(8, 2)`.
  - **`<J(o) : all 111>`:** Mod-2 image order **`192`** (`W(D_4)`, Schreier-Sims orbits `[1, 12, 1, 4, 1, 2, 1, 2]`), exact kernel `K = G \cap 2^{1+8}_+` order **`128`** (contains `-I`, `64` cosets forming a `6`-dimensional subspace of `F_2^8`, containing `c_PF`), total group order **`24,576`** (index **`7,257,600`** in `G_E8`).
  - **`<J(o) : 54 neutral Q = 0>`:** Mod-2 image order **`24`** (`W(A_3) ~ S_4`, Schreier-Sims orbits `[1, 6, 1, 1, 1, 2, 1, 2]`), exact kernel order **`64`** (contains `-I`, `32` cosets forming a `5`-dimensional subspace of `F_2^8`, containing `c_PF`), total group order **`1,536`** (index **`116,121,600`** in `G_E8`).
  - **`<J(o) : 57 charged Q = +-1>`:** Mod-2 image order **`24`** (`W(A_3) ~ S_4`), exact kernel order **`64`** (`32` cosets, `5`-dimensional subspace, contains `-I` and `c_PF`), total group order **`1,536`** (index **`116,121,600`** in `G_E8`).

### P2 Results (`U_W9(o)^k` for `k = 0..30` across all `4` quadrants; `shape, not a result`)
Canonical representatives chosen:
- `(True, 0)` (`Q=0, Y=-1/2`, `bip` control): `o = [0, 1, 0, 0, 1, 0, 1, 0]`, `r = (1, 2, 2, 3, 2, 2, 2, 1)`.
- `(True, 1)` (`Q=0, Y=+1/2`): `o = [0, 0, 0, 0, 0, 0, 0, 1]`, `r = (1, 1, 2, 3, 3, 2, 2, 1)`.
- `(False, 0)` (`Q=-1, Y=-1/2`): `o = [0, 0, 0, 1, 0, 0, 0, 0]`, `r = (1, 1, 2, 3, 2, 2, 1, 1)`.
- `(False, 1)` (`Q=+1, Y=+1/2`): `o = [0, 0, 0, 1, 0, 0, 0, 1]`, `r = (1, 2, 2, 3, 3, 2, 2, 1)`.

Results:
- **P2a HELD 100%:** On both `Q = +-1` representatives (`(False, 0)` and `(False, 1)`), at `k = 15`, all `16/16` computational states give exact `3`-qubit GHZ spectra `S / ln 2 = 0` on `P_F | rest` and `S / ln 2 = 1` (`eigenvalues (1/2, 1/2)`) on all `4` remaining cuts (`(P_F, D_5)|A_3`, `D_5|(P_F, A_3)`, `D_{5,0}|rest`, `D_{5,1}|rest`). Meanwhile on both `Q = 0` representatives (`(True, 0)` and `(True, 1)`), `k = 15` gives `S = 0` across all `5` cuts. On all `4` quadrants, `U_W9(o)^{30} = +I` (`S = 0` across all `5` cuts). Also, at every `k = 0..30` on all `4` quadrants, all `16` initial computational states share identical reduced-density-matrix spectra (`all_16_identical_spectra = True`).
- **P2b PARTIALLY FAILED ON BOTH `Q = +-1` QUADRANTS (SURPRISE):**
  - On both `Q = 0` cuts (`(True, 0)` and `(True, 1)`), `<P_F>(k) = 0` at every `k not in {0, 15, 30}` (`0` nonzero intermediates), and `<P_F>(15) = +1` on `V_+` (`-1` on `V_-`).
  - On BOTH `Q = +-1` cuts (`(False, 0)` and `(False, 1)`), `<P_F>(15) = +1` on `V_+` (`-1` on `V_-`, no sign flip at `k = 15`, holding for the `k = 15` part of P2b). **HOWEVER, at `k = 2` and `k = 17` (`= 15 + 2`), `<P_F>(k)` IS NONZERO (`+1` or `-1`, specifically `(-1)^{pf + a_1 + b}`!) across all `16/16` states (`32` nonzero `(k, state)` pairs per cut)!** Even more: on both `(False, 0)` and `(False, 1)`, at `k = 2` all `5` bipartitions drop to `S = 0` (a complete intermediate product-state revival at `k = 2` with chiral `V_+ <-> V_-` exchange controlled by `a_1 ^ b`), and at `k = 17 = 15 + 2` the state returns to the exact `3`-qubit GHZ entropy signature `(0, 1, 1, 1, 1)` with `<P_F> in {-1, +1}`! (Also `k = 1` on `(False, 0)` and `k = 29` on `(False, 0)` have `S = (0, 0, 0, 1, 1)`, i.e. `P_F` and `A_3` unentangled while `D_{5,0}, D_{5,1}` form a Bell pair.)

### P3 Results (P3 HELD 100%, with exact Tits group structure)
- All `8/8` word-constructed Tits lifts `n_{r(a,b,c)}` match `nRoot8(r, c_r)` on all `480` states `(v, e)` (`240` roots x `2` signs), with `c_r = b` (`0` for `b=0`, `1` for `b=1`) for the shortest BFS words from `e_0` (`j = 0`).
- All `8/8` satisfy `n_r^2(v, e) = (v, e + pair8(v, r) mod 2)`, `n_r^4 = +I`, and `n_r * P_F = P_F * n_r` identically on all `480` states (`240` roots).
- On the `64` matter roots (`C1..C4`) and `64` mirror roots (`-C1..-C4`):
  - All `32` Yukawa-moved (`L <-> R`) matter roots (`pair8(v, r) = +-1`) acquire `n_r^2 = -1` (exact double-cover `-1` spinor sign), and all `32` fixed matter roots (`pair8(v, r) = 0`) acquire `n_r^2 = +1` (and even at first power `n_r(v, 0) = (v, 0)`, i.e. `+1` on `32/32` fixed roots!). Same `32` `-1` / `32` `+1` split on the `64` mirror roots.
- Exact `8 x 8` commutation / braid summary among the `8` lifts:
  - Orthogonal pairs (`pair8(r_1, r_2) = 0`, `12` pairs `i < j`): `[n_1, n_2] = +I` identically on all `480` states (independent of `c_1, c_2 in {0, 1}`), and `(n_1 n_2)^4 = +I` (not order `2`, because `(n_1 n_2)^2 = h_{r_1}(-1) h_{r_2}(-1)`!).
  - `pair8 = -1` (`4` pairs) and `pair8 = +1` (`12` pairs): `(n_1 n_2)^3 = +I`, and BOTH `n_1 n_2 n_1 = n_2 n_1 n_2` AND `n_1 n_2^{-1} n_1 = n_2^{-1} n_1 n_2^{-1}` hold identically on all `480` states!
  - Faithful group orders on the `480` root states: `<n_{r(a,b,c)} : all 8>` has order **`3,072 = 16 * 192`** (`Z_2^4 . W(D_4)`, no `-I` on `240` roots because `D_4` does not span `E_8`); `<n_r : Q = 0>` (`T_neutral`) and `<n_r : Q = +-1>` (`T_charged`) each have order **`192 = 8 * 24`** (`Z_2^3 . W(A_3)`, no `-I`).

## Failed predictions and slips
- **Failed prediction:** **P2b failed on both `Q = +-1` representative cuts** (`(False, 0)` with `o = [0,0,0,1,0,0,0,0]` and `(False, 1)` with `o = [0,0,0,1,0,0,0,1]`): instead of `<P_F>(k) = 0` for all `k not in {0, 15, 30}`, `<P_F>(k)` equals `(-1)^{pf + a_1 + b} in {+1, -1}` across all `16/16` states at **`k = 2`** (complete `S = (0,0,0,0,0)` revival) and **`k = 17` (`= 15 + 2`)** (`3`-qubit GHZ state `S = (0, 1, 1, 1, 1)`), giving `32` nonzero `(k, state)` pairs per cut. (Note: P2b did hold at `k = 15`, where `<P_F>(15) = +1` on `V_+` and `-1` on `V_-` on all `4` quadrants, and held for all `k` on both `Q = 0` representatives.)
- **Slips fixed during run:**
  1. Initial `run.py` sorted `orbits` by `o["Q_values"]` containing mixed `int` and `str` (`TypeError`); fixed by sorting on `[str(x) for x in o["Q_values"]]`, and cast `charges.electric(r)` to `int` in `hd_lifts` for JSON serialization.
  2. Total runtime was `62.02s` (slightly above the `40s` target, cleanly completed with exit code `0`).

## Limits
- Pure Python 3.9.6 exact arithmetic (`int`, `Fraction`, `Q(sqrt(2))`, dyadic `Z[sqrt(2)]`, `Q(sqrt(2), i)`).
- Part 2 tested 1 canonical representative cut per quadrant (`4` of `256` cuts); whether `<P_F>(2) != 0` happens on ALL `128` `Q = +-1` cuts or depends on `o` within a quadrant is not yet checked across all `256` cuts.
- One round, not yet read by a hostile reader; no Lean proof for the `16D` and `W(D_4)` group orders; no comparison with experimental measurements.

