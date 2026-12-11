# Lab Notes: Run 1534 (Wave 11)

Date: 28 Nov 2026
Script: `sims/run1534/run.py` (`python3 sims/run1534/run.py`, pure Python 3.9 stdlib + `tower/`)
Output: `sims/run1534/results.json`

## Searched first (carried from coordinator)
1. `"GHZ 61 double pocket theta weak"` -> 0 records.
2. `"E38 cuts 137 billion modular trace"` -> 0 records.
3. Prior clean-crystal modules and runs referenced: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, `sims/run1517/run.py`, `sims/run1529/run.py`, `sims/run1532/run.py`.

## What is put in
- Clean crystal only: `tower/e8.py`, `tower/charges.py`, `tower/standard_model.py`, pure Python 3.9 stdlib (`int`, `Fraction`, `math`, `itertools`, `collections`, `random`, `json`).
- Diagrams `C_N` (`N = 13, 18, 25, 38, 61`): Bourbaki `E_8` on nodes `1..8`, closing node `9` (the ninth mirror where the stack meets `E_8`) attached to `8`, web node `10` attached to `9`, and path nodes `11..N`.
- Bipartite full turn `T_N = G_N * F_N` with `F_N = {i in 1..N : i in {2, 3} or (i >= 5 and i is odd)}` and `G_N = {1..N} \ F_N`.
- Four matter copies (`tower/standard_model.py`, put-in reading): `C_1 = (1, 0, 0)`, `C_2 = (1, 1, 0)`, `C_3 = (1, 1, 1)`, `C_4 = (-3, -2, -1)` (16 roots each, embedded in `Z^N` as `v_r = r + (0,) * (N - 8)`), with species names (`u, d, u^c, d^c, nu, e, e^c, nu^c`) and charges (`T3, Y, Q`, colour) from `tower/charges.py` and `tower/standard_model.py` (marked **shape, not a result**).
- Exact `E_9` orientation bit convention of `sims/run1529/run.py`: `EDGES9_1BASED = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]` (`[(0,2),(2,3),(3,1),(3,4),(4,5),(5,6),(6,7),(7,8)]` 0-based), where bit `o_k = 1` means `a -> b` (`a` acts before `b` in evaluation order) and `o_k = 0` means `b -> a`, so `o_bip = (0, 1, 0, 0, 1, 0, 1, 0)` gives `T_9 = G_9 * F_9`.

## Pre-run predictions (written before running `sims/run1534/run.py`)
1. **Part 1 (Tail-Invariance Theorem and all-cut invariance of `E18_Phi12`, `E25_Phi18`, `E38_Phi30`):**
   - **Tail-Invariance Theorem (`by hand`):** For any `N >= 10` and any `E_8` root `v_r = (r, 0, ..., 0)`, `s_{10..N}` fix `v_r` pointwise, and Steinberg flips at `{10..N}` connect all `2^{N-9}` orientations of tail edges `{9..N}` without changing `||P_{V(o)}(v_r)||^2` (to be verified on random tail-flip paths for `E_{18}, E_{25}, E_{38}`).
   - **P1a:** `zero_nodes = [7]` on `E_{18}`, `[8]` on `E_{25}`, and `[9]` on `E_{38}` hold across ALL `256/256` `E_9` cuts (and hence across ALL `2^{17} = 131,072`, `2^{24} = 16,777,216`, and `2^{37} = 137,438,953,472` cuts, via the same `L_v + A_{N-v}` unique-`Phi_h` decoupling mechanism).
   - **P1b:** The exact copy splits (`2 + 1 + 1` on `E_{18}`, `3 + 1` on `E_{25}`, `2 + 1 + 1` on `E_{38}`) and exact per-copy `||P||^2` multisets and quark/lepton means hold across ALL `256/256` `E_9` cuts (hence all `137` billion cuts of `E_{38}`).
   - **P1c:** Count how many distinct `240`-root `||P||^2` vectors appear on `E_{18}`, `E_{25}`, and `E_{38}`: coordinator prediction is that `E_{38}` has ONLY `1` or very few because `E_8` alone is `8D` (so `P_{E38}` on `E_8` might be 100% constant or depend only on `E_8` flips).
2. **Part 2 (Correlation of `E13_Phi8`'s `20` species triples with `Z_GUT` / half-day bits):**
   - **P2:** The `20` zero-projection triples `(z_1, z_2, z_3)` of `E13_Phi8` across `(C_1, C_2, C_3)` split sharply by `o_2 == o_3` (`Z_GUT` invariance / `Q(r) = 0`) or `o_0 == o_1` (colour invariance), isolating which cuts send `nu^c` vs `u/d/e^c` to zero projection.
3. **Part 3 (First double pocket `E_{61}`: `Phi_8` `4D` + `Phi_{18}` `6D` = `10D`):**
   - **P3:** Because `Phi_8` and `Phi_{18}` are distinct irreducible factors of the isometry `T_{61}` with distinct eigenvalues on the unit circle, `V_8` (`zero_nodes = [6, 14, 22, 30, 38, 46, 54]`) and `V_{18}` (`zero_nodes = [8, 26, 44]`) are strictly orthogonal under `C_{61}` (`B_{61}(V_8, V_{18}) == 0`), so `||P_{10}||^2 = ||P_8||^2 + ||P_{18}||^2`, and since BOTH `E13_Phi8` and `E25_Phi18` are `3 + 1`, their joint `10D` pocket in `E_{61}` is ALSO `3 + 1` (`{1, 2, 3}` vs `{4}`) with `0` zero-projection roots.

---

## Results (`python3 sims/run1534/run.py`, `8.3888` seconds)

### Part 1: Tail-Invariance Theorem and all `2^{N-1}` cuts of `E18_Phi12`, `E25_Phi18`, `E38_Phi30` (`by hand`, `computed`)
- **Tail-Invariance Theorem (`by hand`, verified `computed`):**
  1. For any `N >= 10` and any `E_8` root `v_r = (r, 0, ..., 0) in Z^N`, every node `k in {10..N}` has neighbours only in `{9..N}` where `v_r` vanishes, so `s_k(v_r) = v_r` pointwise (`240/240` roots verified on `N = 18, 25, 38`).
  2. By induction on the path `{9, 10, ..., N}` from the leaf `N` down to `10`, valid Steinberg source/sink flips strictly inside `{10..N}` act transitively on all `2^{N-9}` orientations of the tail edges `(9, 10), ..., (N-1, N)` while fixing all `8` `E_9` edges. Since each `s_k` (`k >= 10`) is a `C_N`-isometry fixing `v_r`, the pairing vector `(C_N(b_j, v_r))` and squared projection `||P_{V(o)}(v_r)||^2` are invariant across all `2^{N-9}` tail extensions of any `E_9` orientation. Verified on `20` random `{10..N}` flip walks (`20` distinct tail orientations each) for `E_{18}, E_{25}, E_{38}`: `all_240_pair_vecs_identical = True`, `zero_node` preserved, `Phi_h(T_N) = 0` and `T_N^{h/2} = -I` on `B`.
- **256-cut `E_9` Steinberg BFS (`computed`) covering all `2^{17} = 131,072` (`E_{18}`), `2^{24} = 16,777,216` (`E_{25}`), and `2^{37} = 137,438,953,472` (`E_{38}`) cuts:**
  - **P1a CONFIRMED (`256/256` `E_9` cuts, hence `100%` of all `2^{N-1}` cuts):**
    - `E18_Phi12`: `zero_nodes = [7]` on `256/256` (`sv_nontrivial_count = 0`, `det = 676 = 26^2`, `dim = 4`, `0.682s`).
    - `E25_Phi18`: `zero_nodes = [8]` on `256/256` (`sv_nontrivial_count = 0`, `det = 15987 = 3 * 73^2`, `dim = 6`, `1.089s`).
    - `E38_Phi30`: `zero_nodes = [9]` on `256/256` (`sv_nontrivial_count = 0`, `det = 2927521 = 1711^2`, `dim = 8`, `2.157s`).
    - `Phi_h(T_N(o)) = 0`, `T_N(o)^{h/2} = -I`, and `Gram(B(o)) == Gram(B_0)` hold on all `256/256` cuts for all three rungs.
  - **P1b PARTIALLY FAILED (surprises on copy splits and quark/lepton means across `E_9` cuts):**
    - **`E18_Phi12` (`131,072` cuts):** Does NOT stay `2 + 1 + 1` on all cuts. Split shapes: **`2 + 1 + 1`** on `192/256` `E_9` cuts (`128` cuts `((1,2),(3),(4))` with `o_5 ^ o_6 == 1`; `64` cuts `((1,3),(2),(4))` with `o_5 == o_6 != o_7`), and **`1 + 1 + 1 + 1`** (`((1),(2),(3),(4))`, all four copies distinct!) on **`64/256`** `E_9` cuts (`32,768` `E_{18}` cuts, characterized by `o_5 == o_6 == o_7`, i.e. edges `(6,7),(7,8),(8,9)` aligned). There are `2` distinct unordered 4-copy `||P||^2` multiset tuples, `3` ordered tuples, `6` ordered per-copy `(quark_mean, lepton_mean)` variants (`4` unordered), and `2` pooled `(q, l, L, R, up, down)` variants (`(175/312, 57/104, 63/104, 53/104, 29/52, 29/52)` vs `(57/104, 61/104, 5/8, 51/104, 29/52, 29/52)`), controlled by `o_3 ^ o_4`.
    - **`E25_Phi18` (`16,777,216` cuts):** Does NOT stay `3 + 1` on all cuts. Split shapes: **`3 + 1`** (`((1,2,3),(4))`) on `192/256` `E_9` cuts (`0` matter zeros), and **`2 + 1 + 1`** (`((1,2),(3),(4))`) on **`64/256`** `E_9` cuts (`4,194,304` `E_{25}` cuts, characterized by **`o_5 == o_6 == o_7`**!). On those `64` cuts, `C_3` acquires a zero-projection matter root (`32` `nu^c`, `16` `e^c`, `8` `d`, `8` `u`). There are `2` unordered 4-copy multiset tuples, `4` per-copy `(q, l)` variants, and `2` pooled `(q, l, L, R, up, down)` variants (`(125/219, 107/219, 128/219, 113/219, 241/438, 241/438)` vs `(128/219, 98/219, 247/438, 235/438, 241/438, 241/438)`), controlled by `o_3 ^ o_4`.
    - **`E38_Phi30` (`137,438,953,472` cuts):** Split shape **`2 + 1 + 1`** and unordered 4-copy `||P||^2` multiset tuple hold on **ALL `256/256` `E_9` cuts** (all `137` billion cuts!), with `0` zero-projection roots (`distinct_240_zero_sets = 1`). However, the **labeled** copy grouping alternates between **`((1, 2), (3,), (4,))`** (`128` cuts, `o_5 ^ o_6 == 1`) and **`((1, 3), (2,), (4,))`** (`128` cuts, `o_5 ^ o_6 == 0`), and per-copy `(quark_mean, lepton_mean)` takes `4` ordered variants (`2` unordered) and pooled `(q, l, L, R, up, down)` takes `2` variants (`(665/1711, 593/1711, 660/1711, 634/1711, 647/1711, 647/1711)` vs `(680/1711, 548/1711, 1275/3422, 1313/3422, 647/1711, 647/1711)`), toggled by `o_3 ^ o_4`.
  - **P1c REFUTED (`E_{38}` has `64` vectors, not `1`):**
    - Distinct `240`-root `||P||^2` vectors across `256` `E_9` cuts: **`96`** on `E_{18}` (`37` zero sets), **`96`** on `E_{25}` (`10` zero sets), and **`64`** on `E_{38}` (`1` empty zero set). On `E_{38}`, bit `7` (`(8, 9)`) never changes `||P||^2` because `s_9` fixes `V(o)` pointwise (`256 -> 128`), and global cut reversal `o <-> ~o` halves `128 / 2 = 64`; `W(E_8)` flips `s_1..s_8` permute roots of `E_8` and change individual root projections (`240_msets = 1` on all three rungs).

### Part 2: `E13_Phi8`'s `20` zero-projection species triples vs `Z_GUT` / half-day bits (`computed`, `shape, not a result`)
- Minimal determining bit subset of `EDGES9` (`o_0..o_7`) for `(z_1, z_2, z_3)`: **`[2, 3, 4, 5, 6, 7]`** (`6` bits: `(4,2), (4,5), (5,6), (6,7), (7,8), (8,9)`). Colour edges `o_0, o_1` (`(1, 3), (3, 4)`) drop out completely.
- **P2 PARTIALLY CONFIRMED / PARTIALLY REFUTED:**
  - **`o_0 == o_1` (colour alignment) has `0/20` pure triples** (all `20` triples split `50/50` across `o_0 == o_1`: `16/16`, `8/8`, or `4/4`).
  - **`a` (`T3(r) = a - 1/2`) splits `20/20` triples purely** (`100%` pure on every single triple!).
  - **`o_2 == o_3` (`Z_GUT` invariance / `Q(r) = 0`) splits `16/20` triples purely** (`160/256` cuts); **`b` (`Y(r) = b - 1/2`) splits `16/20`**; and **`c` (`C1+C3` vs `C2+C3`) splits `16/20`**.
  - Only the `4` largest triples (`('nu^c', 'e^c', 'd')` `n=32`, `('nu^c', 'e^c', 'u')` `n=32`, `('e^c', 'nu^c', 'd')` `n=16`, `('e^c', 'nu^c', 'u')` `n=16`, totaling `96/256` cuts) are `50/50` mixed on `o_2 == o_3`, `b`, and `c`. Every one of the other `16` triples (`n = 16` or `8`, totaling `160/256` cuts) is `100%` pure on ALL FOUR of `(o_2 == o_3, a, b, c)` (for example, `(nu^c, d, e^c)` and `(nu^c, d, u^c)` occur only at `o_2 == o_3`, whereas `(nu^c, u, e^c)` and `(nu^c, u, u^c)` occur only at `o_2 != o_3`).

### Part 3: First double pocket `E_{61}` (`Phi_8` `4D` + `Phi_{18}` `6D` = `10D`) (`computed`, `by hand`)
- `E61_Phi8` (`dim = 4`, `zero_nodes = [6, 14, 22, 30, 38, 46, 54]`): `det = 64516 = 254^2 = (2 * 127)^2`, `min_sq = 16` (`8` shortest), `split = 3 + 1` (`[[1, 2, 3], [4]]`), `6` zero roots out of `240` (`1` per copy `C_1..C_3` plus `3` outside).
- `E61_Phi18` (`dim = 6`, `zero_nodes = [8, 26, 44]`): `det = 3054243 = 3 * 1009^2`, `min_sq = 14` (`18` shortest), `split = 3 + 1` (`[[1, 2, 3], [4]]`), `2` zero roots out of `240` (`0` in matter copies).
- **Orthogonality & saturation (`computed`):** `B_{61}(V_8, V_{18}) == 0` identically (`mutually_orthogonal_under_C61 = True`), `saturation_index_in_Z61 = 1` (so `B_8 (+) B_{18}` is already saturated in `Z^{61}`!), `det(Gram_{10}) = 197047541388 = 64516 * 3054243 = 3 * (254 * 1009)^2`, `min_sq_10D = 14` (`18` shortest), and `||P_{10}(v_r)||^2 == ||P_8(v_r)||^2 + ||P_{18}(v_r)||^2` holds identically on all `240` roots.
- **P3 PARTIALLY FAILED (`2 + 1 + 1` multiset split despite `3 + 1` equal means!):**
  - `all240_zero_count = 0` holds (`0` zero-projection roots).
  - However, the joint `10D` copy split by `||P_{10}||^2` distribution is **`2 + 1 + 1` (`[[1, 2], [3], [4]]`)**, NOT `3 + 1`!
  - Why (`computed`): `C_1, C_2, C_3` STILL have **identical means** (`mean = 308533/768858`, `quark_mean = 55364/128143`, `lepton_mean = 118790/384429`, vs `C_4` `mean = 496753/768858`, `quark_mean = 86734/128143`, `lepton_mean = 212900/384429`), and pooled `(q, l, L, R, up, down) = (126413/256286, 284635/768858, 370447/768858, 340729/768858, 177794/384429, 177794/384429)`. Yet `F_{61}` swaps `C_1 <-> C_2` in both `V_8` and `V_{18}`, while `T_{61}` maps `C_1 -> C_3` in `V_8` (`T^4 = -I`) without doing so in `V_{18}` (`T^9 = -I`), and `s_8` fixes `V_{18}` (`C_2 = C_3`) without fixing `V_8`. Hence `||P_8||^2 + ||P_{18}||^2` pairs the `16` root values differently inside `C_3` than inside `C_1, C_2`, breaking `C_3` apart from `{C_1, C_2}` in the `10D` `||P||^2` multiset.

## Failed predictions (reported plainly)
1. **P1b FAILED for `E_{18}` and `E_{25}` (and labeled copy groups on `E_{38}`):** Predicted `2 + 1 + 1` on `E_{18}`, `3 + 1` on `E_{25}`, and `2 + 1 + 1` on `E_{38}` with invariant per-copy `||P||^2` multisets and quark/lepton means across all `256` `E_9` cuts. Actual: `E_{18}` breaks to `1 + 1 + 1 + 1` on `64/256` cuts (`o_5 == o_6 == o_7`) and swaps `C_2 <-> C_3` on `64` others; `E_{25}` breaks to `2 + 1 + 1` on `64/256` cuts (`o_5 == o_6 == o_7`, gaining a matter zero in `C_3`); `E_{38}` keeps the shape `2 + 1 + 1` (`1` unordered 4-copy multiset tuple) on `256/256` cuts, but swaps `((1,2),(3),(4))` (`128` cuts) with `((1,3),(2),(4))` (`128` cuts) by `o_5 ^ o_6`. Moreover, per-copy and pooled quark/lepton means split into `2` variants by `o_3 ^ o_4` on all three rungs.
2. **P1c FAILED for `E_{38}`:** Predicted `E_{38}` would have only `1` (or very few) distinct `240`-root `||P||^2` vectors. Actual: `64` distinct `240`-root `||P||^2` vectors (halved from `E_{18}, E_{25}`'s `96` because `s_9` fixes `V(o)` pointwise on all cuts, while `W(E_8)` flips permute the `240` roots).
3. **P2 PARTIALLY FAILED:** Predicted `o_2 == o_3` or `o_0 == o_1` would sharply split all `20` species triples. Actual: `o_0 == o_1` has `0/20` pure triples (`o_0, o_1` never affect `(z_1, z_2, z_3)` at all); `o_2 == o_3` splits `16/20` triples purely (`4` largest `nu^c/e^c`-pair triples mix `50/50`), while `a` (`T3(r)`) splits `20/20` purely.
4. **P3 PARTIALLY FAILED:** Predicted `E_{61}`'s joint `10D` pocket `V_8 (+) V_{18}` would be `3 + 1` (`[[1, 2, 3], [4]]`). Actual: it is **`2 + 1 + 1` (`[[1, 2], [3], [4]]`)** in the `16`-root `||P_{10}||^2` multiset, even though `C_1, C_2, C_3` share the exact same mean (`308533/768858`), quark mean (`55364/128143`), and lepton mean (`118790/384429`).

## Slips caught and fixed
- None in `sims/run1534/run.py` (clean exact `8.3888s` runtime; one small diagnostic helper added cleanly for `labeled_groups_bit_rules`, `ql_bit_rules`, and `copy_orbits`).

## Limits
- Exact integer and `Fraction` arithmetic; no Lean proof; not yet read by a hostile reader.
- All Standard Model labels (`tower/charges.py`, `tower/standard_model.py`) are put-in readings; any physics comparison is **shape, not a result**. No experimental measurement is touched.

