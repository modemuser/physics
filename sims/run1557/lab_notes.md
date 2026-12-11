# Run 1557 Lab Notes: Level `L = 2` Modular Identity (`q^{30}`), Level `L = 3` `P_F` vs `weak` Parity (`f = 0..7`), and `E_{11}` `y >= 0` Saturation (`m = 13..16`)

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`, plus exact helpers from `sims/run1525/run.py`, `sims/run1528/run.py`, `sims/run1537/run.py`, `sims/run1540/run.py`, `sims/run1544/run.py`, `sims/run1548/run.py`, `sims/run1551/run.py`).
Pure Python 3.9.6 stdlib (`fractions.Fraction`, exact integers, `math`, `collections`, `json`).
No long dashes anywhere; every claim's standing (`computed`, `by hand`, `textbook`, `reading`) and every physics label (`weak`, `P_F`, `mass shell`, `Siegel weight`, `body`, `orbit`) is marked `shape, not a result`.

## Searched first (carried from coordinator)

1. Pre-run searches already completed by coordinator: `0` records.
2. Prior clean-crystal records built on: `CRY-329` (`run 1536`), `CRY-338` (`run 1548`), `CRY-340` (`run 1551`).

## What is put in

1. **Part 1 (`L = 2` `F_{L2}(q) * phi(q)^8` exact push to `q^{30}` and closed-form modular identification):**
   - Exact `E_8` shells `H[0..8]` (`340,321` vectors) built from `tower/e8.py`.
   - Exact `L = 0, 1, 2` Peterson recursion for `m = -1..29` (`q^0..q^{30}`, `f <= 15`), verifying `mult2[(0, m)] == mult2[(2, m)]` across all even `m <= 28` (`F_2^8` coset-independence).
   - Series `G(q) := F_{L2}(q) * phi(q)^8 = (sum_{m >= -1} mult_{L2}(m) q^{m+1}) * phi(q)^8`, tested for odd-power vanishing through `q^{29}` and matched against closed-form `q^2` products, Lambert/theta series, and `E_9` level-2 / Virasoro characters.
2. **Part 2 (Level `L = 3` `P_F` vs `weak` modular parity test, `f = 0..7`):**
   - Exact `L = 3` Peterson recursion for `f = 0..7` across all `5` `W(E_8)` orbits of `Q(E_8) / 3 Q(E_8)` (`1, 240, 2160, 2240, 1920`), plus direct `F_2^8` coset-independence check inside each `orb_3` for `f = 0..3`.
   - Exact joint `Q(E_8) / 3 Q(E_8)` and `F_2^8` (`0, weak, P_F`) theta series `Theta_{orb3=o, k}(q)` up to `q^{22}` computed in `E_8` wire coordinates `D_8 cup (D_8 + s_0)` (`tower/wires.py`) and cross-checked directly against `H[0..5]`.
   - Exact `Tr_{L=3, f}(P_F)` and `Tr_{L=3, f}(weak)` across all `L = 3` roots (`h(x) <= 3f + 1`, `m >= -1`) and imaginary roots (`m >= 0`) for `f = 0..7`, plus `F_{L3, orb3}(q) * phi(q)^8` parity inspection.
3. **Part 3 (`E_{11}` `y >= 0` saturation test for `m = 13, 14, 15, 16`):**
   - Exact `K_{10}` enumeration up to `M^2 = 64` and `K_{11}^+` (`a >= 0, y >= 0`) positive-cone enumeration for `m = 13..16` (`M^2 = 26..32`).
   - Exact `10D` lattice `L_v = v^perp cap L_{E_{11}}` analysis (`det_Lv`, `R_{L_v}`, `M`, `O(L_v)`, `Stab_{O^+}(v)`) and `O^+(L_{E_{11}})` deduplication across `div_v = 1` and `div_v = 2` (`m = 15`).
   - Exact `2D` genus enumeration for `diag(2, 2m)` (`h_{2D} >= 1`), `10D` Siegel-Minkowski masses for `div_v = 1` and `div_v = 2`, valid glue counts `|O_D|`, `100%` saturation check, and `Omega_{E11}^+(m) - Omega_{10D}(m)` vs `(1/2) * sigma_4(m) * Omega_{E10}(1)`.

## Predictions (written BEFORE running `run.py`)

1. **P4a (`L = 2` `F_{L2}(q) * phi(q)^8`):**
   - Extending `G(q) = F_{L2}(q) * phi(q)^8` from `q^{18}` to `q^{30}` (`m <= 29`), ALL odd powers of `q` (`q^1, q^3, ..., q^{29}`) remain `0`, `mult2` remains independent of `F_2^8` coset (`orb0 == orb2` for all even `m <= 28`), and `G(q)` snaps to an exact closed-form `q^2` identity (we test `1 / phi(q^2)` variants, `(1 + q^2) * G(q)`, Euler exponents, `E_9` level-2 / `Lambda^2(V(1))` expressions, and alternating `q^{2 k^2}` / `q^{k(k+1)}` sums).
2. **P4b (Level `L = 3` `P_F` vs `weak` parity, `f = 0..7`):**
   - `mult(x, 3, f)` does NOT split across `F_2^8` cosets at fixed `(orb_3(x), m)` (guaranteed by `W(E_9)` translation by `3 Q(E_8)`), while `mult3[(orb_3, m)]` splits across the `5` `F_3^8` orbits (already seen at `m = 17, 18` in `run 1536`, and we will identify the exact first `m` where `orb_3`-splitting begins).
   - At `f = 0, 1, 2`, `s_{10}` maps `L = 3` to `L = 0, 1, 2` so `Tr(weak) / Tr(P_F)` stays `-3, +1, -3`. For `f >= 3` (`f = 3..7`), `F_{L3, orb_3}(q) * phi(q)^8` develops odd `q`-powers (and/or `orb_3`-dependence), breaking the universal `+1 / -3` law for the first time at `L = 3`!
3. **P4c (`E_{11}` `y >= 0` saturation for `m = 13..16`):**
   - `K_{11}^+` (`y >= 0`) stays `100%` saturated against ALL `10D` `O^+(L_{E_{11}})` orbits (`div_v = 1` and `div_v = 2`) for `m = 13, 14, 15, 16` (`h_{2D} >= 2` possible at `m = 13, 14, 15, 16`), with zero duplicate `O^+(L_{E_{11}})` orbits in `y >= 0`, and `Omega_{E11}^+(m) - Omega_{10D}(m) == (1/2) * sigma_4(m) * Omega_{E10}(1)` holds identically for all `m = 13..16`.

---

## Results (`python3 sims/run1557/run.py`, `22.211s`, Python 3.9.6, `sims/run1557/results.json`)

### Part 1: Level `L = 2` `F_{L2}(q) * phi(q)^8` push to `q^{30}` (`m = -1..29`) (**computed**)

- Setup built exact `E_8` lattice shells `H[0..8]` (`340,321` vectors, `2.766s`) via wire coordinates `D_8 cup (D_8 + s_0)` (`tower/wires.py`).
- Exact `L = 0, 1, 2` Peterson recursion (`5.699s`, `m = -1..29`, `f <= 15`) confirms `mult_{L2}` is **100% independent of the `F_2^8` coset** across all `15` even `m = 0, 2, ..., 28` (`mult2[(0, m)] == mult2[(2, m)]`).
- Exact `mult_{L2}(m)` for `m = -1..29`:
  `1, 8, 44, 192, 727, 2472, 7747, 22712, 63020, 166840, 424161, 1040664, 2474026, 5717880, 12882567, 28360256, 61125215, 129203160, 268234139, 547655840, 1100913857, 2181190680, 4263089173, 8226227888, 15683499812, 29562504608, 55126359357, 101750832496, 185993460987, 336853378248, 604719831341`.
- **All `15` odd powers `q^1, q^3, ..., q^{29}` of `G(q) := F_{L2}(q) * phi(q)^8` are identically `0`**, extending `CRY-338` from `q^{18}` to `q^{30}`:
  - In `x = q^2`, `G(q) = sum_{k=0}^{15} g_k x^k` with `g_0..g_{15} = [1, 0, 1, -1, 1, -1, 1, -2, 2, -2, 2, -3, 3, -3, 4, -5]`.
  - Note the sparse identities `(1 + x) * G(x) = 1 + x + x^2 - x^7 - x^{11} + x^{14} - x^{15} + O(x^{16})` (`7` nonzero terms out of `16`) and `G(x) * psi(x) = 1 + x + x^2 + x^3 + x^5 - x^{13} + x^{14} + O(x^{16})` (`7` consecutive zeros at `x^6..x^{12}`), where `psi(x) = phi(x^2)^2 / phi(x)`.
  - **Closed-form test (negative for simple `eta`-quotient):** `G(x)` is NOT a finite `eta`-quotient `prod phi(x^d)^{a_d}` (Euler exponents `a_1..a_{15} = [0, -1, 1, 0, 0, 0, 1, -1, 0, 1, 0, -1, 1, -1, 0]`; `1 / G(x) = [1, 0, -1, 1, 0, -1, 1, 1, -2, 0, 3, -2, -2, 4, -1, -4]`).

### Part 2: Level `L = 3` (`f = 0..7`) `P_F` vs `weak` modular parity test (**computed**)

- **Exact `F_2^8` coset-independence at `L = 3`:** Tested all `10` `(orb_2, orb_3)` classes of `Q(E_8) / 6 Q(E_8)` that exist at `h <= 8` (`(0,0), (0,1), (0,2), (1,1), (1,2), (1,3), (1,4), (2,2), (2,3), (2,4)`) directly in `L = 3` Peterson for `f = 0..3` (`27` checks): `mult(x, 3, f)` depends ONLY on `(orb_3(x), m)` and NEVER on the `F_2^8` coset.
- **Exact `orb_3` splitting onset:** Because `h(x) mod 3` is fixed on each `Q(E_8)/3 Q(E_8)` orbit (`0 -> 0, 1 -> 1, 2 -> 2, 3 -> 0, 4 -> 1`), `mult3[(orb_3, m)]` is compared across `(0, 3)` (for `3 | m`) and `(1, 4)` (for `m == 2 mod 3`):
  - `m = -1, 0, 2` match `mult1` (`1, 8, 192`) with NO split.
  - **First split occurs at `m = 3`** (`orb 0` at `f = 1` gives `s_{10}(0, 3, 1) = (0, 1, 3)` with `mult1[3] = 726`, while `orb 3` at `f = 2` gives `s_{10}(x_3, 3, 2) = (x_3, 2, 3)` with `mult_{L2}(3) = 727`, difference `+1`).
  - Splits continue at every shared `m >= 3`: `m = 5` (`7,747` vs `7,749`), `m = 6` (`22,712` vs `22,725`), `m = 8` (`167,099` vs `167,116`), `m = 9` (`425,058` vs `425,156`), `m = 11` (`2,483,871` vs `2,483,970`), `m = 12` (`5,745,720` vs `5,746,226`), `m = 14` (`28,558,597` vs `28,559,052`), `m = 15` (`61,618,101` vs `61,620,301`), `m = 17` (`271,017,466` vs `271,019,272`), `m = 18` (`553,980,032` vs `553,988,407`).
- **Joint `(orb_3, k)` theta series (`q^0..q^{22}`, cross-checked identically on `H[0..8]`) and `L = 3` parity traces (`f = 0..7`):**
  - Across **ALL `L = 3` roots** (`m >= -1`, `h(x) <= 3f + 1`):
    - `f = 0` (`h <= 1`): `dim = 248`, `Tr_PF = -8`, `Tr_weak = 24`, ratio `= -3`.
    - `f = 1` (`h <= 4`): `dim = 213,126`, `Tr_PF = 134`, `Tr_weak = 134`, ratio `= +1`.
    - `f = 2` (`h <= 7`): `dim = 17,367,752`, `Tr_PF = -1,080`, `Tr_weak = 3,240`, ratio `= -3`.
    - **`f = 3` (`h <= 10`, FIRST BREAK OF `+1 / -3`):** `dim = 607,743,378`, `Tr_PF = 5,778`, `Tr_weak = 4,978`, ratio `= 2489/2889` (`!= 1`).
    - `f = 4` (`h <= 13`): `dim = 13,113,423,000`, `Tr_PF = -24,680`, `Tr_weak = 67,128`, ratio `= -8391/3085`.
    - `f = 5` (`h <= 16`): `dim = 204,503,619,861`, `Tr_PF = 91,157`, `Tr_weak = 49,845`, ratio `= 49845/91157`.
    - `f = 6` (`h <= 19`): `dim = 2,513,619,042,512`, `Tr_PF = -302,384`, `Tr_weak = 713,360`, ratio `= -44585/18899`.
    - `f = 7` (`h <= 22`): `dim = 25,691,584,018,628`, `Tr_PF = 921,028`, `Tr_weak = 145,188`, ratio `= 36297/230257`.
  - Across **imaginary `L = 3` roots only** (`m >= 0`, `h <= 3f`), `Tr(weak) / Tr(P_F)` for `f = 0..7` is `1, -523/501, -283/553, -11561/4167, 3995/1311, 35351/5431, -12575/4013, 84249/192961`.

### Part 3: `E_{11}` `y >= 0` saturation test for `m = 13, 14, 15, 16` (**computed**)

- Extending `K_{11}^+` (`y >= 0`) enumeration and signed `O^+(L_{E_{11}})` classification across `m = 1..16` (`197` total orbits, `180` primitive; `87` new orbits at `m = 13..16`, `0` duplicates in `y >= 0`):
  - `m = 13` (`M^2 = 26`): `17` orbits (`5` at `k_1 = 0`, `12` at `k_1 > 0`), `17` primitive, `13` `div_v = 1` `10D` classes (`h_{2D} = 1`, `mass_{2D} = 1/4`, `|O_D| = 4`), `100%` saturated (`128,657 / 2` x `WE8^-1`), `Omega_{E11}^+(13) / Omega_{E10}(1) = 142,938`, `Omega_{10D}(13) / Omega_{E10}(1) = 128,657`, excess `= 14,281 = (1/2) sigma_4(13)`.
  - `m = 14` (`M^2 = 28`): `21` orbits (`8` at `k_1 = 0`, `13` at `k_1 > 0`), `21` primitive, `17` `div_v = 1` `10D` classes, **`h_{2D} = 2`** (`[[2, 0], [0, 28]]` `aut=4` and `[[4, 0], [0, 14]]` `aut=4`, `mass_{2D} = 1/2`, `|O_D| = 4`), `100%` saturated (`90,585` x `WE8^-1`), `Omega_{E11}^+(14) / Omega_{E10}(1) = 201,587`, `Omega_{10D}(14) / Omega_{E10}(1) = 181,170`, excess `= 20,417 = (1/2) sigma_4(14)`.
  - `m = 15` (`M^2 = 30`): `22` orbits (`7` at `k_1 = 0`, `15` at `k_1 > 0`), `22` primitive, `13` `div_v = 1` classes (`h_{2D} = 1`, `mass_{2D} = 1/4`, `|O_D| = 4`) + `3` `div_v = 2` classes (`E_8 + A_1` `x2`, `D_8`, `E_6 + A_4`, `|O_D|_{div2} = |{1, 4, 11, 14}| = 4`), `100%` saturated (`123,256` x `WE8^-1`), `Omega_{E11}^+(15) / Omega_{E10}(1) = 272,178`, `Omega_{10D}(15) / Omega_{E10}(1) = 246,512`, excess `= 25,666 = (1/2) sigma_4(15)`.
  - `m = 16` (`M^2 = 32`): `27` orbits (`9` at `k_1 = 0`, `18` at `k_1 > 0` up to `k_1 = 4`), `21` primitive + `6` nonprimitive, `13` `div_v = 1` classes (`h_{2D} = 1`, `mass_{2D} = 1/4`, `|O_D| = 4`), `100%` saturated (`163,840` x `WE8^-1`), `Omega_{E11}^+(16) / Omega_{E10}(1) = 1,453,095 / 4`, `Omega_{10D, tot}(16) / Omega_{E10}(1) = 1,313,285 / 4`, excess `= 69,905 / 2 = (1/2) sigma_4(16)`.

---

## Failed predictions, slips, and limits

- **Failed / refuted sub-predictions:**
  1. **P4a closed-form `eta`-quotient guess:** While `G(q) := F_{L2}(q) * phi(q)^8` is verified to have ZERO odd `q`-powers all the way to `q^{30}` (`15/15` odd coefficients vanish) and `mult_{L2}` is independent of `F_2^8` coset through `m = 29`, `G(q)` does NOT collapse to a simple 1-line `eta`-quotient `prod phi(q^{2d})^{a_d}` or `1 / phi(q^2)^k`. Its exact `q^2`-coefficients (`1, 0, 1, -1, 1, -1, 1, -2, 2, -2, 2, -3, 3, -3, 4, -5`) give sparse products `(1 + q^2) * G(q) = 1 + q^2 + q^4 - q^{14} - q^{22} + q^{28} - q^{30}` and `G(q) * psi(q^2) = 1 + q^2 + q^4 + q^6 + q^{10} - q^{26} + q^{28}`, whose all-orders formula remains open.
  2. **P4b `F_2^8` coset splitting at `L = 3`:** As expected from `W(E_9)` translation by `3 Q(E_8)`, `mult(x, 3, f)` does NOT split across `F_2^8` cosets (`27/27` checks pass for `f = 0..3`). Instead, `mult3` splits across `Q(E_8) / 3 Q(E_8)` orbits starting already at **`m = 3`** (`726` vs `727`), AND `Tr(weak) / Tr(P_F)` breaks the universal `+1 / -3` law for the first time at **`L = 3, f = 3`** (`2489/2889` instead of `1`), continuing to break at `f = 4, 5, 6, 7`.
- **Slips (caught and fixed during run):**
  - `sims/run1551/run.py`'s `exact_genus_2d_mass(mw)` checked `jordan_at_2(G) == j2_0` instead of Conway-Sloane `2`-adic genus equivalence. That passed for `m = 1..12` (including `m = 11`, where `h_{2D} = 2` had identical `jordan_at_2`), but failed at **`m = 14`** (`det = 56`), where `[[2, 0], [0, 28]]` and `[[4, 0], [0, 14]]` have swapped `e = 1, 2` `type I` units (`(1, 7)` vs `(7, 1)`) in the same Conway-Sloane `2`-adic compartment and are `Z_2`-equivalent (`T = [[2, 11], [3, 33]]`, `det = 33`, `T^T G_0 T == G_1 mod 256`). Replacing naive `jordan_at_2` equality with exact `mod 2^{v_2(4m)+3}` `Z_2`-equivalence (`are_2d_2adically_eq_diag`) reveals `h_{2D} = 2` at `m = 14` (`mass_{2D} = 1/2`) and restores `100%` saturation across all `m = 1..16`.
  - Also `glue_choices_div2_prime` in `run 1551` assumed `mw` prime (`{3, 7, 11}`); generalized cleanly to `glue_choices_div2_sqfree(mw)` for `mw = 15 = 3 * 5` (`|{1, 4, 11, 14}| = 4`).
- **Limits:**
  - `G(q)` odd-power vanishing is verified computationally through `q^{30}` (`m <= 29`); an all-orders proof and closed-form modular expression for `G(q)` remain open.
  - `L = 3` `F_2^8` coset-independence was directly checked across the `10` `(orb_2, orb_3)` classes in `H[0..8]` for `f = 0..3`; for higher `f`, it follows from `W(E_9)` translation symmetry `x -> x + 3 Q(E_8)`.
  - No Lean proof; one round, not yet read by a hostile reader; no experimental measurement is touched.

