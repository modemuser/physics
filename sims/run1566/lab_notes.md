# Lab Notes: Run 1566 (Wave 19B)

Date: 28 Nov 2026
Workspace: `<local-path>`
Rule: Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`). Pure Python 3.9 stdlib (`python3`). Zero long dashes anywhere.

## Searched first (from coordinator)
- `python3 scripts/registry.py find Bott periodicity Arf invariant 128D O-minus Potts L=3 Lambda3` -> 0 records; `seen.py` -> 0 lines.
- `python3 scripts/registry.py find Mahler conductor elliptic curve Euler generating function Salem length 21 23` -> 0 records; `seen.py` -> 0 lines.
- Prior clean-crystal work built on: `sims/run1562/script.py` and `notes/atlas-stack-web/l2-modular-closed-form-ising-and-lambda2.md`.

## What is put in
- `tower/e8.py` (`CARTAN`, `ROOTS`, `node`, `pair`), `tower/stack.py` (`DELTA`, `C10`, `sigma3`, `mirror`), `tower/wires.py` (`UP`, `to_wires`).
- 1D-projected `E_8` Jacobi theta counts `N_x(h, k)` and joint `orb_3` / `orb_4` signed theta counts for `P_F` (`2 e_0`) and `weak` (`e_0 + e_1`) (`shape, not a result`).
- Exact `E_{10}` Peterson recursion at `L = 0, 1, 2, 3, 4` and exact `E_{10}` Weyl-Kac minimal coset representative checks.

## Predictions (stated BEFORE running code)

### Part 1: L = 3 Weyl-Kac decomposition and V_3(Lambda_u)
- **P1.1:** For `u = s_{10} s_9 s_8` in `W(E_{10})`, `rho - u(rho) = alpha_8 + 2 alpha_9 + 3 alpha_{10}` (`L = 3, f = -1, h = 3, m = -6, orb_3 = 3`), `det(u) = -1`, `u(rho)` strictly `E_9`-dominant, and `Lambda_u` has `E_8` Dynkin labels `(0, 0, 0, 0, 0, 0, 1, 0)` (`omega_7`, level `3`) with Weyl dimension `30,380`.
- **P1.2:** `R_3 := chi_3 - (chi_1 * chi_2 - ch(Lambda^3 V_1))` (`f <= 15, m <= 45`) will be non-negative on all `(orb_3, m)`, vanish for `f <= -2`, and match `30,380` at `f = -1`.
- **P1.3:** At least `Lambda^3(V_1)` and `R_3` (and possibly `chi_1 * chi_2`) split across `Q(E_8)/3Q(E_8)`.

### Part 2: Origin and closed-form modular probe of the L = 3 parity defect
- **P2.1:** The individual pieces `chi_1 * chi_2`, `-Lambda^3(V_1)`, and `+R_3` have nonzero defects already at `f = -1` or `f = 0` that cancel at `f = 0, 1, 2` and leave `-800` at `f = 3`.
- **P2.2:** Testing `defect(q)`, `d30(x_3)`, `d41(x_3)`, and `R_3` against `phi(q^k)`, Borwein cubics `a, b, c_0`, and `c = 4/5` Potts characters (`shape, not a result`) will identify exact or structural `Gamma_0(3)` / `eta`-product relations (or rule out simple `eta`-quotient forms for `d30, d41`).

### Part 3: Level L = 4 parity probe (f = 0..6, m = -1..24)
- **P3.1:** `Q(E_8)/4Q(E_8)` has between `8` and `16` `W(E_8)`-orbits (with `3` inside `2Q/4Q` at `h = 0, 4, 8`).
- **P3.2:** `mult_4` is coset-independent at `m = -1, 0, 1` and first splits at `m = 2, 3,` or `4`.
- **P3.3:** `Tr_{L4, f}(weak) == -3 * Tr_{L4, f}(P_F)` holds at `f = 0, 1` and first breaks at `f = 2` or `f = 3`.

---

## Results (`python3 sims/run1566/run.py`, `18.323s`, exit code `0`)

### Part 1: L = 3 Weyl-Kac & V_3(omega_7)
- **P1.1 HELD:** BFS over minimal right coset reps `W(E_9) \ W(E_{10})` confirmed a unique representative at each `L = 1, 2, 3, 4`. At `L = 3`, `u = s_{10} s_9 s_8` (`det = -1`), `rho - u(rho) = [0, 0, 0, 0, 0, 0, 0, 1, 2, 3]` (`L = 3, f = -1, h = 3, m = -6, orb_3 = 3`), `u(rho) - rho` has `E_9` Dynkin labels `[0, 0, 0, 0, 0, 0, 1, 0, 0]` (`omega_7`, level `d_7 = 3`), Weyl dimension `30,380`, and Freudenthal shell decomposition `by_h = {0: 140, 1: 8400, 2: 15120, 3: 6720}`.
- **P1.2 HELD:** Using `ch(Lambda^3 V_1) = (A * ch(Lambda^2 V_1) - A * B + C) / 3` (cross-checked at `f = -1` against explicit 3-fold `H[0..2]` convolution across all `5` orbits), `R_3` is strictly non-negative across all `5` orbits through `f = 15` (`m <= 45`), vanishes for `f <= -2`, and at `f = -1` gives `{0: 140, 1: 35, 2: 7, 3: 1, 4: 0}` summing across `H[0..3]` to `30,380` identically.
- **P1.3 HELD WITH SURPRISE:** All three pieces split across `orb_3` (`chi_1*chi_2` at `m = -4`, `Lambda^3(V_1)` at `m = -6`, `R_3` at `m = -6`), EXCEPT on `(o=4) - (o=1)`:
  - `lam3[(4, m)] == lam3[(1, m)]` identically across all `17` terms (`m = -4..41`)!
  - `(R_3(o=4) - R_3(o=1)) * phi(x_3)^9 == sum_{k in Z} (-1)^k x_3^{(11 k^2 - 9 k)/2} = [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0]` across all `17` computed terms (`m = -4..41`), an exact mod-`11` Jacobi triple product (`(k + h^\vee)/3 = 33/3 = 11`, `M(11, 12)` coset `c = 21/22`, `shape, not a result`)!
  - `R_3(o=3) - R_3(o=0)` does not collapse to a single triple product when multiplied by `phi(x_3)^8` or `phi(x_3)^9`.

### Part 2: L = 3 Parity Defect Origin & Modular Probe
- **P2.1 HELD:** All three pieces carry large nonzero defects starting at `f = -1` (`chi_1*chi_2: 32`, `-Lambda^3: -256`, `+R_3: 224`), cancelling to `0` at `f = -1, 0, 1, 2` and leaving `-800` at `f = 3` (`152,864 - 183,808 + 30,144 = -800`).
- Splitting `F_{L3}` into `F_base + q^4 d30(q^3)|_{o=3} + q^6 d41(q^3)|_{o=4}` shows `G_base(q) = F_base(q) * phi(q)^8` already develops odd powers starting at `q^5` (`[q^1..q^{23}]_odd = [0, 0, 8, 0, -325, 1266, 510, ...]`). At `f = 2`, `F_base` (`+896`) and `d30` (`-896`) cancel; at `f = 3`, `F_base` (`-1184`), `d30` (`+4480`), and `d41` (`-4096`) sum to `-800`.
- **P2.2 MIXED (SIMPLE ETA-QUOTIENT / SINGLE POTTS RULED OUT):**
  - `d30 * phi^8`, `d41 * phi^8`, and `-defect(f)/16` are NOT simple `eta`-quotients (`Euler` exponents: `d30*phi^8` gives `[5, -1, -48, 227, -505, ...]`; `d41*phi^8` gives dyadic rationals `['1/2', '9/8', '5/8', ...]`; `-defect/16` gives powers of `5` in denominators `['216/25', '6247/625', ...]`).
  - Neither `d30` nor `d41` is a single `c = 4/5` 3-state Potts character, though `d41 * phi^9 = [2, -1, 0, -1, 0, -2, 0, -1, 1, 0, 1, 1, 2, 0]` (`chi12(4-1)*phi^9 + R3(4-1)*phi^9`) stays remarkably sparse in `{-2, -1, 0, 1, 2}`.

### Part 3: Level L = 4 Parity Probe & s_{10} Duality
- **P3.1 HELD:** `Q(E_8)/4Q(E_8)` has exactly `10` `W(E_8)`-orbits (`1 + 240 + 2160 + 6720 + 120 + 17280 + 15120 + 15120 + 8640 + 135 = 65536`), with `2Q/4Q` forming `3` orbits (`orb4 = 0, 4, 9` at minimal norms `h = 0, 4, 8`).
- **P3.2 HELD:** `mult_4` is coset-independent for `m = -1..2` and first splits at **`m = 3`** (`726` on `orb4 = 1`, `727` on `orb4 = 6`, both with `parent_orb2 = 1`), and takes `4` distinct values at `m = 8` (`{0: 166840, 4: 167099, 5: 167116, 9: 167133}`).
- **P3.3 HELD:** `Tr_{L4, f}(weak) == -3 * Tr_{L4, f}(P_F)` holds at `f = 0, 1, 2` (`-8, -288, -3384`) and first breaks at **`f = 3`** (`Tr_PF = -24,680`, `Tr_weak = 67,128`, `defect = -6,912`), followed by `f = 4`: `-26,672`, `f = 5`: `-443,904`, `f = 6`: `-1,350,720`.
- **Unpredicted discovery (`s_{10}` duality):** The tenth mirror `s_{10}` maps `(x, L, f) <-> (x, f, L)`, proving `mult(x, L, f) == mult(x, f, L)` (`27/27` checks verified across `L = 1, 2, 3` vs `L = 4`) and `Tr_{L=4, f=3}(K) == Tr_{L=3, f=4}(K)` identically (`-24,680`, `67,128`, `-6,912`).

## Failed predictions & Slips during development
- **Prediction P2.2:** Simple `eta`-quotient / single `c = 4/5` Potts closed form for `d30`, `d41`, `defect(q)` failed (Euler transforms are non-periodic/fractional; only `R3(4-1) * phi^9` collapsed to a single mod-`11` Jacobi triple product).
- **Slip 1 (fixed):** Initial `orb4_reps` scan over `H[0..6]` missed `orb4 = 8` (`min_h = 7`); fixed by scanning `H[0..7]` plus greedy `4 Q(E_8)` reduction.
- **Slip 2 (fixed):** Initial `L = 4` Peterson omitted `c4[(4, -4)] = 1/2` (from `2 * (x', 2, f')` with `m' = -1`) and later double-counted `(2*alpha_10, 2*v')` between `(2, 2) special` and `B_1 * B_2`; fixing both yielded exact integers on all targets (`mval.denominator == 1`).
- **Slip 3 (fixed):** Initial `rocha_caridi` subtracted `r * s` from `e2`, cancelling the `k = 0` term; fixed to `e2 = (p*k + r)*(pp*k + s)`.

## Limits
- No Lean proof; one round, not yet reviewed by a hostile reader; no experimental measurement is touched.
- `R3(4-1) * phi(x_3)^9 == sum (-1)^k x_3^{(11 k^2 - 9 k)/2}` is verified through `17` terms (`m <= 41`, `x_3^{16}`); all-orders proof via `(E_8)_3` Kac-Peterson string functions remains open.
- Closed form for `R3(3-0)` and `chi12(4-1) * phi^9` remains open.
