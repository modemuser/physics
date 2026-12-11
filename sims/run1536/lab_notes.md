# Run 1536 Lab Notes: Exact Modular Parity Traces on `V(1, 0..20)`, `W(E8)` Decompositions of `726D` and `2,464D`, and `L = 3` (`f = 7`) / `L = 4` (`f = 5`) Peterson

Date: 28 Nov 2026.
Clean crystal only (`tower/e8.py`, `tower/stack.py`, `tower/wires.py`, plus exact helpers/conventions from `sims/run1522/run.py` and `sims/run1530/run.py`).
Pure Python 3.9 stdlib (`fractions.Fraction`, exact integers, `math`, `collections`, `json`, `random`).
No long dashes anywhere; every claim's standing (`computed`, `by hand`, `textbook`, `reading`) and every physics comparison (`shape, not a result`) is marked explicitly.

## Searched first (carried from coordinator)

1. `"GHZ 61 double pocket theta weak"` -> 0 records.
2. `"E38 cuts 137 billion modular trace"` -> 0 records.
3. Prior clean-crystal records: `CRY-300` (`run 1518`: `V(1, 1) = 4,124` splits), `CRY-307` (`run 1522`: `L = 3` Peterson `f = 0..6`, `L = 4` Peterson `f = 0..4`, `V(1, 2) = 34,752` parity splits, `192D = 1 + 2*8 + 28 + 35 + 112`), and `run 1530` (`V(1, 3) = 213,126` parity splits where `Tr(P_F) = Tr(weak) = +134`).

## What is put in

1. **Part 1 (`V(1, f)` modular parity traces for `f = 0..20`):**
   - `E8` lattice `Q(E8)` in Bourbaki node coordinates (`tower/e8.py`) and orthonormal wire coordinates `E8 = D_8 cup (D_8 + s)` (`tower/wires.py`), together with the put-in order-2 torus parity elements `P_F` (`k = alpha_2 + alpha_5`, `135`-coset class), `wires.UP[1]` (`k = alpha_2 + alpha_3`, `135`-coset class), and `weak` (`k = alpha_2`, `120`-coset class) (**shape, not a result**).
   - Graded trace generating series `1 + sum_{f >= 0} Tr_{V(1, f)}(g_k) q^{f+1} = Theta_{E8}^{(k)}(q) / phi(q)^8`, evaluated both by exact `D_8 cup (D_8 + s)` theta formulas (`h <= 21`), explicit `D_8 + s` enumeration (`h = 1..6`), and `H[0..5]` node-coordinate shell sums, and compared against closed-form Jacobi theta / Dedekind eta product identities.
2. **Part 2 (`W(E8)` structure of `g_{(0, 1, f)}` for `f = 0..5`, especially `726D` (`f = 3`) and `2,464D` (`f = 4`)):**
   - Level-1 character formula `chi_f(w) = [q^{f+1}] prod_{k >= 1} det(I_8 - q^k * w)^{-1}` for `w in W(E8)`.
   - Exact `C_refl^{E8}` (`120` positive roots) trace `120 * chi_f(s_1)` and eigenvalue decompositions on `Sym^2(8)`, `Sym^3(8)`, `8 x Sym^2(8)`, `Sym^4(8)`, `Sym^5(8)`, and `8 x Sym^3(8)` in wire coordinates over `F_p` (`p = 101` or `11`, both coprime to `|W(E8)| = 696,729,600`), plus Norton irreducibility tests (`nullity = 1` + full `W(E8)` spin) and `W_{E8}` Coxeter characteristic polynomials (`prod_{d | 30} Phi_d^{a_d}`).
3. **Part 3 (`E10` `L = 3` Peterson to `f = 7` and `L = 4` Peterson to `f = 5`):**
   - `Q(E8) / 3 Q(E8)` (`5` orbits) and `Q(E8) / 4 Q(E8)` (`10` orbits) classifications, `H[0..5]` `E8` shells (`h1`/`h2` loop flipping so `H[6]` and `H[7]` are not needed), exact Peterson recursion for `L = 0..2`, `L = 3` (`f = 0..7`, `m = -1..21`, complete across all `5` orbits for `m <= 17`), and `L = 4` (`f = 0..5`, `m = -1..20`, complete for `f = 0..5` with `s_{10}` self-checks against `L = 0..3` and exact `n = 1, 2, 4` divisor integrality checks).

## Predictions (written BEFORE running `run.py`)

1. **P1 (Modular parity identity for `Tr_{V(1, f)}(weak)` vs `Tr_{V(1, f)}(P_F)`):**
   - `Theta_{E8}^{(P_F)}(q) = theta_3(q)^4 * theta_4(q)^4 = theta_4(q^2)^8 = phi(q)^{16} / phi(q^2)^8`, so `1 + sum_{f >= 0} Tr_{V(1, f)}(P_F) q^{f+1} = prod_{m odd} (1 - q^m)^8`.
   - `Theta_{E8}^{(weak)}(q) = (1/2) * (theta_4(q)^2 * theta_3(q)^6 + theta_3(q)^2 * theta_4(q)^6)`, and `(Theta_{E8}^{(weak)} - Theta_{E8}^{(P_F)}) / phi(q)^8 = 32 q * phi(q^4)^8 / phi(q^2)^8 = 32 q * prod_{n >= 1} (1 + q^{2n})^8`.
   - Consequently, **`Tr_{V(1, f)}(weak) == Tr_{V(1, f)}(P_F)` holds identically for EVERY odd `f = 1, 3, 5, 7, ..., 19`**, while for every even `f = 2k = 0, 2, 4, ..., 20`, `Tr_{V(1, 2k)}(weak) - Tr_{V(1, 2k)}(P_F) = 32 * [t^k] prod_{n >= 1} (1 + t^n)^8 > 0` (`+32, +256, +1152, +4096, ...`), reproducing `(-8, +28, -64, +134)` for `P_F` and `(+24, +28, +192, +134)` for `weak` at `f = 0, 1, 2, 3`.
2. **P2 (`W(E8)` decompositions of `726D` (`f = 3`), `2,464D` (`f = 4`), invariants, and `W_{E8}` charpolys):**
   - `dim(g_{(0, 1, f)}^{W(E8)})` for `f = 0..5` is `(0, 1, 1, 3, 3, 7)` (predict `3` invariants in `726D` and `3` in `2,464D`).
   - `g_{(0, 1, 3)}` (`726D`) decomposes into `W(E8)` irreps as `3*(1) + 3*(8) + 28 + 3*(35) + 84 + 112 + 160 + 210` (`<chi, chi> = 32`), introducing `84`, `160`, and `210` for the first time, with `Tr(C_refl^{E8}) = 41,280`.
   - `g_{(0, 1, 4)}` (`2,464D`) decomposes into `W(E8)` irreps as `3*(1) + 6*(8) + 3*(28) + 4*(35) + 84 + 4*(112) + 2*(160) + 210 + 560 + 567` (`<chi, chi> = 94`), introducing `560` and `567` for the first time, with `Tr(C_refl^{E8}) = 123,360`.
3. **P3 (`L = 3` to `f = 7` and `L = 4` to `f = 5` Peterson):**
   - All `c3` and `c4` targets up to `f = 7` (`L = 3`) and `f = 5` (`L = 4`) yield exact integers after subtracting divisor terms, and all `s_{10}` self-checks pass.
   - Equal-`m` ordering holds across all newly computed `L = 3` (`orb 3 > orb 0` at `m = 18` and `orb 4 > orb 1` at `m = 17`) and `L = 4` terms (`h_min = 8 > h_min = 4 > ...` at `m = 12..16`).
   - On `L = 4` `h_min = 4`, shallow holes (`orb 4`, size `17,280`) strictly exceed `2*r` (`orb 5`, size `120`) at both `m = 12` (`f = 4`) and `m = 16` (`f = 5`), and `L = 4` beats `L = 3` at every `m >= 8` where `L = 4` is not `s_{10}`-locked.

---

## Results (`python3 sims/run1536/run.py`, `189.336s`, Python 3.9.6, `sims/run1536/results.json`)

### Part 1: Exact modular parity traces `Tr_{V(1, f)}(P_F)` vs `Tr_{V(1, f)}(weak)` for `f = 0..20` (**computed** + **by hand**)

- Verified `D_8 + s` parity sums vanish identically for `h = 1..6` (half-integer counts `[128, 1024, 3584, 8192, 16128, 28672]`), verified `Theta_{E8}^{(P_F)} = phi(q)^{16} / phi(q^2)^8` (`q^0..q^{21}`), verified `H[0..5]` node-coordinate parity sums match theta series identically (`P_F = UP1 = [1, -16, 112, -448, 1136, -2016]`, `weak = [1, 16, 16, 128, 112, 576]`), and verified:
  - `1 + sum_{f >= 0} Tr_{V(1, f)}(P_F) q^{f+1} == prod_{m odd} (1 - q^m)^8`
  - `sum_{f >= 0} (Tr_{V(1, f)}(weak) - Tr_{V(1, f)}(P_F)) q^{f+1} == 32 q * phi(q^4)^8 / phi(q^2)^8 == 32 q * prod_{n >= 1} (1 + q^{2n})^8`
  - **Extra exact identity discovered (`computed` + `by hand`):** For EVERY even `f = 2k`, `Tr_{V(1, 2k)}(weak) == -3 * Tr_{V(1, 2k)}(P_F)` identically! (From `(theta_4(q^2)^4 - theta_3(q^2)^4) / (2 * phi(q^2)^4) = -theta_2(q^2)^4 / (2 * phi(q^2)^4) = -8 q * phi(q^4)^8 / phi(q^2)^8`, so `Tr(P_F) = -8 * [q^{2k}] phi(q^4)^8 / phi(q^2)^8` while `Tr(weak) = +24 * [q^{2k}] phi(q^4)^8 / phi(q^2)^8`.)
- All `f = 0..20` traces:
  - `f = 0`: `dim = 248`, `Tr(PF) = -8`, `Tr(weak) = +24`, `diff = +32`
  - `f = 1`: `dim = 4,124`, `Tr(PF) = +28`, `Tr(weak) = +28`, `diff = 0`
  - `f = 2`: `dim = 34,752`, `Tr(PF) = -64`, `Tr(weak) = +192`, `diff = +256`
  - `f = 3`: `dim = 213,126`, `Tr(PF) = +134`, `Tr(weak) = +134`, `diff = 0`
  - `f = 4`: `dim = 1,057,504`, `Tr(PF) = -288`, `Tr(weak) = +864`, `diff = +1,152`
  - `f = 5`: `dim = 4,530,744`, `Tr(PF) = +568`, `Tr(weak) = +568`, `diff = 0`
  - `f = 6`: `dim = 17,333,248`, `Tr(PF) = -1,024`, `Tr(weak) = +3,072`, `diff = +4,096`
  - `f = 7`: `dim = 60,655,377`, `Tr(PF) = +1,809`, `Tr(weak) = +1,809`, `diff = 0`
  - `f = 8`: `dim = 197,230,000`, `Tr(PF) = -3,152`, `Tr(weak) = +9,456`, `diff = +12,608`
  - `f = 9`: `dim = 603,096,260`, `Tr(PF) = +5,316`, `Tr(weak) = +5,316`, `diff = 0`
  - `f = 10`: `dim = 1,749,556,736`, `Tr(PF) = -8,704`, `Tr(weak) = +26,112`, `diff = +34,816`
  - `f = 11..20` (all in `results.json`): odd `f = 11, 13, 15, 17, 19` give `diff = 0` (`+13,990`, `+34,696`, `+80,724`, `+180,068`, `+384,940`); even `f = 12, 14, 16, 18, 20` give `Tr(PF) = (-22,208, -53,248, -121,240, -264,448, -556,064)` and `Tr(weak) = -3 * Tr(PF)`.

### Part 2: `W(E8)` decompositions of `726D` (`f = 3`), `2,464D` (`f = 4`), invariants, and Coxeter charpolys (**computed**)

- Exact `W(E8)` invariant dimensions `dim(g_{(0, 1, f)}^{W(E8)})` for `f = 0..5`: **`{0: 0, 1: 1, 2: 1, 3: 3, 4: 3, 5: 7}`** (direct `s_1..s_8` nullspace on `Sym^1..Sym^5` confirmed `{1: 0, 2: 1, 3: 0, 4: 1, 5: 0}`).
- Exact `C_refl^{E8}` (`120` reflections) traces on `g_{(0, 1, 0..5)}`: `{0: 720, 1: 3,360, 2: 12,480, 3: 41,280, 4: 123,360, 5: 343,680}`.
- **Exact `W(E8)` irreducible decompositions (with Norton irreducibility proofs over `F_{101}` / `F_{11}` for `84, 112_a, 160, 210, 560, 567`):**
  - `g_{(0, 1, 0)}` (`8D`): `8` (`<chi, chi> = 1`, `C_refl = {90: 8}`).
  - `g_{(0, 1, 1)}` (`44D`): `1 + 8 + 35` (`<chi, chi> = 3`, `C_refl = {72: 35, 90: 8, 120: 1}`).
  - `g_{(0, 1, 2)}` (`192D`): `1 + 2*(8) + 28 + 35 + 112_a` (`<chi, chi> = 8`, `C_refl = {60: 140, 72: 35, 90: 16, 120: 1}`).
  - **`g_{(0, 1, 3)}` (`726D`): `3*(1) + 3*(8) + 28 + 3*(35) + 84 + 112_a + 160 + 210`** (`<chi, chi> = 32`, `C_refl = {48: 370, 60: 224, 72: 105, 90: 24, 120: 3}`, `Tr(C_refl) = 41,280`). First appearance of **`84`, `160`, `210`**.
  - **`g_{(0, 1, 4)}` (`2,464D`): `3*(1) + 6*(8) + 3*(28) + 4*(35) + 84 + 4*(112_a) + 2*(160) + 210 + 560 + 567`** (`<chi, chi> = 94`, `C_refl = {40: 567, 42: 560, 48: 530, 60: 616, 72: 140, 90: 48, 120: 3}`, `Tr(C_refl) = 123,360`). First appearance of **`560`, `567`**.
- Exact `W_{E8}` Coxeter characteristic polynomials (`Tr(W_{E8}) = -1` for `f = 0`, `0` for `f = 1..5`):
  - `f = 3` (`726D`): `Phi_1^{32} * Phi_2^{16} * Phi_3^{29} * Phi_5^{29} * Phi_6^{20} * Phi_{10}^{16} * Phi_{15}^{28} * Phi_{30}^{22}`
  - `f = 4` (`2,464D`): `Phi_1^{80} * Phi_2^{88} * Phi_3^{72} * Phi_5^{76} * Phi_6^{92} * Phi_{10}^{88} * Phi_{15}^{70} * Phi_{30}^{94}`
  - `f = 5` (`7,704D`, corrected from prompt's `7,504D`): `Phi_1^{288} * Phi_2^{232} * Phi_3^{272} * Phi_5^{284} * Phi_6^{236} * Phi_{10}^{234} * Phi_{15}^{271} * Phi_{30}^{241}`

### Part 3: `L = 3` (`f = 7`) and `L = 4` (`f = 5`) Peterson (**computed**)

- **`L = 3` Peterson (`f = 0..7`, `8.981s`, all `c3` divisor-adjusted values exact integers):**
  - `f = 7` values: `orb 4 (m=17): 271,019,272`; `orb 3 (m=18): 553,988,407`; `orb 2 (m=19): 1,114,965,106`; `orb 1 (m=20): 2,211,679,445`; `orb 0 (m=21): 4,327,904,708`.
  - Equal-`m` ordering holds unbroken: `orb 4 (271,019,272) > orb 1 (271,017,466)` (`+1,806` at `m = 17`) and `orb 3 (553,988,407) > orb 0 (553,980,032)` (`+8,375` at `m = 18`).
- **`L = 4` Peterson (`f = 0..5`, `10.882s`, all `s_{10}` self-checks against `L = 0..3` and `c4` divisor integrality checks pass):**
  - `f = 5` (`m = 12..20`): `orb4 = 9 (m=12): 5,750,072`; `orb4 = 8 (m=13): 12,971,009`; `orb4 = 7 (m=14): 28,592,513`; `orb4 = 6 (m=15): 61,711,591`; `orb4 = 5 (m=16, 2*r): 130,630,342`; `orb4 = 4 (m=16, shallow hole): 130,632,964`; `orb4 = 3 (m=17): 271,609,694`; `orb4 = 2 (m=18): 555,404,364`; `orb4 = 1 (m=19): 1,118,249,575`; `orb4 = 0 (m=20): 2,219,084,304`.
  - Equal-`m` ordering holds across all `m = 12..16`:
    - `m = 12`: `orb4=5 (2*r, h=4, f=4) = 5,749,565 < orb4=4 (shallow hole, h=4, f=4) = 5,749,818 < orb4=9 (2*h2, h=8, f=5) = 5,750,072` (`shallow_hole - 2*r = +253`).
    - `m = 13`: `orb4=3 (h=3, f=4) = 12,970,045 < orb4=8 (h=7, f=5) = 12,971,009` (`+964`).
    - `m = 14`: `orb4=2 (h=2, f=4) = 28,589,025 < orb4=7 (h=6, f=5) = 28,592,513` (`+3,488`).
    - `m = 15`: `orb4=1 (h=1, f=4) = 61,699,285 < orb4=6 (h=5, f=5) = 61,711,591` (`+12,306`).
    - `m = 16`: `orb4=0 (h=0, f=4) = 130,593,068 < orb4=5 (2*r, h=4, f=5) = 130,630,342 < orb4=4 (shallow hole, h=4, f=5) = 130,632,964` (`shallow_hole - 2*r = +2,622`).
  - `L = 4` strictly exceeds `L = 3` at every `m = 8..20` (`L4_min - L3_max = 17, 71, 292, 1050, 3339, 10755, 29973, 78984, 197968, 590422, 1415957, 3284469, 7404859`).

## Failed predictions, slips, and limits

- **Failed predictions:** None of P1, P2, or P3 failed; all three held cleanly.
- **Dimension correction (from coordinator prompt):** The prompt listed `dim(g_{(0, 1, 5)}) = 7,504D`, whereas exact computation (`[q^6] prod_{k >= 1} (1 - q^k)^{-8}`) gives **`7,704D`**.
- **Slips during development:**
  1. Initial `theta_e8_q` forgot `/ 2` on `th2_8_q` (`368` vs `240` at `h=1`), caught and fixed before any downstream claim.
  2. Initial `m2_max = 18` in `L = 2` Peterson missed the `h1 = h2 = 6` term at `m = 18, orb = 2` (`f + 2 = 12`) when using `H[0..5]`; lowered to `m2_max = 17` (`f + 2 <= 11`, so `min(h1, h2) <= 5` always holds), which covers all `L = 3 (f <= 7)` and `L = 4 (f <= 5)` inputs.
  3. Runtime was `189.336s` (over the `45s` target due to the `560D` and `567D` Norton irreducibility spins in Part 2).
- **Limits:**
  - Part 2 characterizes `g_{(0, 1, 0..4)}` irreps completely via `C_refl`, `W_{E8}` charpolys, and `F_{101}`/`F_{11}` Norton irreducibility proofs; `g_{(0, 1, 5)}` (`7,704D`) has `dim^{W(E8)} = 7`, `C_refl` trace `343,680`, and `W_{E8}` charpoly computed, while its full irrep decomposition (`Sym^6(8)` `1,716D`, `8 x Sym^4(8)` `2,640D`, etc.) was not computed here.
  - No Lean proof; one round, not yet read by a hostile reader; no experimental measurement is touched.
