# Lab Notes: Run 1597 (Pre-Registered Trial #25, Wave 28B / Phase 2H-3D Unified Bridge)

**Date:** 2026-11-28
**Script:** `sims/run1597/run.py` (system `python3` 3.9 stdlib + `tower/` + clean-crystal `sims/` helpers only; ZERO `numpy`, `scipy`, `sympy`; ZERO old-map imports or reads; ZERO comparisons with measured physical constants; ZERO em-dashes or en-dashes).
**Pre-Registered Trial:** Row #25 of `notes/atlas-stack-web/OPERATOR-TRIAL-LEDGER.md`.
**Target Question:** Probe our insight that `E_9`'s null arrow `delta_9 = e8.THETA + alpha_9` generates time inside `E_{12}` cut at closing node `9` (`E_8 x A_3^{space}`), audit the `delta_9` parity involution `tau = I_c o (-1)^{<delta_9, .>}` across `l = 0, 1, 2` and `l_1(E_{12})` for ghosts vs kinetic signs, find the exact first `E_{12}` level where `SO(10)` `126 + 126bar` enters, compute `E_{12}`'s `6 + 6` bipartite half-steps `(F_{12}, G_{12})`, and test a unified `14`-component `(S1)` gravity + gauge bridge coupled to `32D` `E_{10}` (`8D` block) `DwellFlip` packets carrying `E_8` `D_5` electric charges (`u_L`, `e_L`, `nu_R^c`).

---

## Biggest Open Debt (Stated Plainly Once)

**Open Debt #1 (`One -> E_8`):** The step from the One (`1`, `0`, whole ticks) to `E_8` (`tower/e8.py`) and its Kac-Moody extensions `E_9..E_{13}` (`tower/stack.py`) is **NOT solid**; it is the biggest open debt of the entire project (`CRY-389`, `CRY-395`). Everything in Trial #25 begins from the clean-crystal `E_8..E_{13}` diagrams and discrete `3D A_3` / `32D E_{10}` lattice constructions.

---

## Searched First (Clean Crystal)

1. `python3 scripts/registry.py find "E12" "delta_9" "3875"` and `python3 scripts/seen.py "delta_9" "tau"` returned `CRY-407` (`sims/run1596`, Trial #24: `E_{12}` cut at closing node `9 -> E_8 x A_3`, `(248, 4)` at `l = 1`, `(3875, 6) + (248, 10) + (1, 6)` at `l = 2`, `l_1(E_{12})` in `E_{13}`, `10`-comp `(S1)` harmonic-gauge wave stub + `D = 4` uniqueness of `r_split = 2`, plus Hostile Read AM `notes/storeys/second-read-atlas-stack-web-am.md`) and `0` lines on `delta_9, tau`.
2. `python3 scripts/registry.py find "126" "3875"`, `python3 scripts/seen.py "126" "E12"`, and `python3 scripts/registry.py find "E_6^perp" "closing"` returned `CRY-288` (`V(1,2) = 1 + 2*248 + 3875 + 30380` in `E_{10}`), `CRY-391` (`E_6^perp` `(3+1)D` Lorentzian `det = -3` inside `E_{10}`), `CRY-402` (`E_8` `D_5` electric charges `h_Q`, `16` anomalies), `CRY-403` (`E_8 -> D_5 x A_3^{fam}`, `3 + 1` copies `C_1..C_4`), `CRY-406` (`E_{10}` web `(1,2)` real `126 + 126bar` vs `(1,1)` zero `126`), `CRY-408` (`Lean Milestone 18` theorems), and `0` clean-crystal records applying `tau = I_c o (-1)^{<delta_9, .>}` to `E_{12}`, checking `E_{12}` `l = 3` for `126`, computing `(F_{12}, G_{12})`, or running a `14`-component `(S1)` gauge+gravity stub with `D_5`-charged `32D` `DwellFlip` packets.

---

## What Is Put In (Explicit Ledger)

1. **Open Debt #1 (`One -> E_8..E_{13}`):** Bourbaki `E_8` and its chain extensions `E_9..E_{13}` (`tower/e8.py`, `tower/stack.py`).
2. **Closing-node gravity cut (`node 9` in `E_{12}`):** Selecting `E_8 x A_3^{space}` (`nodes {1..8} x {10..12}`), isolating a `4D` `SL(4)` line alongside full `E_8` (already shown non-forced in Trial #24).
3. **Cartan parity twist (`tau = I_c o (-1)^{<delta_9, .>}` and `s_9` choice):** Choosing the `Z_2` twist `(-1)^{<delta_9, r>}` (and testing `s_9 = +1` vs `s_9 = -1` inside `(-1)^{n_9 + n_{10}}`) out of the full `2^{12}` Cartan `Z_2` space.
4. **SM & `l_1` readings:** `E_8 -> D_5 x A_3^{fam}` (`CRY-403`), `tower/charges.electric` (`Q`), and `l_1` truncation to `P_0..P_3`.
5. **Discrete `3D A_3` `(S1)` + `32D` `DwellFlip` bridge (`l^2` norm):** `14`-component `(S1)` local Householder stub (`10` `\bar{h}_{\mu\nu}` + `4` `A_\mu`, `k in {0.05, 0.15, 0.20}`), `D = 4` trace-reversal (`h_{\mu\nu}`), `DwellFlip` gravity coupling (`U_m = h_{00}/2, U_s = (h_{00} + h_{sp})/2`, ZERO `exp(-i m Phi)` for gravity), and explicit test comparing pure-dwell `U_EM = Q g_EM A_0` vs `U(1)` Cartan phase `exp(-i Q g_EM A_0)` for `A_0`.
6. **Standing warning:** All physics labels (`gravity`, `time`, `Lorentz`, `Maxwell`, `Yang-Mills`, `gauge`, `ghost`, `charge`, `equivalence principle`, `generation`, `Higgs`, `Majorana`, `126`, `energy`, `momentum`) denote **`shape, not a result`**. Zero comparisons with measured physical constants.

---

## Pre-Registered Falsifiable Predictions (Written Before Running `run.py`)

- **P1 (`Part 25a` `E_8^perp` `(3+1)D` Cartan Geometry):**
  `E_8^perp = span(alpha_{10}, alpha_{11}, alpha_{12}, delta_9)` inside `C_{12}` (`delta_9 = e8.THETA + alpha_9` padded with zeros) is identically orthogonal (`0`) to all `8` simple roots of `E_8`, has exact `Fraction` Gram matrix `[[2,-1,0,-1],[-1,2,-1,0],[0,-1,2,0],[-1,0,0,0]]` with leading principal minors `(2, 3, 4, -3)` and signature `(3, 0, 1)`, and unique (up to scale) vector `w_time = 4*delta_9 + 3*a_{10} + 2*a_{11} + a_{12}` orthogonal to both `E_8` and `A_3^{space}` with `w_time^2 = -12 < 0`. Furthermore, `E_6^perp` inside `E_{10}` (`CRY-391`) has integral basis `(a_8, a_9, a_{10}, DELTA10)` with `det = -3`, signature `(3, 0, 1)`, and an entry-for-entry identical `4 x 4` Gram matrix (while keeping only `E_6` `78`-dim instead of full `E_8` `248`-dim).

- **P2 (`Part 25a` `tau` Automorphism & Kinetic/Ghost Audit Across `l = 0, 1, 2` & `l_1`):**
  1. `tau(E_r) = (-1)^{<delta_9, r>} I_c(E_r)` is an exact involutive `B`-preserving Lie-algebra automorphism of `E_{12}` and `E_{13}` (`<delta_9, r> = -n_{10}`).
  2. At `l = 0`, `(-1)^{<delta_9, r>}` is `+1` on all `240` roots of `E_8` and `(-1, +1, +1)` on `(alpha_{10}, alpha_{11}, alpha_{12})`, giving exact `SO(1,3)` (`3` boosts `Tr = +2`, `3` rotations `Tr = -2`, Killing `diag(4,4,4,-4,-4,-4)`). On `E_8` inside split `E_{12}`, `tau = I_c` fixes the `120`-dim compact subalgebra `so(16)` (`(0,0,120)`) while the `128`-dim coset `E_{8(8)}/SO(16)` (`120` roots + `8` Cartans) is positive-definite `(128,0,0)` (noting explicitly the distinction between `so(16)` fixed by `I_c` on split `E_{8(8)}` vs `248`-dim compact `E_{8(-248)}`).
  3. At `l = 1` (`(248, 4)`, `992` states): `(-1)^{<delta_9, r>}` splits `(248, 4)` cleanly by `A_2 = {11, 12}` multiplets with zero mixed states: `248` states (`A_2` singlet, temporal `A_0`) get `+1` (`B(P,P) = +2`) and `744 = 3*248` states (`A_2` triplet, spatial `A_i`) get `-1` (`B(P,P) = -2`), which has opposite relative sign `(-A_i^2 + A_0^2)` compared to `l = 0` spatial metric `h_{ij}` (`B(P,P) = +2`)! Flipping `s_9 = -1` (twist `(-1)^{n_9 + n_{10}}`, dual vector `delta_9 + a_{10} + a_{12}`) flips `l = 1` to `A_0: -1` (`B(P,P) = -2`), `A_i: +1` (`B(P,P) = +2`, ghost-free spatial Yang-Mills sign matching `h_{ij}`), without changing `l = 0` or `l = 2`.
  4. At `l = 2` (`15,370` root vectors, `25,736` states, invariant under `s_9 = +-1`): `(3875, 6)` and `(1, 6)` split `3` (`-1`, electric `0i`) + `3` (`+1`, magnetic `ij`), and `(248, 10)` splits `1` (`+1`, `00`) + `3` (`-1`, `0i`) + `6` (`+1`, `ij`) = `(+1 x 7, -1 x 3)`.
  5. On `l_1(E_{12})` in `E_{13}` (`n_{13} = 1`): `P_0..P_3` gives `[+1, +1, +1, -1]` (`3` space + `1` time), and `n_9 = 1` `(248, 1)` gives uniform `-1` under `s_9 = +1` (`delta_9`) and uniform `+1` under `s_9 = -1`.

- **P3 (`Part 25a` Exhaustive Cartan Twist Non-Uniqueness Audit):**
  Out of `2^{12} = 4,096` Cartan `Z_2` twists `s = (s_1..s_{12}) in {+1, -1}^{12}` preserving `E_8` (`s_1..s_8 = +1`), `4` choices of `(s_{10}, s_{11}, s_{12})` give `SO(1,3)` on `A_3` (`(-,+,+)`, `(+,+,-)`, `(-,-,+)`, `(+, -, -)`), `3` give `SO(2,2)`, and `1` gives `SO(4)`. With `s_9 in {+1, -1}`, `8` twists give compact `so(16)` x `SO(1,3)`, and only the `2` twists with `(s_{10}, s_{11}, s_{12}) = (-, +, +)` preserve `A_2 = {11, 12}` as the `SO(3)` spatial subgroup on `(1, 4bar)` / `(248, 4)`.

- **P4 (`Part 25b` `A_3^{fam}` vs `A_3^{space}` Decoupling & Exact First `E_{12}` Level for `126 + 126bar`):**
  1. `A_3^{fam} = {alpha_7, alpha_8, -e8.THETA}` inside `E_8` and `A_3^{space} = {alpha_{10}, alpha_{11}, alpha_{12}}` have identically `0` `C_{12}` inner product across all `144` root pairs.
  2. In `E_{12}` `l = 2` (`(3875, 6)`), `3875` of `E_8` has exact `D_5 x A_3^{fam}` branching summing to `3875` with **`0` copies of `126` or `126bar`** (`max ||x||^2 = 4 < 5`).
  3. In `E_{12}` `l = 3` (`n_9 = 3`), `SO(10)` **`126 + 126bar` first enters `E_{12}` at `l = 3` (`n_9 = 3`)** as real roots inside `(30380, 20)` (via `30380`'s `D_5 x A_3^{fam}` branching, mirroring `E_{10}` `(1, 2)` in `CRY-406`).

- **P5 (`Part 25b` `E_{12}` `6 + 6` Bipartite Machine Half-Steps `(F_{12}, G_{12})`):**
  `F_{12} = {2, 3, 5, 7, 9, 11}` and `G_{12} = {1, 4, 6, 8, 10, 12}` satisfy `F_{12}^2 = G_{12}^2 = I_{12}`, `D_{12}^T C_{12} D_{12} = C_{12}` (`D_{12} = G_{12} o F_{12}`), `F_{12}(delta_9) == delta_9`, and `D_{12}(delta_9) = G_{12}(delta_9) = delta_9 + alpha_{10}` (mixing `E_8` and `A_3^{space}` across closing node `9` and node `10`). Pre-registered spectral prediction: `lambda_{12} > lambda_{11} > lambda_{10} = 1.1762808` (to be falsified or confirmed directly from the exact characteristic polynomial of `D_{12}`).

- **P6 (`Part 25c` Shared `14`-Component `(S1)` Light Cone & Gauge/Gravity Field Laws, ZERO FFT):**
  On `3D A_3` FCC (`14` components = `10` `\bar{h}_{\mu\nu}` + `4` `A_\mu`):
  1. Energy conservation `< 1e-13` (both total `(S1)` norm and `tau`-graded Minkowski gauge norm `-E_{A0} + E_{Ai}`), `0.0` causal cone leak (`t = 1..8`), `0.0` `14`-component superposition cross-talk, and exact speed lock `|c_EM - c_grav| < 1e-13` (`k = 0.15` `z`-packets matching `sqrt(2(1-k)/3)`).
  2. Static point charge `J_0` (`L = 48, k = 0.05`): `p_{A0} = 1.00 +- 0.05` and radial `E_r = -D_r A_0` slope `p_E = 2.00 +- 0.08`; spinning `4`-site loop `J_i`: `p_{Aphi} = 2.00 +- 0.15` and polar `B_z = (curl A)_z` slope `p_B = 3.00 +- 0.25` (with nonzero local FCC `div A` near the loop).

- **P7 (`Part 25c` Simultaneous WEP Universality vs Charge Separation on `32D` `E_{10}` (`8D` Block) `DwellFlip` Packets):**
  1. At `A_0 = 0` (pure `DwellFlip` gravity from `(S1)` `(h_{00}, h_{sp})`, ZERO `exp(-i m Phi)`): all `3` species (`u_L: Q = +2/3`, `e_L: Q = -1`, `nu_R^c: Q = 0`) fall with identical acceleration (`rel_spread < 1e-12`, norm error `< 1e-13`).
  2. Turning on `A_0`: pure dwell `theta(U_grav + Q g A_0)` gives linear `Q`-proportional splitting only in the weak-field `theta_0 > 0` window, failing unitarity (`cos theta > 1`) for repulsive charges when `theta_0 = 0` and giving mass-independent acceleration (`F ~ m Q E`); whereas coupling `A_0` via the `U(1)` Cartan phase `exp(-i Q g_EM A_0)` (alongside pure `DwellFlip` gravity) preserves exact unitarity (`< 1e-13`), leaves `nu_R^c (Q = 0)` on the exact pure-gravity trajectory (`< 1e-13`), separates `u_L (+2/3)` and `e_L (-1)` linearly with `|Delta a(u_L)/(+2/3) - Delta a(e_L)/(-1)| / |...| < 0.02` in weak field, and exhibits `Q / m_eff` mass scaling (`Delta a_EM(mu = 0.15) > Delta a_EM(mu = 0.45)`).

---

## Results (`python3 sims/run1597/run.py`, `32.112s`, exit `0`, saved `sims/run1597/results.json`)

**Standing of claims:** All Lie-algebra, branching, Cartan geometry, twist enumeration, bipartite matrix, and discrete lattice simulation numbers below are **computed** directly by `sims/run1597/run.py` in pure Python stdlib + `tower/`. Physics analogies (`gravity`, `Lorentz`, `Maxwell`, `Yang-Mills`, `ghost`, `gauge`, `WEP`, `charge`, `126`, `Majorana`, `Higgs`, `energy`, `momentum`) are **reading / shape, not a result**.

### Part 25a: `E_{12}` (`E_8 x A_3^{space}`) `E_8^perp` Geometry & `tau` Involution Audit (`4.863s`)

1. **`E_8^perp` vs `E_6^perp` `(3+1)D` Cartan Geometry:**
   - Exact `Fraction` orthogonality error of `E_8^perp = span(alpha_{10}, alpha_{11}, alpha_{12}, delta_9)` against all `8` simple roots of `E_8` is `0`.
   - Exact Gram matrix `[[2,-1,0,-1],[-1,2,-1,0],[0,-1,2,0],[-1,0,0,0]]`, leading principal minors `[2, 3, 4, -3]`, Sylvester signature `[3, 0, 1]` (`3` spacelike, `0` null, `1` timelike).
   - Unique (up to scale) root-lattice vector orthogonal to both `E_8` and `A_3^{space}`: `w_time = (8, 12, 16, 24, 20, 16, 12, 8, 4, 3, 2, 1) = 4*delta_9 + 3*alpha_{10} + 2*alpha_{11} + alpha_{12}` with exact `w_time^2 = -12 < 0` and `<w_time, delta_9> = -3`.
   - Side-by-side comparison (`CRY-391`): `E_6^perp` inside `E_{10}` with basis `["alpha_10", "alpha_9", "alpha_8", "DELTA10"]` has `gram_identical_to_e8_perp = True`, minors `[2, 3, 4, -3]`, signature `[3, 0, 1]`, `w_time^2 = -12`, while keeping only `E_6` (`78`-dim) instead of full `E_8` (`248`-dim).
2. **`tau` Automorphism & Kinetic/Ghost Audit Across `l = 0, 1, 2` & `l_1(E_{12})`:**
   - `<delta_9, alpha_i>` equals `[0]*9 + [-1, 0, 0]` in `E_{12}` (`[0]*9 + [-1, 0, 0, 0]` in `E_{13}`), passing `4,048` exact root-additivity checks from `l = 1 + l = 1 -> l = 2`.
   - **Level `l = 0` (`E_8 x A_3^{space}`):** `(-1)^{<delta_9, r>} = +1` on all `240` roots of `E_8`. Inside split `E_{8(8)}`, `tau = I_c` fixes the `120`-dim compact subalgebra `so(16)` (`sig (0,0,120)`), while the `8` Cartans + `120` `P_r` generators sit in the non-compact coset `E_{8(8)}/SO(16)` (`128`-dim, `sig (128,0,0)`), distinct from the `248`-dim compact real form `E_{8(-248)}`. On `A_3^{space}`, `(-1)^{<delta_9, alpha_{10..12}>} = (-1, +1, +1)` yields `eta_diag = [1, -1, -1, -1]` and exact `SO(1,3)` (`k_killing_diag = [4, 4, 4, -4, -4, -4]`, `k_gen_sq_traces = [2, 2, 2, -2, -2, -2]`, `p_coset_metric_sig = [6, 0, 3]` with `3` boosts having `Tr = -2` and `3` spatial shears having `Tr = +2`).
   - **Level `l = 1` (`(248, 4)`, `992` states = `960` real + `32` null):**
     - **Pure `delta_9` (`s_9 = +1`, `(-1)^{n_{10}}`):** Splits `(248, 4)` cleanly by `A_2 = {11, 12}` multiplets with zero mixed states: `A_0` (`(0,0,0)`, `248` states = `240` real + `8` null) gets parity `+1` (`B(P,P) = +2 > 0`), while `A_i` (`(1,0,0), (1,1,0), (1,1,1)`, `744` states = `720` real + `24` null) gets parity `-1` (`B(P,P) = -2 < 0`). Relative to `l = 0`'s spatial `h_{ij}` (`+2 > 0`), pure `delta_9` gives spatial `A_i` a **ghost kinetic sign**.
     - **Flipped `s_9 = -1` (`(-1)^{n_9 + n_{10}}`, dual vector `delta_9 + alpha_{10} + alpha_{12}` mod `2`):** Preserves `l = 0` and `l = 2` identically while flipping `l = 1` to `A_0`: `-1` (`248` states, `-2`) and `A_i`: `+1` (`744` states, `+2`, ghost-free spatial Yang-Mills sign matching `h_{ij}`).
   - **Level `l = 2` (`15,370` root vectors, `25,736` states; identical for `s_9 = +-1`):** `13,364` `+1` states and `12,372` `-1` states. By irrep: `(3875, 6)` splits `11,625` (`-1`, `n_{10} = 1`) + `11,625` (`+1`, `n_{10} = 2`); `(1, 6)` splits `3` (`-1`) + `3` (`+1`); `(248, 10)` splits `1,488` (`n_{10} = 0`, `+1`) + `744` (`n_{10} = 1`, `-1`) + `248` (`n_{10} = 2`, `+1`) = `1,736` (`+1`) + `744` (`-1`).
   - **`l_1(E_{12})` in `E_{13}` (`n_{13} = 1`):** `P_0..P_3` gives parities `[+1, +1, +1, -1]` for both `s_9 = +-1`; the `n_9 = 1` `(248, 1)` multiplet is uniform `-1` (`248`) under `s_9 = +1` (`delta_9`) and uniform `+1` (`248`) under `s_9 = -1`.
3. **Exhaustive `4,096` Cartan `Z_2` Twist Census:**
   - Exactly `1` twist on `E_8` (`s_1..s_8 = +1`) keeps `E_8` untouched (`valid_E8_identity_twists = 1`).
   - Out of `16` tail choices `(s_9, s_{10}, s_{11}, s_{12})`: `8` give `SO(1,3)` on `A_3` (`4` `(s_{10..12})` choices `x 2` `s_9`), `6` give `SO(2,2)` (`3` `(s_{10..12})` choices `x 2` `s_9`), and `2` give `SO(4)` (`1 x 2`). Exactly `2` twists (`[+1, -1, +1, +1]` = `delta_9` and `[-1, -1, +1, +1]` = `delta_9 + a_{10} + a_{12}` mod `2`) give `SO(1,3)` while preserving `A_2 = {11, 12}`.

### Part 25b: `E_8 -> D_5 x A_3^{fam}`, First `126` Level in `E_{12}`, & `(F_{12}, G_{12})` (`4.758s`)

1. **`A_3^{fam}` vs `A_3^{space}` Decoupling:** `max |<A_3^{fam}, A_3^{space}>| = 0` and `max |<D_5, A_3^{space}>| = 0`.
2. **`3875` (`E_{12}` `l = 2`) under `D_5 x A_3^{fam}`:** Branches into `16` irreps summing to `3875` (`54x1 + 144x4 + 144x4bar + 10x10 + 10x10bar + 45x15 + 120x6 + 210x1 + 16x20 + 16barx20bar + 1x20' + 10x6 + 16x4bar + 16barx4 + 1x15 + 1x1`) with **`0` copies of `126` or `126bar`**.
3. **Exact `E_{12}` Level `l = 3` (`n_9 = 3`) & First `126 + 126bar` Entry:**
   - `E_{12}` `l = 3` decomposes into `8` `E_8 x A_3^{space}` irreps totaling `1,300,532` states (Peterson cross-check `e10_v12_check = 34752`): `(248, 20 [3,0,0])` (`4960`, `a^2=2`), `(30380, 20 [1,1,0])` (`607600`, `a^2=2`), `(3875, 20)` (`77500`, `a^2=0`), `(248, 20)` (`4960`, `a^2=-2`), `(147250, 4bar [0,0,1])` (`589000`, `a^2=2`), `(1, 20)` (`20`, `a^2=-4`), `(3875, 4bar)` (`15500`, `a^2=-2`), `(248, 4bar)` (`992`, `a^2=-4`).
   - **`SO(10)` `126 + 126bar` FIRST enters `E_{12}` at `l = 3` (`n_9 = 3`)**: inside `30380` (`33` `D_5 x A_3^{fam}` irreps) as `1*(126, 6) + 1*(126bar, 6)` (`6` copies each; `x 20 = 15,120` states each), AND inside `147250` (`59` `D_5 x A_3^{fam}` irreps) as `1*(126, 10 [2,0,0]) + 1*(126bar, 10bar [0,0,2]) + 1*(126, 6) + 1*(126bar, 6)` (`16` copies each; `x 4 = 8,064` states each). Total at `E_{12}` `l = 3`: **`23,184` states (`184` copies) each of `126` and `126bar`** (Read AQ precision: `88` of the `184` highest-weight `126` copies -- `72` in `30380` + `16` in `147250` -- sit on `alpha^2 = +2` real roots, while `96` highest-weight copies and inner `D_5` weights sit on `alpha^2 <= 0`).
4. **`E_{12}` `6 + 6` Bipartite Half-Steps (`F_{12}, G_{12}, D_{12}`):**
   - `F_{12} = {2, 3, 5, 7, 9, 11}`, `G_{12} = {1, 4, 6, 8, 10, 12}` satisfy `F_{12}^2 = G_{12}^2 = I_{12}`, `D_{12}^T C_{12} D_{12} = C_{12}`.
   - Exact characteristic polynomials (`asc` coeffs): `E_{10}` (`[1,1,0,-1,-1,-1,-1,-1,0,1,1]`, `lambda_{10} = 1.17628082`), `E_{11}` (`[1,1,0,-1,-1,-1,-1,-1,-1,0,1,1]`, `lambda_{11} = 1.23039143`), `E_{12}` (`[1,1,0,-1,-1,-1,-1,-1,-1,-1,0,1,1]`, `lambda_{12} = 1.26123096`).
   - `F_{12}(delta_9) = delta_9`, while `D_{12}(delta_9) = G_{12}(delta_9) = delta_9 + alpha_{10}` (a null arrow crossing node `10`), and `D_{12}` maps `w_time` across nodes `8, 9, 10`; `(F_{12}, G_{12}, D_{12})` keep **`(126, 240, 126)` of all `240` `E_8` roots** (`(63, 120, 63)` of the `120` positive `E_8` roots; see Read AQ catch in §Implementation Slips) and `(6, 12, 6)` of `12` `A_3` roots inside `A_3`.

### Part 25c: Shared `14`-Component `(S1)` Bridge + Charged `32D` `DwellFlip` Packets (`22.453s`)

1. **`14`-Component `(S1)` Field Laws (`L = 48` `3D A_3` FCC, zero FFT):**
   - Total `14`-comp energy drift `8.613e-15`; `tau`-graded Minkowski gauge norm drift `7.220e-15`; causal cone leak `t = 1..8`: `0.0`; `14`-comp superposition cross-talk: `0.0`.
   - Shared light-cone speed (`k = 0.15` `z`-packets): `c_grav = 0.74916223`, `c_em = 0.74916223`, `|c_grav - c_em| = 0.0` (`c_theory = 0.75277265`).
   - Static/Loop (`L = 48, k = 0.05`): `p_A0 = 1.000556` (`R^2 = 0.999783`), `p_Er = 2.018849` (`R^2 = 0.998117`), `p_Aphi = 2.041163` (`R^2 = 0.994519`), `p_Bz = 2.879760` (`R^2 = 0.998694`), with local `max |div A| = 0.06271` near the loop (off-axis FCC lattice source structure).
2. **`32D` `E_{10}` (`8D` block) `DwellFlip` Packets (`Nx = 160, x_well = 80, x0 = 74, T = 34`, `E_8` `D_5` Cartan `Q`):**
   - Exact `tower/charges.electric` charges: `u_L (idx 60) = +2/3`, `e_L (idx 70) = -1`, `nu_R^c (idx 56) = 0`, `d_L (idx 58) = -1/3`. Free-wrap drift check: `dx = -5.83e-13`.
   - **Pure Gravity (`A_0 = 0`, ZERO `exp(-i m Phi)`, fixed `mu = 0.25`):** ALL `4` charge species fall identically with `dx = +0.08247147`, `a_fit = +8.72888e-06`, `dP_sin_k = +0.00486995`, `rel_spread = 0.0`, `max_norm_err = 6.22e-15` (exact charge-universality at fixed `mu = 0.25`; Read AQ verified varying `mu in {0.15, 0.25, 0.45}` at `th_0 = 0.25, g_em = 0` gives `dx = -0.1368, +0.0825, +0.3151`, NOT mass-independent WEP).
   - **Combined Gravity + `U(1)` `A_0` (`g_em = 0.05`):**
     - `u_L (+2/3)`: `dx = -0.022914`, `delta_dx_EM/Q = -0.15808`, `delta_dP_EM/Q = -0.0017873`
     - `d_L (-1/3)`: `dx = +0.134278`, `delta_dx_EM/Q = -0.15542`, `delta_dP_EM/Q = -0.0017229`
     - `e_L (-1)`: `dx = +0.236054`, `delta_dx_EM/Q = -0.15358`, `delta_dP_EM/Q = -0.0016787`
     - `nu_R^c (0)`: `dx = +0.082471` (identically `0` shift from pure gravity)
     - Relative linearity error `u_L` vs `e_L`: `lin_err(dx) = 2.926%`, `lin_err(dP) = 6.469%` (max norm error `6.99e-15`).
   - **Pure Dwell vs `U(1)` Phase Audit:**
     - At `th0 = 0.0` (pure EM, `g_em = -0.05` / `+0.05`): `pure_dwell` hits `cos(theta) > 1` saturation for repulsive `u_L (+2/3)` (`clipped_cos_theta_gt_1 = True`, `dx = -5.12e-13`, fails repulsion!), while `u1_phase` stays unitary (`max_norm_err <= 6.8e-15`, `u_L dx = -0.11890`, `e_L dx = +0.17550`).
     - At `th0 = 0.25` (pure EM, `g_em = 0.05`): `u1_phase` gives `dx(u_L, d_L, e_L) = (-0.11514, +0.05704, +0.16999)` (`dx/Q` spread `1.60%`, `dP/Q` spread `3.67%`); `pure_dwell` (`g_em = -0.05`) gives `(-0.01325, +0.00655, +0.01954)` (`dx/Q` spread `1.71%`, `dP/Q` spread `0.24%`).
     - **Mass scaling (`mu = 0.15` vs `mu = 0.45`, `e_L`, `T = 16`, `x0 = 70`, `g_em = 0.10` / `-0.10`):** `u1_phase` gives `dx(0.15) = +0.02407` vs `dx(0.45) = +0.01581` (`dx_ratio = 1.522`, `dP_ratio = 0.735`, lighter moves further!), while `pure_dwell` gives `dP(0.15) = +0.0001400` vs `dP(0.45) = +0.0007198` (`dP_ratio = 0.1945`, confirming `F ~ m Q E`, and negative ZB-transient `dx = -0.00477` vs `-0.000355`).

---

## Held vs Failed Predictions Scorecard

| Pred | Claim | Verdict | Plain Details |
| :--- | :--- | :--- | :--- |
| **P1** | `E_8^perp` `(3+1)D` & `E_6^perp` identical Gram | **HELD** (after basis-order fix) | Minors `[2,3,4,-3]`, sig `(3,0,1)`, `w_time^2 = -12`, `e8_orthogonality_err = 0`; `E_6^perp` Gram matches identically when ordered `[alpha_{10}, alpha_9, alpha_8, DELTA10]`. |
| **P2** | `tau` automorphism & ghost audit (`l=0,1,2`, `l_1`) | **HELD** (including the critical ghost finding) | Exact `4,048` root-additivity checks; `so(16)` fixed in `E_8`; `SO(1,3)` on `A_3`; pure `delta_9` (`s_9=+1`) gives ghost spatial `A_i` (`-2`) relative to `h_{ij}` (`+2`), fixed cleanly by `s_9=-1` (`(-1)^{n_9+n_{10}}`) without changing `l=0,2`; `l_1` gives `[+1,+1,+1,-1]` on `P_0..P_3`. |
| **P3** | Exhaustive `4,096` Cartan `Z_2` census | **PARTIAL / VERIFIED** | `(8 SO(1,3), 6 SO(2,2), 2 SO(4))` across `16` tail twists (`4, 3, 1` across `8` `(s_{10..12})` pairs), `1` `E_8` identity twist, and `2` `A_2`-preserving `SO(1,3)` twists (`[+1,-1,+1,+1]` and `[-1,-1,+1,+1]`). |
| **P4** | `A_3^{fam}` vs `A_3^{space}`, `3875` `0` `126`, `l=3` first `126` | **HELD (plus extra `147250` channel)** | `[A_3^{fam}, A_3^{space}] = 0`; `3875` has `0` copies of `126`; `126+126bar` first enters at `l = 3` in BOTH `(30380, 20)` (`6` copies each) AND `(147250, 4bar)` (`16` copies each) = `23,184` states each. |
| **P5** | `(F_{12}, G_{12})` & `lambda_{12} > lambda_{11} > lambda_{10}` | **HELD** | `lambda_{12} = 1.261231 > lambda_{11} = 1.230391 > lambda_{10} = 1.176281`; `F_{12}(delta_9) = delta_9`; `D_{12}(delta_9) = delta_9 + alpha_{10}`; `(126,240,126)/240` `E_8` roots kept (`(63,120,63)/120` positive roots; Read AQ bug fix). |
| **P6** | `14`-comp `(S1)` shared cone, Coulomb & dipole laws | **HELD** | Energy drifts `< 9e-15`, `0.0` cone leak, `0.0` `|c_grav - c_em|`, `0.0` cross-talk; `p_A0 = 1.0006`, `p_Er = 2.0188`, `p_Aphi = 2.0412`, `p_Bz = 2.8798`, `max|div A| = 0.06271`. |
| **P7** | Fixed-mass charge-universality + `< 2%` EM linearity + `Q/m` vs `F ~ m Q E` | **PARTIAL FAIL on `< 2%` tolerance** | **HELD:** Charge-blind gravity at fixed `mu = 0.25` (`rel_spread = 0.0`; NOT mass-independent WEP per Read AQ: `mu in {0.15, 0.25, 0.45}` gives `dx = -0.1368, +0.0825, +0.3151`); `nu_R^c` untouched; `pure_dwell` clips `cos > 1` at `th0 = 0.0` and gives `dP_ratio = 0.1945` (`F ~ m Q E`) while `u1_phase` gives `dx_ratio = 1.522` (`Q/m`). **FAILED:** Combined `Grav + U(1) A_0` nonlinearity `u_L` vs `e_L` is `6.47%` (`dP`) and `2.93%` (`dx`), exceeding `< 2%` (even pure EM `dP` is `3.67%`), due to steep `1/r` spatial shift at `g_em = 0.05` and finite `U_grav`. |

---

## Implementation Slips Caught & Fixed During Development (Plus Hostile Read AQ Audit)

1. **Basis orientation in `E_6^perp` vs `E_8^perp`:** Initial comparison put `[alpha_8, alpha_9, alpha_{10}, DELTA10]`, giving transposed off-diagonals relative to `[alpha_{10}, alpha_{11}, alpha_{12}, delta_9]`. Reversing `E_6^perp`'s `A_3` simple roots to `[alpha_{10}, alpha_9, alpha_8, DELTA10]` matched the `4 x 4` Gram matrix entry-for-entry.
2. **Cartan builder typo (`build_cartan(3)` vs `build_an(3)`):** Used `build_cartan(3)` (which builds `E_3 = A_2 + A_1`, not `A_3`!) inside the `E_{12}` `l = 3` irrep-peeling decomposition, causing an exact root-count mismatch until replaced with `build_an(3)`.
3. **Prime-level Peterson divisor in `l = 3` `E_{12}`:** Initial `c(r)` in `l = 3` omitted the Peterson `1/k` contribution `c(3*r_1) = (1/3)*mult(r_1)` (for roots where `r/3` is a root) and `2*r_1`, causing a `20`-state discrepancy on `e10_v12_check` until exact Peterson divisors `1, 2, 3` were summed.
4. **Periodic wrap & small-lattice ZB bias in `1D` `DwellFlip`:** Initial `(Nx = 80, T = 18, pk = 0.04)` had `A_0`/`h_{00}` wrap across boundaries and a `-0.0069` ZB/dispersion negative drift masking the weak `mu = 0.15` dwell signal; fixed cleanly with `Nx = 160, x0 = 74, pk = 0.16, T = 34` (verified `free_wrap_dx_check = -5.83e-13`).
5. **Hostile Read AQ catch (`run.py` line 1282 `finite_weyl_roots` unpacking bug):** `_, all_e8_sub = finite_weyl_roots(C8)` unpacked the `120` positive roots of `E_8` instead of all `240` roots, causing `(63, 120, 63)` to be mislabeled as out of `240`. True counts over all `240` `E_8` roots are `(126, 240, 126)/240` (`(63, 120, 63)/120` positive roots). Also qualified `rel_spread = 0.0` as charge-universality at fixed `mu = 0.25` (not mass-independent WEP) and added `88` real / `96` null-timelike breakdown for `l = 3` `126`.

---

## Honest Limits

1. **Non-uniqueness of the closing cut and parity twist (`tau`):** `node 9` is one cut among many (`CRY-407`), and even after fixing `E_8` (`s_1..s_8 = +1`) and preserving `A_2 = {11, 12}`, two `SO(1,3)` twists remain (`s_9 = +1` pure `delta_9` vs `s_9 = -1` `delta_9 + a_{10} + a_{12}` mod `2`), trading off spatial `A_i` ghost signs (`B(P,P) = -2` vs `+2`) and flipping the `n_9 = 1` `(248, 1)` multiplet in `E_{13}`.
2. **`so(16)` vs `E_8`, and `s_9 = -1` shift:** On split `E_{8(8)}`, `tau = I_c` leaves only `so(16)` (`120`-dim) compact; fixing all `248` generators compact requires an external real-form choice (`E_{8(-248)}`) outside standard `K(E_{12})`. Moreover, moving from `s_9 = +1` to `s_9 = -1` shifts the Cartan dual vector by `(alpha_{10} + alpha_{12}) mod 2` so the twist is no longer `delta_9` alone.
3. **First-order `E_{12}/K(E_{12})` dynamics vs decoupled `(S1)`:** As emphasized in Hostile Read AM, the `14`-component `(S1)` update uses independent second-order Householder steps on `(h_{\mu\nu}, A_\mu)` in a fixed Lorenz-like sector, NOT self-interacting Einstein-Yang-Mills equations derived from the `E_{12}/K(E_{12})` sigma model. Non-abelian `E_8` self-couplings and dynamical backreaction remain untested here.
4. **Gauge coupling still needs `U(1)` Cartan phase `exp(-i Q g A_0)`:** Pure dwell cannot preserve unitarity for repulsive charges at `theta_0 = 0` and predicts `F ~ m Q E` (`dP_ratio = 0.1945`). While `exp(-i Q g A_0)` solves both issues, it reintroduces a `U(1)` gauge phase alongside pure-dwell gravity (`ZERO exp(-i m Phi)` for gravity), leaving open why gauge symmetry acts by complex phase while gravity acts by dwell delay.
5. **Combined `Grav + EM` linearity misses `< 2%` at `g_em = 0.05`:** `6.47%` (`dP`) and `2.93%` (`dx`) nonlinear splitting at `g_em = 0.05` shows finite-displacement sampling across a steep `1/r` gradient (verified exact `0.0` pure-gravity WEP spread).
6. **Higher `E_{12}` gauge/Yukawa closure:** `126 + 126bar` (`SO(10)` Majorana / symmetry-breaking scalar candidate) enters at `E_{12}` `l = 3` (`n_9 = 3`), where `K(E_{12})` Lorentz spinors and dynamical Yukawa contractions remain unbuilt.

