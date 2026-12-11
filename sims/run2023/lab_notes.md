# Run 2023 Lab Notes: Complex Boost-Turn Fusion, 1D Higgs Ratio/Phase Scan, and Mercator Modem Bridge

## Searched First
1. `.venv/bin/python scripts/registry.py find Mercator modem tanh` and `.venv/bin/python scripts/seen.py Mercator modem tanh` (22 registry records, `HL-35`, `spine/the-hinge.md`, `CRY-1281`, `CRY-1312`, `CRY-1583`, `CRY-1584`, `CRY-1585`, `CRY-1771` / `sims/run2007/lab_notes.md`).
2. `.venv/bin/python scripts/registry.py find E38_Bm_rule mir_diff_min` and `.venv/bin/python scripts/seen.py E38_Bm_rule mir_diff_min` (`CRY-1779` / `sims/run2012/run.py`, `sims/run2021/`).
3. Inspected `SPINE-INDEX.md` (`The map at the modem`, `A mass joins left to right`), `src/python/physics/hinge.py`, `src/python/physics/labels.py`, `sims/run1926/pdg/*.json`, `sims/run1875/run.py` (`MZ_MEM`), and `notes/literature/pdg-ckm-2026.md`.
- **On file:** `CRY-1779` established that `E38_Bm_rule(mir_diff_min)` Plain `5-2` hits `|V_CKM|` within `max|dV|=0.0113` (`J_CKM = 0`) at `P=2X` (`c0`) and per-sector-mixed simultaneous 3-sector mass ratios within `4.911x` at `P=23`. `CRY-1771` established the 8 `c_8`-orbits of `E38` with exact rational orbit shares $\alpha_{38}^{\text{orb}}(r) = \langle r, K_8^{-2} r\rangle / \langle r, K_8^{-1} r\rangle$, $\omega_{38}^{\text{orb}} = 1 - \alpha_{38}^{\text{orb}}$. `HL-35` (`CRY-1583`, `CRY-1584`) gives the literal Mercator modem dictionary ($u = \omega - \alpha = \tanh\varphi$, $N = \alpha/\omega = e^{-2\varphi}$, $\psi^2 = (2\omega)^2$, $\operatorname{sech}^2\varphi = 4\alpha\omega$).
- **Not on file in this concise vectorized form:** a direct BEFORE-vs-AFTER Mercator modem comparison combining the true `CRY-1771` orbit shares (`K_8^{-2}/K_8^{-1}`), `E38` pocket shares (`n_38/2`), and boost/turn rapidities ($\Delta y_m$, $m\ln\lambda_{38}$) with complex boost fusion (`+ i*Om_m`, `+ i*Om_0`, `+ i*J`, `+ i*K8invJ`, `omega`) and a vectorized 1D Higgs ratio + unit-modulus complex phase scan $v(h_1)/v(h_2) = r e^{i\theta}$, verified at 70-dps `mpmath` under `std == bip_g8_tits`.

## Tested (`sims/run2023/run.py`)
- `241` lines (`< 250` budget), `7.06s` total wall-clock (`< 30s` budget).
- Exact integer/rational/`sympy` setup for $E_8$, $E_9$, $E_{38}$ (`SAL38_C` Salem polynomial, $\lambda_{38}$ and dual boost vectors $k_+, k_-$ solved in 70-dps `mpmath`), `Q_Tm` for $m \in [-26, 26]$, $J_{\text{mat}}$, $K_8^{-1}J$, `CRY-1771` orbit shares $u_{38}^{\text{orb}}(r) = 1 - 2\langle r, K_8^{-2} r\rangle / \langle r, K_8^{-1} r\rangle$, and full Lie-algebra Tits lift $\tilde{g}_8$ (`G8_WORD = [4,2,3,1,5,4,2,3,1,6,5,4,7,6,8]`, verified on all 13,440 `PAIRS_M1`).
- Carried BOTH labellings: `tick_frame_label` (5 places `1,2,3,4,X`, Plain `5-2` across all 10 pairs `P` in `strict` 3x3 and `wide` 3x4, `c0`/`trace`/`omega`) and `old_label` (Copies `1,2,3` `3x3` `up` subtable spot-check).
- Carried BOTH Coxeter orders (`standard` vs `bipartite`), verifying `std == bip_g8_tits` vs `bip_g8_roots_only` at 70-dps `mpmath` on the top 3 winners.
- Evaluated 55 operators (`OP_CATALOG`) at unit Higgs amounts `v(h) = 1`, and 16 operators (`SCAN_OPS`) across 1D real ratios $r \in [10^{-3}, 10^3]$ (`121` pts) and unit-modulus Higgs phases $e^{i\theta}$ (`72` pts) on `P=23` and `P=2X`.

## Predictions vs Results (Failed Predictions Plainly First)
1. **FAILED — `P1b` (boost-rapidity modem on `1` reaches `10/10` single-colour `up` rank 3):** `one|dy:sech2|real` reached only `r3(c0, tr, om) = (7, 9, 6)/10` (not `10/10`), and `T38_min|dy:sech2|real` stayed `(0, 9, 6)/10` (`0/10` on `c0`).
2. **FAILED — `P2a` (`Bm_min + i*K8invJ` on `P=2X` preserves `max|dV| ~ 0.01-0.05`):** On `P=2X`, `Bm_min|none|iK8invJ` shifted `max|dV|` up to `> 0.05` (overall best across 10 pairs was `0.0490` at `P=23 omega`, while `Bm_min|none|iOm_m` at `P=2X c0` gave `max|dV| = 0.0385` with `J = +2.051e-5` and `0.0423` in `strict`).
3. **FAILED — `P3a` (`BEFORE T_38` has `0` PDG hits `<= 1.3x` and `AFTER` splits flat `P=2X` `u/c=1.20, d/s=1.80` broadly):** Pure `T38_min|none|real` indeed had `0/10` `c0` rank 3 and `0` PDG hits, AND `T38_min|orbLR:N|real` (`P=23 trace wide`) hit `D <= 1.3x` at `1.257x`, **but** on `P=2X c0` `Bm_min|orbLR:sech2|real` barely shifted the flat ratios (`u/c = 1.21, d/s = 1.82`, vs `1.20, 1.80`), while `Bm_min|dy:sech2|real` broke `u/c` to `886.18` at the cost of raising `max|dV|` to `0.1568`.
4. **HELD:**
   - `P1a`: `std == bip_g8_tits` matched to `<= 5.93e-66` (Plain `5-2`) and `<= 3.42e-68` (Older `3x3`) on all 3 winners; `bip_g8_roots_only` diverged (`0.455` on `Winner#2` `omega`).
   - `P1c`: All complex fusions (`+ i*Om_m`, `+ i*K8invJ`, etc.) lifted `up` `(10,10,10)/10`, gave `0/10` `lep=c*dn`, and gave `J_CKM != 0` on `10/10` pairs (`trace` and `omega`).
   - `P2b`: 1D `v(h_1)/v(h_2)` reduced simultaneous `(U, D, L)` worst factor from `4.911x` (`CRY-1779` mixed) / `15.664x` (consistent) down to **`2.702x`** (`P=2X`, `Bm_min|none|iOm_0`, `c0`, `wide`, `s1`, `r = 70.795`, `U=2.70, D=2.51, L=2.13`; `MZ=2.60x` at `r=63.096`), and a pure unit-modulus phase $v(h_1) = e^{i\theta}$ (`-0.57+0.82j` on slot `14`, $|v|=1$) on `P=2X Bm_min|orbLR:sech2|real c0` turned on **`J_CKM = +1.48e-5`** while preserving **`max|dV| = 0.0106`**!
   - `P3a` (gap reduction): Zero-parameter `Bm_min|orbLR:psi2|real` lowered `CRY-1779`'s `4.911x` per-sector mixed metric to **`4.064x`** (`P=23`), `Bm_max|none|iOm_0` lowered consistent unit-amount `(cm,wide)` worst factor from `15.664x` to **`8.342x`** (`P=23 c0`), and `Bm_min|dy:psi2|real` (`P=23 omega wide`) hit **`max|dV| = 0.0078`** with **`J_CKM = +8.01e-7`**. Zero-parameter simultaneous 9-fermion `<= 1.3x` pass count remained `0`.

## Results: STRUCTURE vs READING

### STRUCTURE (exact mathematics, independent of measured guides)
1. **$\tilde{g}_8$-Tits invariance across `standard` and `bipartite`:** Using `G8_WORD = [4,2,3,1,5,4,2,3,1,6,5,4,7,6,8]` ($\det = -1$) and full Lie-algebra cocycle signs $\eta(r)$ (`G8_LIFT`), `std == bip_g8_tits` holds to `4.76e-66`, `5.93e-66`, `2.15e-66` (Plain `5-2`) and `1.97e-68`, `3.42e-68`, `1.97e-68` (Older `3x3` Copies `1..3`) on the top 3 winners, whereas dropping $\eta$ (`bip_g8_roots_only`) breaks `omega` colour sums by `0.455` (`Winner#2`).
2. **BEFORE vs AFTER Mercator Modem (`HL-35` & `CRY-1771`) on rank & $J_{\text{CKM}}$:**
   - Pure integer `T38_min|none|real` has `r3(c0, tr, om) = (0, 10, 9)/10`, `J!=0(tr, om) = (0, 4)/10`.
   - `Bm_min|none|real` has `(10, 10, 10)/10`, `J!=0 = (0, 10)/10`.
   - Adding `+ i*Om_m`, `+ i*K8invJ`, `+ i*Om_0`, `+ i*J`, or `orbLR:sech2 + i*K8invJ`, `orbH:N + i*Om_m` yields `(10, 10, 10)/10`, `lep=dn = 0/10`, and `J!=0(tr, om) = (10, 10)/10`.
   - On `T38_min`, dressing by `dy:sech2` leaves `r3 = (0, 9, 6)/10`; `one|dy:sech2|real` reaches `(7, 9, 6)/10`.

### READING (post-computation comparison against PDG 2026, `MZ_MEM`, and CKM 2026 guides)
1. **Zero-parameter Mercator Modem (`BEFORE` vs `AFTER`):**
   - On `CRY-1779`'s per-sector mixed metric (`P=23`), `Bm_min|none|real` (`4.911x`) improves under `CRY-1771` `E38` orbit-share modems to **`4.064x`** (`Bm_min|orbLR:psi2|real`), `4.581x` (`orbH:cosh2`), `4.658x` (`pktLR:N`), `4.686x` (`orbH:psi2`), `4.886x` (`orbLR:sech2`).
   - On consistent single `(cm, wide)` evaluation: `Bm_min|none|real` (`15.664x`) improves to **`8.342x`** (`MZ=9.73x`, `Bm_max|none|iOm_0 P=23 c0`) and **`11.897x`** (`Bm_min|orbLR:sinh|real P=13 omega wide`).
   - Individual sector `<= 1.3x` hits at unit `v=1`: `Bm_min|pktLR:N|real` (`P=24 c0`) hits `U = 1.214x`; pure integer `T38_min|orbLR:N|real` (`P=23 trace wide`) hits `D = 1.257x` (vs `0` hits for bare `T38_min`).
   - On CKM: bare `Bm_min|none|real` (`P=2X c0`) had `max|dV| = 0.0113, J = 0, u/c = 1.20, d/s = 1.80`. The `E38` orbit modem `Bm_min|orbLR:sech2|real` sharpens this to **`max|dV| = 0.0106`** with `|V_us| = 0.2252` (vs PDG `0.22517`), while `Bm_min|dy:psi2|real` (`P=23 omega wide`) reaches **`max|dV| = 0.0078`** (`V=(0.2179, 0.0423, 0.00865)`) with **`J_CKM = +8.01e-7`** (70 dps), and `Bm_min|none|iOm_m` (`P=2X c0 wide`) gives `max|dV| = 0.0385` with **`J_CKM = +2.051e-5`**.
2. **1D `v(h_1)/v(h_2)` Ratio & Complex Phase Scan (`P=23`, `P=2X`):**
   - Pure 1D real ratio (`s1`: `v(14) = 70.795` on `P=2X Bm_min|none|iOm_0 c0 wide`) compresses simultaneous `(U, D, L)` worst factor to **`2.702x`** (`U=2.70, D=2.51, L=2.13`, `MZ=2.60x` at `63.096`), but destroys CKM (`max|dV| = 0.936`).
   - Pure unit-modulus phase (`ph1`: `v(14) = -0.57 + 0.82i`, $|v|=1$, on `P=2X Bm_min|orbLR:sech2|real c0 wide`) turns on **`J_CKM = +1.48e-5`** while holding **`max|dV| = 0.0106`** (`V=(0.2176, 0.0504, 0.01175)`), leaving `u/c = 1.21, d/s = 1.69` flat (`ew = 487.3x`).
   - Combined 1D `max|dV| < 0.05` + `J != 0` best mass ratio is `ew = 32.933x` (`P=23 Bm_max|none|iOm_0 c0 wide s0`, `r=0.089`, `max|dV| = 0.0271`, `J = +1.96e-5`).

## Slips & Limits
- Initial drafts of `run.py` had a swapped `(kp, km)` eigenvector convention (`kp <-> km`, flipping `m -> -m`) and exceeded 250 lines (`449 -> 318 -> 307 -> 274 -> 241` lines); both were caught against `CRY-1779`'s `P=2X max|dV|=0.0113` and fixed before final output (`241` lines, `7.06s`).
- Fast scan runs in IEEE `float64`/`complex128` (`numpy`), with 70-dps `mpmath` + `bip_g8_tits` run only on the top 3 winners (and Older `3x3` `up` spot-check). Only `standard` and `bipartite` Coxeter orders were checked (not all 256 `E_9` orientations), and `Class C` was not re-scanned here (covered in `CRY-1779`). No simultaneous 9-fermion `<= 1.3x` + CKM `max|dV| < 0.03` pass was found in Plain `5-2` with zero or 1D parameters.

## New Relative to Which Record
- Relative to `CRY-1779` (`run2012`), `CRY-1771` (`run2007`), and `CRY-1583`/`HL-35`: fuses `E38_Bm_rule(mir_diff_min/max)` with `i*Om_m`, `i*Om_0`, `i*J`, `i*K8invJ`, `omega` colour sums, and a 1D complex Higgs ratio/phase scan; and executes a direct `BEFORE` vs `AFTER` Mercator modem test using `CRY-1771`'s true `K_8^{-2}/K_8^{-1}` orbit shares (`4.911x -> 4.064x` mixed, `15.664x -> 8.342x` consistent, `max|dV| = 0.0113 -> 0.0078`, and `P=2X` `max|dV|=0.0106, J=+1.48e-5` under a pure unit-modulus phase on `Bm_min|orbLR:sech2`).

## Next Computation
Test a **discrete 2-parameter `(1D ratio r, 1D phase e^{i\theta})` + `CRY-1771` orbit-modem** scan on Plain `5-2` `P=23`/`P=2X` OR combine `Bm_min|orbLR:psi2` / `Bm_min|orbLR:sech2` with `Class C` antisymmetry (`CRY-1779`/`CRY-1780`) to see whether separating the `u/c` splitting mechanism from the Higgs phase breaks the remaining `4.06x` / `2.70x` vs `max|dV|=0.0106` mass-CKM wall.
