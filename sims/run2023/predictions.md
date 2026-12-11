# Run 2023 Predictions: Fast Complex Boost-Turn & Mercator Modem Probe

**Closed before creating or executing `sims/run2023/run.py`.**

## Context Checked Before Predicting
- Searched twice with `.venv/bin/python scripts/registry.py find` and `.venv/bin/python scripts/seen.py`:
  1. `Mercator modem tanh` (22 records in registry, `HL-35` in `registry/headlines.json`, `spine/the-hinge.md`, `CRY-1281`, `CRY-1312`, `CRY-1583`, `CRY-1584`, `CRY-1585`, `CRY-1771`).
  2. `E38_Bm_rule mir_diff_min` (`CRY-1779` / `sims/run2012/run.py`, `sims/run2021/`).
- Inspected `SPINE-INDEX.md` (`The map at the modem`, `A mass joins left to right`), `src/python/physics/hinge.py`, `src/python/physics/labels.py`, `sims/run2007/lab_notes.md` (`CRY-1771` `E38` 8-orbit shares $\alpha_{38}^{\text{orb}} = \langle K_8^{-2}\rangle / \langle K_8^{-1}\rangle$, $\omega_{38}^{\text{orb}} = 1 - \alpha_{38}^{\text{orb}}$), `sims/run2012/run.py`, `sims/run1926/pdg/*.json`, `sims/run1875/run.py` (`MZ_MEM`), and `notes/literature/pdg-ckm-2026.md`.
- Carries both labellings (`tick_frame_label` 5 places `1,2,3,4,X` for Plain `5 - 2`, and `old_label` `3x3` copy subtables on top winners) and both Coxeter reflection orders (`standard` vs `bipartite` under the node-9-fixed Lie-algebra Tits lift `bip_g8_tits`).

---

## Pre-Registered Predictions

### P1. Exact Structure, Rank-3 Lifting, and `std == bip_g8_tits` Invariance
- **P1a (`std == bip_g8_tits`):** On the top winners, 70-dps `mpmath` evaluation under `standard` vs `bipartite` with the full Lie-algebra Tits lift $\tilde{g}_8$ (`bip_g8_tits`, carrying $\eta(a)\eta(b)\eta(h)$ cocycle signs and $g_8(r)$) will match identically (`< 1e-60`) for all singular values, CKM $|V|$, and $J_{\text{CKM}}$, while `bip_g8_roots_only` (dropping $\eta$) fails on 3-colour `trace` and `omega`.
- **P1b (`T_38` BEFORE vs `modem` AFTER rank-3 lifting):**
  - Pure integer `T_38(mir_diff_min/max)` gives `0/10` single-colour `up` rank 3 and `J_CKM = 0` (`c0`/`trace`).
  - Passing pure `1` or `B_38(m)` through boost-rapidity Mercator modems ($\tanh\Delta y_m, \operatorname{sech}\Delta y_m, \operatorname{sech}^2\Delta y_m, \sinh\Delta y_m, \cosh^2\Delta y_m$) will lift single-colour `up` to rank 3 on **10/10** pairs and break `lep = c * dn` on **10/10** pairs.
  - Passing pure integer `T_38(mir_diff_min/max)` through `E38` orbit-share modems (`CRY-1771` $\alpha_{38}^{\text{orb}} = \langle K_8^{-2}\rangle/\langle K_8^{-1}\rangle$) or boost-rapidity modems: **unknown** whether `T_38 * modem` reaches `10/10` or stays `<= 4/10` on single-colour `up` (since `T_38` has structural zero entries on some `up` pairs).
- **P1c (Complex fusion `J_CKM != 0`):** Fusing `E38_Bm_rule(mir_diff_min/max)` with `+ i*Omega_38(m)`, `+ i*Omega_38(0)`, `+ i*<a, J b>`, `+ i*<a, K8^-1 J b>`, `omega` colour sum, or complex Higgs phase $v(h_1)/v(h_2) = r e^{i\theta}$ will yield `10/10` `up` rank 3, `0/10` `lep = c*dn`, and $J_{\text{CKM}} \neq 0$ on **9..10/10** pairs.

### P2. Complex Boost Fusion & Fast 1D `v(h_1)/v(h_2)` Ratio/Phase Scan (`P=23`, `P=2X`, all 10 pairs)
- **P2a (Unit amounts on `P=2X`):** Adding `+ i*Omega_38(m)` or `+ i*<a, K8^-1 J b>` or `+ i*<a, J b>` to `E38_Bm_rule(mir_diff_min)` at `P=2X` will turn on $|J_{\text{CKM}}| \sim 10^{-4}\text{--}10^{-2}$ while preserving `max|dV|` near `0.01--0.05`; `omega` colour sum will shift CKM substantially (`max|dV| > 0.1`).
- **P2b (1D `v(h_1)/v(h_2)` ratio & phase scan):**
  - Scanning 1D real ratio $r \in [10^{-3}, 10^3]$ and 1D complex phase $e^{i\theta}$ ($\theta \in [0, 2\pi)$) on `P=23` and `P=2X` will bring individual sectors (`U`, `D`, `L`) below `1.3x`, and reduce the simultaneous 3-sector `(U, D, L)` worst ratio factor below `CRY-1779`'s `4.911x` down to **`~1.8x--3.0x`**.
  - A pure complex phase $v(h_1)/v(h_2) = e^{i\theta}$ (unit modulus) on real `E38_Bm_rule(mir_diff_min)` will turn on $J_{\text{CKM}} \neq 0$ (`~10^{-4}--10^{-2}`) without changing the modulus of `v(h)`.
  - **Unknown:** whether any 1D `v(h_1)/v(h_2) = r e^{i\theta}` solution simultaneously passes all 9 fermion masses within `1.3x` AND hits hierarchical PDG CKM (`max|dV| < 0.05`, $|J_{\text{CKM}}| \sim 3.16\times 10^{-5}$).

### P3. Literal Mercator Modem Bridge (`BEFORE` vs `AFTER`, zero continuous tuned parameters)
- **P3a (Closing integer gaps):**
  - `BEFORE` (`T_38(mir_diff_min/max)`): fails single-colour `up` rank 3 (`0/10`), gives `0` PDG/MZ sector hits `<= 1.3x`, and fails CKM (`max|dV| > 0.2` on trace).
  - `AFTER` (literal `HL-35` Mercator maps `tanh, sech, sech^2, sinh, cosh^2, N, psi^2` from `CRY-1771` `E38` orbit shares $\alpha_{38}^{\text{orb}}$, pocket shares $n_{38}/2$, and tower rapidities $m\ln\lambda_{38}$ / $\Delta y_m$): will lift rank 3 and produce single-sector `<= 1.3x` hits, split the flat `P=2X` `u/c = 1.20`, `d/s = 1.80` (`1.46` unaligned) ratios, and reduce the simultaneous 3-sector gap below `4.911x` (we predict `~2.5x--4.2x`).
  - We predict **0** zero-parameter simultaneous 9-fermion `<= 1.3x` passes; **unknown** whether any `CRY-1771` orbit-share or `sinh`/`cosh^2` modem closes simultaneous 3-sector masses below `2.0x` while preserving `max|dV| < 0.03`.
