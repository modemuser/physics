# Lab Notes: Run 2025 — Intermediate Carrier Modems Projected into E38

## 1. Searched First
Ran two distinct registry + repo searches before creating/running `run.py`:
- `.venv/bin/python scripts/registry.py find carrier pocket E13 E18 E25` and `.venv/bin/python scripts/seen.py carrier pocket E13 E18 E25`
  Found `CRY-1757` (run 1994: $E_{12}$ $\Phi_3$, $E_{13}$ $\Phi_8$, $E_{14}$ $\Phi_5$, $E_{15}$ carrier-only pockets; no steady count above $E_9$), `CRY-299` (run 1517: 5-rung ladder $E_9 \to E_{13} \to E_{18} \to E_{25} \to E_{38}$), `CRY-321` (tail invariance), `CRY-1774`, `CRY-1783` (run 2024: Copy-4 seesaw).
- `.venv/bin/python scripts/registry.py find E38 projector K8inv modem` and `.venv/bin/python scripts/seen.py E38 projector K8inv modem`
  Found `CRY-1771` (run 2007: $E_{38}$ $\Phi_{30}$ pocket projector $\Pi_{38}$, $K_8^{-1}$, 8 $c_8$-orbits with exact shares $\alpha_{38}, \omega_{38}$), `CRY-1782` (run 2023: `HL-35` Mercator modem + `Bm_min` on Plain `5-2`), `CRY-1781` (run 2022: `5x5 -> 3x3` `P`-seesaw on Plain `5-2`), `CRY-681`.
- Inspected `SPINE-INDEX.md` sections `The turn above E8` and `A mass joins left to right` / `Higgs and neutrinos: one slot`, and code in `sims/run1994/run.py`, `sims/run2007/run.py`, `sims/run2022/run.py`, `sims/run2023/run.py`, `sims/run2024/run.py`.

## 2. Tested & Formulas
- Exact rational projectors $\tilde{\Pi}_n = \tilde{B}_n^T G_n^{-1} \tilde{B}_n C_{38}$ in $E_{38}$ ($G_n = B_n C_n B_n^T$) for $(n, m) \in \{(12,3), (13,8), (14,5), (18,12), (25,18), (38,30)\}$ in both `std` and `bip` reflection orders, plus chained cascades $\Pi_{38}\tilde{\Pi}_{25}\tilde{\Pi}_{18}\tilde{\Pi}_{13}$ (`Casc13_18_25`), `Casc12_18_25`, and `Casc_all`.
- Principal squared cosines $\cos^2\theta_i = \operatorname{eig}(G_n^{-1} C_{n,38} G_{38}^{-1} C_{n,38}^T)$ with $C_{n,38} = \tilde{B}_n C_{38} B_{38}^T$, positive-definiteness of $V_n + V_{38}$, blind-root counts ($\tilde{\Pi}_n r = 0$ and $\Pi_{38}\tilde{\Pi}_n r = 0$), and induced shares in $V_{38}$:
  $$z_n(r) = \Pi_{38}\tilde{\Pi}_n(r, 0_{30}) = (u_n(r), 0, w_n(r)), \quad \alpha_n(r) = \frac{\langle u_n, u_n \rangle_{C_8}}{\langle z_n, z_n \rangle_{C_{38}}}, \quad \omega_n(r) = 1 - \alpha_n(r), \quad u = \omega_n - \alpha_n.$$
- `HL-35` Mercator modem functions $N(u) = (1-u)/(1+u)$, $\psi^2(u) = (1+u)^2$, $\operatorname{sech}^2(u) = 1-u^2$ on relativistic rapidity difference $u_{LR} = (u_L - u_R)/(1 - u_L u_R)$ and Higgs root $u_H = u_n(h)$.
- Composed $8\times 8$ Hermitian operators $h_Q = Q + \frac{i}{2}(Q J_{\text{mat}} - (Q J_{\text{mat}})^T)$ for:
  - $Q_n = (C_{38}\tilde{\Pi}_n)_{:8,:8}$ ($g_8$-conjugate),
  - $Q_{\text{KQK}, n} = C_8 K_8^{-1} C_8^{-1} Q_n K_8^{-1}$ ($g_8$-conjugate),
  - $Q_{\text{P38P}, n} = (\tilde{\Pi}_n^T C_{38} \Pi_{38} \tilde{\Pi}_n)_{:8,:8}$ and `Casc_13_18_25` (NOT $g_8$-conjugate),
  - `KQK_casc` using symmetrized product of $Q_{25}C_8^{-1}Q_{18}C_8^{-1}Q_{13}$ ($g_8$-conjugate).
- Tested on BOTH `tick_frame_label` Plain `5-2` (places `1,2,3,4,X`, with and without `run2022`'s `5x5 -> 3x3` `P`-seesaw, across all 10 pairs `P`, `cm in (c0, trace, omega)`, `wide in (False, True)`) and `old_label` Copy-4 `4x4 -> 3x3` seesaw (`only4_E12` and `TH_3p1_E12`), at zero free parameters and 1D ratio/phase scan (`rg` in `[1e-3, 1e3]`, `tg` in `[0, 2pi)`), scored against PDG 2026 (`sims/run1926/pdg/`, `notes/literature/pdg-ckm-2026.md`) and `MZ_MEM` as a guide only.

## 3. Failed Predictions Plainly First
1. **P1 (second part) FAILED:** I predicted $V_{12}(\Phi_3)$ and $V_{14}(\Phi_5)$ would have larger mean $\cos^2\theta$ with $V_{38}$ than $V_{13}(\Phi_8), V_{18}(\Phi_{12}), V_{25}(\Phi_{18})$. False: the means are `0.1938` ($E_{12}$) and `0.1729` ($E_{14}$) vs `0.2120` ($E_{13}$) and `0.2344` ($E_{18}$, largest mean!). Only $E_{25}$ (`0.1461`) is smaller because of its 6D tail.
2. **P4 FAILED for `Pi_38 Pi_n` and induced shares $(\alpha_n, \omega_n)$:** I predicted ALL projected operators and shares would satisfy `g8`-conjugacy (`std == bip_g8_tits`). False! While `Qn`, `KQK_n`, `KQK_casc`, and `K8inv` are **100% $g_8$-conjugate** (`std == bip_g8_tits` verified to `1.39e-67`, `4.55e-68`, `5.57e-69`), the full-$E_{38}$ composed projections `P38P_n`, `Casc_13_18_25`, AND ALL intermediate induced shares $u_n(r) = \omega_n(r) - \alpha_n(r)$ ($n < 38$) **break $g_8$-conjugacy**: $\max |u_{\text{std}}(r) - u_{\text{bip}}(g_8 r)|$ is `0.00092` ($E_{12}$), `0.1848` ($E_{13}$), `0.0109` ($E_{14}$), `0.1285` ($E_{18}$), `0.1993` ($E_{25}$), `0.0431` (`Casc13_18_25`), `0.4161` (`Casc12_18_25`), `0.1629` (`Casc_all`), vs `0.0` for `E38`! Cause: `E38` has node $9 = 0$ on $V_{38}$, decoupling $E_8$ from nodes $\ge 9$, whereas all intermediate pockets $V_{12}..V_{25}$ have nonzero node 9 and `g8` conjugates only $E_8$'s Coxeter order `std_ord(8) -> bip_ord(8)`, not the chain reflections $s_9 \dots s_n$.
3. **P5 (CKM part) & P7 (zero-param / 1D quality) FAILED:**
   - Un-seesawed Plain `5-2` zero-param best `max|dV|` was `0.0551` (worse than predicted `~0.01–0.05`, and with `J = 0` at `KQK_14_real P=14`), and 1D scan failed to reach `ew <= 10x` (`best ew = 21.834x` at `KQK_13_real P=24`, `dV = 0.996`).
   - `old_label` Copy-4 seesaw without multi-parameter $\lambda_{38}^k$ scalings gave `ew = 118.234x` at zero parameters and `ew = 21.159x` in 1D scan (`KQK_13_herm`, `only4_E12`), failing the predicted `ew <= 10x` and `all13` in `3x..12x`!

## 4. Results (STRUCTURE vs READING)
**STRUCTURE (exact mathematics, independent of measured values):**
- **Injection & positive-definiteness (`E12..E25 -> E38`):** For all five pockets, $V_n + V_{38}$ is positive definite (`pos = True`), $\Pi_{38}|_{V_n}$ has full rank `2, 4, 4, 4, 6`, and principal $\cos^2\theta \in (0, 1)$:
  - $E_{12}(\Phi_3)$: `[0.24829534, 0.13939217]`
  - $E_{13}(\Phi_8)$: `[0.42564810, 0.37879815, 0.02667720, 0.01675165]`
  - $E_{14}(\Phi_5)$: `[0.25786631, 0.18391258, 0.15552299, 0.09418104]`
  - $E_{18}(\Phi_{12})$: `[0.43030065, 0.32385225, 0.13680953, 0.04654600]`
  - $E_{25}(\Phi_{18})$: `[0.49503766, 0.18013661, 0.09317288, 0.08601100, 0.01955778, 0.00294586]`
- **Blind roots & induced shares:** `dir_blind == e38_blind` on all five pockets: `72` ($E_{12}$), `6` ($E_{13}$), `20` ($E_{14}$), `4` ($E_{18}$), `2` ($E_{25}$), `0` ($E_{38}$). Cascades: `Casc13_18_25` has rank `4` and `6` blind roots (`42` share values); `Casc12_18_25` and `Casc_all` collapse to rank `2` and `72` blind roots (`6` share values). For all $n < 38$ and all cascades, $(\alpha_n, \omega_n)$ is **not** constant on $c_8$-orbits (`orb_const = False`), splitting the 240 roots into `4, 31, 15, 39, 61` classes vs `8` at $E_{38}$.
- **Tits invariance dichotomy:** `Qn = (C_N Pi_N)[:8,:8]` and `KQK_n = C8 K8^-1 C8^-1 Q_n K8^-1` and `KQK_casc` are **exact $g_8$-conjugates** (`std == bip_g8_tits` to `1.39e-67`, `4.55e-68`, `5.57e-69` at 70-dps `mpmath` across both `tick_frame_label` and `old_label`). By contrast, `P38P_n`, `Casc_13_18_25`, and $u_n(r)$ depend on the tail reflection order (`std` vs `bip`) above node 8.

**READING (PDG 2026 / `MZ_MEM` guide only):**
- **Plain `5-2` without `P`-seesaw (`tick_frame_label`):** Zero-param best `ew = 25.665x` PDG (`46.89x` MZ, `dV = 0.2040`, `J = 0`, `KQK_13_real`, `P=24`, `c0`); best CKM `dV = 0.0551` (`KQK_14_real`, `P=14`, `ew = 107.09x`). 1D scan best `ew = 21.834x` (`KQK_13_real`, `P=24`, `s0=100`, `dV = 0.996`).
- **Plain `5-2` WITH `5x5 -> 3x3` `P`-seesaw (`tick_frame_label`):** Zero-param best `ew = 19.714x` PDG (`18.92x` MZ, `dV = 0.8835`, `KQK_14_real`, `P=3X`, `c0`); 1D scan best `ew = 14.722x` (`15.08x` MZ, `dV = 0.9101`, `J = -1.79e-2`, `KQK_14_real`, `P=3X`, `omega`, `s1 = 19.95`). No `HL-35` intermediate-modem dressing beat bare `KQK_14_real` or approached `run2022`'s `2.04x` or `run2023`'s `Bm_min` (`4.06x` / `2.70x`).
- **`old_label` Copy-4 `4x4 -> 3x3` seesaw:** Zero-param best `ew = 118.23x` (`KQK_25_real`, `only4_E12`); 1D scan best `ew = 21.159x` (`21.60x` MZ, `dV = 0.1937`, `J = -1.06e-4`, `KQK_13_herm`, `only4_E12`, `w4[1]=1000`).

## 5. Slips & Limits
- Initial draft was 407 lines and hit an `IndexError` in `bip_g8_tits` `gp()` filtering before fixing to filter `places(r)` prior to `tf`; trimmed cleanly to 249 lines and 29.68s runtime (`results.json`, `out.txt`).
- **Limits:** Tested `std` and `bip` orders only (not all 256 $E_9$ cuts or $W(E_N)$ tail conjugations $g_N$ for $N > 8$); did not fuse `KQK_n` with `E38`'s boost factor `Bm_min` (which was `run2023`'s driver) because the test isolated intermediate pocket projectors and `HL-35` shares on their own.

## 6. New Relative to Prior Records
- Relative to `CRY-1757`, `CRY-299`, `CRY-1771`: computes exact rational projections $\Pi_{38}\tilde{\Pi}_n$ and principal angles for all five intermediate carrier pockets $E_{12}..E_{25}$ into $E_{38}$, proves $V_n + V_{38}$ positive-definiteness and injectivity, enumerates blind roots and root-level $(\alpha_n, \omega_n)$ shares, and proves that $g_8$-conjugacy holds for $Q_n$ and $K_8^{-1}C_8^{-1}Q_n K_8^{-1}$ but fails for $\Pi_{38}\tilde{\Pi}_n$ and $u_n(r)$ due to nonzero node 9.
- Relative to `CRY-1781`, `CRY-1782`, `CRY-1783`: shows that replacing $E_{38}$ boost/orbit operators by intermediate pocket projections (`KQK_n`, `P38P_n`, cascades, `HL-35` $u_n$) alone gives `ew >= 14.7x` across Plain `5-2` (`noSS`/`Pss`) and `old_label` Copy-4 seesaw at zero/1D parameters.

## 7. Next Computation
Compute the exact $W(E_N)$ conjugation $g_N$ mapping `std_ord(N) -> bip_ord(N)` for $N = 13, 18, 25$ (whose $E_8$ restriction differs from $g_8$) to test whether `Pi_38 Pi_n` and $u_n(r)$ become invariant under $g_N$, and test whether combining `KQK_13` / `KQK_14` with `run2023`'s `E38` `Bm_min` boost breaks `run2023`'s `2.70x` mass-vs-CKM trade-off.
